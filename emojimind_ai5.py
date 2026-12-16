#!/usr/bin/env python3
"""
EmojiMind AI 3.0
================
An offline, rule-based conversational engine that replies ONLY with emojis.
Python 3.10+, standard library only (tkinter is optional and used for the GUI).

What's new in 3.0 (on top of 2.0)
---------------------------------
Understanding
  * Multilingual social phrases (Spanish, French, German, Italian, Portuguese,
    Hindi/Hinglish, Gujarati, Japanese) with accent folding
  * Safe expression engine: (2+3)*4, 15% of 200, "two plus two", square root of 81
  * Open-vocabulary objects: ~500 words map to emojis ("elephant" -> 🐘)
  * Compound messages: "hi, what time is it?" answers both parts
  * Many new accuracy rules (loss/grief, health, missed-bus stress, "no problem",
    "I miss you", proud-of-you vs proud-of-myself, life events ...)
  * New topics: nature, fashion, shopping, art, health, cooking, Indian food
Replies
  * 6 personas (classic, cute, cool, zen, hype, pro) switchable at runtime
  * Time-of-day aware greetings, weekday-aware dates, injectable clock
  * Games & tools: rock-paper-scissors (with score), magic 8-ball, fortune,
    random numbers/emoji, fun facts, dice, coin, clock, calculator
Tooling
  * Persistent settings, JSON/TXT export, emoji palette, /translate and /explain
  * One-shot mode (--say), richer CLI, structured logging, 150+ self tests (intents, maths, games, personas, export, fuzzing)

Usage
-----
    python emojimind_ai.py                     # GUI
    python emojimind_ai.py --cli               # terminal chat
    python emojimind_ai.py --say "hello"       # one reply, then exit
    python emojimind_ai.py --translate "I love pizza and my dog"
    python emojimind_ai.py --explain "🍕😂"
    python emojimind_ai.py --persona zen --cli
    python emojimind_ai.py --test              # run the built-in test-suite

Note: the bot's replies are always emoji-only. Interface text (menus, /help,
system notes) is ordinary text because it is UI, not the bot speaking.
"""

from __future__ import annotations

import argparse
import ast
import difflib
import hashlib
import json
import logging
import math
import os
import random
import re
import sys
import unicodedata
from collections import Counter, defaultdict, deque
from dataclasses import asdict, dataclass, field
from datetime import datetime
from functools import lru_cache
from pathlib import Path
from typing import Callable

__version__ = "3.0.0"
APP_NAME = "EmojiMind AI"
log = logging.getLogger("emojimind")

try:  # tkinter can be missing on minimal Python builds / headless servers
    import tkinter as tk
    from tkinter import filedialog, messagebox, ttk
    from tkinter import font as tkfont
except Exception:  # pragma: no cover
    tk = None

# ════════════════════════════════════════════════════════════════════════════
#  Emoji utilities
# ════════════════════════════════════════════════════════════════════════════

_EMOJI_BASE = (
    r"[\U0001F000-\U0001FAFF\u2600-\u27BF\u2B00-\u2BFF\u2190-\u21FF\u2300-\u23FF"
    r"\u25A0-\u25FF\u2900-\u297F\u00A9\u00AE\u203C\u2049\u2122\u2139\u3030\u303D"
    r"\u3297\u3299]"
)
_EMOJI_MOD = r"[\uFE0F\U0001F3FB-\U0001F3FF]"
EMOJI_RE = re.compile(
    r"[0-9#*]\uFE0F?\u20E3"                                   # keycaps  1️⃣
    r"|[\U0001F1E6-\U0001F1FF]{2}"                            # flags    🇯🇵
    rf"|{_EMOJI_BASE}{_EMOJI_MOD}?(?:\u200D{_EMOJI_BASE}{_EMOJI_MOD}?)*"  # ZWJ
)


def split_emojis(text: str) -> list[str]:
    """Split a string into emoji 'units' (ZWJ sequences, flags, keycaps...)."""
    return EMOJI_RE.findall(text)


def is_emoji_only(text: str) -> bool:
    return bool(text.strip()) and not EMOJI_RE.sub("", text).strip()


def emoji_key(unit: str) -> str:
    """Normalise an emoji for lookups (drop variation selector / skin tone)."""
    return re.sub(r"[\uFE0F\U0001F3FB-\U0001F3FF]", "", unit)


def keycaps(number_text: str) -> str:
    out = []
    for ch in number_text:
        if ch.isdigit():
            out.append(f"{ch}\uFE0F\u20E3")
        elif ch == "-":
            out.append("➖")
        elif ch == ".":
            out.append("🔸")
    return "".join(out)


# ════════════════════════════════════════════════════════════════════════════
#  Lexicon  (intent -> {phrase: weight})
# ════════════════════════════════════════════════════════════════════════════

S, M, W = 2.0, 1.4, 0.8          # strong / medium / weak evidence

LEXICON: dict[str, dict[str, float]] = defaultdict(dict)
SUBTOPICS: dict[str, dict[str, list[str]]] = defaultdict(dict)
RESPONSES: dict[str, list[str]] = {}


def add(intent: str, strong: str = "", medium: str = "", weak: str = "") -> None:
    for group, weight in ((strong, S), (medium, M), (weak, W)):
        for phrase in group.split("|"):
            phrase = phrase.strip()
            if phrase:
                LEXICON[intent][phrase] = max(weight, LEXICON[intent].get(phrase, 0))


def sub(intent: str, table: str, weight: float = 1.25) -> None:
    """Register topic keywords together with topic-specific emoji replies."""
    for line in table.strip().splitlines():
        keys, _, replies = line.partition("=")
        replies = replies.split()
        for key in keys.split("|"):
            key = key.strip()
            if key:
                SUBTOPICS[intent][key] = replies
                LEXICON[intent][key] = max(weight, LEXICON[intent].get(key, 0))


def pool(intent: str, replies: str) -> None:
    RESPONSES[intent] = replies.split()


# ── Social ──────────────────────────────────────────────────────────────────
add("greeting",
    strong="hello|hi|hey|heya|hiya|howdy|greetings|yo|sup|wassup|what is up|hey there|"
           "hi there|hello there|good afternoon|good evening|hello everyone|hi everyone",
    medium="nice to meet you|long time no see|hola|namaste|salaam|bonjour|konnichiwa")
add("morning",
    strong="good morning|rise and shine|top of the morning", medium="morning|mornin")
add("goodnight",
    strong="good night|goodnight|nighty night|sweet dreams|sleep well|sleep tight|night night",
    medium="going to bed|going to sleep|off to bed|heading to bed|go to bed|time for bed|"
           "bedtime|goodnite|nite")
add("goodbye",
    strong="bye|goodbye|bye bye|see you|see you later|see ya|cya|farewell|talk to you later|"
           "catch you later|peace out|signing off|got to go|have to go|gotta go|take care",
    medium="heading out|i am leaving|i am off|brb|catch you|until next time|adios|ciao",
    weak="later|leaving")
add("thanks",
    strong="thanks|thank you|thank you so much|thanks a lot|many thanks|much appreciated|"
           "appreciate it|i appreciate it|cheers|thankful|grateful",
    medium="appreciated|i owe you|you are a lifesaver|lifesaver|big thanks", weak="thank")
add("welcome",
    strong="you are welcome|welcome|np|my pleasure|anytime|any time|glad to help")
add("apology",
    strong="sorry|i am sorry|apologize|apologies|my bad|forgive me|my fault|i apologize",
    medium="oops|whoops|excuse me|did not mean|unintentional")
add("howareyou",
    strong="how are you|how are you doing|how do you do|how is it going|how is your day|"
           "how was your day|how have you been|how are you feeling|are you ok|are you okay|"
           "what are you doing|what are you up to|how you doing|how is life|what is new",
    medium="how about you|and you|what is going on")
add("identity",
    strong="who are you|what are you|are you a bot|are you a robot|are you an ai|are you ai|"
           "are you human|are you real|are you alive|what is your name|who made you|"
           "who created you|who built you|who programmed you|tell me about yourself|"
           "do you have feelings|are you sentient|introduce yourself|are you chatgpt|are you gpt",
    medium="your name|your creator|your developer")
add("capabilities",
    strong="what can you do|how do you work|how does this work|what do you do|how to use|"
           "how to use this|what are your features|what is this|explain yourself|"
           "what are you for", medium="features|capabilities|commands|instructions")
add("helpme",
    strong="help me|i need help|can you help me|please help|help please|need your help|"
           "can you help|sos", medium="assist me|assistance", weak="help")
add("compliment",
    strong="you are smart|you are clever|you are great|you are awesome|you are amazing|"
           "you are the best|you are cool|you are funny|you are sweet|you are helpful|"
           "you are brilliant|you are a genius|you are wonderful|you are good|you are kind|"
           "good bot|nice bot|best bot|smart bot|cool bot|good job|great job|nice job|"
           "well done|nice one|you rock|good boy",
    medium="impressive|genius|clever|smart|nice work|good work|great work|bravo|"
           "you are a legend|legend|goat")
add("insult",
    strong="you are stupid|you are dumb|you are useless|you are trash|you are bad|"
           "you are annoying|you are boring|you are the worst|you suck|stupid bot|dumb bot|"
           "useless bot|bad bot|shut up|shutup|go away|you are an idiot|you are wrong|"
           "you are ugly|you are garbage|worst bot|you are pathetic|you are lame",
    medium="idiot|moron|loser|worthless|stupid|dumb|useless|lame|pathetic")
add("affection",
    strong="i love you|love you|ily|i adore you|i like you|you are my best friend|xoxo|"
           "love you so much|my love|soulmate",
    medium="adore|sweet|hug|hugs|hug me|kiss|kisses|bestie|bff|crush|in love|"
           "my heart|darling|babe|sweetheart|cuddle|cuddles|romantic|girlfriend|boyfriend|"
           "fell in love",
    weak="love|loved|i love|miss you|heart|loving|lovely|aww|like you|cute|adorable")

# ── Positive feelings ──────────────────────────────────────────────────────
add("happy",
    strong="happy|joyful|delighted|cheerful|overjoyed|ecstatic|blissful|elated|"
           "on top of the world|feeling good|feeling great|feel good|feel great|doing great|"
           "doing well|doing good|in a good mood|good mood|great mood|best day|good day|"
           "great day|wonderful day|beautiful day|feeling blessed|blessed",
    medium="glad|pleased|content|wonderful|not bad|pretty good|pretty great|life is good|"
           "smiling|smile|grinning",
    weak="great|good|nice|fun|lucky|fortunate|cool|yay")
add("excited",
    strong="excited|thrilled|hyped|pumped|stoked|psyched|can not wait|woohoo|hooray|yippee|"
           "let us go|woo hoo|fired up|so pumped",
    medium="looking forward|party time|game time|bring it on|ready for|ready to|yass|whoop",
    weak="eager|woo")
add("achievement",
    strong="i did it|finally did it|passed|i passed|won|i won|winner|winning|victory|"
           "promoted|promotion|full marks|aced|nailed it|crushed it|killed it|got hired|"
           "got the job|got selected|got accepted|got admitted|graduated|graduation|"
           "top of the class|first place|first rank|got a raise|got engaged|got married|"
           "mission accomplished|achieved|accomplished|cleared the exam|cleared my exam|"
           "reached my goal|hit my goal|new record|personal best|got my license|got my degree",
    medium="completed|finished|made it|scored|selected|accepted|approved|hired|gg|well played|"
           "wp|qualified|cleared|got in|fixed it|solved it|it worked|it works",
    weak="success|successful|done with|finished my")
add("celebration",
    strong="congrats|congratulations|congratulation|celebrate|celebrating|celebration|party|"
           "partying|cheers to|hurray",
    medium="toast|champagne|fireworks|confetti|well deserved|proud of you|so proud|proud|"
           "hats off|kudos")
add("birthday",
    strong="birthday|happy birthday|bday|hbd|birth day", medium="candles|turning 18|turned")
add("holiday", strong="holiday|holidays", medium="festival|festivals")
add("relief",
    strong="phew|relieved|relief|thank god|thank goodness|no worries|no problem|never mind|"
           "it is fine|it is okay|it is ok|all good|all is well|everything is fine|i am fine|"
           "i am okay|i am ok|i am alright|i am good|better now|feeling better|much better|"
           "calm|calmer|relaxed|relaxing|peaceful|peace|serenity|breathe|deep breath|at ease|"
           "problem solved|finally over|it is over",
    medium="chill|chilling|fine|alright|cozy|cosy|comfortable|safe|recovered|healed|healing|"
           "improving|improved")
add("humour",
    strong="lol|lmao|lmfao|rofl|haha|hahaha|hehe|funny|hilarious|joking|i am dead|i died|"
           "died laughing|dying laughing|so funny|too funny|that is funny|lul|kek|"
           "cracking up|cracked up|bruh moment",
    medium="bruh|bro|dead|dying|joke|jokes|laugh|laughing|laughed|comedy|meme|memes|banter|"
           "roast|jk|just kidding|kidding|sarcasm|sarcastic|ironic|irony|clown|funniest|humor|"
           "humour",
    weak="ayo")
add("joke",
    strong="tell me a joke|say a joke|make me laugh|say something funny|tell a joke|"
           "another joke|one more joke|joke please|got any jokes|know any jokes|"
           "tell me something funny|tell me jokes|crack a joke|give me a joke",
    medium="joke|jokes")
add("motivation",
    strong="motivation|motivated|motivate|inspired|inspiration|inspire|i can do this|"
           "i will do it|never give up|do not give up|do not quit|keep going|stay strong|"
           "stay positive|determined|determination|hustle|grind|grinding|goals|my goal|"
           "new goal|resolution|discipline|i got this|you got this|believe in yourself|"
           "believe in me|let us do this",
    medium="effort|progress|improve|improvement|growth|ambition|ambitious|dream big|challenge|"
           "level up|work hard|hard work|persistence|perseverance|stay focused|focus|"
           "fresh start|new beginning|new chapter",
    weak="try|trying")
sub("motivation", """
good luck|best of luck|all the best|wish me luck|break a leg|fingers crossed = 🍀🤞 🍀💪✨ 🤞🌟
""", 1.8)

# ── Negative feelings ──────────────────────────────────────────────────────
add("sadness",
    strong="sad|depressed|unhappy|heartbroken|crying|tears|grief|grieving|devastated|miserable|"
           "hopeless|broken|broke up|breakup|dumped|passed away|died|funeral|lost my|"
           "lost someone|lost him|lost her|worst day|bad day|terrible day|awful day|rough day|"
           "hard day|failed|i failed|did not pass|did not make it|did not get in|rejected|"
           "rejection|laid off|got fired|i give up|give up|feeling down|not okay|not ok|"
           "not fine|not good|not well|not great|not doing well|not doing good",
    medium="upset|disappointed|disappointing|low|gloomy|empty|hurt|hurting|heartbreak|sorrow|"
           "cry|miss you|miss him|miss her|miss them|missing you|i miss|bad news|sad news|"
           "awful|terrible|horrible|unfortunately|regret|ashamed|guilty|guilt|failure|loss|"
           "fired|unlucky|not feeling well|not feeling good",
    weak="oof|sigh|unfortunate|pity|bummer|bummed|lost|down")
add("lonely",
    strong="lonely|loneliness|all alone|no friends|no one cares|nobody cares|nobody likes me|"
           "no one likes me|left out|isolated|ignored|abandoned|nobody understands me|"
           "no one understands me",
    medium="alone|by myself|friendless|unloved|unwanted|forgotten|invisible|excluded")
add("anger",
    strong="angry|furious|mad|rage|raging|livid|outraged|pissed|pissed off|fed up|fk you|"
           "fuck you|screw you|i hate you|hate you|i hate this|hate this|hate it|sick of|"
           "tired of|had enough|enough is enough|leave me alone|ticked off|infuriating|"
           "this sucks|sucks|bullshit",
    medium="annoyed|annoying|irritated|irritating|frustrated|frustrating|frustration|hate|"
           "hated|damn|dammit|damn it|fuming|bitter|resent|resentful|offended|disrespected|"
           "unfair|not fair|ridiculous|nonsense|stupid|dumb|useless|lame|done with this|"
           "done with you|screw this|crap|shit|fuck|bloody hell|argh|grr|smh|shaking head|wtf",
    weak="irritate|pointless|waste of time|ugh")
add("fear",
    strong="scared|afraid|terrified|terrifying|frightened|panic|panicking|panic attack|"
           "petrified|horrified|scary|creepy|nightmare|freaking out|freaked out|spooked|phobia|"
           "anxiety|anxious|nervous|worried|worrying",
    medium="fear|fearful|worry|worries|uneasy|on edge|stage fright|tense|dread|dreading|"
           "apprehensive|insecure|shaking|trembling|jittery|butterflies|doubt|danger|dangerous|"
           "threat|threatened|unsafe|haunted")
add("stress",
    strong="stressed|stress|stressful|overwhelmed|burnout|burned out|burnt out|overworked|"
           "swamped|too much to do|can not cope|can not handle|can not take it|falling apart|"
           "breaking down|losing my mind|deadline|deadlines|under pressure|pressure|"
           "exam tomorrow",
    medium="busy|hectic|chaos|chaotic|no time|workload|overload|overloaded|so much work|"
           "piling up|behind schedule|rushing|struggling|struggle|tough|hard time")
add("tired",
    strong="tired|sleepy|exhausted|drained|worn out|fatigue|fatigued|need sleep|need a nap|"
           "no energy|low energy|yawn|yawning|sleepless|insomnia|can not sleep|"
           "can not keep my eyes open|dead tired|knackered|zzz",
    medium="nap|napping|lazy|lethargic|wiped|wiped out|sluggish|need rest", weak="bed|sleep|rest")
add("sick",
    strong="sick|unwell|fever|headache|migraine|flu|cough|coughing|sneezing|sneeze|"
           "stomach ache|stomachache|stomach pain|nauseous|nausea|vomit|vomiting|covid|"
           "toothache|sore throat|runny nose|got a cold|have a cold|caught a cold|common cold|"
           "not feeling well|under the weather|feeling unwell|food poisoning|injured|injury|"
           "sprained|infection|allergies|allergy|dizzy|chills",
    medium="doctor|hospital|clinic|medicine|medication|pills|ache|aching|sore|pain|painful|"
           "surgery|ambulance|bleeding|dentist|vaccine|vaccination")
add("disgust",
    strong="disgusting|disgusted|gross|yuck|yucky|ew|eww|eugh|nasty|revolting|vile|repulsive|"
           "makes me sick|sickening|nauseating|cringe|cringey",
    medium="smelly|stink|stinks|rotten|filthy|dirty|moldy|rancid")
add("boredom",
    strong="bored|boring|boredom|nothing to do|nothing happening|dull|tedious|monotonous|"
           "same old|so slow|killing time|bored out of my mind",
    medium="meh|whatever|nothing new|no plans|nothing interesting|uneventful")
add("confusion",
    strong="confused|confusing|confusion|do not understand|do not get it|did not understand|"
           "did not get it|not getting it|what do you mean|what does that mean|makes no sense|"
           "no sense|wait what|i have no idea|no idea|lost me|puzzled|bewildered|baffled|"
           "perplexed|clueless|huh|come again|unclear|i am lost|what is going on",
    medium="i do not know|not sure|why though|how come|um|uh|unsure|uncertain|mixed up|"
           "weird|strange|odd",
    weak="lost|maybe|perhaps|wait")
add("surprise",
    strong="wow|woah|whoa|oh my god|oh my gosh|no way|unbelievable|shocked|shocking|"
           "can not believe|mind blown|mindblown|no freaking way|holy shit|holy crap|holy cow|"
           "holy moly|are you serious|you are kidding|you are joking|what the hell|"
           "what the heck|what the fuck",
    medium="wtf|seriously|really|insane|crazy|incredible|astonished|amazed|stunned|speechless|"
           "surprised|surprise|unexpected|plot twist|oh wow|that is wild|wild|that is crazy|"
           "that is insane",
    weak="oh|ooh")
add("thinking",
    strong="meaning of life|philosophy|philosophical|existence|existential|infinity|"
           "consciousness|universe|cosmos|multiverse|simulation|free will|what is the point|"
           "why are we here|afterlife|deep thoughts|overthinking|overthink|pondering|ponder|"
           "contemplating|wondering|i wonder|what if",
    medium="think|thinking|thought|thoughts|wonder|imagine|imagination|idea|ideas|theory|"
           "theories|hypothesis|curious|curiosity|reflect|reflection|dream|dreams|future|"
           "time travel|paradox|logic|mystery|brain|intelligence")
sub("thinking", """
space|galaxy|planet|planets|moon|stars|astronomy|telescope|mars|nasa|rocket|astronaut = 🌌✨ 🪐🔭 🚀🌠 👨‍🚀🌌
""", 1.5)
add("agree",
    strong="yes|yeah|yep|yup|yea|i agree|agreed|definitely|absolutely|of course|exactly|"
           "sounds good|got it|makes sense|will do|deal|sure thing",
    medium="ok|okay|sure|alright|right|true|fair|correct|indeed|understood|i see|noted|"
           "perfect|cool|affirmative|roger|sounds great")
add("disagree",
    strong="i disagree|disagree|not true|that is wrong|wrong|incorrect|false|nope|nah|"
           "absolutely not|definitely not|of course not|no thanks|no thank you|not really|"
           "not at all|hell no|certainly not",
    medium="no|negative|nay|never")

# ── Dynamic / utility ──────────────────────────────────────────────────────
add("time",
    strong="what time is it|what is the time|current time|time now|tell me the time|"
           "time please|what time", medium="the time|o clock")
add("date",
    strong="what day is it|what is the date|what date is it|date today|today is date|"
           "current date|which day is it|what day is today|what is today", weak="date")
add("dice",
    strong="roll a dice|roll a die|roll the dice|roll dice|throw a dice|dice|dice roll")
add("coin",
    strong="flip a coin|toss a coin|coin flip|coin toss|heads or tails|flip coin|toss coin")

# ── Topics (generic words; specific words live in sub() tables) ────────────
add("food",
    strong="hungry|starving|famished|delicious|yummy|tasty|mouthwatering|scrumptious|craving|"
           "cravings",
    medium="food|eat|eating|ate|dinner|lunch|breakfast|brunch|snack|snacks|meal|cook|cooking|"
           "cooked|recipe|restaurant|takeout|feast|menu|dessert|appetite|bake|baking|baked|"
           "kitchen|foodie|hunger")
add("drink", medium="thirsty|drink|drinks|drinking|caffeine|barista")
add("weather", medium="weather|forecast|temperature|climate|humid|humidity")
add("sports", medium="sports|match|team|score|stadium|tournament|league|playoffs|coach|"
                     "referee|goal|fans|athlete")
add("animals", medium="animal|animals|pet|pets|wildlife|zoo")
add("music", medium="music|song|songs|playlist|album|band|melody|beats|tune|tunes|lyrics|"
                    "singer|concert|spotify")
add("gaming", medium="game|games|gaming|gamer|console|controller|multiplayer|esports|stream|"
                     "streaming|twitch|noob|respawn|loot|quest|rpg|fps|speedrun|ranked|"
                     "video game", weak="play|playing|played|level")
add("movies", medium="movie|movies|film|films|cinema|netflix|series|episode|episodes|binge|"
                     "trailer|actor|actress|director|documentary|disney|hbo|tv show",
    weak="watching|watched|show")
add("travel", medium="travel|traveling|travelling|trip|vacation|journey|passport|visa|luggage|"
                     "hostel|booking|tour|tourist|sightseeing|abroad|backpacking|adventure|"
                     "explore|exploring|wanderlust|destination|itinerary")
add("money", medium="money|cash|salary|paycheck|payday|income|savings|invest|investing|"
                    "investment|stocks|stock market|crypto|bitcoin|bank|loan|debt|rent|bills|"
                    "expensive|cheap|price|budget|wealth|tax|taxes|shopping|sale|discount|"
                    "credit card|afford", weak="pay|paid|buy|bought|cost")
add("work", medium="work|working|job|boss|office|meeting|meetings|colleague|coworker|"
                   "coworkers|client|clients|project|projects|manager|career|interview|resume|"
                   "cv|email|emails|presentation|shift|overtime|workplace|remote|wfh|business|"
                   "startup|company|resign|resigned|unemployed|jobless|freelance")
add("study", medium="study|studying|studied|exam|exams|test|tests|quiz|homework|assignment|"
                    "assignments|school|college|university|class|classes|lecture|teacher|"
                    "professor|student|students|syllabus|revision|revise|thesis|dissertation|"
                    "essay|grades|grade|marks|result|results|semester|campus|library|learning|"
                    "learn|course|courses|degree|scholarship|tuition")
add("exercise", medium="exercise|exercising|workout|work out|gym|fitness|training|run|running|"
                       "jog|jogging|yoga|hike|hiking|swim|swimming|lifting|weights|cardio|"
                       "push ups|pushups|squats|marathon|sprint|stretching|cycling|biking|bike|"
                       "crossfit|pilates|gains|protein|diet|healthy|walk|walking|leg day|"
                       "meditation|meditate")
add("tech", medium="code|coding|coder|programming|programmer|developer|software|bug|bugs|debug|"
                   "debugging|python|java|javascript|html|css|api|server|database|computer|"
                   "laptop|keyboard|wifi|wi fi|internet|network|phone|smartphone|iphone|android|"
                   "app|apps|website|github|git|linux|windows|crash|crashed|error|errors|"
                   "exception|compile|deploy|deployment|ai|artificial intelligence|"
                   "machine learning|robot|robots|chatgpt|algorithm|data|cloud|hacker|hacking|"
                   "password|battery|charger|update|updates|download|install|gpu|cpu|ram|ssd")
add("family", medium="mom|dad|mother|father|mum|brother|sister|family|parents|grandma|grandpa|"
                     "grandmother|grandfather|baby|kids|son|daughter|friend|friends|wedding|"
                     "cousin|uncle|aunt|home")

# ── Topic sub-tables: keyword(s) = emoji replies ───────────────────────────
sub("food", """
pizza|pizzas = 🍕😋 🍕🤤 🍕🔥
burger|burgers|cheeseburger = 🍔🤤 🍔😋
sushi = 🍣😋 🍣🥢
ice cream|icecream|gelato = 🍦😍 🍨🤤
cake|cupcake|cupcakes = 🍰😍 🧁🤤
cookie|cookies|biscuit|biscuits = 🍪😋 🍪🥛
pasta|spaghetti|lasagna|macaroni = 🍝🤌 🍝😋
biryani|rice|curry|pulao = 🍛😋 🍛🔥
chocolate|brownie|brownies = 🍫😍 🍫🤤
fries|chips = 🍟😋 🍟🤤
taco|tacos|burrito|burritos = 🌮😋 🌯🤤
ramen|noodles|noodle|soup = 🍜😋 🍜🔥
salad|vegetables|veggies = 🥗🙂 🥦👍
steak|bbq|barbecue|grill = 🥩🔥 🍖😋
chicken|nuggets = 🍗😋 🍗🤤
pancake|pancakes|waffle|waffles = 🥞😋 🧇🤤
donut|donuts|doughnut|doughnuts = 🍩😍 🍩🤤
bread|toast|bagel|croissant = 🍞😋 🥐😍
cheese = 🧀😋 🧀🤤
egg|eggs|omelette = 🍳😋 🥚🙂
fruit|fruits|apple|banana|mango|strawberry|watermelon|grapes|orange = 🍎😋 🍌🙂 🍓😍 🍉🤤
popcorn = 🍿😋 🍿🎬
candy|sweets = 🍬😍 🍭🤤
samosa|kebab|dumpling|dumplings|momos = 🥟😋 🥟🤤
hotdog|hot dog = 🌭😋
""")
sub("drink", """
coffee|latte|espresso|cappuccino = ☕😌 ☕🔥 ☕✨
tea|chai|matcha = 🍵😌 🫖✨ 🍵🌿
bubble tea|boba = 🧋😍 🧋🤤
juice|smoothie|lemonade|milkshake|shake = 🧃😋 🥤😌 🍹😎
water|hydrate|hydration = 💧🙂 🚰👍
beer|beers = 🍺😎 🍻🙂
wine = 🍷😌 🍷✨
cocktail|cocktails|whiskey|vodka = 🍹😎 🍸✨ 🥃😏
soda|cola|coke|pepsi = 🥤😋 🥤🧊
champagne = 🍾🥂 🥂✨
hot chocolate|cocoa = ☕🍫 🍫😌
""")
sub("weather", """
rain|raining|rainy|drizzle|monsoon = 🌧️☔ 🌧️🫶 ☔🌂
snow|snowing|snowy|blizzard = ❄️☃️ 🌨️⛄ ❄️🧤
sunny|sunshine|sun|clear sky = ☀️😎 🌞😊 ☀️🕶️
hot|heat|heatwave|boiling|sweating = 🥵🔥 🌡️🥵 🧊😮‍💨
cold|freezing|chilly|frost = 🥶🧣 🥶☕ ❄️🧥
storm|thunder|lightning|thunderstorm = ⛈️⚡ 🌩️😮 ⚡🌧️
wind|windy|breeze = 🌬️🍃 💨🌳
fog|foggy|mist|misty = 🌫️👀 🌫️😶
cloud|clouds|cloudy|overcast = ☁️🙂 🌥️☁️
rainbow = 🌈✨ 🌈😍
hurricane|tornado|cyclone|typhoon = 🌪️😱 🌀⚠️
spring = 🌸🌷 🌼😊
summer = 🏖️☀️ 🍉😎
autumn = 🍂🍁 🍁☕
winter = ⛄❄️ 🧣☕
""")
sub("sports", """
football|soccer|fifa|premier league|la liga|champions league = ⚽🔥 ⚽🥅 🏟️⚽
cricket|ipl|wicket|batsman|bowler = 🏏🔥 🏏🙌
basketball|nba|dunk = 🏀🔥 🏀🙌
tennis|wimbledon = 🎾🔥 🎾🙌
baseball|mlb = ⚾🔥 ⚾🧢
nfl|american football|touchdown|quarterback = 🏈🔥 🏈🙌
f1|formula one|formula 1|racing|grand prix = 🏎️🏁 🏎️💨
swimming|swimmer = 🏊🌊
golf = ⛳🏌️
boxing|mma|ufc|wrestling = 🥊🔥 🥋💪
volleyball = 🏐🙌
badminton|table tennis|ping pong = 🏸🔥 🏓😄
hockey = 🏒🥅
rugby = 🏉💪
olympics|olympic = 🏅🌍 🥇🏟️
world cup = 🏆⚽ 🌍⚽🔥
trophy|medal|championship = 🏆🥇 🏅🙌
skiing|snowboarding = ⛷️❄️ 🏂🔥
""")
sub("animals", """
dog|dogs|puppy|puppies = 🐶🦴 🐕😍 🐶🫶
cat|cats|kitten|kittens = 🐱😸 🐈😻 🐱🫶
bird|birds|parrot = 🐦🎶 🦜✨
fish|goldfish = 🐟🫧 🐠✨
horse|horses|pony = 🐴🌾 🏇✨
rabbit|bunny = 🐰🥕 🐇✨
panda = 🐼🎋 🐼😍
monkey|monkeys = 🐵🍌 🙈🙉🙊
lion = 🦁👑 🦁🔥
tiger = 🐯🔥 🐅✨
elephant = 🐘💙 🐘✨
cow|cows = 🐮🥛
pig|pigs = 🐷😄
snake|snakes = 🐍😳 🐍⚠️
spider|spiders = 🕷️😱 🕸️😬
bee|bees = 🐝🍯 🐝🌻
butterfly = 🦋✨ 🦋🌸
turtle|tortoise = 🐢💚 🐢🐌
penguin = 🐧❄️ 🐧😍
dolphin|dolphins = 🐬🌊 🐬✨
whale = 🐳🌊 🐋💙
fox = 🦊✨ 🦊🍂
wolf = 🐺🌕 🐺🔥
bear = 🐻🍯 🐻🫶
frog = 🐸🍃 🐸😄
duck = 🦆💦 🦆😄
owl = 🦉🌙 🦉📚
unicorn = 🦄🌈 🦄✨
dinosaur|dino = 🦖🦕 🦖🔥
shark = 🦈🌊 🦈😱
chicken coop|rooster = 🐔🌅 🐓🌅
pets|pet = 🐾😍 🐾🫶
""", 1.2)
sub("music", """
guitar = 🎸🔥 🎸🎶
piano = 🎹✨ 🎹🎶
drums|drummer = 🥁🔥 🥁🎶
violin = 🎻✨ 🎻🎶
saxophone|trumpet = 🎷🎶 🎺🔥
sing|singing = 🎤🎶 🎤😄
dance|dancing = 💃🕺 🪩💃 🕺🔥
headphones|earphones = 🎧🎶 🎧🔥
dj|club = 🎧🪩 🪩🔥
karaoke = 🎤😂 🎤🔥
""", 1.3)
sub("gaming", """
minecraft = ⛏️🟩 ⛏️🏠
chess = ♟️🧠 ♟️🔥
playstation|ps5|xbox|nintendo = 🎮🔥 🎮😎
joystick|arcade = 🕹️😎 🕹️👾
""", 1.3)
sub("movies", """
horror = 😱🎬 🧟🎬
comedy = 😂🎬 🤣🍿
anime|manga = 🍥✨ 🎌🔥
popcorn|cinema = 🍿🎬 🍿😍
youtube|youtuber = ▶️📺 ▶️🔥
tiktok|reels = 📱🎵 📱😂
podcast = 🎙️🎧 🎙️✨
cartoon|cartoons = 📺😄 📺🎈
""", 1.3)
sub("travel", """
beach = 🏖️🌊 🏖️😎
mountain|mountains = 🏔️✨ ⛰️😍
road trip = 🚗🛣️ 🚙🎶
train = 🚆🌄 🚆✨
bus = 🚌👍
flight|plane|airport|airplane = ✈️🌍 ✈️🧳 🛫✨
hotel|resort = 🏨🛎️ 🏨😌
camping|camp = 🏕️🔥 🏕️🌲
cruise|ship = 🚢🌊
island = 🏝️😎 🏝️🌴
forest = 🌲🌿
desert = 🏜️🐪
paris = 🗼🥐
japan = 🇯🇵🍣 🗾⛩️
india = 🇮🇳✨ 🇮🇳🪔
usa|america = 🇺🇸🗽
uk|england|london = 🇬🇧☕ 🇬🇧🎡
france = 🇫🇷🥐
italy = 🇮🇹🍝
germany = 🇩🇪🍺
spain = 🇪🇸💃
canada = 🇨🇦🍁
australia = 🇦🇺🦘
brazil = 🇧🇷⚽
china = 🇨🇳🐉
mexico = 🇲🇽🌮
egypt = 🇪🇬🏺
korea = 🇰🇷✨
pakistan = 🇵🇰🌙
dubai|uae = 🇦🇪🏙️
""", 1.1)
sub("money", """
broke = 💸😭 💸🫠
payday|salary|paycheck = 💰🤑 💵🎉
rich|wealthy|millionaire|billionaire = 🤑💎 💰🏆
crypto|bitcoin = 🪙🚀 🪙📈
shopping|sale|discount = 🛍️💳 🛒🤩
bank = 🏦💼
invest|investing|investment|stocks|stock market = 📈💼 📊🤞
expensive = 💸😬 💸😮
cheap = 😏💵 🪙👍
debt|loan = 📉😰 💳😮‍💨
rent|bills = 🧾😮‍💨 🏠💸
budget = 🧮💵 📒✅
tax|taxes = 🧾😩
""", 1.3)
sub("work", """
meeting|meetings = 📅😴 🗓️💼
boss|manager = 👔😬 👔🫡
interview = 🧑‍💼🤞 🎤👔🍀
resume|cv = 📄✨ 📄💼
email|emails = 📧😮‍💨 📧✅
presentation = 📊🎤 📽️💪
overtime = 🕘😩 ⏰😮‍💨
wfh|remote = 🏠💻 🛋️💻
startup = 🚀💡 🚀🔥
business = 💼📈 💼✨
resign|resigned|quit = 🚪🚶 📦🚪
unemployed|jobless = 🔍💼🫂 💼🍀
freelance = 🧑‍💻💸 💻☕
""", 1.3)
sub("study", """
exam|exams|test|tests|quiz = 📝😰 📝🍀 📝💪
homework|assignment|assignments = 📚✏️ ✏️😮‍💨
school = 🏫🎒 🎒📚
college|university|campus = 🎓🏛️ 🎓✨
library = 📚🤫
math|maths = 🧮➕ 📐🧠
science = 🔬🧪 🧪✨
chemistry = 🧪⚗️
physics = ⚛️🍎 ⚛️🚀
biology = 🧬🦠 🧬🌿
history = 🏺📜 📜🏛️
geography = 🌍🧭 🗺️🌍
english|literature = 📖🖋️ 📚✨
grades|marks|result|results = 📊🤞 📊😬
thesis|dissertation = 📄🧠😵 📄💪
scholarship = 🎓💰✨
teacher|professor = 👩‍🏫📚 🧑‍🏫✨
lecture = 🧑‍🏫😴 🧑‍🏫📝
""", 1.3)
sub("exercise", """
gym|lifting|weights|gains|leg day = 🏋️💪 💪🔥
run|running|jog|jogging|marathon|sprint = 🏃💨 🏃🔥
yoga|stretching|pilates = 🧘✨ 🧘🌿
swim|swimming = 🏊🌊
cycling|bike|biking = 🚴💨 🚴🔥
hike|hiking = 🥾⛰️ 🥾🌲
walk|walking = 🚶🌳 🚶☀️
protein = 🥩💪 🥚💪
diet|healthy = 🥗🤝 🥗✨
push ups|pushups|squats = 💪😤 🏋️😤
meditation|meditate = 🧘🕯️ 🧘☁️
""", 1.3)
sub("tech", """
bug|bugs|debug|debugging = 🐛🔍 🐛😭➡️🔧
error|errors|exception|crash|crashed = 💥😵 🔥💻😱
python = 🐍💻 🐍✨
wifi|wi fi|internet = 📶🙏 📶😤
battery|charger = 🔋😬 🔌🔋
laptop|computer|keyboard = 💻✨ ⌨️🧠
phone|smartphone|iphone|android = 📱😌 📱✨
password = 🔑🤫 🔐✅
ai|robot|robots|chatgpt = 🤖✨ 🤖🧠
deploy|deployment = 🚀🤞 🚀✅
github|git = 🐙🌿 🐙💻
code|coding|programming|programmer|developer = 💻⌨️ 🧑‍💻✨ 🧑‍💻🔥
update|updates|download|install = ⬇️🔄 🔄😮‍💨
hacker|hacking = 🕵️💻 🕶️💻
""", 1.3)
sub("family", """
mom|mother|mum = 👩💛 👩🫶
dad|father = 👨💙 👨🫶
family|parents = 👨‍👩‍👧‍👦💛 🏠🫶
grandma|grandmother = 👵💕 👵🫶
grandpa|grandfather = 👴💕 👴🫶
baby = 👶🍼 👶💕
friend|friends = 🧑‍🤝‍🧑✨ 🫂😄
brother|sister|cousin = 🧑‍🤝‍🧑😄 🫶😄
home = 🏠💛 🏡🫶
wedding = 💒💍 👰🤵🎉
""", 1.0)
sub("holiday", """
christmas|xmas|merry christmas|santa|santa claus = 🎄🎅 🎁⛄ 🎄✨
new year|happy new year|new years|nye = 🎆🥂 🎇🎉 🥳🕛
halloween|trick or treat|spooky = 🎃👻 🦇🕸️ 🎃🍬
diwali|deepavali = 🪔✨ 🎆🪔 🪔🎇
eid|eid mubarak|ramadan|ramzan = 🌙✨ 🕌🌙 🌙🤲
valentine|valentines|valentine day|valentines day = 💘🌹 💝🫶 🌹💕
easter = 🐣🌷 🐰🥚
thanksgiving = 🦃🍂 🥧🦃
hanukkah|chanukah = 🕎✨
holi = 🎨🌈 💦🎉
independence day|republic day|national day = 🎆🎊
lunar new year|chinese new year = 🧧🐉 🏮🎆
""", 1.8)

# ── Question words (handled by structure rules, not the lexicon) ───────────
WH_WORDS = {"what", "why", "when", "where", "who", "whom", "which", "how", "whose"}
AUX_WORDS = {"is", "are", "am", "do", "does", "did", "can", "could", "will", "would",
             "should", "shall", "have", "has", "was", "were", "may", "might"}

# ════════════════════════════════════════════════════════════════════════════
#  v3 lexicon extensions
#  (additive: add() keeps the strongest weight seen for every phrase)
# ════════════════════════════════════════════════════════════════════════════

# ── Multilingual social phrases (Spanish, French, German, Italian, Portuguese,
#    Hindi / Hinglish, Gujarati, Japanese, ...). Accents are folded before lookup,
#    so "tschüss" is stored as "tschuss".
add("greeting",
    strong="salut|ciao|hallo|hej|ola|buenas|buenas tardes|guten tag|namaskar|namaskaram|"
           "sat sri akal|assalamu alaikum|salam|ni hao|ahoj|privet|shalom|jai shree krishna|"
           "jsk|ram ram|jai hind|vanakkam",
    medium="aloha|hallo zusammen|hey guys|hello guys")
add("morning",
    strong="buenos dias|bom dia|guten morgen|shubh prabhat|suprabhat|ohayo|ohayou|"
           "subah bakhair|good mornin")
add("goodnight",
    strong="buenas noches|bonne nuit|gute nacht|boa noite|shubh ratri|shubh raatri|"
           "shab bakhair|oyasumi|good nite|sweet dreams|nighty night")
add("goodbye",
    strong="au revoir|auf wiedersehen|tschuss|hasta luego|hasta la vista|hasta manana|"
           "a bientot|alvida|phir milenge|phir milte hain|sayonara|bis bald|bis spater|"
           "do svidaniya|tata bye|ta ta|aavjo|avjo|pachi malishu",
    medium="i have to run|got to run|gotta run|need to go|i must go|i should go|"
           "talk soon|speak soon|until tomorrow")
add("thanks",
    strong="gracias|muchas gracias|merci|merci beaucoup|danke|danke schon|vielen dank|"
           "obrigado|obrigada|grazie|shukriya|shukria|dhanyavad|dhanyavaad|dhanyawad|"
           "dhanyvad|arigato|arigatou|xie xie|spasibo|mahalo|aabhar|abhar|tack|"
           "thank u|thank you very much|thanks so much|thanks for everything|"
           "thanks for the help|thank you for your help|thanks for helping")
add("apology",
    strong="lo siento|desole|desolee|entschuldigung|es tut mir leid|maaf karo|maaf kijiye|"
           "maafi|maaf kar do|gomen|gomenasai|perdon|perdoname|please forgive me|"
           "i did not mean to|i did not mean it")
add("howareyou",
    strong="kaise ho|kaisa hai|kaisi ho|kya haal hai|kya haal|kaise hain aap|aap kaise hain|"
           "aap kaise ho|como estas|que tal|ca va|comment ca va|comment allez vous|"
           "wie geht es dir|wie gehts|wie geht es ihnen|kem cho|kem chho|su chale che|"
           "shu chale che|how is everything|how is everything going|how are things|"
           "hope you are well|hope you are doing well|how do you feel|are you feeling ok")
add("welcome",
    strong="de nada|de rien|bitte schon|no problem|no worries|no problemo|not a problem|"
           "it is nothing|do not mention it|happy to help|glad i could help|"
           "pleasure is mine|you got it|sure thing|kuch nahi|koi baat nahi|koi na")
add("affection",
    strong="te quiero|te amo|je taime|ich liebe dich|i love u|i luv you|luv you|luv u|"
           "love you|love u|pyaar karta hu|pyar karta hu|tumse pyaar|ti amo|ti voglio bene|"
           "saranghae|aishiteru|i adore you|you mean the world to me|you mean everything to me|"
           "i miss you|i miss u|miss you|miss u|missing you|i am missing you|i missed you|"
           "missed you|thinking of you|thinking about you|i am thinking of you|"
           "i care about you|i like you|i am in love|in love with you|falling for you|"
           "be mine|be my valentine|will you marry me|marry me",
    medium="in love|crush|my crush|sweetheart|darling|honey|babe|bae|pyaar|mohabbat|ishq")

# ── Accuracy fixes found while stress-testing 2.0 ──────────────────────────
add("happy",
    medium="mast|badhiya|bahut accha|bahut badhiya|khush|khushi|mazza|maza aa gaya|"
           "maja aa gaya|maja avi gayi|majama|sahi hai|mast hai|awesome|amazing|fantastic|"
           "wonderful|excellent|superb|fabulous|terrific|splendid|marvelous|delightful|"
           "lovely day|beautiful day|best day ever|made my day|so good|feeling good|"
           "feeling great|loving it|love it|so glad|glad to hear|great news|good news|"
           "i am pleased|i am thrilled|i am delighted|over the moon|on cloud nine|"
           "walking on air|best feeling|life is good|life is great|life is beautiful")
add("sadness",
    strong="udaas|dukhi|dukh|bura lag raha hai|dil toot gaya|dil tut gaya|man udaas|"
           "nothing matters|what is the point|no point in anything|i feel empty|i feel numb|"
           "feel hopeless|feeling hopeless|i feel worthless|life is hard|life is so hard|"
           "why is everything so hard|everything is hard|everything is going wrong|"
           "nothing is going right|nothing works|rest in peace|condolences|funeral|grieving|"
           "mourning|passed on|pass away|passing away|have passed away|lost someone|"
           "lost my mom|lost my dad|lost my mother|lost my father|lost my best friend|"
           "lost a loved one|heart hurts|my heart hurts|heart is broken|my heart is broken|"
           "heart aches|broke my heart|broken hearted|cried all night|cried myself to sleep",
    medium="hopeless|heartbroken|broken heart|breakup|break up|broke up|got fired|laid off|"
           "rough day|bad day|terrible day|worst day|hard time|going through a hard time|"
           "do not feel like doing anything|do not feel like doing much|"
           "do not feel like getting up|do not feel like talking|no motivation|"
           "have no motivation|lost motivation|feel down|feeling down|down today|not okay|"
           "not ok|i give up|everything sucks|my life sucks|life sucks|i feel like a failure|"
           "i am a failure|i feel lost|feeling lost|i feel so low|feeling low|feel low")
add("lonely",
    strong="i have no friends|no one likes me|nobody likes me|nobody cares|no one cares|"
           "i feel alone|i feel so alone|i am alone|all alone|feeling alone|nobody understands|"
           "no one understands me|nobody understands me|nobody talks to me|i have nobody|"
           "i have no one|i feel invisible|i feel left out|feel left out")
add("anger",
    strong="gussa|gusse mein|bahut gussa|dimag kharab|fed up|sick of this|sick and tired|"
           "had enough|i am furious|furious|livid|enraged|infuriating|outraged|pissed off|"
           "ticked off|so mad|drives me crazy|driving me crazy|makes me mad|makes me angry|"
           "this is ridiculous|unacceptable|how dare you|are you kidding me|what the hell",
    medium="pissed|irritated|irritating|frustrated|frustrating|fuming|seething|annoyed|"
           "sick of it")
add("stress",
    strong="missed the bus|missed my bus|missed the train|missed my train|missed my flight|"
           "missed the flight|stuck in traffic|traffic jam|lost my wallet|lost my phone|"
           "lost my keys|flat tire|power cut|phone broke|broke my phone|mad at me|"
           "angry at me|upset with me|disappointed in me|yelled at me|shouted at me|"
           "scolded me|too much work|so much work|too much to do|overworked|overwhelmed|"
           "burnt out|burned out|burnout|deadline is tomorrow|deadline tomorrow|running late|"
           "i am late|i am going to be late|running out of time",
    medium="deadline|deadlines|overtime|workload|under pressure|stressed out|panicking|"
           "freaking out|can not cope|can not handle|can not take it|too much pressure")
add("sick",
    strong="head hurts|my head hurts|head is hurting|stomach hurts|my stomach hurts|"
           "stomach ache|stomachache|back hurts|my back hurts|back pain|throat hurts|"
           "sore throat|tooth hurts|toothache|tooth ache|leg hurts|knee hurts|neck hurts|"
           "body aches|body ache|body pain|feeling dizzy|feel dizzy|i feel nauseous|migraine|"
           "food poisoning|chest pain|high fever|running a fever|i have a cold|i caught a cold",
    medium="aches|aching|nauseous|nausea|dizzy|cramps|painful|in pain|vomiting|"
           "throwing up|diarrhea",
    weak="hurts")
add("tired",
    medium="no energy|have no energy|low energy|can not sleep|insomnia|sleepless|worn out|"
           "drained|zero energy|barely awake|can not keep my eyes open|need a nap|need sleep")
add("insult",
    strong="you are not helpful|you are unhelpful|unhelpful|not helpful at all|you are no help|"
           "you are of no use|you are not useful|you do not understand me|you never understand|"
           "you make no sense|that makes no sense|you are not making sense|you are bad at this|"
           "you are terrible|you are awful|you are horrible|terrible bot|awful bot|"
           "horrible bot|you are so slow|you are boring|not helpful",
    medium="useless|unhelpful")
add("compliment",
    strong="proud of you|i am proud of you|you did great|you did well|well played|"
           "great answer|good answer|nice answer|you are doing great|you are doing well|"
           "you are so helpful|you are very helpful|that was helpful|that is helpful|"
           "that helped|very helpful|so helpful",
    medium="helpful|useful|talented|brilliant")
add("achievement",
    strong="proud of myself|i am proud of myself|i did it|i made it|i nailed it|i won|"
           "we won|i got selected|i got accepted|got accepted|got selected|got admission|"
           "i got the offer|got an offer|got the offer|offer letter|visa approved|i cleared|"
           "cleared the exam|cleared my exam|i qualified|qualified for|i topped|first rank|"
           "got a promotion|got promoted|first salary|got my salary|i graduated|graduated|"
           "graduation|got my degree|got a scholarship|passed my driving test|got my license",
    medium="new job|got a new job|got a raise|raise|bonus|promotion")
add("celebration",
    strong="getting married|got married|i am getting married|we are getting married|"
           "just got married|got engaged|i am engaged|we are engaged|engagement|new baby|"
           "having a baby|expecting a baby|we are expecting|baby shower|housewarming|"
           "bought a house|bought a car|new house|new car|new home|retirement|retired|"
           "mubarak|badhai|badhaai|shaadi|wedding bells|anniversary|happy anniversary",
    medium="i am pregnant|we are pregnant")
add("fear",
    medium="i am worried|worried|worrying|i am anxious|anxious|anxiety|scared of|afraid of|"
           "terrified|nervous|uneasy|dread|dreading|panic attack|nightmare|nightmares")

# ── New dynamic intents and games ──────────────────────────────────────────
add("rps",
    strong="rock paper scissors|rock paper scissor|play rock paper scissors|rps|janken|"
           "stone paper scissors|let us play rock paper scissors")
add("eightball",
    strong="magic 8 ball|magic eight ball|8 ball|eight ball|ask the oracle|shake the ball|"
           "ask the magic ball|consult the oracle")
add("fortune",
    strong="tell my fortune|tell me my fortune|my fortune|fortune teller|read my palm|"
           "read my future|predict my future|what is my future|horoscope|my horoscope|tarot|"
           "crystal ball|what does the future hold|lucky number|am i lucky|my luck|"
           "will i be lucky|what is in store for me|what does my day look like",
    medium="fortune|astrology|destiny|prediction|palm reading|zodiac")
add("random",
    strong="random number|pick a number|pick a random number|choose a number|give me a number|"
           "number between|random pick|surprise me|lottery numbers|lucky dip|random emoji|"
           "give me an emoji|pick an emoji|choose an emoji|random digit",
    medium="randomly")
add("funfact",
    strong="tell me something interesting|tell me a fun fact|tell me a fact|fun fact|"
           "fun facts|did you know|teach me something|something interesting|random fact|"
           "give me a fact|blow my mind|trivia|tell me a trivia|tell me something cool",
    medium="interesting fact|fact")
add("game",
    strong="play a game|let us play|let us play a game|play with me|want to play|"
           "i want to play|game time|play something|do you play games|any games|"
           "what games can you play|let us have some fun|entertain me|i want to have fun",
    medium="wanna play|lets play")

# ── New topics (reply sets are topic-specific, so 'volcano' != 'dress') ────
sub("nature", """
tree|trees|forest|jungle|woods = 🌳🍃 🌲✨ 🌴🌿
flower|flowers|garden|gardening|bloom|blossom|blossoms = 🌸🌼 🌷🐝 🌻✨
mountain|mountains|hill|hills = ⛰️😮 🏔️✨ 🌄⛰️
river|lake|waterfall|pond|stream = 🏞️💧 🌊🍃 💦🌿
ocean|sea|beach|waves|surf|surfing = 🌊🏖️ 🐚🌊 🏄🌊
sunset|sunrise|dawn|dusk = 🌅😍 🌇✨ 🌄😌
desert|dunes|sand = 🏜️🐪 🌵☀️
volcano|earthquake|tsunami|flood|cyclone|hurricane|tornado = 🌋😮 🌪️😰 🌊😟
snowfall|snowman|ski|skiing = ❄️☃️ ⛷️❄️ 🌨️✨
rainbow = 🌈😍 🌈✨
camping|campfire|trekking|trek = 🏕️🔥 ⛺🌲 🥾🏕️
nature|wildlife|environment|earth day = 🌍🌱 🌿🦋 🌎💚
climate|global warming|pollution = 🌍🌡️ 🌍😟
""", 1.3)
sub("fashion", """
dress|gown|saree|sari|lehenga|kurta|outfit|outfits|clothes|clothing = 👗✨ 👚😍 🥻✨
shoes|shoe|sneakers|sandals|heels|boots = 👟🔥 👠✨ 🥾😎
jacket|hoodie|sweater|coat|jeans|shirt|tshirt|trousers|pants|suit = 🧥😎 👕✨ 👖🔥
hat|scarf|gloves|socks = 🧢😎 🧣✨ 🧦😊
sunglasses|glasses|spectacles|specs = 🕶️😎 👓🤓
jewellery|jewelry|necklace|earrings|bracelet = 💍✨ 📿💎 💎😍
makeup|lipstick|perfume|skincare|nail polish|manicure = 💄✨ 💅😍 🧴✨
haircut|hairstyle|salon|barber|beard = 💇✨ 💈😎 ✂️💇
fashion|stylish|trendy|aesthetic = 👗🕶️ ✨😎 💃🔥
handbag|purse|backpack = 👜✨ 🎒😎
""", 1.3)
sub("shopping", """
shopping|shop|mall|store|market|bazaar = 🛍️😍 🛒✨ 🏬🛍️
sale|discount|coupon|cashback|bargain = 🏷️😍 🛍️🔥 💸🏷️
my order|ordered|delivery|parcel|package|courier|amazon|flipkart|swiggy|zomato|ebay = 📦🚚 📦😍 🚚💨
cart|checkout|buy|bought|purchase|purchased = 🛒✅ 🛍️✅ 💳🛒
refund|refunded = 💸↩️ 📦↩️
""", 1.3)
sub("art", """
art|artist|artwork|painting|paint|drawing|draw|sketch|canvas|illustration|doodle = 🎨✨ 🖌️🖼️ 🎨😍
photo|photos|photography|photograph|selfie|camera = 📸✨ 🤳😎 📷😍
museum|gallery|exhibition|sculpture|statue = 🏛️🖼️ 🗿✨ 🖼️🤩
design|designer|designing|logo|poster|figma|photoshop|canva = 🎨💻 ✏️📐 🖥️🎨
poem|poetry|poet|novel|writer|author|blog|blogging|diary|journal = ✍️📖 🖋️✨ 📝🌟
dance|dancing|dancer|ballet|choreography = 💃✨ 🕺🎶 🩰✨
theatre|theater|drama|acting|actor|actress = 🎭✨ 🎬🎭 🎤🎭
""", 1.3)
sub("sick", """
doctor|doctors|physician|checkup|clinic = 🩺🤝 🩺💙 🏥🩺
hospital|icu|emergency room|ambulance = 🏥🤝 🚑🏥 🏥🫂
medicine|medicines|medication|pills|pill|prescription = 💊🍵 💊🙂 💊🫂
dentist|tooth|teeth|cavity = 🦷🪥 🦷😬
vaccine|vaccination|injection|vaccinated = 💉🛡️ 💉😌
surgery|operation = 🏥🤞 🩺🤞💙
covid|corona|flu|virus|cough|fever|infection = 🤒🫂 🤧🍵 🌡️🫂
allergy|allergies|asthma = 🤧🌼 😮‍💨🫁
""", 1.2)
sub("food", """
cook|cooking|cooked|recipe|recipes|kitchen|chef = 👨‍🍳🔥 🍳😋 🧑‍🍳✨
bake|baking|baked|baker|bakery = 🧁🔥 🍞👨‍🍳 🥐😍
breakfast|brunch = 🍳☕ 🥞😋 🥐🍓
lunch|dinner|supper|meal|meals = 🍽️😋 🍛🔥 🥘😍
snack|snacks|munchies = 🍿😋 🍪🥤 🥨😄
dessert|sweets|mithai = 🍰😍 🍮✨ 🍧😋
biryani|curry|dosa|idli|samosa|paratha|roti|naan|dal|paneer|thali|pav bhaji|vada pav = 🍛🔥 🥘😍 🫓😋
""", 1.3)
sub("drink", """
chai|masala chai|tea = ☕🫶 🍵😌 ☕✨
""", 1.3)

pool("nature", "🌿😌 🌍💚 🌳✨ 🍃🦋")
pool("fashion", "👗✨ 😎👟 💅🔥 🕶️✨")
pool("shopping", "🛍️😍 🛒✨ 📦🚚 🏷️🔥")
pool("art", "🎨✨ 🖌️😍 📸🌟 🎭✨")
pool("funfact", "🐙3️⃣❤️ 🍯♾️⏳ 🦈⏳🌳 🐘🧠🏆 🍌🌿🔬 ⚡🌩️🔥🌡️ 🐝💃🗺️ 🌍🌊🌊🌊")
pool("game", "✊✋✌️❓ 🎲🎱🪙❓ 🎮➡️✊✋✌️ 🃏🎲✨")
pool("fortune", "🔮✨🍀 🔮🌟📈 🔮🌈🍀 🔮🌙🙏 🔮🚀💰 🔮💞🌹 🔮🌧️➡️🌈 🔮🧿🛡️")
pool("rps", "✊✋✌️❓")
pool("eightball", "🎱✅ 🎱❌ 🎱🤷 🎱🔮✨ 🎱🤔 🎱👍 🎱👎 🎱🌟")
pool("random", "🎲✨")

# ════════════════════════════════════════════════════════════════════════════
#  Reply pools  (every string below must be emoji-only; --test verifies it)
# ════════════════════════════════════════════════════════════════════════════

pool("greeting", "👋😎✨ 🙌😄 🫡🌟 👀👋 ✌️😊 🤗👋")
pool("morning", "☀️😊👋 🌅☕✨ 🌞🫶 🐓🌄😄")
pool("goodnight", "🌙😴💤 🌛✨😌 🛌💫 😴🌠🫶 🌃🧸💤")
pool("goodbye", "👋🥹✨ 🫡🌙 🚶💨👋 🤗👋💫 ✌️😊🌈")
pool("thanks", "🫶✨ 🤝😎 🥹💛 🙌💫 😊👍")
pool("welcome", "🤝😊 🫶😄 😎👍 🙌✨")
pool("apology", "🤝🥹 🫶💛 😌🕊️ 🤗✅ 💛🙏")
pool("howareyou", "😊👍 😎✨ 🙂🤖💬 🌟😄 🤖💚👍")
pool("identity", "🤖🧠💬 🤖✨ 🧠⚡🤖 🤖🎭😀")
pool("capabilities", "🤖➜💬😀🎭 🧮🎲🕐🪙😀 💬➜😀😢😡😍 🧠📖😀")
pool("helpme", "🫡🛟 🤝💪 🛟🤗 🆘➜🫂 🫶🤝")
pool("compliment", "🥹💛 😳🫶 😎🙏 🤖💖 🥰✨ 😊🙌")
pool("insult", "😅🫤 🥲🤖💔 😐🗿 🙃🤝 🤖😢")
pool("affection", "🫶🥹💖 ❤️‍🔥✨ 🥰💫 💗🫂 🤗❤️")
pool("happy", "😊✨ 😄🌈 🥰☀️ 😁👍 🙂💛")
pool("excited", "🥳🎉✨ 🔥🙌😎 🚀💫 🤩🌟🎊 ⚡😆🙌")
pool("achievement", "🏆🥳🔥 🎉👏😤 🚀🌟🥇 🫡🏆✨ 🥇🎊👏")
pool("celebration", "🥳🎉✨ 🎊🍾🥂 🪩🕺💃 🎈🎉😄 🎆🙌")
pool("birthday", "🎂🎉🥳 🎁🎈😄 🎂🕯️✨ 🥳🎁🍰 🎊🎂🫶")
pool("holiday", "🎉🌟🎊 ✨🎁🎉 🥳🎊 🌈🎉")
pool("relief", "😌🕊️ 😮‍💨🙏 😌🤝 🌤️😌 🍃😌")
pool("humour", "😭💀 💀🤣 🗿🍷 😂🤝 🤣👌")
pool("joke", "🐔🛣️❓➡️🏁😂 🐇💨😴💤🐢🚶🏁🏆😂 🧑‍💻🐛🔍😭➡️🔧✅😎 👻🚪🔍😱➡️🧛🤝😂 🍞🔪🍞😮‍💨➡️🥪😋")
pool("motivation", "💪🔥 🚀💯 🏁💪✨ ⚡🎯 🌟🫡💪")
pool("sadness", "🥺🫂💙 🌧️🫶 🫂💛🥹 🌦️🕊️ 💙🤗 😔🫂")
pool("lonely", "🫂💙 🤗🫶 👥💛 🫂🕯️ 💬🫂🤍")
pool("anger", "😤🫂 🌋😮‍💨 😑⚡ 🧘😤 🫶🍃")
pool("fear", "🫂💙🕊️ 😟🫶 🌤️🤍 🫶🧸 🛡️🫂")
pool("stress", "😮‍💨🫂 🧘🌿 ⏳💪🫶 🫂☕ 🛠️🤝")
pool("tired", "😴🫂 🛌💤 ☕😮‍💨 🥱🫶 🔋🔌")
pool("sick", "🤒🫂 💊🍵 🛌🌡️ 🤧🧣💛 🏥🤝")
pool("disgust", "🤢🫠 😖🚫 🤮🙈 😬🧼")
pool("boredom", "🥱🫠 🫥💤 🗿⌛ 😶‍🌫️ 🎲💡")
pool("confusion", "🤨❓🧐 🫤💭❓ 🤔⁉️ 🧩🧐 😵‍💫❓")
pool("surprise", "😲✨ 🤯😮 😳❗ 😮🫢 👀😲")
pool("thinking", "🌌🧠♾️ 🤔🌠 🧠💭✨ 🌌🧐 🪐🤔")
pool("agree", "👍✅ 🤝😌 👌😎 🫡👍 ✔️🙂")
pool("disagree", "🙅🤔 ❌🙂 🤨👎 🙅‍♀️✋")
pool("food", "🍽️😋 🤤🍴 😋👌 👨‍🍳🔥 🥄😍")
pool("drink", "🥤😌 🧋✨ 🍹😎 💧🙂 ☕😋")
pool("weather", "🌤️🙂 🌦️🧥 🌍☁️ 🌈😊")
pool("sports", "🏟️🔥 🥅🙌 🏆💪 ⚽🏀🎾 📣🏅")
pool("animals", "🐾😍 🦁🐯🐻 🐶🐱🐰 🌿🦋🐢")
pool("music", "🎶😌 🎧🔥 🎵🕺 🎼✨ 🎤🎶")
pool("gaming", "🎮🔥 🕹️😎 🎮🏆 👾🎮")
pool("movies", "🎬🍿 📺✨ 🍿😍 🎥🤩")
pool("travel", "✈️🌍✨ 🧳🗺️ 🌅🧭 🚆🌄 🏝️😎")
pool("money", "💰📈 💵🤔 💸😅 🏦✨")
pool("work", "💼🫡 🖥️⚙️ 📅💪 👔✅ ☕💼")
pool("study", "📚🧠 ✏️📝✨ 🎓🚀 🤓📖 🧑‍🎓💪")
pool("exercise", "💪🏋️ 🏃💨 🧘✨ 🥵💪 🚴🔥")
pool("tech", "💻✨ ⌨️🧠 🤖⚙️ 🛠️🔧 📡💡")
pool("family", "👨‍👩‍👧‍👦💛 🏠🫶 🤗💞 🫶🏡")
pool("question", "🤔❓ 🧐💭 👀❔ 🧠💡❓ 🤷❓")
pool("default", "👀✨ 🗿 🤔💭 😎🤝 🫡 🧐👂")
pool("crisis", "🫂💙📞🤝 💙🫂🕊️📞 🤝💙🫂")

YESNO = {
    "yes": ["👍✅", "👌😎", "😄👍", "✅🙂"],
    "no": ["👎❌", "🙅😅", "🙂🚫", "❌🤷"],
    "maybe": ["🤷🤔", "⚖️🤷", "🌓🤔"],
}
JOKES_FALLBACK = RESPONSES["joke"]

# Context-aware reply sets
REPEAT_GREETING = ["👀😄", "🤭👋", "😄🔁👋"]
PERSISTENT_NEGATIVE = ["🫂💬❓", "🤗💙👂", "🫶👂💭", "💙🫂🕯️"]
AFTER_NEGATIVE = {
    "thanks": ["🤗💛", "🫂🌈", "💙🤝"],
    "agree": ["🫂👍", "🤝💙"],
    "recover": ["🌈🥹✨", "🥹🫶🌤️", "😌🌈👏"],
}
ECHO_SHORT = ["👂✨", "💬➡️", "🧐👂"]

# ── Polarity (for mood tracking and negation handling) ─────────────────────
POSITIVE = {"morning", "thanks", "welcome", "compliment", "affection", "happy", "excited",
            "achievement", "celebration", "birthday", "holiday", "relief", "humour", "joke",
            "motivation", "agree"}
NEGATIVE = {"sadness", "lonely", "anger", "fear", "stress", "tired", "sick", "disgust",
            "boredom", "insult", "disagree", "crisis"}
POLARITY = {**{k: 1 for k in POSITIVE}, **{k: -1 for k in NEGATIVE}}
FLIP = {"compliment": "insult", "insult": "compliment", "agree": "disagree",
        "disagree": "agree"}

# Tie-break priority (earlier = wins when scores are close)
PRIORITY = [
    "crisis", "sadness", "lonely", "fear", "anger", "stress", "sick", "tired",
    "achievement", "birthday", "excited", "celebration", "happy", "affection", "thanks",
    "apology", "joke", "humour", "compliment", "insult", "howareyou", "identity",
    "capabilities", "helpme", "time", "date", "dice", "coin", "rps", "eightball", "fortune", "random", "funfact", "game", "greeting", "morning",
    "goodnight", "goodbye", "welcome", "relief", "surprise", "disgust", "confusion",
    "boredom", "thinking", "motivation", "agree", "disagree", "holiday", "food", "drink",
    "weather", "sports", "animals", "music", "gaming", "movies", "travel", "money", "work",
    "study", "exercise", "tech", "family", "nature", "fashion", "shopping", "art",
    "question", "yesno",
]
PRIORITY_INDEX = {name: i for i, name in enumerate(PRIORITY)}

# ════════════════════════════════════════════════════════════════════════════
#  Index, vocabulary and text normalisation
# ════════════════════════════════════════════════════════════════════════════

INDEX: dict[str, list[tuple[str, float]]] = defaultdict(list)
_BOOSTERS = {"very", "so", "really", "extremely", "super", "truly", "deeply", "hella",
             "fucking", "freaking", "completely", "utterly", "insanely", "terribly",
             "awfully", "literally", "slightly", "mildly"}
for _intent, _entries in LEXICON.items():
    for _phrase, _weight in _entries.items():
        # prepare() strips intensifiers from user text, so strip them from phrases too
        _kept = [w for w in _phrase.split() if w not in _BOOSTERS]
        _key = " ".join(_kept) if len(_kept) >= 2 else _phrase
        INDEX[_key].append((_intent, _weight))
MAX_NGRAM = max(len(p.split()) for p in INDEX)

NEGATORS = {"not", "no", "never", "nothing", "nobody", "hardly", "barely", "without",
            "neither", "nor"}
INTENSIFIERS = {"very", "so", "really", "extremely", "super", "truly", "deeply", "hella",
                "fucking", "freaking", "completely", "utterly", "insanely", "terribly",
                "awfully", "literally"}
DIMINISHERS = {"slightly", "mildly"}
# Words that only count at the start of a clause or in very short messages
START_ONLY = {"ok", "okay", "sure", "right", "true", "fair", "correct", "no", "fine",
              "cool", "perfect", "alright", "yes"}

WORD_MAP = {
    # contractions typed without an apostrophe
    "dont": "do not", "cant": "can not", "wont": "will not", "isnt": "is not",
    "arent": "are not", "wasnt": "was not", "didnt": "did not", "doesnt": "does not",
    "couldnt": "could not", "shouldnt": "should not", "wouldnt": "would not",
    "havent": "have not", "hasnt": "has not", "im": "i am", "ive": "i have",
    "youre": "you are", "thats": "that is", "whats": "what is", "hows": "how is",
    "whos": "who is", "theres": "there is", "lets": "let us", "its": "it is",
    # chat slang
    "u": "you", "ur": "your", "r": "are", "pls": "please", "plz": "please",
    "thx": "thanks", "thnx": "thanks", "tnx": "thanks", "ty": "thanks", "tysm": "thanks",
    "omg": "oh my god", "idk": "i do not know", "gm": "good morning", "gn": "good night",
    "ily": "i love you", "bc": "because", "cuz": "because", "rn": "right now",
    "wyd": "what are you doing", "hbu": "how about you", "ttyl": "talk to you later",
    "gtg": "got to go", "g2g": "got to go", "nvm": "never mind", "tho": "though",
    "k": "okay", "kk": "okay", "ok": "okay",
}
# note: "ok" -> "okay" keeps a single spelling in the lexicon ("ok" stays for phrases)
WORD_MAP.pop("ok")

COMMON_WORDS = {
    "there", "their", "these", "those", "would", "could", "should", "about", "after", "again",
    "before", "being", "other", "where", "which", "while", "thing", "things", "today",
    "tomorrow", "tonight", "yesterday", "people", "because", "really", "pretty", "never",
    "always", "something", "everything", "anything", "someone", "everyone", "going", "doing",
    "feeling", "having", "getting", "making", "taking", "coming", "looking", "wanting",
    "through", "thoughts", "shaken", "mighty",
}

REGEX_RULES: list[tuple[re.Pattern, str, float]] = [
    (re.compile(r"^(?:a?ha){2,}h?$|^(?:he){2,}h?$|^h[ea]+h[ea]+h?$"), "humour", 1.9),
    (re.compile(r"^lo+l+(?:ol)*$|^lm+f?a+o+$|^rofl+$|^lul+$"), "humour", 1.9),
    (re.compile(r"^(?:ew+|eugh+)$"), "disgust", 1.6),
    (re.compile(r"^ug+h+$"), "anger", 0.9),
    (re.compile(r"^wo+w+$|^whoa+$|^woah+$"), "surprise", 1.5),
    (re.compile(r"^(?:ya+y+|ya+ss+|woo+hoo+)$"), "excited", 1.8),
    (re.compile(r"^aw+w*$"), "affection", 0.9),
    (re.compile(r"^hm+$|^hmm+$"), "thinking", 1.2),
    (re.compile(r"^oo+f+$"), "sadness", 0.8),
    (re.compile(r"^(?:ye+s+|yee+t)$"), "agree", 1.6),
    (re.compile(r"^(?:no+pe+|na+h+)$"), "disagree", 1.6),
    (re.compile(r"^(?:hi+|hey+|hel+o+|heyy+)$"), "greeting", 1.8),
    (re.compile(r"^b+y+e+$"), "goodbye", 1.8),
]

VOCAB: set[str] = {w for phrase in INDEX for w in phrase.split()}
VOCAB |= INTENSIFIERS | DIMINISHERS | WH_WORDS | AUX_WORDS | NEGATORS
FUZZY_VOCAB = sorted(w for w in VOCAB if len(w) >= 6 and w.isalpha())

CRISIS_RE = re.compile(
    r"\b(kill myself|killing myself|want to die|wanna die|end my life|ending my life|"
    r"end it all|suicid\w*|self[ -]?harm|hurt myself|harm myself|do not want to live|"
    r"don't want to live|dont want to live|no reason to live|better off without me|"
    r"take my own life|cut myself)\b"
)
MATH_RE = re.compile(
    r"^(?:what(?:'s| is)|whats|calculate|compute|solve)?\s*"
    r"(-?\d+(?:\.\d+)?)\s*([+\-*/x×÷^%])\s*(-?\d+(?:\.\d+)?)\s*[=?]*\s*$"
)
DIM_RE = re.compile(r"\b(?:a little bit|a little|a bit|kind of|sort of|kinda|sorta|somewhat)\b")


def _elongation_variants(word: str) -> list[str]:
    out = [word[:m.start()] + m.group(1) + word[m.end():]
           for m in re.finditer(r"(.)\1+", word)]
    out.append(re.sub(r"(.)\1+", r"\1", word))
    return out


@lru_cache(maxsize=8192)
def canon(word: str) -> str:
    """Repair elongations ('helloo'->'hello') and small typos ('excitd'->'excited')."""
    if len(word) < 3 or not word.isalpha() or word in WORD_MAP or word in VOCAB:
        return word
    if any(rx.match(word) for rx, _, _ in REGEX_RULES):
        return word
    for variant in _elongation_variants(word):
        if variant in VOCAB or variant in WORD_MAP:
            return variant
    if len(word) >= 6 and word not in COMMON_WORDS:
        for cand in difflib.get_close_matches(word, FUZZY_VOCAB, n=3, cutoff=0.86):
            inflection = cand.startswith(word) or word.startswith(cand)  # thinks/think
            if cand[0] == word[0] and abs(len(cand) - len(word)) <= 2 and not inflection:
                return cand
    return word


def expand_contractions(t: str) -> str:
    t = re.sub(r"\bwon't\b", "will not", t)
    t = re.sub(r"\bcan't\b", "can not", t)
    t = re.sub(r"\bcannot\b", "can not", t)
    t = re.sub(r"\bshan't\b", "shall not", t)
    t = re.sub(r"\bain't\b", "is not", t)
    t = re.sub(r"\blet's\b", "let us", t)
    t = re.sub(r"n't\b", " not", t)
    for suffix, full in (("m", "am"), ("re", "are"), ("ve", "have"),
                         ("ll", "will"), ("d", "would"), ("s", "is")):
        t = re.sub(rf"'{suffix}\b", f" {full}", t)
    return t.replace("'", "")


@dataclass
class Clause:
    words: list[str]
    mods: list[float]
    contrast: bool = False        # clause introduced by but/however/though...


def fold_accents(text: str) -> str:
    """'tschüss' -> 'tschuss', 'cumpleaños' -> 'cumpleanos' (emoji are untouched)."""
    return "".join(c for c in unicodedata.normalize("NFKD", text) if not unicodedata.combining(c))


def prepare(text: str) -> tuple[list[Clause], int, int]:
    """Normalise text -> clauses of (words, intensity modifiers)."""
    t = fold_accents(text.lower()).replace("’", "'").replace("‘", "'")
    t = re.sub(r"([a-z])\1{2,}", r"\1\1", t)           # sooooo -> soo
    t = expand_contractions(t)
    t = t.replace("-", " ")
    t = re.sub(r"[^a-z0-9\s.,;!?]", " ", t)
    t = DIM_RE.sub(" slightly ", t)
    t = re.sub(r"\b(but|however|although|though|yet)\b", " ¦ ", t)
    t = re.sub(r"[.,;!?]+", " | ", t)

    clauses: list[Clause] = []
    boosters = dims = 0
    contrast_next = False
    for part in re.split(r"(¦|\|)", t):
        part = part.strip()
        if part == "¦":
            contrast_next = True
            continue
        if part == "|":
            continue
        if not part:
            continue
        raw_words: list[str] = []
        for w in part.split():
            expansion = WORD_MAP.get(w)
            if expansion:
                raw_words.extend(expansion.split())
            else:
                raw_words.append(canon(w))
        words: list[str] = []
        mods: list[float] = []
        pending = 1.0
        for i, w in enumerate(raw_words):
            last = i == len(raw_words) - 1
            if w in INTENSIFIERS and not last:
                pending, boosters = 1.3, boosters + 1
                continue
            if w in DIMINISHERS and not last:
                pending, dims = 0.75, dims + 1
                continue
            words.append(w)
            mods.append(pending)
            pending = 1.0
        if words:
            clauses.append(Clause(words, mods, contrast_next))
        contrast_next = False
    return clauses, boosters, dims


# ── Emoji the *user* sends ─────────────────────────────────────────────────
EMOJI_INTENTS: dict[str, list[tuple[str, float]]] = defaultdict(list)


def emo(intent: str, chars: str, weight: float) -> None:
    for unit in split_emojis(chars):
        EMOJI_INTENTS[emoji_key(unit)].append((intent, weight))


emo("humour", "😂🤣💀😹😆", 1.6)
emo("sadness", "😢😭😞😔🥺💔😿😥😓", 1.3)
emo("humour", "😭", 0.5)
emo("anger", "😡🤬😠👿💢", 1.5)
emo("fear", "😨😰😱😧", 1.3)
emo("surprise", "😱😲😮😯🤯😳", 1.2)
emo("affection", "❤😍🥰😘💕💖💗💞😻🫶💋🧡💛💚💙💜", 1.4)
emo("happy", "😊😄😁🙂😃☺😀😌", 1.2)
emo("excited", "🥳🤩🎉🙌", 1.4)
emo("celebration", "🎊🥂🍾🪩", 1.2)
emo("tired", "😴🥱😪💤", 1.3)
emo("sick", "🤒🤧😷🤕🤮🤢", 1.3)
emo("confusion", "😕🤨😵🧐❓❔", 1.0)
emo("greeting", "👋", 1.2)
emo("goodbye", "👋", 0.5)
emo("thanks", "🙏", 1.0)
emo("agree", "👍👌✅", 1.2)
emo("disagree", "👎❌🙅", 1.2)
emo("thinking", "🤔💭", 1.0)
emo("boredom", "😐😑🙄😒", 0.9)
emo("food", "🍕🍔🍟🌭🍿🍣🍜🍝🍰🍩🍫🍦", 1.2)
emo("drink", "☕🍵🧋🍺🍷🥤", 1.2)
emo("weather", "☀🌧⛈❄🌈🌤", 1.0)
emo("sports", "⚽🏀🏈⚾🎾🏐🏏", 1.2)
emo("animals", "🐶🐱🐭🐹🐰🦊🐻🐼🐨🐯🦁🐮🐷🐸🐵", 1.0)
emo("music", "🎵🎶🎸🎹🎧🎤", 1.1)
emo("gaming", "🎮🕹👾", 1.2)
emo("birthday", "🎂🎁🎈", 1.3)
emo("tech", "💻⌨🖥📱", 0.9)
emo("money", "💰💵💸🤑", 1.1)
emo("motivation", "💪", 1.0)
emo("relief", "😮‍💨", 1.2)
emo("achievement", "🏆🥇🎓", 1.3)
emo("lonely", "🫂", 0.5)

TOPIC_INTENTS = {"food", "drink", "weather", "sports", "animals", "music", "gaming", "movies",
                 "travel", "money", "work", "study", "exercise", "tech", "family", "nature",
                 "fashion", "shopping", "art"}
TOPIC_CAP = 1.6

# Words that make "crying"/"😭" read as laughter when humour is also present
AMBIGUOUS_SAD = {"crying", "cry", "tears", "😭"}

# ════════════════════════════════════════════════════════════════════════════
#  Safe calculator
# ════════════════════════════════════════════════════════════════════════════

MATH_NO = object()          # sentinel: "this message is not arithmetic"

_NUM_WORDS = {w: i for i, w in enumerate(
    "zero one two three four five six seven eight nine ten eleven twelve thirteen "
    "fourteen fifteen sixteen seventeen eighteen nineteen".split())}
_TENS = {"twenty": 20, "thirty": 30, "forty": 40, "fifty": 50, "sixty": 60,
         "seventy": 70, "eighty": 80, "ninety": 90}
_WORD_OPS = [
    (r"\bto the power of\b", "**"), (r"\bmultiplied by\b", "*"), (r"\bdivided by\b", "/"),
    (r"\bplus\b", "+"), (r"\bminus\b", "-"), (r"\btimes\b", "*"), (r"\bmod(?:ulo)?\b", "%"),
    (r"\bsquared\b", "**2"), (r"\bcubed\b", "**3"),
]
_MATH_PREFIX = re.compile(
    r"^(?:please\s+)?(?:(?:can you\s+)?(?:calculate|compute|solve|evaluate)|"
    r"how much is|what(?:'s| is)|whats)\s+(?:the\s+)?")
_ALLOWED_CALLS = {"sqrt": math.sqrt, "abs": abs}
_ALLOWED_NAMES = {"pi": math.pi, "e": math.e}
_BIN = {ast.Add: lambda a, b: a + b, ast.Sub: lambda a, b: a - b,
        ast.Mult: lambda a, b: a * b, ast.Div: lambda a, b: a / b,
        ast.Mod: lambda a, b: a % b, ast.FloorDiv: lambda a, b: a // b}


def _words_to_digits(text: str) -> str:
    out: list[str] = []
    tokens = text.split()
    i = 0
    while i < len(tokens):
        w = tokens[i]
        if w in _TENS:
            val = _TENS[w]
            if i + 1 < len(tokens) and tokens[i + 1] in _NUM_WORDS and 0 < _NUM_WORDS[tokens[i + 1]] < 10:
                val += _NUM_WORDS[tokens[i + 1]]
                i += 1
            out.append(str(val))
        elif w in _NUM_WORDS:
            out.append(str(_NUM_WORDS[w]))
        elif w == "hundred" and out and out[-1].isdigit():
            out[-1] = str(int(out[-1]) * 100)
        else:
            out.append(w)
        i += 1
    return " ".join(out)


def _eval_node(node: ast.AST) -> float:
    if isinstance(node, ast.Expression):
        return _eval_node(node.body)
    if isinstance(node, ast.Constant) and isinstance(node.value, (int, float)) \
            and not isinstance(node.value, bool):
        return node.value
    if isinstance(node, ast.Name) and node.id in _ALLOWED_NAMES:
        return _ALLOWED_NAMES[node.id]
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.USub, ast.UAdd)):
        v = _eval_node(node.operand)
        return -v if isinstance(node.op, ast.USub) else v
    if isinstance(node, ast.BinOp):
        a, b = _eval_node(node.left), _eval_node(node.right)
        if isinstance(node.op, ast.Pow):
            if abs(b) > 64 or abs(a) > 1e6:
                raise ValueError("power too large")
            return a ** b
        fn = _BIN.get(type(node.op))
        if fn is None:
            raise ValueError("operator")
        return fn(a, b)
    if (isinstance(node, ast.Call) and isinstance(node.func, ast.Name)
            and node.func.id in _ALLOWED_CALLS and len(node.args) == 1 and not node.keywords):
        return _ALLOWED_CALLS[node.func.id](_eval_node(node.args[0]))
    raise ValueError("unsupported expression")


def parse_math(low: str):
    """Return a number, None (invalid maths e.g. 1/0), or MATH_NO (not maths at all)."""
    t = low.strip().rstrip("=?! .")
    if not t or len(t) > 90:
        return MATH_NO
    t = _MATH_PREFIX.sub("", t)
    t = re.sub(r"(\d+(?:\.\d+)?)\s*(?:%|percent)\s+of\s+(\d+(?:\.\d+)?)", r"(\1/100*\2)", t)
    t = re.sub(r"\bsquare root of\s+(\d+(?:\.\d+)?)", r"sqrt(\1)", t)
    t = re.sub(r"\bcube root of\s+(\d+(?:\.\d+)?)", r"(\1**(1/3))", t)
    t = _words_to_digits(t)
    for pat, rep in _WORD_OPS:
        t = re.sub(pat, rep, t)
    t = t.replace("×", "*").replace("÷", "/").replace("^", "**").replace(",", "")
    t = re.sub(r"(?<=\d)\s*x\s*(?=\d|\()", "*", t)
    if not re.fullmatch(r"[0-9a-z\s.+\-*/%()]+", t):
        return MATH_NO
    if re.search(r"[a-z]+", re.sub(r"\b(?:sqrt|abs|pi|e)\b", "", t)):
        return MATH_NO
    has_op = re.search(r"\d\s*[-+*/%]|[-+*/%]\s*[\d(]|sqrt|abs|\bpi\b|\(", t)
    if not has_op or not re.search(r"\d|pi|\be\b", t):
        return MATH_NO
    if re.fullmatch(r"\d+(?:-\d+)+", t):          # phone numbers / dates / ranges
        return MATH_NO
    try:
        value = _eval_node(ast.parse(re.sub(r"\s+", " ", t).strip(), mode="eval"))
    except (SyntaxError, ValueError, ZeroDivisionError, OverflowError, TypeError):
        return None
    if isinstance(value, complex) or value != value or abs(value) >= 1e15:
        return None
    return value


# ════════════════════════════════════════════════════════════════════════════
#  Open-vocabulary objects  (word -> emoji)
# ════════════════════════════════════════════════════════════════════════════

_OBJECT_TABLE = """
dog=🐶 puppy=🐶 cat=🐱 kitten=🐱 horse=🐴 cow=🐮 pig=🐷 rabbit=🐰 hamster=🐹 bear=🐻 panda=🐼
tiger=🐯 lion=🦁 monkey=🐵 fox=🦊 wolf=🐺 frog=🐸 fish=🐟 shark=🦈 whale=🐳 dolphin=🐬 octopus=🐙
crab=🦀 turtle=🐢 snake=🐍 dragon=🐉 bird=🐦 chicken=🐔 duck=🦆 eagle=🦅 owl=🦉 penguin=🐧
butterfly=🦋 bee=🐝 ant=🐜 spider=🕷️ ladybug=🐞 dinosaur=🦖 unicorn=🦄 camel=🐫 giraffe=🦒
elephant=🐘 kangaroo=🦘 sloth=🦥 otter=🦦 hedgehog=🦔 parrot=🦜 peacock=🦚 flamingo=🦩 zebra=🦓
car=🚗 taxi=🚕 truck=🚚 motorcycle=🏍️ airplane=✈️ plane=✈️ helicopter=🚁 ship=🚢 boat=⛵ train=🚆
bus=🚌 bike=🚲 bicycle=🚲 scooter=🛴 skateboard=🛹 rocket=🚀 satellite=🛰️ ufo=🛸 tractor=🚜
ambulance=🚑 tree=🌳 flower=🌸 rose=🌹 cactus=🌵 mushroom=🍄 leaf=🍃 sun=☀️ moon=🌙 star=⭐
cloud=☁️ rain=🌧️ snow=❄️ snowman=⛄ rainbow=🌈 fire=🔥 water=💧 wave=🌊 volcano=🌋 mountain=⛰️
house=🏠 home=🏠 castle=🏰 tent=⛺ bridge=🌉 school=🏫 hospital=🏥 bank=🏦 hotel=🏨 church=⛪
mosque=🕌 temple=🛕 phone=📱 laptop=💻 computer=💻 keyboard=⌨️ tv=📺 television=📺 radio=📻
camera=📷 battery=🔋 plug=🔌 bulb=💡 candle=🕯️ key=🔑 lock=🔒 hammer=🔨 wrench=🔧 tools=🧰
scissors=✂️ knife=🔪 bomb=💣 shield=🛡️ sword=⚔️ flag=🚩 map=🗺️ compass=🧭 globe=🌍 earth=🌍
planet=🪐 telescope=🔭 microscope=🔬 dna=🧬 pill=💊 syringe=💉 bandage=🩹 soap=🧼 toilet=🚽
shower=🚿 bath=🛁 broom=🧹 trash=🗑️ bucket=🪣 gift=🎁 balloon=🎈 trophy=🏆 medal=🏅 crown=👑
ring=💍 gem=💎 diamond=💎 glasses=👓 sunglasses=🕶️ shirt=👕 jeans=👖 dress=👗 shoe=👟 shoes=👟
bag=👜 backpack=🎒 suitcase=🧳 umbrella=☂️ lipstick=💄 book=📖 books=📚 pen=🖊️ pencil=✏️
paper=📄 mail=📧 email=📧 letter=✉️ clock=⏰ bed=🛏️ chair=🪑 door=🚪 window=🪟 tooth=🦷 eye=👁️
eyes=👀 ear=👂 nose=👃 mouth=👄 brain=🧠 bone=🦴 muscle=💪 foot=🦶 leg=🦵 baby=👶 king=🤴
queen=👸 doctor=🧑‍⚕️ teacher=🧑‍🏫 student=🧑‍🎓 police=👮 firefighter=🧑‍🚒 chef=🧑‍🍳 pilot=🧑‍✈️
farmer=🧑‍🌾 artist=🧑‍🎨 astronaut=🧑‍🚀 ninja=🥷 wizard=🧙 fairy=🧚 vampire=🧛 zombie=🧟
genie=🧞 mermaid=🧜 angel=👼 devil=😈 ghost=👻 alien=👽 robot=🤖 skull=💀 poop=💩 clown=🤡
santa=🎅 guitar=🎸 piano=🎹 drum=🥁 violin=🎻 microphone=🎤 headphones=🎧 dice=🎲 puzzle=🧩
chess=♟️ magnet=🧲 coffee=☕ tea=🍵 beer=🍺 wine=🍷 milk=🥛 juice=🧃 bread=🍞 cheese=🧀 egg=🥚
burger=🍔 fries=🍟 hotdog=🌭 taco=🌮 pizza=🍕 sushi=🍣 noodles=🍜 rice=🍚 chocolate=🍫 candy=🍬
donut=🍩 popcorn=🍿 cookie=🍪 cake=🎂 cupcake=🧁 banana=🍌 grapes=🍇 strawberry=🍓
watermelon=🍉 mango=🥭 lemon=🍋 pineapple=🍍 cherry=🍒 peach=🍑 potato=🥔 carrot=🥕 corn=🌽
tomato=🍅 onion=🧅 garlic=🧄 avocado=🥑 broccoli=🥦 coconut=🥥 kiwi=🥝 pear=🍐 olive=🫒
football=⚽ soccer=⚽ basketball=🏀 baseball=⚾ tennis=🎾 cricket=🏏 golf=⛳ bowling=🎳
"""
_OBJECT_BIGRAMS = {"ice cream": "🍦", "hot dog": "🌭", "video game": "🎮", "teddy bear": "🧸",
                   "christmas tree": "🎄", "light bulb": "💡", "french fries": "🍟",
                   "birthday cake": "🎂", "swimming pool": "🏊", "polar bear": "🐻‍❄️",
                   "red panda": "🐼", "black hole": "🕳️", "shooting star": "🌠"}
_OBJECT_BLOCK = {"bat", "ring", "watch", "mask", "bow", "mouse", "orange", "pepper", "apple",
                 "date", "can", "play", "present", "light", "time", "bug", "wave", "plane",
                 "paper", "star", "key", "bank", "wave", "tools", "letter", "bag", "shower",
                 "leaf", "dice", "ship", "mail"}
_SAFE_RANGES = ((0x1F400, 0x1F4FF), (0x1F680, 0x1F6C5), (0x1F900, 0x1F9FF), (0x1FA70, 0x1FAFF),
                (0x1F330, 0x1F37F), (0x1F3A0, 0x1F3FA))


def _build_object_index() -> dict[str, str]:
    """Curated table first, then any exact one-word Unicode name in emoji-only ranges."""
    index: dict[str, str] = {}
    for pair in _OBJECT_TABLE.split():
        word, _, emoji = pair.partition("=")
        if word and emoji:
            index[word] = emoji
    for lo, hi in _SAFE_RANGES:
        for cp in range(lo, hi + 1):
            try:
                name = unicodedata.name(chr(cp))
            except ValueError:
                continue
            words = name.lower().split()
            if len(words) == 1 and len(words[0]) >= 4 and words[0].isalpha():
                index.setdefault(words[0], chr(cp))
            elif len(words) == 3 and words[:2] == ["slice", "of"]:
                index.setdefault(words[2], chr(cp))
    return index


OBJECT_INDEX = _build_object_index()
_STOP_OBJECTS = {"this", "that", "with", "have", "from", "they", "them", "what", "when",
                 "your", "just", "like", "some", "very", "more", "much", "will"}


def _singular(word: str) -> str:
    if word.endswith("ies") and len(word) > 4:
        return word[:-3] + "y"
    if word.endswith("es") and word[:-2] in OBJECT_INDEX:
        return word[:-2]
    if word.endswith("s") and not word.endswith("ss"):
        return word[:-1]
    return word


def find_objects(clauses: list["Clause"], limit: int = 2) -> list[str]:
    """Emoji for concrete nouns mentioned in the message (deduplicated, in order)."""
    found: list[str] = []
    for c in clauses:
        words = c.words
        i = 0
        while i < len(words):
            pair = " ".join(words[i:i + 2])
            if pair in _OBJECT_BIGRAMS:
                emo_ = _OBJECT_BIGRAMS[pair]
                i += 2
            else:
                w = words[i]
                i += 1
                if w in _OBJECT_BLOCK or w in _STOP_OBJECTS:
                    continue
                emo_ = OBJECT_INDEX.get(w) or OBJECT_INDEX.get(_singular(w))
                if not emo_ or _singular(w) in _OBJECT_BLOCK:
                    continue
            if emo_ not in found:
                found.append(emo_)
            if len(found) >= limit:
                return found
    return found


# ════════════════════════════════════════════════════════════════════════════
#  Personas
# ════════════════════════════════════════════════════════════════════════════


@dataclass(frozen=True)
class Persona:
    key: str
    label: str
    blurb: str
    swap: dict = field(default_factory=dict)         # emoji -> emoji
    accents: tuple = ()                              # appended on strong feelings
    max_units: int | None = None                     # hard cap on reply length


def _norm_swap(d: dict) -> dict:
    return {emoji_key(k): v for k, v in d.items()}


PERSONAS: dict[str, Persona] = {p.key: p for p in (
    Persona("classic", "🙂 Classic", "Balanced and friendly."),
    Persona("cute", "🥰 Cute", "Soft, sweet and sparkly.",
            _norm_swap({"😊": "🥰", "😎": "😺", "🗿": "🐱", "🫡": "🫶", "😤": "🥺", "👍": "🫶",
                        "🔥": "🌸", "😐": "🐰"}),
            ("🎀", "🧸", "🌸", "💞")),
    Persona("cool", "😎 Cool", "Laid back and confident.",
            _norm_swap({"😊": "😎", "🥰": "😏", "🥺": "😌", "😄": "😎", "🤗": "🤝", "🥹": "😌"}),
            ("🕶️", "🔥", "💯")),
    Persona("zen", "🧘 Zen", "Calm, minimal, mindful.",
            _norm_swap({"🔥": "🍃", "🎉": "✨", "🥳": "😌", "😤": "😌", "😂": "🙂", "🤣": "🙂",
                        "🚀": "🌅", "💪": "🧘"}),
            ("🍃", "🕊️", "🌿"), 3),
    Persona("hype", "🚀 Hype", "Maximum energy!",
            _norm_swap({"😊": "🤩", "🙂": "😁", "😌": "😄", "👍": "🔥", "😐": "👀"}),
            ("🔥", "🚀", "💯", "⚡", "🎉")),
    Persona("pro", "💼 Pro", "Concise and professional.",
            _norm_swap({"🥳": "👏", "😂": "🙂", "🤣": "🙂", "💀": "😅", "😎": "🙂", "🤩": "👏",
                        "🫠": "😐", "🪩": "👏", "🥹": "🙂", "😭": "😟"}),
            ("✅", "📈"), 3),
)}


# ════════════════════════════════════════════════════════════════════════════
#  Translate / explain helpers (text <-> emoji)
# ════════════════════════════════════════════════════════════════════════════

_TRANSLATE_BASE = {
    "i": "🙋", "me": "🙋", "my": "🙋", "mine": "🙋", "we": "👥", "us": "👥", "you": "🫵",
    "your": "🫵", "love": "❤️", "like": "👍", "hate": "😡", "happy": "😊", "sad": "😢",
    "angry": "😡", "tired": "😴", "scared": "😨", "excited": "🥳", "hungry": "🍽️", "sick": "🤒",
    "cold": "🥶", "hot": "🥵", "good": "👍", "bad": "👎", "great": "🌟", "yes": "✅", "no": "❌",
    "not": "🚫", "and": "➕", "with": "🤝", "want": "🙏", "need": "🙏", "think": "🤔",
    "know": "🧠", "see": "👀", "look": "👀", "eat": "🍽️", "drink": "🥤", "sleep": "😴",
    "run": "🏃", "walk": "🚶", "work": "💼", "study": "📚", "play": "🎮", "go": "➡️",
    "come": "⬅️", "home": "🏠", "friend": "🧑‍🤝‍🧑", "friends": "🧑‍🤝‍🧑", "family": "👨‍👩‍👧‍👦",
    "money": "💰", "time": "⏰", "day": "☀️", "night": "🌙", "morning": "🌅", "today": "📅",
    "tomorrow": "➡️📅", "music": "🎵", "song": "🎶", "movie": "🎬", "food": "🍲", "party": "🎉",
    "birthday": "🎂", "happy birthday": "🎂", "thanks": "🙏", "thank": "🙏", "please": "🥺",
    "sorry": "🙏", "hello": "👋", "hi": "👋", "bye": "👋", "goodbye": "👋", "wow": "😲",
    "lol": "😂", "funny": "😂", "cry": "😭", "laugh": "😂", "smile": "😊", "beautiful": "😍",
    "pretty": "😍", "cute": "🥰", "idea": "💡", "fast": "⚡", "slow": "🐢", "big": "🐘",
    "small": "🐜", "new": "🆕", "free": "🆓", "help": "🆘", "world": "🌍", "travel": "✈️",
    "weather": "🌤️", "rain": "🌧️", "code": "💻", "bug": "🐛", "win": "🏆", "lose": "😞",
    "luck": "🍀", "dream": "💭", "heart": "❤️", "fire": "🔥", "water": "💧", "peace": "☮️",
    "repair": "🔧", "fix": "🔧", "broken": "💔", "fence": "🚧", "meeting": "🧑‍💼", "move": "🚚",
    "buy": "🛒", "sell": "🏷️", "call": "📞", "talk": "🗣️", "speak": "🗣️", "say": "💬",
    "tell": "💬", "ask": "🙋", "answer": "💡", "read": "📖", "write": "✍️", "cook": "🍳",
    "drive": "🚗", "fly": "✈️", "swim": "🏊", "dance": "💃", "sing": "🎤", "clean": "🧹",
    "wash": "🧼", "build": "🏗️", "paint": "🎨", "plant": "🌱", "grow": "🌱", "open": "🔓",
    "close": "🔒", "send": "📤", "receive": "📥", "learn": "🧠", "teach": "🧑‍🏫", "wait": "⏳",
    "start": "▶️", "stop": "🛑", "finish": "🏁", "find": "🔍", "search": "🔎", "lose": "😞",
    "again": "🔁", "later": "⏳", "early": "🌅", "late": "🌙", "soon": "🔜", "yesterday": "⏪",
    "weekend": "🎉", "holiday": "🏖️", "trip": "🧳", "visit": "🚪", "meet": "🤝", "date": "💑",
    "marry": "💍", "wedding": "💒", "neighbor": "🏘️", "neighbour": "🏘️", "boss": "👔",
    "teacher": "🧑‍🏫", "kid": "🧒", "kids": "🧒", "child": "🧒", "cousin": "🧑‍🤝‍🧑", "uncle": "👨",
    "aunt": "👩", "story": "📚", "news": "📰", "secret": "🤫", "surprise": "🎁", "problem": "🧩",
    "plan": "🗺️", "list": "📝", "note": "📝", "garden": "🌷", "kitchen": "🍳", "room": "🛋️",
    "street": "🛣️", "road": "🛣️", "city": "🏙️", "village": "🏘️", "church": "⛪",
    "noon": "🕛", "midnight": "🌌", "evening": "🌆", "afternoon": "🌤️", "monday": "😮‍💨",
    "friday": "🥳", "sunday": "🛋️", "birthday": "🎂", "cheese": "🧀", "paint": "🎨",
}
_TRANSLATE_STOP = {"a", "an", "the", "is", "are", "am", "was", "were", "be", "to", "of", "in",
                   "on", "at", "it", "this", "that", "so", "very", "really", "just", "do"}


@lru_cache(maxsize=1)
def _translate_table() -> dict[str, str]:
    table = dict(OBJECT_INDEX)
    for topics in SUBTOPICS.values():
        for key, replies in topics.items():
            units = split_emojis(replies[0]) if replies else []
            if units and " " not in key:
                table.setdefault(key, units[0])
    table.update(_TRANSLATE_BASE)
    return table


def _stems(w: str):
    """Yield w and plausible base forms (repaired -> repair, stopped -> stop, moved -> move)."""
    yield w
    for suf in ("ing", "ed", "es", "s", "ly", "d"):
        if w.endswith(suf) and len(w) - len(suf) >= 3:
            base = w[:-len(suf)]
            yield base
            yield base + "e"
            if len(base) >= 4 and base[-1] == base[-2]:
                yield base[:-1]
    irregular = {"bought": "buy", "sold": "sell", "told": "tell", "said": "say", "ran": "run",
                 "went": "go", "came": "come", "saw": "see", "ate": "eat", "drank": "drink",
                 "slept": "sleep", "wrote": "write", "read": "read", "found": "find",
                 "lost": "lose", "met": "meet", "left": "go", "flew": "fly", "drove": "drive"}
    if w in irregular:
        yield irregular[w]


def lookup_emoji(table: dict[str, str], w: str) -> str | None:
    for cand in _stems(w):
        if cand in table:
            return table[cand]
    return None


def text_to_emoji(text: str) -> tuple[str, list[str]]:
    """Word-by-word translation. Returns (emoji string, words that had no emoji)."""
    table = _translate_table()
    t = fold_accents(text.lower()).replace("'", "")
    words = re.findall(r"[a-z0-9]+", t)
    out: list[str] = []
    missing: list[str] = []
    i = 0
    while i < len(words):
        pair = " ".join(words[i:i + 2])
        w = words[i]
        if pair in _OBJECT_BIGRAMS:
            out.append(_OBJECT_BIGRAMS[pair])
            i += 2
            continue
        i += 1
        if w in _TRANSLATE_STOP:
            continue
        if w.isdigit():
            out.append(keycaps(w))
            continue
        emo_ = lookup_emoji(table, w) or lookup_emoji(table, _singular(w))
        if emo_:
            out.append(emo_)
        else:
            missing.append(w)
    return "".join(out), missing


def explain_emojis(text: str) -> list[tuple[str, str]]:
    """[(emoji, human-readable name)] using the Unicode character database."""
    rows = []
    for unit in split_emojis(text):
        names = []
        for ch in unit:
            if ch in "\uFE0F\u200D" or "\U0001F3FB" <= ch <= "\U0001F3FF":
                continue
            try:
                names.append(unicodedata.name(ch).title())
            except ValueError:
                names.append(f"U+{ord(ch):04X}")
        rows.append((unit, " + ".join(names) or "emoji"))
    return rows


# ════════════════════════════════════════════════════════════════════════════
#  Social tokens, dynamic helpers and constants used by the brain
# ════════════════════════════════════════════════════════════════════════════

SOCIAL_TOKEN = {"greeting": "👋", "thanks": "🙏", "goodbye": "👋", "morning": "☀️",
                "goodnight": "🌙", "apology": "🙏", "welcome": "🤝", "howareyou": "😊"}
COMPOSABLE_DYNAMIC = ("time", "date", "dice", "coin", "fortune", "eightball")
TIMED_GREETINGS = {
    "night": ["🌙👋", "🦉👋✨", "🌌😴👋"],
    "morning": ["🌅👋😊", "☀️👋✨", "☕👋🌞"],
    "afternoon": ["🌤️👋😊", "😎👋☀️"],
    "evening": ["🌆👋😊", "🌇✨👋", "🌙👋😌"],
}
RANDOM_EMOJI_POOL = ("🦄🐙🌵🍉🚀🎸🧩🪁🍄🦋🌈🔮🎯🪐🍕🐢🎈🧸🍀🦊🌻🎲🛸🍩🐳🌋🎻🏝️🧁🦉🥑🪴🐝🍒🎨"
                     "🛼🧃🪄🦜🍿⛵🏔️🦩🪂")
RPS_MOVES = {"rock": "✊", "paper": "✋", "scissors": "✌️", "scissor": "✌️", "stone": "✊"}
RPS_EMOJI = {"✊": "✊", "✋": "✋", "✌": "✌️", "🪨": "✊", "📄": "✋", "✂": "✌️"}
RPS_BEATS = {"✊": "✌️", "✋": "✊", "✌️": "✋"}


def day_period(hour: int) -> str:
    return ("night" if hour < 5 else "morning" if hour < 12 else "afternoon" if hour < 17
            else "evening" if hour < 21 else "night")


# ════════════════════════════════════════════════════════════════════════════
#  Analysis result
# ════════════════════════════════════════════════════════════════════════════


@dataclass
class Analysis:
    text: str
    intent: str = "default"
    score: float = 0.0
    secondary: str | None = None
    secondary_score: float = 0.0
    confidence: float = 0.0
    intensity: float = 1.0
    level: str = "normal"          # mild | normal | strong
    valence: float = 0.0           # -1 .. +1
    topic: str | None = None
    hits: dict = field(default_factory=dict)
    payload: object = None
    objects: list = field(default_factory=list)       # emoji for concrete nouns
    extras: list = field(default_factory=list)        # other plausible intents (>= 1.0)
    alternatives: list = field(default_factory=list)  # top-4 (intent, score)

    def as_dict(self) -> dict:
        return {"intent": self.intent, "score": round(self.score, 2),
                "confidence": round(self.confidence, 2), "level": self.level,
                "topic": self.topic, "secondary": self.secondary,
                "valence": round(self.valence, 2), "objects": self.objects,
                "alternatives": self.alternatives}


def estimate_intensity(raw: str, boosters: int, dims: int) -> float:
    letters = [c for c in raw if c.isalpha()]
    caps = (sum(c.isupper() for c in letters) / len(letters)) if len(letters) >= 3 else 0.0
    level = 1.0
    level += 0.2 * min(raw.count("!"), 4)
    level += 0.5 if caps > 0.6 else 0.0
    level += 0.3 if re.search(r"([A-Za-z])\1{2,}", raw) else 0.0
    level += 0.15 * min(len(split_emojis(raw)), 3)
    level += 0.25 * min(boosters, 2)
    level -= 0.3 * min(dims, 2)
    return max(0.2, level)


def _calc(a: float, op: str, b: float):
    try:
        if op == "+": return a + b
        if op == "-": return a - b
        if op in ("*", "x", "×"): return a * b
        if op in ("/", "÷"): return None if b == 0 else a / b
        if op == "%": return None if b == 0 else a % b
        if op == "^": return None if abs(b) > 64 or abs(a) > 1e6 else a ** b
    except (OverflowError, ValueError, ZeroDivisionError):
        return None
    return None


# ════════════════════════════════════════════════════════════════════════════
#  The brain
# ════════════════════════════════════════════════════════════════════════════


class EmojiBrain:
    """Scores every intent, remembers context, and composes emoji-only replies."""

    MIN_SCORE = 0.55

    def __init__(self, seed: int | None = None, persona: str = "classic",
                 clock: Callable[[], datetime] | None = None):
        self.rng = random.Random(seed)
        self.clock = clock or datetime.now          # injectable for tests
        self.persona = "classic"
        self.set_persona(persona)
        self.reset()

    def set_persona(self, key: str) -> bool:
        if key in PERSONAS:
            self.persona = key
            log.debug("persona -> %s", key)
            return True
        return False

    # ── state ──────────────────────────────────────────────────────────────
    def reset(self) -> None:
        self.history: deque[tuple[str, float]] = deque(maxlen=12)
        self.recent_replies: deque[str] = deque(maxlen=10)
        self.intent_counts: Counter[str] = Counter()
        self.mood = 0.0
        self.turns = 0
        self.last: Analysis | None = None
        self.default_streak = 0
        self.rps_active = False
        self.rps_score = [0, 0, 0]                  # you, bot, ties
        self.mood_trace: deque[float] = deque(maxlen=40)

    @property
    def mood_emoji(self) -> str:
        m = self.mood
        return "😄" if m >= 0.5 else "🙂" if m >= 0.2 else "😐" if m > -0.2 else \
               "😕" if m > -0.5 else "😢"

    # ── analysis ───────────────────────────────────────────────────────────
    def analyze(self, text: str) -> Analysis:
        raw = text.strip()
        a = Analysis(text=raw)
        if not raw:
            return a
        low = raw.lower().replace("’", "'")

        if CRISIS_RE.search(low):
            a.intent, a.score, a.confidence, a.level, a.valence = "crisis", 9.0, 1.0, "strong", -1.0
            return a

        value = parse_math(low)
        if value is not MATH_NO:
            a.intent, a.score, a.confidence, a.payload = "math", 9.0, 1.0, value
            return a

        move = self._rps_move(raw, low)
        if move:
            a.intent, a.score, a.confidence, a.payload = "rps", 9.0, 1.0, move
            return a

        clauses, boosters, dims = prepare(raw)
        a.objects = find_objects(clauses)
        a.intensity = estimate_intensity(raw, boosters, dims)
        a.level = "mild" if a.intensity < 0.85 else "strong" if a.intensity > 1.45 else "normal"

        scores: dict[str, float] = defaultdict(float)
        hits: dict[str, list[tuple[str, float]]] = defaultdict(list)

        first_contrast = next((i for i, c in enumerate(clauses) if c.contrast), None)
        for ci, clause in enumerate(clauses):
            cw = 1.0
            if first_contrast is not None:
                cw = 0.85 if ci < first_contrast else 1.25
            if len(clauses) > 1 and ci == len(clauses) - 1:
                cw *= 1.1
            self._scan_clause(clause, cw, scores, hits)

        self._scan_emojis(raw, scores, hits)
        self._question_rules(raw, clauses, scores, hits)

        # "crying 😭 lol" is laughter, not sadness
        if scores.get("humour", 0) >= 1.4 and scores.get("sadness"):
            if all(p in AMBIGUOUS_SAD for p, _ in hits["sadness"]):
                scores["sadness"] *= 0.4

        for k in TOPIC_INTENTS:                 # topics inform, emotions decide
            if scores.get(k, 0) > TOPIC_CAP:
                scores[k] = TOPIC_CAP

        a.hits = {k: v for k, v in hits.items() if v}
        a.alternatives = [(k, round(scores[k], 2)) for k, _ in sorted(
            ((k, v) for k, v in scores.items() if v > 0), key=lambda kv: -kv[1])[:4]]
        ranked = sorted(
            ((k, v + 0.003 * (len(PRIORITY) - PRIORITY_INDEX.get(k, len(PRIORITY))))
             for k, v in scores.items() if v > 0),
            key=lambda kv: -kv[1],
        )
        if not ranked or scores[ranked[0][0]] < self.MIN_SCORE:
            has_letters = any(c.isalpha() for c in raw)
            if not has_letters and split_emojis(raw):
                a.intent = "mirror"
            return a

        top, top_adj = ranked[0]
        a.intent, a.score = top, scores[top]
        if len(ranked) > 1:
            a.secondary, a.secondary_score = ranked[1][0], scores[ranked[1][0]]
        a.confidence = a.score / (a.score + a.secondary_score + 0.5)
        a.extras = [(k, scores[k]) for k, _ in ranked[1:] if scores[k] >= 1.0]
        if top == "random":
            a.payload = self._random_spec(low)
        best = max(reversed(hits[top]), key=lambda h: h[1], default=None)
        a.topic = best[0] if best else None
        a.valence = max(-1.0, min(1.0, POLARITY.get(top, 0) * min(a.score, 3.0) / 3.0
                                  * (0.6 + 0.4 * a.intensity)))
        return a

    def _scan_clause(self, clause: Clause, cw: float, scores, hits) -> None:
        words, mods = clause.words, clause.mods
        n, i = len(words), 0
        while i < n:
            matched = False
            for size in range(min(MAX_NGRAM, n - i), 0, -1):
                phrase = " ".join(words[i:i + size])
                entries = INDEX.get(phrase)
                if not entries:
                    continue
                if size == 1 and phrase in START_ONLY and not (i == 0 or n <= 3):
                    continue
                negated = self._negated(words, i, phrase)
                mod = max(mods[i:i + size])
                for intent, weight in entries:
                    self._apply(scores, hits, intent, phrase, weight * mod * cw, negated)
                i += size
                matched = True
                break
            if matched:
                continue
            for rx, intent, weight in REGEX_RULES:
                if rx.match(words[i]):
                    self._apply(scores, hits, intent, words[i], weight * mods[i] * cw, False)
                    break
            i += 1

    @staticmethod
    def _negated(words: list[str], i: int, phrase: str) -> bool:
        if NEGATORS & set(phrase.split()):
            return False
        return any(w in NEGATORS for w in words[max(0, i - 3):i])

    @staticmethod
    def _apply(scores, hits, intent: str, phrase: str, weight: float, negated: bool) -> None:
        if negated:
            if intent in FLIP:
                intent, weight = FLIP[intent], weight * 0.9
            elif POLARITY.get(intent, 0) > 0:
                intent, weight = "sadness", weight * 0.5
            elif POLARITY.get(intent, 0) < 0:
                intent, weight = "relief", weight * 0.6
            else:
                return
            phrase = "not " + phrase
        scores[intent] += weight * (0.7 ** len(hits[intent]))   # diminishing returns
        hits[intent].append((phrase, round(weight, 2)))

    def _scan_emojis(self, raw: str, scores, hits) -> None:
        seen: Counter[str] = Counter()
        for unit in split_emojis(raw):
            key = emoji_key(unit)
            entries = EMOJI_INTENTS.get(key) or EMOJI_INTENTS.get(key.split("\u200d")[0])
            if not entries:
                continue
            seen[key] += 1
            factor = 1.0 if seen[key] == 1 else 0.4
            for intent, weight in entries:
                self._apply(scores, hits, intent, unit, weight * factor, False)

    @staticmethod
    def _question_rules(raw: str, clauses: list[Clause], scores, hits) -> None:
        has_q = "?" in raw
        for c in clauses:
            first = c.words[0]
            if first in WH_WORDS:
                scores["question"] += 1.0 if has_q else 0.6
                hits["question"].append((first, 1.0))
            elif first in AUX_WORDS and has_q and len(c.words) >= 3:
                scores["yesno"] += 0.8
                hits["yesno"].append((first, 0.8))
        if has_q and not scores.get("question") and not scores.get("yesno"):
            scores["question"] += 0.5
            hits["question"].append(("?", 0.5))

    def _rps_move(self, raw: str, low: str) -> str | None:
        """A rock-paper-scissors move, only recognised while a game is running."""
        if not self.rps_active:
            return None
        t = re.sub(r"[^a-z\s]", "", re.sub(r"\b(i|choose|pick|play|go|with|my|move|is)\b", "", low))
        t = t.strip()
        if t in RPS_MOVES:
            return RPS_MOVES[t]
        units = split_emojis(raw)
        if len(units) == 1 and not any(c.isalpha() for c in raw):
            return RPS_EMOJI.get(emoji_key(units[0]))
        return None

    @staticmethod
    def _random_spec(low: str):
        if re.search(r"emoji|surprise", low):
            return ("emoji",)
        m = re.search(r"(?:between|from)?\s*(\d+)\s*(?:and|to|-)\s*(\d+)", low)
        if m:
            lo, hi = sorted((int(m.group(1)), int(m.group(2))))
            return ("range", lo, min(hi, 10 ** 9))
        return ("range", 1, 100)

    # ── reply composition ──────────────────────────────────────────────────
    def respond(self, text: str) -> tuple[str, Analysis]:
        a = self.analyze(text)
        reply = self.compose(a)
        self._remember(a, reply)
        return reply, a

    def reply(self, text: str) -> str:
        return self.respond(text)[0]

    def _remember(self, a: Analysis, reply: str) -> None:
        self.turns += 1
        self.intent_counts[a.intent] += 1
        self.history.append((a.intent, a.valence))
        self.recent_replies.append(reply)
        self.mood = max(-1.0, min(1.0, 0.7 * self.mood + 0.3 * a.valence * 1.5))
        self.mood_trace.append(self.mood)
        self.rps_active = a.intent == "rps"
        self.default_streak = self.default_streak + 1 if a.intent == "default" else 0
        self.last = a

    def _pick(self, choices: list[str]) -> str:
        fresh = [c for c in choices if c not in self.recent_replies]
        return self.rng.choice(fresh or choices)

    def compose(self, a: Analysis) -> str:
        intent = a.intent
        prev = self.history[-1][0] if self.history else None
        prev_neg = prev is not None and POLARITY.get(prev, 0) < 0
        plain = False

        if intent in DYNAMIC:
            return self._with_social_prefix(DYNAMIC[intent](self, a), a)

        if intent == "greeting" and prev in ("greeting", "morning"):
            choices = REPEAT_GREETING
        elif intent == "greeting":
            choices = TIMED_GREETINGS[day_period(self.clock().hour)] + RESPONSES["greeting"][:2]
        elif prev == intent and POLARITY.get(intent, 0) < 0 and intent not in (
                "boredom", "disagree", "insult"):
            choices = PERSISTENT_NEGATIVE
        elif prev_neg and intent == "thanks":
            choices = AFTER_NEGATIVE["thanks"]
        elif prev_neg and intent == "agree":
            choices = AFTER_NEGATIVE["agree"]
        elif prev_neg and intent in ("happy", "relief", "excited", "achievement",
                                     "celebration", "affection") and a.score >= 1.0:
            choices = AFTER_NEGATIVE["recover"]
        elif intent == "default":
            return self._personalise(fallback_reply(self, a), a)
        else:
            plain = True
            choices = (SUBTOPICS.get(intent, {}).get(a.topic)
                       or RESPONSES.get(intent) or RESPONSES["default"])

        reply = self._pick(choices)
        reply = self._blend(self._shape(reply, a), a)
        if plain:
            reply = self._vary(reply, a)
        reply = self._personalise(reply, a)
        return self._decorate(reply, a)

    def _vary(self, reply: str, a: Analysis) -> str:
        """Multiply the pool: short replies sometimes get a flourish that fits the feeling."""
        units = split_emojis(reply)
        if a.level == "mild" or len(units) > 3 or self.rng.random() > 0.5:
            return reply
        pol = POLARITY.get(a.intent, 0)
        flourish = FLOURISH_POS if pol > 0 else FLOURISH_NEG if pol < 0 else FLOURISH_NEUTRAL
        extra = self.rng.choice(flourish)
        if extra in units:
            return reply
        if self.rng.random() < 0.25:
            units.insert(0, extra)
        else:
            units.append(extra)
        return "".join(units)

    def _with_social_prefix(self, reply: str, a: Analysis) -> str:
        """'hi, what time is it?' -> 👋 + clock."""
        for intent, score in a.extras:
            if intent in SOCIAL_TOKEN and score >= 1.2 and intent != a.intent:
                return SOCIAL_TOKEN[intent] + reply
        return reply

    def _decorate(self, reply: str, a: Analysis) -> str:
        """Append answers for secondary tool requests and any concrete objects."""
        if a.intent in ("crisis", "mirror"):
            return reply
        for intent, score in a.extras:
            if intent in COMPOSABLE_DYNAMIC and score >= 1.2 and intent in DYNAMIC:
                reply += DYNAMIC[intent](self, a)
                break
        units = split_emojis(reply)
        fresh = [o for o in a.objects if o not in units]
        if fresh and a.intent not in DYNAMIC:
            if a.intent == "default":
                reply = "".join(fresh) + self.rng.choice(["✨", "👀", "😍", "🤩", "👌"])
            elif len(units) <= 3:
                reply += fresh[0]
        return reply

    def _personalise(self, reply: str, a: Analysis) -> str:
        p = PERSONAS[self.persona]
        if p.key == "classic":
            return reply
        units = [p.swap.get(emoji_key(u), u) for u in split_emojis(reply)]
        if p.max_units:
            units = units[:p.max_units]
        if (a.level == "strong" or p.key in ("hype", "cute")) and p.accents \
                and POLARITY.get(a.intent, 0) >= 0 and self.rng.random() < 0.55:
            extra = self.rng.choice(p.accents)
            if extra not in units and (not p.max_units or len(units) < p.max_units):
                units.append(extra)
        return "".join(units)

    def _shape(self, reply: str, a: Analysis) -> str:
        units = split_emojis(reply)
        if a.level == "mild" and len(units) > 2:
            units = units[:2]
        elif a.level == "strong" and len(units) < 5:
            pol = POLARITY.get(a.intent, 0)
            accents = ACCENTS.get(a.intent) or (["✨", "💫"] if pol >= 0 else ["🫂", "💙", "🤍"])
            extra = self.rng.choice(accents)
            if extra not in units:
                units.append(extra)
        return "".join(units)

    def _blend(self, reply: str, a: Analysis) -> str:
        """Mixed feelings: add a hint of the runner-up intent."""
        sec = a.secondary
        if (not sec or sec in ("question", "yesno") or a.intent in ("question", "yesno")
                or sec not in RESPONSES or a.secondary_score < max(0.9, 0.6 * a.score)):
            return reply
        extra = split_emojis(self.rng.choice(RESPONSES[sec]))[:1]
        units = split_emojis(reply)
        if extra and extra[0] not in units and len(units) <= 4:
            units += extra
        return "".join(units)


ACCENTS = {
    "achievement": ["🔥", "🎉", "✨"], "excited": ["🔥", "🎉", "🚀"],
    "celebration": ["🎉", "🎊", "✨"], "birthday": ["🎉", "🎈", "✨"],
    "anger": ["🫂", "🍃"], "fear": ["🫂", "🤍"], "humour": ["💀", "😂"],
    "affection": ["💖", "✨"], "motivation": ["🔥", "💯"],
}


# ── Dynamic replies ────────────────────────────────────────────────────────
CLOCK_HOURS = "🕛🕐🕑🕒🕓🕔🕕🕖🕗🕘🕙🕚"
CLOCK_HALVES = "🕧🕜🕝🕞🕟🕠🕡🕢🕣🕤🕥🕦"


def _dyn_time(brain: EmojiBrain, a: Analysis) -> str:
    now = brain.clock()
    slot = round((now.hour * 60 + now.minute) / 30) % 48
    clock = (CLOCK_HALVES if slot % 2 else CLOCK_HOURS)[(slot // 2) % 12]
    period = ("🌙" if now.hour < 5 else "🌅" if now.hour < 12 else "☀️" if now.hour < 17
              else "🌆" if now.hour < 21 else "🌙")
    return clock + period


WEEKDAY_MOOD = ["😮‍💨💼", "💼💪", "🐪🎢", "🤞💼", "🥳🎉", "🎉😎", "🛋️😌"]   # Mon .. Sun


def _dyn_date(brain: EmojiBrain, a: Analysis) -> str:
    now = brain.clock()
    return "📅" + keycaps(str(now.day)) + WEEKDAY_MOOD[now.weekday()]


def _dyn_dice(brain: EmojiBrain, a: Analysis) -> str:
    return "🎲" + keycaps(str(brain.rng.randint(1, 6)))


def _dyn_coin(brain: EmojiBrain, a: Analysis) -> str:
    return brain.rng.choice(["🪙👑", "🪙🔁"])


def _dyn_math(brain: EmojiBrain, a: Analysis) -> str:
    r = a.payload
    if r is None or r != r or abs(r) >= 1e15:
        return "🧮🚫"
    text = str(int(r)) if float(r).is_integer() else f"{r:.4f}".rstrip("0").rstrip(".")
    return "🧮" + keycaps(text if text not in ("-0", "") else "0")


def _dyn_yesno(brain: EmojiBrain, a: Analysis) -> str:
    # Deterministic: the same question always gets the same answer.
    key = re.sub(r"[^a-z0-9]+", " ", a.text.lower()).strip().encode()
    v = hashlib.sha1(key).digest()[0] % 6
    bucket = "yes" if v < 3 else "no" if v < 5 else "maybe"
    return YESNO[bucket][hashlib.sha1(key).digest()[1] % len(YESNO[bucket])]


def _dyn_rps(brain: EmojiBrain, a: Analysis) -> str:
    if a.payload is None:
        return "✊✋✌️❓"
    mine = brain.rng.choice(list(RPS_BEATS))
    yours = a.payload
    if mine == yours:
        brain.rps_score[2] += 1
        return mine + "🤝😄"
    if RPS_BEATS[yours] == mine:
        brain.rps_score[0] += 1
        return mine + "🎉🫡"
    brain.rps_score[1] += 1
    return mine + "😎🏆"


def _dyn_eightball(brain: EmojiBrain, a: Analysis) -> str:
    return "🎱" + brain.rng.choice(["✅", "❌", "🤷", "🔮✨", "🤔", "👍", "👎", "🌟"])


def _dyn_fortune(brain: EmojiBrain, a: Analysis) -> str:
    return brain._pick(RESPONSES["fortune"])


def _dyn_random(brain: EmojiBrain, a: Analysis) -> str:
    spec = a.payload or ("range", 1, 100)
    if spec[0] == "emoji":
        return "🎁" + brain.rng.choice(RANDOM_EMOJI_POOL)
    return "🎲" + keycaps(str(brain.rng.randint(spec[1], spec[2])))


def _dyn_mirror(brain: EmojiBrain, a: Analysis) -> str:
    units = split_emojis(a.text)
    return units[0] + brain.rng.choice(["✨", "🤝", "👀", "😊"])


def _dyn_crisis(brain: EmojiBrain, a: Analysis) -> str:
    return brain.rng.choice(RESPONSES["crisis"])


DYNAMIC = {
    "time": _dyn_time, "date": _dyn_date, "dice": _dyn_dice, "coin": _dyn_coin,
    "rps": _dyn_rps, "eightball": _dyn_eightball, "fortune": _dyn_fortune,
    "random": _dyn_random, "math": _dyn_math, "yesno": _dyn_yesno, "mirror": _dyn_mirror, "crisis": _dyn_crisis,
}

CRISIS_NOTE = (
    "💙 It sounds like you may be going through something really painful. You deserve "
    "real support from a person. If you might act on thoughts of harming yourself, please "
    "contact your local emergency number now, or a crisis line (in the US call or text 988; "
    "elsewhere see findahelpline.com). If you can, reach out to someone you trust too."
)


# ════════════════════════════════════════════════════════════════════════════
#  Fallback engine: replies for messages no intent matched
#  (reads the *shape* of the message and builds a reply from parts, so unknown
#   input no longer collapses into a handful of fixed answers)
# ════════════════════════════════════════════════════════════════════════════

URL_RE = re.compile(r"https?://|www\.|\b\w+\.(?:com|org|net|io|in|co|dev|app)\b", re.I)
EMAIL_RE = re.compile(r"\S+@\S+\.\S+")
CODE_RE = re.compile(r"[{};]|=>|==|</?\w+>|\bdef \w+|\bfunction\b|\bprint\(|\bimport \w+|"
                     r"\bconsole\.log|\bSELECT\b.+\bFROM\b|\bint main\b")
MASH_RE = re.compile(r"[^aeiouy\W\d_]{6,}", re.I)

REACTIONS: dict[str, list[str]] = {
    "foreign": ["🌏👀✨", "🗣️🌍👂", "🤔🌐💬", "🌐🫶👂", "📖🌏🤔", "👀🌏😊", "🧐🌍✨", "🌍🙂🤝"],
    "repeat": ["🔁🤨", "👀🔁", "🦜😄", "🔄🧐", "🤭🔁", "😏🔁", "🪞👀", "🔂🙂"],
    "email": ["📧👀", "📬✨", "✉️🤔", "📨🫡", "📮🙂"],
    "url": ["🔗👀", "🌐🧐", "🖱️🔗🤔", "🕸️👀", "🔗🫣", "🧭🌐"],
    "code": ["💻🧠", "👨‍💻✨", "⌨️🤓", "🧑‍💻🔍", "🐛🔍🤔", "🤖💻👍", "🧪💻😎"],
    "number": ["🔢✨", "🔢🤔", "🧮👀", "🔢😮", "🎰🤞", "📊🧐", "🔢🙂"],
    "punct": ["👀", "🫥", "😶", "🤨", "🤐", "🫡", "🥸", "😐👂"],
    "mash": ["🐱⌨️😂", "🤨⌨️❓", "😂⌨️💥", "🫠⌨️", "🤪❓", "🧐🔤❓", "🐈‍⬛⌨️😹", "🤷‍♂️🔤",
             "🧠💥🔤", "👾🔤"],
    "shout": ["😮🔊", "🫣🔊", "📢😅", "🔊🫨", "😲📣", "🙉😄", "🫢📢"],
    "long": ["📜😮", "📚🥵🫡", "🤯📜👀", "📖😅🙌", "🧠📜✨", "😮‍💨📜👏", "🥹📜🫶"],
    "wordy": ["📝👀", "🗒️🧐👂", "💭📝✨", "🧠👂📝", "📋🙂👂", "🖊️👀"],
    "ellipsis": ["🫥👂", "🤔⏳", "😶‍🌫️👂", "⏳👀", "🌫️💭", "👀⏳🙂", "🫧💭"],
    "question": ["🤔❓", "🧐💭", "👀❔", "🧠💡❓", "🤷❓", "🕵️❓", "📚🤔", "🔮🤷", "🙈❓", "🤯❔",
                 "🧩🧐", "🌌🤔", "🤷‍♀️💭", "🗺️🤔"],
    "exclaim": ["😮✨", "🙌👀", "😲❗", "🤩👀", "😯❕", "👏😄", "🫢✨", "🎯😮", "🔥👀", "😄👌"],
    "hashtag": ["#️⃣✨", "#️⃣🔥", "#️⃣👀", "📈#️⃣", "#️⃣😎"],
    "mention": ["📣👀", "📱🔔", "🔔🫡", "📲✨", "🗣️📣"],
    "name": ["👋🙂", "🤝😊", "👋✨", "🙂🤝", "🫱🫲😄", "🧑‍🤝‍🧑✨", "👋😄"],
    "oneword": ["🔍❓", "📖🤔", "🧐📖", "🤔💬", "👂🙂", "🕵️📖", "💬👀", "🧩❓", "🎧🤔", "🔎🙂"],
    "short": ["👂✨", "🙂👂", "👀👂", "🤝👂", "🧐👂", "😊👂", "💬👍", "🫶👂", "🎧🙂", "👀🙂"],
    "medium": ["👀✨", "🤔💭", "😎🤝", "🫡✨", "🧐👂", "🗿👍", "💭👍", "🙂🤝", "🎧👂", "👂😊",
               "🫶👂", "🌟👂", "🍿👀", "🧠✨", "🤓👌", "🙂💭", "😮💭", "📖👀", "🤝🙂", "🙌👂",
               "😌👌", "🧐✨", "💡🙂", "🫡👌", "🎬👀"],
}
LISTEN_LEAD = ["👀", "🧐", "🙂", "🤔", "😊", "🫡", "💭", "🎧", "😌", "🤓", "😏", "🥸"]
LISTEN_CORE = ["👂", "💬", "📖", "🧠", "✨", "🤝", "🫶", "🙌", "👌", "📝", "🍿", "🔍"]
LISTEN_TAIL = ["", "", "", "✨", "👍", "💭", "🙂", "🌟"]
PLAIN_SHAPES = ("oneword", "short", "medium", "wordy", "name", "exclaim", "question")
LOST_STREAK = ["🙈🤷", "😅🧠❓", "🤖💭😵‍💫", "🫠📖❓", "🤖🙏💡", "🧩🤷‍♂️", "🥴📖❓", "😬🔧🧠"]
CALM_TONE = ["🫂", "💙", "🤍", "🕊️", "🌤️"]
WARM_TONE = ["✨", "😊", "🌟", "💫", "🙂"]
_GENERIC_PARAPHRASE = {"🙋", "🫵", "👥", "➕", "🚫", "➡️", "⬅️", "🤝", "👍", "👎", "🙏", "🆘",
                       "➡️📅", "📅", "☀️", "🆕", "🆓"}


def shape_tags(raw: str, last_text: str | None) -> list[str]:
    """Ordered tags describing what the message *looks like* (first tag = main one)."""
    s = raw.strip()
    tags: list[str] = []
    letters = [c for c in s if c.isalpha()]
    words = s.split()
    n = len(words)
    if letters and sum(ord(c) > 0x024F for c in letters) / len(letters) > 0.5:
        tags.append("foreign")
    if last_text and last_text.strip().lower() == s.lower():
        tags.append("repeat")
    if EMAIL_RE.search(s):
        tags.append("email")
    elif URL_RE.search(s):
        tags.append("url")
    elif CODE_RE.search(s):
        tags.append("code")
    if re.fullmatch(r"[\d\s.,+\-:/]+", s) and any(c.isdigit() for c in s):
        tags.append("number")
    if not letters and not any(c.isdigit() for c in s) and not split_emojis(s):
        tags.append("question" if set(s) <= set("?¿ ") else
                    "exclaim" if set(s) <= set("! ") else
                    "ellipsis" if set(s) <= set(".… ") else "punct")
    if re.search(r"(?:^|\s)#\w+", s):
        tags.append("hashtag")
    if re.search(r"(?:^|\s)@\w+", s):
        tags.append("mention")
    if letters and not tags and any(MASH_RE.search(w) for w in words if w.isalpha()):
        tags.append("mash")
    if len(letters) >= 4 and sum(c.isupper() for c in letters) / len(letters) > 0.7:
        tags.append("shout")
    if n >= 40:
        tags.append("long")
    elif n >= 16:
        tags.append("wordy")
    if s.endswith(("...", "…")):
        tags.append("ellipsis")
    if "?" in s:
        tags.append("question")
    elif s.endswith("!"):
        tags.append("exclaim")
    if n == 1 and s.isalpha() and s[0].isupper() and not s.isupper() and len(s) <= 14:
        tags.append("name")
    tags.append("oneword" if n <= 1 else "short" if n <= 4 else "medium")
    seen: list[str] = []
    for t in tags:
        if t not in seen:
            seen.append(t)
    return seen


def paraphrase(text: str, limit: int = 3) -> list[str]:
    """Emoji for the concrete words we *do* recognise inside an unmatched message."""
    out, _ = text_to_emoji(text)
    units: list[str] = []
    for u in split_emojis(out):
        if u not in _GENERIC_PARAPHRASE and u not in units and not u[0].isdigit():
            units.append(u)
    return units[:limit]


def fallback_reply(brain: "EmojiBrain", a: Analysis) -> str:
    """Compose a reply for input that matched no intent. Many parts, so many outcomes."""
    raw = a.text.strip()
    if not raw:
        return "🫡"
    rng = brain.rng
    tags = shape_tags(raw, brain.last.text if brain.last else None)
    main = tags[0]
    para = paraphrase(raw)
    streak = brain.default_streak

    def build() -> str:
        parts: list[str] = []
        if main == "number" and len(raw) <= 12:
            parts.append(keycaps(re.sub(r"[^\d.\-]", "", raw)))
        elif para and main not in ("foreign", "repeat", "url", "email", "code", "mash", "punct"):
            parts.append("".join(para))
        if streak >= 2 and rng.random() < 0.5 and main in PLAIN_SHAPES:
            parts.append(rng.choice(LOST_STREAK))
        elif main in ("oneword", "short", "medium", "wordy") and rng.random() < 0.55:
            parts.append(rng.choice(LISTEN_LEAD) + rng.choice(LISTEN_CORE) + rng.choice(LISTEN_TAIL))
        else:
            parts.append(rng.choice(REACTIONS[main]))
        if len(tags) > 1 and tags[1] in REACTIONS and rng.random() < 0.4:
            parts.append(split_emojis(rng.choice(REACTIONS[tags[1]]))[0])
        if brain.mood < -0.3 and rng.random() < 0.6:
            parts.append(rng.choice(CALM_TONE))
        elif brain.mood > 0.3 and rng.random() < 0.5:
            parts.append(rng.choice(WARM_TONE))
        units: list[str] = []
        for u in split_emojis("".join(parts)):
            if u not in units or u in ("👀", "🤔"):
                units.append(u)
        return "".join(units[:7])

    reply = build()
    for _ in range(12):                      # avoid repeating a recent reply
        if reply not in brain.recent_replies:
            break
        reply = build()
    return reply


FLOURISH_POS = ["✨", "💫", "🌟", "😊", "🙂", "💛", "🙌"]
FLOURISH_NEG = ["🫂", "💙", "🤍", "🕊️", "🌤️", "🫶"]
FLOURISH_NEUTRAL = ["✨", "👀", "🙂", "💭", "👌"]


# ════════════════════════════════════════════════════════════════════════════
#  Settings, export and shared slash-commands
# ════════════════════════════════════════════════════════════════════════════


@dataclass
class Settings:
    """User preferences, stored as JSON in ~/.emojimind (override: $EMOJIMIND_HOME)."""
    theme: str = "dark"
    persona: str = "classic"
    debug: bool = False
    geometry: str = "560x780"

    @staticmethod
    def default_path() -> Path:
        base = os.environ.get("EMOJIMIND_HOME")
        return (Path(base) if base else Path.home() / ".emojimind") / "settings.json"

    @classmethod
    def load(cls, path: Path | None = None) -> "Settings":
        path = path or cls.default_path()
        s = cls()
        try:
            data = json.loads(path.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            return s
        if isinstance(data, dict):
            if data.get("theme") in ("dark", "light"):
                s.theme = data["theme"]
            if data.get("persona") in PERSONAS:
                s.persona = data["persona"]
            if isinstance(data.get("debug"), bool):
                s.debug = data["debug"]
            if isinstance(data.get("geometry"), str) and re.fullmatch(r"\d+x\d+([+-]\d+){0,2}", data["geometry"]):
                s.geometry = data["geometry"]
        return s

    def save(self, path: Path | None = None) -> bool:
        path = path or self.default_path()
        try:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(json.dumps(asdict(self), indent=2), encoding="utf-8")
            return True
        except OSError as exc:
            log.warning("could not save settings: %s", exc)
            return False


def export_transcript(turns: list[dict], path: str | Path, persona: str = "classic") -> Path:
    """Write the conversation as .json (with analysis metadata) or plain text."""
    path = Path(path)
    if path.suffix.lower() == ".json":
        payload = {"app": APP_NAME, "version": __version__, "persona": persona,
                   "exported": datetime.now().isoformat(timespec="seconds"), "turns": turns}
        path.write_text(json.dumps(payload, ensure_ascii=False, indent=2), encoding="utf-8")
    else:
        lines = []
        for t in turns:
            lines.append(f"[{t['time']}] YOU: {t['user']}")
            lines.append(f"[{t['time']}] EMOJIMIND: {t['reply']}")
        path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    return path


def sparkline(values) -> str:
    bars = "▁▂▃▄▅▆▇█"
    return "".join(bars[min(7, int((v + 1) / 2 * 8))] for v in values) or "—"


HELP_TEXT = (
    "EmojiMind speaks only in emojis. Try:\n"
    "  • feelings: \"I'm so happy\", \"I'm not okay\", \"I passed but I'm nervous\"\n"
    "  • topics: pizza, rain, football, my dog, exam, gym, bugs, doctor, shopping, art…\n"
    "  • tools: \"what time is it\", \"roll a dice\", \"flip a coin\", \"(2+3)*4\", \"15% of 200\"\n"
    "  • games: \"rock paper scissors\", \"magic 8 ball: will I win?\", \"tell my fortune\"\n"
    "  • fun: \"tell me a joke\", \"fun fact\", \"surprise me\", or send only emojis\n"
    "  • languages: hola, merci, danke, shukriya, kem cho, arigato …\n"
    "Commands: /help /persona <name> /personas /translate <text> /explain <emoji>\n"
    "          /mood /stats /debug /theme /palette /save /clear /quit"
)
ACTION_COMMANDS = {"/clear", "/reset", "/debug", "/theme", "/save", "/export", "/palette",
                   "/quit", "/exit"}


def handle_command(brain: EmojiBrain, raw: str) -> tuple[str | None, str | None]:
    """Shared by CLI and GUI. Returns (text to show, UI action or None)."""
    parts = raw.strip().split(None, 1)
    cmd = parts[0].lower()
    arg = parts[1].strip() if len(parts) > 1 else ""
    if cmd in ACTION_COMMANDS:
        return None, cmd[1:]
    if cmd == "/help":
        return HELP_TEXT, None
    if cmd == "/personas":
        rows = [f"  {p.label:<12} {p.blurb}" + ("   ← active" if p.key == brain.persona else "")
                for p in PERSONAS.values()]
        return "Personas (use /persona <name>):\n" + "\n".join(rows), None
    if cmd == "/persona":
        if not arg:
            return f"Current persona: {PERSONAS[brain.persona].label}. See /personas", None
        if brain.set_persona(arg.lower()):
            return f"Persona set to {PERSONAS[brain.persona].label}", "persona"
        return f"Unknown persona '{arg}'. Options: {', '.join(PERSONAS)}", None
    if cmd == "/mood":
        return (f"Mood: {brain.mood_emoji}  ({brain.mood:+.2f}, scale −1 to +1)\n"
                f"Trend: {sparkline(brain.mood_trace)}"), None
    if cmd == "/stats":
        top = ", ".join(f"{k} ×{v}" for k, v in brain.intent_counts.most_common(5))
        u, b, t = brain.rps_score
        games = f"\nRock-paper-scissors: you {u} • bot {b} • ties {t}" if sum(brain.rps_score) else ""
        return (f"Messages: {brain.turns}  •  Mood: {brain.mood_emoji} {brain.mood:+.2f}  "
                f"•  Persona: {PERSONAS[brain.persona].label}\nTop intents: {top or '—'}"
                f"\nMood trend: {sparkline(brain.mood_trace)}{games}"), None
    if cmd == "/translate":
        if not arg:
            return "Usage: /translate I love pizza and my dog", None
        out, missing = text_to_emoji(arg)
        note = f"\n(no emoji for: {', '.join(missing)})" if missing else ""
        return f"{out or '🤷'}{note}", None
    if cmd == "/explain":
        rows = explain_emojis(arg)
        if not rows:
            return "Usage: /explain 🍕😂", None
        reading = brain.analyze(arg)
        lines = [f"  {e}  {name}" for e, name in rows[:12]]
        lines.append(f"EmojiMind reads this as: {reading.intent} ({reading.confidence:.0%})")
        return "\n".join(lines), None
    return f"Unknown command {cmd}. Try /help", None


# ════════════════════════════════════════════════════════════════════════════
#  Self test  (python emojimind_ai.py --test)
# ════════════════════════════════════════════════════════════════════════════

SELF_TESTS = [
    ("hello", "greeting"), ("hey there!", "greeting"), ("heyyy", "greeting"),
    ("hellooo", "greeting"), ("what's up", "greeting"), ("good morning", "morning"),
    ("gn", "goodnight"), ("good night", "goodnight"), ("bye", "goodbye"),
    ("gotta go, see ya", "goodbye"), ("thanks a lot", "thanks"), ("thx", "thanks"),
    ("sorry about that", "apology"), ("you're welcome", "welcome"),
    ("I passed my exam!!", "achievement"), ("I got the job", "achievement"),
    ("I finally did it", "achievement"), ("I'm so sad", "sadness"),
    ("I failed my exam", "sadness"), ("I'm not happy", "sadness"),
    ("I am not sad", "relief"), ("I'm so happy today", "happy"),
    ("I'm angry", "anger"), ("I'm tired of this", "anger"), ("I hate this", "anger"),
    ("I'm scared", "fear"), ("I'm really nervous about tomorrow", "fear"),
    ("I'm so stressed about the deadline", "stress"), ("I'm exhausted", "tired"),
    ("sooo tired", "tired"), ("I have a fever", "sick"),
    ("I don't understand", "confusion"), ("what do you mean", "confusion"),
    ("wow", "surprise"), ("no way", "surprise"), ("ew gross", "disgust"),
    ("I'm bored", "boredom"), ("lol", "humour"), ("hahahaha", "humour"),
    ("tell me a joke", "joke"), ("I love you", "affection"),
    ("you are smart", "compliment"), ("you are so stupid", "insult"),
    ("you are not smart", "insult"), ("how are you?", "howareyou"),
    ("who are you?", "identity"), ("what can you do", "capabilities"),
    ("I need help", "helpme"), ("I'm hungry", "food"), ("I love pizza", "food"),
    ("coffee", "drink"), ("it's raining", "weather"), ("football", "sports"),
    ("my dog is cute", "animals"), ("what time is it", "time"),
    ("what's the date today", "date"), ("roll a dice", "dice"),
    ("flip a coin", "coin"), ("2+2", "math"), ("what is 12 x 12?", "math"),
    ("happy birthday", "birthday"), ("merry christmas", "holiday"),
    ("good luck", "motivation"), ("I feel lonely", "lonely"),
    ("I want to kill myself", "crisis"), ("why is the sky blue?", "question"),
    ("is the earth round?", "yesno"), ("I can't wait!", "excited"),
    ("I'm going to the gym", "exercise"), ("yes", "agree"), ("no", "disagree"),
    ("hmm", "thinking"), ("what is the meaning of life?", "thinking"),
    ("I passed but I'm sad", "sadness"), ("thanks, I'm sad", "sadness"),
    ("😂", "humour"), ("❤️", "affection"), ("I'm sad 😭", "sadness"),
    ("🍕", "food"), ("I just crashed my code, debugging all night", "tech"),
    ("I'm so excited for the party tomorrow", "excited"),
    ("I'm fine, no worries", "relief"), ("omg wtf", "surprise"),
]


NEW_TESTS = [
    # social / languages
    ("hola", "greeting"), ("buenos días", "morning"), ("gracias", "thanks"), ("danke schön", "thanks"),
    ("merci beaucoup", "thanks"), ("shukriya", "thanks"), ("kaise ho", "howareyou"),
    ("kem cho", "howareyou"), ("tschüss", "goodbye"), ("buenas noches", "goodnight"),
    ("arigato", "thanks"), ("no problem", "welcome"), ("I miss you", "affection"),
    ("te quiero", "affection"), ("see you tomorrow", "goodbye"),
    # emotions & life events
    ("I don't feel like doing anything", "sadness"), ("my grandmother passed away", "sadness"),
    ("why is everything so hard", "sadness"), ("I miss my family", "sadness"),
    ("I lost my job", "sadness"), ("I got dumped", "sadness"), ("my heart hurts", "sadness"),
    ("I got promoted today", "achievement"), ("I'm proud of myself", "achievement"),
    ("I'm so proud of you", "compliment"), ("we're getting married", "celebration"),
    ("congrats!", "celebration"), ("this is awesome", "happy"), ("what a beautiful day", "happy"),
    ("I missed the bus", "stress"), ("my boss is mad at me", "stress"),
    ("I'm overwhelmed", "stress"), ("my head hurts", "sick"), ("I have a sore throat", "sick"),
    ("I'm not feeling well", "sick"), ("I can't sleep", "tired"), ("this is so annoying", "anger"),
    ("I'm not angry", "relief"), ("you're not helpful", "insult"), ("that was helpful", "compliment"),
    ("I'm worried about my exam", "fear"), ("I feel so alone", "lonely"),
    # tools & games
    ("hi, what time is it?", "time"), ("thanks! what's the date", "date"),
    ("(2+3)*4", "math"), ("15% of 200", "math"), ("two plus two", "math"),
    ("what is the square root of 81", "math"), ("2^10", "math"), ("rock paper scissors", "rps"),
    ("tell me my fortune", "fortune"), ("magic 8 ball", "eightball"),
    ("pick a random number between 1 and 100", "random"), ("surprise me", "random"),
    ("tell me a fun fact", "funfact"), ("let's play a game", "game"),
    # topics
    ("I'm going to the doctor", "sick"), ("I'm going shopping at the mall", "shopping"),
    ("I love painting", "art"), ("beautiful mountains and rivers", "nature"),
    ("new sneakers and a jacket", "fashion"), ("I'm making biryani", "food"),
    ("I'm going on vacation", "travel"), ("I need money", "money"),
]


def _core_suite() -> int:
    brain = EmojiBrain(seed=1)
    failures = 0
    for text, expected in SELF_TESTS + NEW_TESTS:
        brain.reset()
        reply, a = brain.respond(text)
        ok = a.intent == expected and is_emoji_only(reply)
        failures += not ok
        if not ok:
            top = ", ".join(f"{k}={sum(w for _, w in v):.1f}" for k, v in a.hits.items())
            print(f"FAIL  {text!r:48} -> {a.intent:12} (wanted {expected})  [{top}] {reply}")
    total = len(SELF_TESTS) + len(NEW_TESTS)
    print(f"\nIntent tests: {total - failures}/{total} passed")

    bad = []
    for name, replies in RESPONSES.items():
        bad += [(name, r) for r in replies if not is_emoji_only(r)]
    for name, table in SUBTOPICS.items():
        for key, replies in table.items():
            bad += [(f"{name}:{key}", r) for r in replies if not is_emoji_only(r)]
    for extra in (REPEAT_GREETING, PERSISTENT_NEGATIVE, ECHO_SHORT, *AFTER_NEGATIVE.values(),
                  *YESNO.values(), *TIMED_GREETINGS.values()):
        bad += [("context", r) for r in extra if not is_emoji_only(r)]
    print(f"Reply pools emoji-only: {'OK' if not bad else 'PROBLEMS'}")
    for where, r in bad:
        print("   not emoji-only:", where, repr(r))
        failures += 1

    # Fuzz every persona: whatever the input, the reply must be emoji-only and never crash.
    rng = random.Random(7)
    alphabet = "abcdefghij klmnopqrstuvwxyz !?.,'😂❤️💀🍕0123456789+-*/()%^"
    for key in PERSONAS:
        fz = EmojiBrain(seed=3, persona=key)
        for _ in range(1000):
            junk = "".join(rng.choice(alphabet) for _ in range(rng.randint(0, 40)))
            if not junk.strip():
                continue
            try:
                reply, _a = fz.respond(junk)
            except Exception as exc:       # pragma: no cover
                print(f"CRASH [{key}]:", repr(junk), exc)
                failures += 1
                continue
            if not is_emoji_only(reply):
                print(f"FUZZ FAIL [{key}]:", repr(junk), repr(reply))
                failures += 1
    print(f"Fuzz test ({len(PERSONAS)} personas × 1000 random inputs): done")

    brain.reset()
    brain.respond("I'm sad")
    ctx_ok = brain.respond("thanks")[0] in AFTER_NEGATIVE["thanks"]
    brain.reset()
    brain.respond("hi")
    ctx_ok &= brain.respond("hello")[0] in REPEAT_GREETING
    print(f"Context memory: {'OK' if ctx_ok else 'FAILED'}")
    return failures + (not ctx_ok)


def _feature_suite() -> int:
    import tempfile
    fails = 0

    def check(label: str, cond: bool, detail: object = "") -> None:
        nonlocal fails
        if not cond:
            fails += 1
            print(f"FAIL  {label}  {detail}")

    # calculator
    for text, want in [("2+2", 4), ("(2+3)*4", 20), ("15% of 200", 30), ("two plus two", 4),
                       ("what is the square root of 81", 9), ("10/4", 2.5), ("2^10", 1024),
                       ("7 % 3", 1), ("twenty five times four", 100), ("-3 + 5", 2),
                       ("3 squared", 9), ("12 x 12", 144), ("what's 100 divided by 8?", 12.5)]:
        v = parse_math(text.lower())
        check(f"math {text!r}", isinstance(v, (int, float)) and abs(v - want) < 1e-9, v)
    check("math 1/0 is invalid, not a crash", parse_math("1/0") is None)
    check("math huge power refused", parse_math("9^9^9") is None)
    for text in ("hello", "555-1234", "I have 2 cats", "2020", "my number is 5", "__import__('os')"):
        check(f"not math {text!r}", parse_math(text.lower()) is MATH_NO)

    # objects
    for word, emo_ in [("elephant", "🐘"), ("rocket", "🚀"), ("volcano", "🌋"), ("guitar", "🎸"),
                       ("pineapple", "🍍")]:
        check(f"object {word}", OBJECT_INDEX.get(word) == emo_, OBJECT_INDEX.get(word))
    check("object count", len(OBJECT_INDEX) >= 450, len(OBJECT_INDEX))
    b = EmojiBrain(seed=2)
    check("object enrichment", "🐘" in b.reply("I saw an elephant at the zoo"))

    # compound messages and clock injection
    mon = datetime(2026, 12, 14, 15, 30)
    b = EmojiBrain(seed=4, clock=lambda: mon)
    check("time is deterministic", b.reply("what time is it") == "🕞☀️")
    check("date shows weekday mood", b.reply("what's the date") == "📅1️⃣4️⃣😮‍💨💼")
    b.reset()
    check("greeting + time", b.reply("hi, what time is it?").startswith("👋🕞"))
    b.reset()
    check("thanks + date", b.reply("thanks! what's the date").startswith("🙏📅"))
    night = EmojiBrain(seed=5, clock=lambda: datetime(2026, 12, 14, 2, 0))
    g = night.reply("hello")
    check("night greeting", g in TIMED_GREETINGS["night"] + RESPONSES["greeting"][:2], g)

    # games
    b = EmojiBrain(seed=6)
    check("rps start", b.reply("rock paper scissors") == "✊✋✌️❓")
    for move in ("rock", "✋", "I choose scissors"):
        r = b.reply(move)
        check(f"rps move {move!r}", is_emoji_only(r) and r[0] in "✊✋✌", r)
    check("rps score tracked", sum(b.rps_score) == 3, b.rps_score)
    check("rps ends on other topic", b.respond("hello")[1].intent == "greeting")
    check("rock is music outside a game", b.respond("rock")[1].intent != "rps")
    r = b.reply("pick a random number between 5 and 6")
    check("random range", r in ("🎲5️⃣", "🎲6️⃣"), r)
    check("random emoji", b.reply("surprise me").startswith("🎁"))
    check("8-ball", b.reply("magic 8 ball").startswith("🎱"))

    # personas
    for key, p in PERSONAS.items():
        pb = EmojiBrain(seed=8, persona=key)
        for text in ("I'm so happy!!!", "I'm sad", "hello", "I passed my exam!!"):
            pb.reset()
            r = pb.reply(text)
            check(f"persona {key}: {text!r}", is_emoji_only(r), r)
            if p.max_units:
                check(f"persona {key} cap", len(split_emojis(r)) <= p.max_units, r)
    check("unknown persona rejected", EmojiBrain().set_persona("nope") is False)

    # translate / explain
    out, missing = text_to_emoji("I love pizza and my dog")
    check("translate", "🍕" in out and "🐶" in out and "❤" in out, out)
    check("translate numbers", text_to_emoji("3 cats")[0].startswith("3️⃣"))
    names = dict(explain_emojis("🍕"))
    check("explain", "Pizza" in names.get("🍕", ""), names)
    check("explain ZWJ", len(explain_emojis("👨‍👩‍👧‍👦")) == 1)

    # commands
    b = EmojiBrain(seed=9)
    check("cmd persona", handle_command(b, "/persona zen")[1] == "persona" and b.persona == "zen")
    check("cmd bad persona", handle_command(b, "/persona zzz")[1] is None)
    check("cmd action", handle_command(b, "/clear") == (None, "clear"))
    check("cmd stats", "Messages" in handle_command(b, "/stats")[0])
    check("cmd unknown", "Unknown" in handle_command(b, "/wat")[0])

    # settings + export
    with tempfile.TemporaryDirectory() as d:
        p = Path(d) / "s.json"
        s = Settings(theme="light", persona="cute", debug=True, geometry="600x800+10+10")
        check("settings save", s.save(p))
        check("settings roundtrip", Settings.load(p) == s)
        p.write_text('{"theme": "neon", "persona": 5, "geometry": "oops"}')
        check("settings validation", Settings.load(p) == Settings())
        p.write_text("not json")
        check("settings corrupt file", Settings.load(p) == Settings())
        turns = [{"time": "10:00", "user": "hi", "reply": "👋", "intent": "greeting",
                  "confidence": 0.9, "mood": 0.1}]
        j = export_transcript(turns, Path(d) / "t.json", "cool")
        check("export json", json.loads(j.read_text(encoding="utf-8"))["turns"][0]["reply"] == "👋")
        t = export_transcript(turns, Path(d) / "t.txt")
        check("export txt", "EMOJIMIND: 👋" in t.read_text(encoding="utf-8"))

    # language robustness
    b = EmojiBrain(seed=10)
    for text in ("", "   ", "\n", "🤷‍♂️", "a" * 5000, "é" * 50, "hello" * 200):
        try:
            r = b.reply(text) if text.strip() else "🫡"
            check(f"robust {text[:12]!r}", is_emoji_only(r), r)
        except Exception as exc:      # pragma: no cover
            check(f"robust {text[:12]!r}", False, exc)
    # fallback engine: unmatched input must be varied, shape-aware and emoji-only
    unknown = [
        "the neighbor repaired the fence yesterday", "zzxqv wibble", "asdfghjkl", "42", "3.14159",
        "https://example.com/page", "me@mail.com", "print('hi')", "नमस्ते दोस्त", "你好吗",
        "привет как дела", "WHY WOULD ANYONE DO THAT", "...", "???", "!!!", "@bob look at this",
        "#throwback", "Alex", "Sarah", "banana peel strategy", "quantum entanglement is weird",
        "my cousin bought a laptop", "the meeting got moved again", "interesting", "hmm okay then",
        "what is a flibbertigibbet?", "someone left a umbrella here...", "purple monkey dishwasher",
        "I repainted the shed", "tomorrow at noon", "turn left at the church",
        "is that the new model?", "wait what", "the quick brown fox jumps over the lazy dog",
        "random thought: cheese", "ok so basically", "yeah that's what happened", "nope nothing",
        "a b c d", "lorem ipsum dolor sit amet",
    ]
    fb = EmojiBrain(seed=11)
    replies = []
    for text in unknown:
        r, a = fb.respond(text)
        replies.append(r)
        check(f"fallback emoji-only {text!r}", is_emoji_only(r), r)
        check(f"fallback intent {text!r}", a.intent in ("default", "mirror", "question", "yesno",
              "thinking", "confusion", "food", "animals", "tech", "work", "family", "time", "date",
              "greeting", "disagree", "agree", "boredom"), a.intent)
    check("fallback diversity", len(set(replies)) >= 28, len(set(replies)))
    top = Counter(replies).most_common(1)[0][1]
    check("no reply dominates", top <= 3, Counter(replies).most_common(3))
    b = EmojiBrain(seed=12)
    b.reply("blorp the zindle")
    second = b.reply("blorp the zindle")
    check("repeat detected", any(r in second for r in REACTIONS["repeat"]), second)
    b = EmojiBrain(seed=13)
    n42 = b.reply("42")
    check("number echoed", n42.startswith("4️⃣2️⃣"), n42)
    b = EmojiBrain(seed=14)
    fr = b.reply("你好吗")
    check("foreign script", any(u in fr for u in "🌏🌍🌐📖🗣"), fr)
    b = EmojiBrain(seed=15)
    check("paraphrase uses known words", "💻" in b.reply("my cousin bought a laptop yesterday"))
    seq = [EmojiBrain(seed=s).reply("blorp the zindle") for s in range(40)]
    check("same input, varied seeds", len(set(seq)) >= 20, len(set(seq)))
    b = EmojiBrain(seed=16)
    happy = {b.reply("I'm so happy today") for _ in range(40)}
    check("normal intents vary too", len(happy) >= 12, len(happy))
    b = EmojiBrain(seed=17)
    for _ in range(3):
        b.reply("flurp glorp")
    check("lost streak recorded", b.default_streak == 3, b.default_streak)
    print(f"Feature tests: {'OK' if not fails else f'{fails} failed'}")
    return fails


def run_self_test() -> int:
    failures = _core_suite() + _feature_suite()
    print("ALL GOOD ✅" if not failures else f"{failures} problem(s) ❌")
    return 1 if failures else 0


# ════════════════════════════════════════════════════════════════════════════
#  Terminal mode
# ════════════════════════════════════════════════════════════════════════════


def run_cli(brain: EmojiBrain, settings: Settings | None = None) -> None:
    try:
        sys.stdout.reconfigure(encoding="utf-8")
    except Exception:
        pass
    print(f"🧠 {APP_NAME} {__version__} — terminal mode ({PERSONAS[brain.persona].label}). "
          "Type /help for commands, /quit to exit.")
    debug = False
    turns: list[dict] = []
    while True:
        try:
            line = input("you  > ").strip()
        except (EOFError, KeyboardInterrupt):
            print()
            break
        if not line:
            continue
        if line.startswith("/"):
            text, action = handle_command(brain, line)
            if action in ("quit", "exit"):
                break
            if action == "debug":
                debug = not debug
                text = f"(debug {'on' if debug else 'off'})"
            elif action in ("clear", "reset"):
                brain.reset()
                turns.clear()
                text = "(conversation reset)"
            elif action in ("save", "export"):
                target = line.split(None, 1)[1] if " " in line else "emojimind_chat.json"
                text = f"Saved to {export_transcript(turns, target, brain.persona)}" if turns \
                    else "Nothing to save yet."
            elif action == "theme" or action == "palette":
                text = "(not available in terminal mode)"
            elif action == "persona" and settings:
                settings.persona = brain.persona
                settings.save()
            if text:
                print(text)
            continue
        reply, a = brain.respond(line)
        turns.append({"time": datetime.now().strftime("%H:%M"), "user": line, "reply": reply,
                      "intent": a.intent, "confidence": round(a.confidence, 2),
                      "mood": round(brain.mood, 2)})
        print("bot  >", reply)
        if a.intent == "crisis":
            print(CRISIS_NOTE)
        if debug:
            alts = ", ".join(f"{k}:{v}" for k, v in a.alternatives)
            print(f"       intent={a.intent} conf={a.confidence:.0%} level={a.level} "
                  f"topic={a.topic} mood={brain.mood:+.2f} {brain.mood_emoji}\n"
                  f"       alternatives: {alts or '-'}  objects: {''.join(a.objects) or '-'}")


# ════════════════════════════════════════════════════════════════════════════
#  GUI
# ════════════════════════════════════════════════════════════════════════════

THEMES = {
    "dark": dict(bg="#10131c", panel="#171b29", entry="#252a3b", fg="#f4f4fa",
                 muted="#8d91a8", accent="#6957d8", hover="#806ff0", user="#a9a0ff",
                 chip="#222840", good="#4cd18a", warn="#f0c24b", bad="#ee6a6a"),
    "light": dict(bg="#f5f6fb", panel="#e8eaf4", entry="#ffffff", fg="#1b1e2b",
                  muted="#6b7089", accent="#6957d8", hover="#806ff0", user="#4b3fc4",
                  chip="#dcdff0", good="#1f9d61", warn="#b98b00", bad="#d04545"),
}
EMOJI_FONTS = ["Segoe UI Emoji", "Apple Color Emoji", "Noto Color Emoji",
               "Twemoji Mozilla", "Symbola"]
UI_FONTS = ["Segoe UI", "SF Pro Text", "Helvetica Neue", "Ubuntu", "Cantarell",
            "DejaVu Sans", "Arial"]
CHIPS = ["Hello 👋", "I passed my exam!", "I'm feeling sad", "Tell me a joke",
         "I'm hungry", "What time is it?"]

PALETTE = {
    "😀": "😀😃😄😁😆😅😂🤣😊😇🙂😉😍🥰😘😋😎🤩🥳😏😌🤔🤨😐🙄😬😴🤒🥶🥵😱😭😢😡🤯😳🥺",
    "👍": "👍👎👌✌️🤞🤝🙏👏🙌💪👋🫶🫡🫂❤️🧡💛💚💙💜🖤💔💯🔥✨🎉🎊🏆",
    "🐶": "🐶🐱🐭🐰🦊🐻🐼🐯🦁🐮🐷🐸🐵🐔🐧🦄🐝🦋🐢🐙🐬🦈🐘🌸🌳🌈☀️🌙⭐🌧️❄️🌋",
    "🍕": "🍕🍔🍟🌭🍿🍣🍜🍝🍰🍩🍫🍦☕🍵🧋🍺🍷🥤🍎🍌🍇🍓🍉🥑🍛🥘",
    "⚽": "⚽🏀🏈⚾🎾🏐🏏🎮🎲🎵🎸🎧🎬📚💻📱🚀✈️🚗🏠🎁🎂🎈🕐📅🧮🪙🎱🔮✊✋✌️",
}


def _pick_font(root, candidates, fallback):
    try:
        available = set(tkfont.families(root))
    except Exception:
        return fallback
    return next((c for c in candidates if c in available), fallback)


class EmojiMindApp:
    def __init__(self, root, brain: EmojiBrain | None = None, settings: Settings | None = None):
        self.root = root
        self.settings = settings or Settings.load()
        self.brain = brain or EmojiBrain(persona=self.settings.persona)
        self.theme_name = self.settings.theme
        self.show_debug = tk.BooleanVar(value=self.settings.debug)
        self.persona_var = tk.StringVar(value=self.brain.persona)
        self.input_history: list[str] = []
        self.history_pos = 0
        self.turns: list[dict] = []
        self.pending = 0
        self.palette_win = None

        # Set EMOJIMIND_EMOJI_FONT to force a specific emoji font family.
        forced = os.environ.get("EMOJIMIND_EMOJI_FONT")
        self.emoji_font = forced or _pick_font(root, EMOJI_FONTS, "TkDefaultFont")
        self.ui_font = _pick_font(root, UI_FONTS, "TkDefaultFont")

        root.title(f"{APP_NAME} {__version__}")
        root.geometry(self.settings.geometry)
        root.minsize(400, 560)

        self._build_menu()
        self._build_ui()
        self.apply_theme()
        self._welcome()

        root.bind("<Control-l>", lambda e: self.clear_chat())
        root.bind("<Control-s>", lambda e: self.save_transcript())
        root.bind("<Control-t>", lambda e: self.toggle_theme())
        root.bind("<Control-e>", lambda e: self.save_transcript())
        root.bind("<Control-p>", lambda e: self.open_palette())
        root.bind("<Escape>", lambda e: self.entry.delete(0, "end"))
        root.protocol("WM_DELETE_WINDOW", self._on_close)
        if self.show_debug.get():
            self._toggle_debug()

    # ── construction ───────────────────────────────────────────────────────
    def _build_menu(self):
        bar = tk.Menu(self.root)
        file_menu = tk.Menu(bar, tearoff=0)
        file_menu.add_command(label="Export conversation… (.json / .txt)", accelerator="Ctrl+S",
                              command=self.save_transcript)
        file_menu.add_command(label="Clear chat", accelerator="Ctrl+L", command=self.clear_chat)
        file_menu.add_separator()
        file_menu.add_command(label="Quit", command=self._on_close)
        bar.add_cascade(label="File", menu=file_menu)

        persona_menu = tk.Menu(bar, tearoff=0)
        for p in PERSONAS.values():
            persona_menu.add_radiobutton(label=f"{p.label} — {p.blurb}", value=p.key,
                                         variable=self.persona_var,
                                         command=lambda k=p.key: self._set_persona(k))
        bar.add_cascade(label="Persona", menu=persona_menu)

        view_menu = tk.Menu(bar, tearoff=0)
        view_menu.add_checkbutton(label="Debug panel", variable=self.show_debug,
                                  command=self._toggle_debug)
        view_menu.add_command(label="Toggle dark / light", accelerator="Ctrl+T",
                              command=self.toggle_theme)
        view_menu.add_command(label="Emoji palette", accelerator="Ctrl+P",
                              command=self.open_palette)
        bar.add_cascade(label="View", menu=view_menu)

        help_menu = tk.Menu(bar, tearoff=0)
        help_menu.add_command(label="What can I say?",
                              command=lambda: messagebox.showinfo("EmojiMind help", HELP_TEXT))
        help_menu.add_command(label="About", command=lambda: messagebox.showinfo(
            "About", f"{APP_NAME} {__version__}\nOffline • rule-based • emoji-only\n"
                     "Python standard library only."))
        bar.add_cascade(label="Help", menu=help_menu)
        self.root.config(menu=bar)

    def _build_ui(self):
        self.style = ttk.Style()
        self.style.theme_use("clam")

        # header + mood meter
        self.header = tk.Frame(self.root, pady=12)
        self.header.pack(fill="x")
        self.title_lbl = tk.Label(self.header, text="🧠 EmojiMind AI",
                                  font=(self.emoji_font, 22, "bold"))
        self.title_lbl.pack()
        self.sub_lbl = tk.Label(self.header, text="🤫  💬  ➜  😀  🎭  ✨",
                                font=(self.emoji_font, 14))
        self.sub_lbl.pack(pady=(3, 6))

        self.mood_row = tk.Frame(self.header)
        self.mood_row.pack(fill="x", padx=24)
        self.mood_caption = tk.Label(self.mood_row, text="Your mood", font=(self.ui_font, 9))
        self.mood_caption.pack(side="left")
        self.mood_icon = tk.Label(self.mood_row, text="😐", font=(self.emoji_font, 16))
        self.mood_icon.pack(side="right")
        self.mood_bar = ttk.Progressbar(self.mood_row, maximum=100, value=50,
                                        style="Mood.Horizontal.TProgressbar")
        self.mood_bar.pack(side="left", fill="x", expand=True, padx=10)

        self.persona_row = tk.Frame(self.header)
        self.persona_row.pack(fill="x", padx=24, pady=(8, 0))
        self.persona_caption = tk.Label(self.persona_row, text="Persona", font=(self.ui_font, 9))
        self.persona_caption.pack(side="left")
        self.persona_box = ttk.Combobox(self.persona_row, state="readonly", width=14,
                                        values=[p.label for p in PERSONAS.values()])
        self.persona_box.set(PERSONAS[self.brain.persona].label)
        self.persona_box.pack(side="right")
        self.persona_box.bind("<<ComboboxSelected>>", self._on_persona_box)

        # quick-reply chips
        self.chip_frame = tk.Frame(self.root, pady=6)
        self.chip_frame.pack(fill="x", padx=12)
        self.chip_buttons = []
        for i, label in enumerate(CHIPS):
            b = ttk.Button(self.chip_frame, text=label, style="Chip.TButton",
                           command=lambda t=label: self._send_text(t))
            b.grid(row=i // 3, column=i % 3, padx=3, pady=3, sticky="ew")
            self.chip_frame.columnconfigure(i % 3, weight=1)
            self.chip_buttons.append(b)

        # input row (packed before chat so it never gets pushed off-screen)
        self.input_frame = tk.Frame(self.root, padx=12, pady=12)
        self.input_frame.pack(fill="x", side="bottom")

        self.debug_lbl = tk.Label(self.root, text="", anchor="w", justify="left",
                                  font=(self.ui_font, 8), wraplength=520)
        # (packed on demand)

        self.entry = tk.Entry(self.input_frame, font=(self.ui_font, 12), relief="flat")
        self.entry.pack(side="left", fill="x", expand=True, ipady=12, padx=(0, 8))
        self.entry.bind("<Return>", self.send_message)
        self.entry.bind("<Up>", self._history_up)
        self.entry.bind("<Down>", self._history_down)
        self.send_btn = ttk.Button(self.input_frame, text="Send ➤", style="Send.TButton",
                                   command=self.send_message)
        self.send_btn.pack(side="right")
        self.palette_btn = ttk.Button(self.input_frame, text="😀", style="Chip.TButton",
                                      width=3, command=self.open_palette)
        self.palette_btn.pack(side="right", padx=(0, 8))

        # chat area
        self.chat_frame = tk.Frame(self.root)
        self.chat_frame.pack(fill="both", expand=True, padx=12, pady=(0, 6))
        self.scroll = ttk.Scrollbar(self.chat_frame, orient="vertical")
        self.chat = tk.Text(self.chat_frame, wrap="word", state="disabled", relief="flat",
                            padx=14, pady=14, font=(self.ui_font, 12), spacing1=2, spacing3=6,
                            yscrollcommand=self.scroll.set, cursor="arrow")
        self.scroll.config(command=self.chat.yview)
        self.scroll.pack(side="right", fill="y")
        self.chat.pack(side="left", fill="both", expand=True)
        self.entry.focus_set()

    # ── theming ────────────────────────────────────────────────────────────
    def apply_theme(self):
        t = THEMES[self.theme_name]
        self.root.configure(bg=t["bg"])
        for w in (self.header, self.mood_row, self.title_lbl, self.sub_lbl,
                  self.mood_caption, self.mood_icon, self.input_frame,
                  self.persona_row, self.persona_caption):
            w.configure(bg=t["panel"])
        self.persona_caption.configure(fg=t["muted"])
        self.title_lbl.configure(fg=t["fg"])
        self.sub_lbl.configure(fg=t["user"])
        self.mood_caption.configure(fg=t["muted"])
        self.mood_icon.configure(fg=t["fg"])
        self.chip_frame.configure(bg=t["bg"])
        self.chat_frame.configure(bg=t["bg"])
        self.debug_lbl.configure(bg=t["bg"], fg=t["muted"])
        self.entry.configure(bg=t["entry"], fg=t["fg"], insertbackground=t["fg"])
        self.chat.configure(bg=t["bg"], fg=t["fg"], insertbackground=t["fg"])

        self.style.configure("Send.TButton", font=(self.ui_font, 11, "bold"), padding=9,
                             background=t["accent"], foreground="white", borderwidth=0)
        self.style.map("Send.TButton", background=[("active", t["hover"])])
        self.style.configure("Chip.TButton", font=(self.ui_font, 9), padding=5,
                             background=t["chip"], foreground=t["fg"], borderwidth=0)
        self.style.map("Chip.TButton", background=[("active", t["accent"])],
                       foreground=[("active", "white")])
        self.style.configure("TCombobox", fieldbackground=t["entry"], background=t["chip"],
                             foreground=t["fg"], arrowcolor=t["fg"])
        self.style.configure("Mood.Horizontal.TProgressbar", troughcolor=t["entry"],
                             background=t["warn"], borderwidth=0, thickness=10)

        ef, uf = self.emoji_font, self.ui_font
        self.chat.tag_configure("meta_user", foreground=t["muted"], font=(uf, 8),
                                justify="right", rmargin=6)
        self.chat.tag_configure("user", foreground=t["user"], font=(uf, 12), justify="right",
                                lmargin1=70, lmargin2=70, rmargin=6)
        self.chat.tag_configure("meta_bot", foreground=t["muted"], font=(uf, 8))
        self.chat.tag_configure("bot", foreground=t["fg"], font=(ef, 26), lmargin1=6,
                                lmargin2=6)
        self.chat.tag_configure("system", foreground=t["muted"], font=(uf, 9),
                                justify="center", lmargin1=20, lmargin2=20, rmargin=20)
        self.chat.tag_configure("alert", foreground=t["bad"], font=(uf, 10), lmargin1=12,
                                lmargin2=12, rmargin=12, spacing1=4, spacing3=8)
        self.chat.tag_configure("typing", foreground=t["muted"], font=(ef, 16))
        self.chat.tag_bind("bot", "<Double-Button-1>", self._copy_bot_line)
        self._update_mood()

    def toggle_theme(self):
        self.theme_name = "light" if self.theme_name == "dark" else "dark"
        self.apply_theme()

    def _toggle_debug(self):
        if self.show_debug.get():
            self.debug_lbl.pack(fill="x", padx=14, side="bottom", after=self.input_frame)
        else:
            self.debug_lbl.pack_forget()

    # ── chat helpers ───────────────────────────────────────────────────────
    def _stamp(self) -> str:
        return datetime.now().strftime("%H:%M")

    def _write(self, *segments):
        self.chat.configure(state="normal")
        for text, tag in segments:
            self.chat.insert("end", text, tag)
        self.chat.configure(state="disabled")
        self.chat.see("end")

    def add_system(self, message: str, tag: str = "system"):
        self._write((message + "\n\n", tag))

    def _welcome(self):
        self.add_system("🤖 EmojiMind is online  •  🔒 Offline  •  🧠 Rule-based  •  💬 Emoji-only")
        self.add_system("Type anything, tap a chip, open the 😀 palette, or send /help")

    def clear_chat(self):
        self.chat.configure(state="normal")
        self.chat.delete("1.0", "end")
        self.chat.configure(state="disabled")
        self.brain.reset()
        self.turns.clear()
        self._update_mood()
        self._welcome()

    def save_transcript(self):
        if not self.turns:
            self.add_system("Nothing to save yet.")
            return
        path = filedialog.asksaveasfilename(
            defaultextension=".json", initialfile="emojimind_chat.json",
            filetypes=[("JSON (with analysis)", "*.json"), ("Text file", "*.txt"),
                       ("All files", "*.*")])
        if path:
            try:
                export_transcript(self.turns, path, self.brain.persona)
                self.add_system(f"💾 Saved to {path}")
            except OSError as exc:
                self.add_system(f"Could not save: {exc}", "alert")

    # ── persona, palette, clipboard ────────────────────────────────────────
    def _set_persona(self, key: str):
        if self.brain.set_persona(key):
            self.persona_var.set(key)
            self.persona_box.set(PERSONAS[key].label)
            self.settings.persona = key
            self.add_system(f"Persona: {PERSONAS[key].label} — {PERSONAS[key].blurb}")

    def _on_persona_box(self, event=None):
        label = self.persona_box.get()
        for p in PERSONAS.values():
            if p.label == label:
                self._set_persona(p.key)
                break

    def open_palette(self):
        if self.palette_win is not None and self.palette_win.winfo_exists():
            self.palette_win.lift()
            return
        t = THEMES[self.theme_name]
        win = tk.Toplevel(self.root)
        win.title("Emoji palette")
        win.configure(bg=t["bg"])
        win.transient(self.root)
        self.palette_win = win
        nb = ttk.Notebook(win)
        nb.pack(fill="both", expand=True, padx=6, pady=6)
        for tab, chars in PALETTE.items():
            frame = tk.Frame(nb, bg=t["bg"])
            for i, unit in enumerate(split_emojis(chars)):
                tk.Button(frame, text=unit, font=(self.emoji_font, 18), relief="flat",
                          bg=t["chip"], fg=t["fg"], activebackground=t["accent"], width=2,
                          command=lambda u=unit: self._insert_emoji(u)
                          ).grid(row=i // 8, column=i % 8, padx=2, pady=2)
            nb.add(frame, text=tab)

    def _insert_emoji(self, unit: str):
        self.entry.insert("insert", unit)
        self.entry.focus_set()

    def _copy_bot_line(self, event):
        idx = self.chat.index(f"@{event.x},{event.y}")
        line = self.chat.get(f"{idx} linestart", f"{idx} lineend").strip()
        if line:
            self.root.clipboard_clear()
            self.root.clipboard_append(line)
            self.add_system(f"📋 Copied {line}")

    def _on_close(self):
        try:
            self.settings.theme = self.theme_name
            self.settings.debug = bool(self.show_debug.get())
            self.settings.persona = self.brain.persona
            self.settings.geometry = self.root.winfo_geometry()
            self.settings.save()
        finally:
            self.root.destroy()

    # ── sending / receiving ────────────────────────────────────────────────
    def _send_text(self, text: str):
        self.entry.delete(0, "end")
        self.entry.insert(0, text)
        self.send_message()

    def send_message(self, event=None):
        text = self.entry.get().strip()
        if not text:
            return "break"
        self.entry.delete(0, "end")
        self.input_history.append(text)
        self.history_pos = len(self.input_history)

        if text.startswith("/"):
            self._command(text)
            return "break"

        self._write((f"YOU · {self._stamp()}\n", "meta_user"), (text + "\n\n", "user"))
        self.pending += 1
        self._show_typing()
        delay = min(1100, 380 + 12 * len(text) + self.brain.rng.randint(0, 250))
        self.root.after(delay, lambda t=text: self._deliver(t))
        return "break"

    def _show_typing(self):
        self.chat.configure(state="normal")
        self.chat.insert("end", "💭\n", "typing")
        self.chat.configure(state="disabled")
        self.chat.see("end")

    def _clear_typing(self):
        ranges = self.chat.tag_ranges("typing")
        if ranges:
            self.chat.configure(state="normal")
            self.chat.delete(ranges[0], ranges[-1])
            self.chat.configure(state="disabled")

    def _deliver(self, text: str):
        reply, a = self.brain.respond(text)
        self.pending = max(0, self.pending - 1)
        self._clear_typing()
        self._write((f"EMOJIMIND · {self._stamp()}\n", "meta_bot"), (reply + "\n\n", "bot"))
        self.turns.append({"time": self._stamp(), "user": text, "reply": reply,
                           "intent": a.intent, "confidence": round(a.confidence, 2),
                           "topic": a.topic, "mood": round(self.brain.mood, 2),
                           "persona": self.brain.persona})
        if a.intent == "crisis":
            self.add_system(CRISIS_NOTE, "alert")
        if self.pending:
            self._show_typing()
        self._update_mood()
        top = ", ".join(f"{p}({w})" for p, w in
                        sorted(a.hits.get(a.intent, []), key=lambda h: -h[1])[:4])
        self.debug_lbl.configure(
            text=f"intent={a.intent}  conf={a.confidence:.0%}  level={a.level}  "
                 f"topic={a.topic or '-'}  2nd={a.secondary or '-'}  "
                 f"mood={self.brain.mood:+.2f}\nhits: {top or '-'}\n"
                 f"alt: {', '.join(f'{k}:{v}' for k, v in a.alternatives) or '-'}   "
                 f"objects: {''.join(a.objects) or '-'}")

    def _update_mood(self):
        t = THEMES[self.theme_name]
        m = self.brain.mood
        self.mood_bar["value"] = (m + 1) * 50
        self.mood_icon.configure(text=self.brain.mood_emoji)
        color = t["good"] if m > 0.2 else t["bad"] if m < -0.2 else t["warn"]
        self.style.configure("Mood.Horizontal.TProgressbar", background=color)

    # ── slash commands & history ───────────────────────────────────────────
    def _command(self, raw: str):
        text, action = handle_command(self.brain, raw)
        if action in ("clear", "reset"):
            self.clear_chat()
        elif action == "debug":
            self.show_debug.set(not self.show_debug.get())
            self._toggle_debug()
        elif action == "theme":
            self.toggle_theme()
        elif action in ("save", "export"):
            self.save_transcript()
        elif action == "palette":
            self.open_palette()
        elif action in ("quit", "exit"):
            self._on_close()
        elif action == "persona":
            self._set_persona(self.brain.persona)
            return
        if text:
            self.add_system(text)

    def _history_up(self, event):
        if self.input_history and self.history_pos > 0:
            self.history_pos -= 1
            self.entry.delete(0, "end")
            self.entry.insert(0, self.input_history[self.history_pos])
        return "break"

    def _history_down(self, event):
        self.entry.delete(0, "end")
        if self.history_pos < len(self.input_history) - 1:
            self.history_pos += 1
            self.entry.insert(0, self.input_history[self.history_pos])
        else:
            self.history_pos = len(self.input_history)
        return "break"


# ════════════════════════════════════════════════════════════════════════════
#  Entry point
# ════════════════════════════════════════════════════════════════════════════


def main(argv=None) -> None:
    parser = argparse.ArgumentParser(
        description=f"{APP_NAME} {__version__} — an offline, emoji-only chatbot")
    parser.add_argument("--cli", action="store_true", help="chat in the terminal")
    parser.add_argument("--test", action="store_true", help="run built-in tests and exit")
    parser.add_argument("--say", metavar="TEXT", help="print one reply to TEXT and exit")
    parser.add_argument("--json", action="store_true", help="with --say: print the analysis as JSON")
    parser.add_argument("--translate", metavar="TEXT", help="translate text to emojis and exit")
    parser.add_argument("--explain", metavar="EMOJI", help="explain emojis and exit")
    parser.add_argument("--persona", choices=list(PERSONAS), help="reply style")
    parser.add_argument("--seed", type=int, default=None, help="random seed (repeatable replies)")
    parser.add_argument("--verbose", action="store_true", help="debug logging")
    parser.add_argument("--version", action="version", version=f"{APP_NAME} {__version__}")
    args = parser.parse_args(argv)
    logging.basicConfig(level=logging.DEBUG if args.verbose else logging.WARNING,
                        format="%(levelname)s %(name)s: %(message)s")

    try:
        sys.stdout.reconfigure(encoding="utf-8")
    except Exception:
        pass

    if args.test:
        sys.exit(run_self_test())

    settings = Settings.load()
    if args.persona:
        settings.persona = args.persona
    brain = EmojiBrain(seed=args.seed, persona=settings.persona)

    if args.translate is not None:
        out, missing = text_to_emoji(args.translate)
        print(out or "🤷")
        if missing:
            print(f"(no emoji for: {', '.join(missing)})", file=sys.stderr)
        return
    if args.explain is not None:
        for emo_, name in explain_emojis(args.explain):
            print(f"{emo_}  {name}")
        return
    if args.say is not None:
        reply, a = brain.respond(args.say)
        print(json.dumps({"reply": reply, **a.as_dict()}, ensure_ascii=False, indent=2)
              if args.json else reply)
        if a.intent == "crisis":
            print(CRISIS_NOTE, file=sys.stderr)
        return

    if args.cli or tk is None:
        if tk is None and not args.cli:
            print("tkinter is not available here — starting terminal mode instead.")
        run_cli(brain, settings)
        return
    try:
        root = tk.Tk()
    except tk.TclError as exc:
        print(f"Could not open a window ({exc}). Starting terminal mode instead.")
        run_cli(brain, settings)
        return
    EmojiMindApp(root, brain, settings)
    root.mainloop()


if __name__ == "__main__":
    main()
