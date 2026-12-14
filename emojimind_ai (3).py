#!/usr/bin/env python3
"""
EmojiMind AI 2.0
================
A completely offline, rule-based chatbot that replies ONLY with emojis.
Python 3.10+. Standard library only.

What's new compared with 1.0
----------------------------
Understanding
  * Weighted scoring engine instead of "first regex wins" (50+ intents)
  * Negation ("not happy" -> sadness, "not sad" -> relief)
  * Clause logic ("I passed but I'm sad" -> the part after "but" dominates)
  * Typo / elongation tolerance ("heyyy", "helloo", "excitd", "thx", "ily")
  * Intensity detection (CAPS, "!!!", "sooo", "very", "a bit")
  * Emoji understanding on the input side (😭 💀 ❤️ 🍕 ...)
  * Topic sub-replies (pizza -> 🍕, rain -> 🌧️, football -> ⚽ ...)
  * Safety: crisis phrases get a caring reply plus a real-world help note
Replies
  * Context memory, running mood, anti-repeat, blended replies for mixed feelings
  * Live replies: clock 🕒, date 📅, dice 🎲, coin 🪙, math 🧮, yes/no answers
Interface
  * Typing indicator, timestamps, mood meter, quick-reply chips, dark/light theme
  * Input history (Up/Down), debug panel, transcript export, slash commands
  * CLI mode (--cli) and a built-in self test (--test)

Usage
-----
    python emojimind_ai.py            # GUI
    python emojimind_ai.py --cli      # terminal chat
    python emojimind_ai.py --test     # run built-in accuracy tests

Note: the bot's replies are always emoji-only. Interface text (menus, /help,
system notes) is ordinary text because it is UI, not the bot speaking.
"""

from __future__ import annotations

import argparse
import difflib
import hashlib
import os
import random
import re
import sys
from collections import Counter, defaultdict, deque
from dataclasses import dataclass, field
from datetime import datetime
from functools import lru_cache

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
    "capabilities", "helpme", "time", "date", "dice", "coin", "greeting", "morning",
    "goodnight", "goodbye", "welcome", "relief", "surprise", "disgust", "confusion",
    "boredom", "thinking", "motivation", "agree", "disagree", "holiday", "food", "drink",
    "weather", "sports", "animals", "music", "gaming", "movies", "travel", "money", "work",
    "study", "exercise", "tech", "family", "question", "yesno",
]
PRIORITY_INDEX = {name: i for i, name in enumerate(PRIORITY)}

# ════════════════════════════════════════════════════════════════════════════
#  Index, vocabulary and text normalisation
# ════════════════════════════════════════════════════════════════════════════

INDEX: dict[str, list[tuple[str, float]]] = defaultdict(list)
for _intent, _entries in LEXICON.items():
    for _phrase, _weight in _entries.items():
        INDEX[_phrase].append((_intent, _weight))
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


def prepare(text: str) -> tuple[list[Clause], int, int]:
    """Normalise text -> clauses of (words, intensity modifiers)."""
    t = text.lower().replace("’", "'").replace("‘", "'")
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
                 "travel", "money", "work", "study", "exercise", "tech", "family"}
TOPIC_CAP = 1.6

# Words that make "crying"/"😭" read as laughter when humour is also present
AMBIGUOUS_SAD = {"crying", "cry", "tears", "😭"}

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

    def __init__(self, seed: int | None = None):
        self.rng = random.Random(seed)
        self.reset()

    # ── state ──────────────────────────────────────────────────────────────
    def reset(self) -> None:
        self.history: deque[tuple[str, float]] = deque(maxlen=12)
        self.recent_replies: deque[str] = deque(maxlen=5)
        self.intent_counts: Counter[str] = Counter()
        self.mood = 0.0
        self.turns = 0
        self.last: Analysis | None = None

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

        m = MATH_RE.match(low)
        if m:
            a.intent, a.score, a.confidence = "math", 9.0, 1.0
            a.payload = _calc(float(m.group(1)), m.group(2), float(m.group(3)))
            return a

        clauses, boosters, dims = prepare(raw)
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
        self.last = a

    def _pick(self, choices: list[str]) -> str:
        fresh = [c for c in choices if c not in self.recent_replies]
        return self.rng.choice(fresh or choices)

    def compose(self, a: Analysis) -> str:
        intent = a.intent
        prev = self.history[-1][0] if self.history else None
        prev_neg = prev is not None and POLARITY.get(prev, 0) < 0

        if intent in DYNAMIC:
            return DYNAMIC[intent](self, a)

        if intent == "greeting" and prev in ("greeting", "morning"):
            choices = REPEAT_GREETING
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
            short = len(a.text.split()) <= 2
            choices = ECHO_SHORT if (prev and short) else RESPONSES["default"]
        else:
            choices = (SUBTOPICS.get(intent, {}).get(a.topic)
                       or RESPONSES.get(intent) or RESPONSES["default"])

        reply = self._pick(choices)
        return self._blend(self._shape(reply, a), a)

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
    now = datetime.now()
    slot = round((now.hour * 60 + now.minute) / 30) % 48
    clock = (CLOCK_HALVES if slot % 2 else CLOCK_HOURS)[(slot // 2) % 12]
    period = ("🌙" if now.hour < 5 else "🌅" if now.hour < 12 else "☀️" if now.hour < 17
              else "🌆" if now.hour < 21 else "🌙")
    return clock + period


def _dyn_date(brain: EmojiBrain, a: Analysis) -> str:
    return "📅" + keycaps(str(datetime.now().day))


def _dyn_dice(brain: EmojiBrain, a: Analysis) -> str:
    return "🎲" + keycaps(str(brain.rng.randint(1, 6)))


def _dyn_coin(brain: EmojiBrain, a: Analysis) -> str:
    return brain.rng.choice(["🪙👑", "🪙🔁"])


def _dyn_math(brain: EmojiBrain, a: Analysis) -> str:
    r = a.payload
    if r is None or r != r or abs(r) >= 1e15:
        return "🧮🚫"
    text = str(int(r)) if float(r).is_integer() else f"{r:.4f}".rstrip("0").rstrip(".")
    return "🧮" + keycaps(text)


def _dyn_yesno(brain: EmojiBrain, a: Analysis) -> str:
    # Deterministic: the same question always gets the same answer.
    key = re.sub(r"[^a-z0-9]+", " ", a.text.lower()).strip().encode()
    v = hashlib.sha1(key).digest()[0] % 6
    bucket = "yes" if v < 3 else "no" if v < 5 else "maybe"
    return YESNO[bucket][hashlib.sha1(key).digest()[1] % len(YESNO[bucket])]


def _dyn_mirror(brain: EmojiBrain, a: Analysis) -> str:
    units = split_emojis(a.text)
    return units[0] + brain.rng.choice(["✨", "🤝", "👀", "😊"])


def _dyn_crisis(brain: EmojiBrain, a: Analysis) -> str:
    return brain.rng.choice(RESPONSES["crisis"])


DYNAMIC = {
    "time": _dyn_time, "date": _dyn_date, "dice": _dyn_dice, "coin": _dyn_coin,
    "math": _dyn_math, "yesno": _dyn_yesno, "mirror": _dyn_mirror, "crisis": _dyn_crisis,
}

CRISIS_NOTE = (
    "💙 It sounds like you may be going through something really painful. You deserve "
    "real support from a person. If you might act on thoughts of harming yourself, please "
    "contact your local emergency number now, or a crisis line (in the US call or text 988; "
    "elsewhere see findahelpline.com). If you can, reach out to someone you trust too."
)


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


def run_self_test() -> int:
    brain = EmojiBrain(seed=1)
    failures = 0
    for text, expected in SELF_TESTS:
        brain.reset()
        reply, a = brain.respond(text)
        ok = a.intent == expected and is_emoji_only(reply)
        failures += not ok
        if not ok:
            top = ", ".join(f"{k}={sum(w for _, w in v):.1f}" for k, v in a.hits.items())
            print(f"FAIL  {text!r:48} -> {a.intent:12} (wanted {expected})  [{top}] {reply}")
    print(f"\nIntent tests: {len(SELF_TESTS) - failures}/{len(SELF_TESTS)} passed")

    bad = []
    for name, replies in RESPONSES.items():
        bad += [(name, r) for r in replies if not is_emoji_only(r)]
    for name, table in SUBTOPICS.items():
        for key, replies in table.items():
            bad += [(f"{name}:{key}", r) for r in replies if not is_emoji_only(r)]
    for extra in (REPEAT_GREETING, PERSISTENT_NEGATIVE, ECHO_SHORT,
                  *AFTER_NEGATIVE.values(), *YESNO.values()):
        bad += [("context", r) for r in extra if not is_emoji_only(r)]
    print(f"Reply pools emoji-only: {'OK' if not bad else 'PROBLEMS'}")
    for where, r in bad:
        print("   not emoji-only:", where, repr(r))
        failures += 1

    # Fuzz: whatever the input, the reply must be emoji-only and never crash.
    rng = random.Random(7)
    alphabet = "abcdefghij klmnopqrstuvwxyz !?.,'😂❤️💀🍕0123456789+-*/"
    for _ in range(3000):
        junk = "".join(rng.choice(alphabet) for _ in range(rng.randint(0, 40)))
        reply, _ = brain.respond(junk) if junk.strip() else ("🫡", None)
        if not is_emoji_only(reply):
            print("FUZZ FAIL:", repr(junk), repr(reply))
            failures += 1
    print("Fuzz test (3000 random inputs): done")

    # Context behaviour
    brain.reset()
    brain.respond("I'm sad")
    r_thanks = brain.respond("thanks")[0]
    ctx_ok = r_thanks in AFTER_NEGATIVE["thanks"]
    brain.reset()
    brain.respond("hi")
    ctx_ok &= brain.respond("hello")[0] in REPEAT_GREETING
    print(f"Context memory: {'OK' if ctx_ok else 'FAILED'}")
    failures += not ctx_ok
    print("ALL GOOD ✅" if not failures else f"{failures} problem(s) ❌")
    return 1 if failures else 0


def run_cli(brain: EmojiBrain) -> None:
    try:
        sys.stdout.reconfigure(encoding="utf-8")
    except Exception:
        pass
    print("🧠 EmojiMind AI — terminal mode. Type /quit to exit, /debug to toggle details.")
    debug = False
    while True:
        try:
            line = input("you  > ").strip()
        except (EOFError, KeyboardInterrupt):
            print()
            break
        if not line:
            continue
        if line in ("/quit", "/exit"):
            break
        if line == "/debug":
            debug = not debug
            print(f"(debug {'on' if debug else 'off'})")
            continue
        reply, a = brain.respond(line)
        print("bot  >", reply)
        if a.intent == "crisis":
            print(CRISIS_NOTE)
        if debug:
            print(f"       intent={a.intent} conf={a.confidence:.0%} level={a.level} "
                  f"topic={a.topic} mood={brain.mood:+.2f} {brain.mood_emoji}")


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

HELP_TEXT = (
    "EmojiMind speaks only in emojis. Try:\n"
    "  • feelings: \"I'm so happy\", \"I'm not okay\", \"I passed but I'm nervous\"\n"
    "  • topics: pizza, rain, football, my dog, exam, gym, bugs in my code…\n"
    "  • tools: \"what time is it\", \"roll a dice\", \"flip a coin\", \"12 x 12\"\n"
    "  • fun: \"tell me a joke\", \"is the sky blue?\", or send only emojis\n"
    "Commands: /help /clear /debug /mood /stats /save /theme /quit"
)


def _pick_font(root, candidates, fallback):
    try:
        available = set(tkfont.families(root))
    except Exception:
        return fallback
    return next((c for c in candidates if c in available), fallback)


class EmojiMindApp:
    def __init__(self, root, brain: EmojiBrain | None = None):
        self.root = root
        self.brain = brain or EmojiBrain()
        self.theme_name = "dark"
        self.show_debug = tk.BooleanVar(value=False)
        self.input_history: list[str] = []
        self.history_pos = 0
        self.transcript: list[str] = []
        self.pending = 0

        # Set EMOJIMIND_EMOJI_FONT to force a specific emoji font family.
        forced = os.environ.get("EMOJIMIND_EMOJI_FONT")
        self.emoji_font = forced or _pick_font(root, EMOJI_FONTS, "TkDefaultFont")
        self.ui_font = _pick_font(root, UI_FONTS, "TkDefaultFont")

        root.title("EmojiMind AI 2.0")
        root.geometry("560x780")
        root.minsize(400, 560)

        self._build_menu()
        self._build_ui()
        self.apply_theme()
        self._welcome()

        root.bind("<Control-l>", lambda e: self.clear_chat())
        root.bind("<Control-s>", lambda e: self.save_transcript())
        root.bind("<Control-t>", lambda e: self.toggle_theme())
        root.bind("<Escape>", lambda e: self.entry.delete(0, "end"))

    # ── construction ───────────────────────────────────────────────────────
    def _build_menu(self):
        bar = tk.Menu(self.root)
        file_menu = tk.Menu(bar, tearoff=0)
        file_menu.add_command(label="Save transcript…", accelerator="Ctrl+S",
                              command=self.save_transcript)
        file_menu.add_command(label="Clear chat", accelerator="Ctrl+L", command=self.clear_chat)
        file_menu.add_separator()
        file_menu.add_command(label="Quit", command=self.root.destroy)
        bar.add_cascade(label="File", menu=file_menu)

        view_menu = tk.Menu(bar, tearoff=0)
        view_menu.add_checkbutton(label="Debug panel", variable=self.show_debug,
                                  command=self._toggle_debug)
        view_menu.add_command(label="Toggle dark / light", accelerator="Ctrl+T",
                              command=self.toggle_theme)
        bar.add_cascade(label="View", menu=view_menu)

        help_menu = tk.Menu(bar, tearoff=0)
        help_menu.add_command(label="What can I say?",
                              command=lambda: messagebox.showinfo("EmojiMind help", HELP_TEXT))
        help_menu.add_command(label="About", command=lambda: messagebox.showinfo(
            "About", "EmojiMind AI 2.0\nOffline • rule-based • emoji-only\n"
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
                  self.mood_caption, self.mood_icon, self.input_frame):
            w.configure(bg=t["panel"])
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
        self.add_system("Type anything, tap a chip, or send /help")

    def clear_chat(self):
        self.chat.configure(state="normal")
        self.chat.delete("1.0", "end")
        self.chat.configure(state="disabled")
        self.brain.reset()
        self.transcript.clear()
        self._update_mood()
        self._welcome()

    def save_transcript(self):
        if not self.transcript:
            self.add_system("Nothing to save yet.")
            return
        path = filedialog.asksaveasfilename(
            defaultextension=".txt", initialfile="emojimind_chat.txt",
            filetypes=[("Text file", "*.txt"), ("All files", "*.*")])
        if path:
            with open(path, "w", encoding="utf-8") as fh:
                fh.write("\n".join(self.transcript) + "\n")
            self.add_system(f"💾 Saved to {path}")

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
        self.transcript.append(f"[{self._stamp()}] YOU: {text}")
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
        self.transcript.append(f"[{self._stamp()}] EMOJIMIND: {reply}")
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
                 f"mood={self.brain.mood:+.2f}\nhits: {top or '-'}")

    def _update_mood(self):
        t = THEMES[self.theme_name]
        m = self.brain.mood
        self.mood_bar["value"] = (m + 1) * 50
        self.mood_icon.configure(text=self.brain.mood_emoji)
        color = t["good"] if m > 0.2 else t["bad"] if m < -0.2 else t["warn"]
        self.style.configure("Mood.Horizontal.TProgressbar", background=color)

    # ── slash commands & history ───────────────────────────────────────────
    def _command(self, raw: str):
        cmd = raw.lower().split()[0]
        if cmd == "/help":
            self.add_system(HELP_TEXT)
        elif cmd == "/clear":
            self.clear_chat()
        elif cmd == "/debug":
            self.show_debug.set(not self.show_debug.get())
            self._toggle_debug()
        elif cmd == "/theme":
            self.toggle_theme()
        elif cmd == "/save":
            self.save_transcript()
        elif cmd == "/mood":
            self.add_system(f"Mood: {self.brain.mood_emoji}  ({self.brain.mood:+.2f}, "
                            f"scale −1 to +1)")
        elif cmd == "/stats":
            top = ", ".join(f"{k} ×{v}" for k, v in self.brain.intent_counts.most_common(5))
            self.add_system(f"Messages: {self.brain.turns}  •  Mood: {self.brain.mood_emoji} "
                            f"{self.brain.mood:+.2f}\nTop intents: {top or '—'}")
        elif cmd in ("/quit", "/exit"):
            self.root.destroy()
        else:
            self.add_system(f"Unknown command {cmd}. Try /help")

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
    parser = argparse.ArgumentParser(description="EmojiMind AI — an emoji-only chatbot")
    parser.add_argument("--cli", action="store_true", help="chat in the terminal")
    parser.add_argument("--test", action="store_true", help="run built-in tests and exit")
    parser.add_argument("--seed", type=int, default=None, help="random seed (repeatable replies)")
    args = parser.parse_args(argv)

    if args.test:
        sys.exit(run_self_test())

    brain = EmojiBrain(seed=args.seed)
    if args.cli or tk is None:
        if tk is None and not args.cli:
            print("tkinter is not available here — starting terminal mode instead.")
        run_cli(brain)
        return
    try:
        root = tk.Tk()
    except tk.TclError as exc:
        print(f"Could not open a window ({exc}). Starting terminal mode instead.")
        run_cli(brain)
        return
    EmojiMindApp(root, brain)
    root.mainloop()


if __name__ == "__main__":
    main()
