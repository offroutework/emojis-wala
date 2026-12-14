"""
EmojiMind AI
A completely offline, rule-based chatbot that replies only with emojis.
Compatible with Python 3.10+ (including Python 3.13). No external packages.
"""

import random
import re
import tkinter as tk
from tkinter import ttk


class EmojiBrain:
    """Small rule-based intent and emotion detector."""

    def __init__(self):
        self.previous_intent = None
        self.previous_reply = None

        self.patterns = [
            ("greeting", [
                r"\b(hi|hello|hey|yo|sup|good morning|good evening)\b"
            ]),
            ("goodbye", [
                r"\b(bye|goodbye|see you|gotta go|leaving|good night)\b"
            ]),
            ("thanks", [
                r"\b(thanks|thank you|thx|ty|appreciate it)\b"
            ]),
            ("achievement", [
                r"\b(passed|pass my|won|winner|completed|finished|achieved|"
                r"got selected|got accepted|finally did it|i did it|"
                r"promoted|full marks|aced the exam)\b"
            ]),
            ("celebration", [
                r"\b(awesome|amazing|fantastic|let's go|lets go|"
                r"that's great|so happy|excited|best day)\b"
            ]),
            ("sadness", [
                r"\b(sad|depressed|unhappy|lonely|heartbroken|miss you|"
                r"miss them|crying|upset|disappointed|bad day|lost someone)\b"
            ]),
            ("anger", [
                r"\b(angry|mad|furious|annoyed|irritated|hate this|"
                r"fed up|pissed|frustrated|fk you|fuck you)\b"
            ]),
            ("confusion", [
                r"\b(confused|don't understand|dont understand|"
                r"what do you mean|how come|why though|huh|"
                r"makes no sense|not getting it)\b"
            ]),
            ("question", [
                r"\b(what|why|when|where|who|which|how|can you|"
                r"could you|would you|is it|are you|do you)\b"
            ]),
            ("affection", [
                r"\b(love you|ily|love this| adore |cute|❤️|😘|🥰)\b"
            ]),
            ("humour", [
                r"\b(lol|lmao|rofl|joke|funny|hilarious|bruh|"
                r"that's crazy|thats crazy|no way)\b"
            ]),
            ("thinking", [
                r"\b(think|thought|philosophy|meaning of life|"
                r"deep|universe|existence|future|infinity)\b"
            ]),
            ("boredom", [
                r"\b(bored|boring|nothing to do|meh|whatever)\b"
            ]),
            ("fear", [
                r"\b(scared|afraid|fear|nervous|worried|anxious|"
                r"terrified|panic)\b"
            ]),
            ("apology", [
                r"\b(sorry|apologize|my bad|forgive me)\b"
            ]),
        ]

        self.responses = {
            "greeting": ["👋😎✨", "🙌😄", "🫡🌟", "👀👋"],
            "goodbye": ["👋🥹✨", "🫡🌙", "🚶💨👋"],
            "thanks": ["🫶✨", "🤝😎", "🥹💛", "🙌💫"],
            "achievement": ["🏆🥳🔥", "🎉👏😤", "🚀🌟🥇", "🫡🏆✨"],
            "celebration": ["🥳🎉✨", "🔥🙌😎", "🚀💫", "🤩🌟🎊"],
            "sadness": ["🥺🫂💙", "🌧️🫶", "🫂💛🥹", "🌦️🕊️"],
            "anger": ["😤💢", "🌋😮‍💨", "🫠💀", "😑⚡"],
            "confusion": ["🤨❓🧐", "🫤💭❓", "🤔⁉️", "🧩🧐"],
            "question": ["🤔❓", "🧐💭", "👀❔", "🧠💡❓"],
            "affection": ["🫶🥹💖", "❤️‍🔥✨", "🥰💫", "💗🫂"],
            "humour": ["😭💀", "💀🤣", "🗿🍷", "😂🤝"],
            "thinking": ["🌌🧠♾️", "🤔🌠", "🧠💭✨", "🌌🧐"],
            "boredom": ["🥱🫠", "🫥💤", "🗿⌛", "😶‍🌫️"],
            "fear": ["🫂💙🕊️", "😟🫶", "🌤️🤍", "🫶🧸"],
            "apology": ["🤝🥹", "🫶💛", "😌🕊️"],
            "default": ["👀✨", "🗿", "🤔💭", "😎🤝", "🫡"],
        }

    @staticmethod
    def clean(text):
        return re.sub(r"\s+", " ", text.strip().lower())

    def detect(self, text):
        message = self.clean(text)
        if not message:
            return "default"

        # Strong conversational signals take priority.
        for intent, patterns in self.patterns:
            for pattern in patterns:
                if re.search(pattern, message, re.IGNORECASE):
                    # Avoid treating a question containing "why" as confusion
                    # when it is clearly asking for information.
                    if intent == "confusion" and re.search(
                        r"\b(why|what|how|where|when)\b", message
                    ):
                        continue
                    return intent

        if "?" in message:
            return "question"

        if any(ch in message for ch in ("😭", "💀", "🤣", "😂")):
            return "humour"

        if any(ch in message for ch in ("❤️", "💕", "😘", "🥰")):
            return "affection"

        return "default"

    def reply(self, text):
        intent = self.detect(text)
        choices = self.responses[intent]

        # Avoid repeating the exact same emoji sequence twice in a row.
        options = [item for item in choices if item != self.previous_reply]
        answer = random.choice(options or choices)

        self.previous_intent = intent
        self.previous_reply = answer
        return answer


class EmojiMindApp:
    def __init__(self, root):
        self.root = root
        self.root.title("EmojiMind AI")
        self.root.geometry("520x680")
        self.root.minsize(380, 500)
        self.root.configure(bg="#10131c")

        self.brain = EmojiBrain()
        self.build_ui()

    def build_ui(self):
        style = ttk.Style()
        style.theme_use("clam")
        style.configure(
            "Emoji.TButton",
            font=("Segoe UI", 11, "bold"),
            padding=9,
            background="#6957d8",
            foreground="white",
        )
        style.map("Emoji.TButton", background=[("active", "#806ff0")])

        header = tk.Frame(self.root, bg="#171b29", pady=17)
        header.pack(fill="x")

        tk.Label(
            header, text="🧠 EmojiMind AI", font=("Segoe UI Emoji", 22, "bold"),
            bg="#171b29", fg="#ffffff"
        ).pack()

        tk.Label(
            header, text="🤫  💬  ➜  😀  🎭  ✨",
            font=("Segoe UI Emoji", 15), bg="#171b29", fg="#b8b4ff"
        ).pack(pady=(5, 0))

        self.chat = tk.Text(
            self.root, wrap="word", state="disabled",
            bg="#10131c", fg="#f4f4fa",
            insertbackground="white", relief="flat",
            padx=16, pady=16, font=("Segoe UI", 12),
            spacing1=7, spacing3=12
        )
        self.chat.pack(fill="both", expand=True, padx=12, pady=12)

        self.chat.tag_configure(
            "user", foreground="#a9a0ff", font=("Segoe UI", 11, "bold")
        )
        self.chat.tag_configure(
            "bot", foreground="#ffffff", font=("Segoe UI Emoji", 24)
        )
        self.chat.tag_configure(
            "system", foreground="#8d91a8", font=("Segoe UI", 9)
        )

        input_frame = tk.Frame(self.root, bg="#171b29", padx=12, pady=12)
        input_frame.pack(fill="x", side="bottom")

        self.entry = tk.Entry(
            input_frame, font=("Segoe UI", 12),
            bg="#252a3b", fg="white", insertbackground="white",
            relief="flat"
        )
        self.entry.pack(side="left", fill="x", expand=True, ipady=12, padx=(0, 8))
        self.entry.bind("<Return>", self.send_message)

        send_button = ttk.Button(
            input_frame, text="Send ➤", style="Emoji.TButton",
            command=self.send_message
        )
        send_button.pack(side="right")

        self.add_system("🤖 EmojiMind is online.")
        self.add_system("🔒 Offline • 🧠 Rule-based • 💬 Emoji-only")

        self.entry.focus_set()

    def add_system(self, message):
        self.chat.configure(state="normal")
        self.chat.insert("end", message + "\n", "system")
        self.chat.configure(state="disabled")
        self.chat.see("end")

    def send_message(self, event=None):
        message = self.entry.get().strip()
        if not message:
            return

        self.entry.delete(0, "end")

        self.chat.configure(state="normal")
        self.chat.insert("end", "YOU\n", "user")
        self.chat.insert("end", message + "\n\n")
        self.chat.insert("end", "EMOJIMIND\n", "system")
        self.chat.insert("end", self.brain.reply(message) + "\n\n", "bot")
        self.chat.configure(state="disabled")
        self.chat.see("end")


def main():
    root = tk.Tk()
    EmojiMindApp(root)
    root.mainloop()


if __name__ == "__main__":
    main()
