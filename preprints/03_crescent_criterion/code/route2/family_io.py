"""Load word families from the shipped JSON or the legacy pickle format."""

import json
import pickle


def _words_from_json(path):
    with open(path, "r", encoding="utf-8") as fh:
        data = json.load(fh)
    return [tuple(entry["word_application_order"]) for entry in data["words"]]


def load_words(path):
    """Return a list of application-order word tuples."""
    if path.endswith(".json"):
        return _words_from_json(path)
    with open(path, "rb") as fh:
        data = pickle.load(fh)
    if isinstance(data, dict) and "words" in data:
        return [tuple(entry["word_application_order"]) for entry in data["words"]]
    return [tuple(word) for word in data]


def load_certified(path="certified_family.json"):
    """Return (words, results) with results keyed by application-order tuple."""
    with open(path, "r", encoding="utf-8") as fh:
        data = json.load(fh)
    words = []
    results = {}
    for entry in data["words"]:
        word = tuple(entry["word_application_order"])
        words.append(word)
        results[word] = (entry["b_lo"], entry["a_up"], entry["margin"])
    return words, results
