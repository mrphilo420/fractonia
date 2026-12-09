"""Extract the DP-optimal family of exactly k words at exponent t.

Usage: python3 route2/extract_family.py T K OUT.json
Reads route2/candidates.json (from search_route2.py).
"""
import json
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import search_route2 as S


def main():
    t = float(sys.argv[1])
    k = int(sys.argv[2])
    out = sys.argv[3]
    good = {}
    for e in json.load(open("route2/candidates.json"))["words"]:
        w = tuple(e["word_application_order"])
        good[w] = (e["b_float"], e["a_float"], e["margin_float"])
    keys = [tuple(reversed(w)) for w in good]
    children, is_word = S.build_trie(keys)
    logb = {w: np.log(good[w][0]) for w in good}
    weight = {key: float(np.exp(t * logb[tuple(reversed(key))])) for key in keys}
    Froot, F, choice = S.dp_family(children, is_word, weight, k)
    print(f"t={t} k={k}: DP max sum = {Froot[k]:.9f}")
    assert Froot[k] > 1, "DP max is not > 1"
    fam = []
    assert S.extract(children, is_word, weight, F, (), k, fam)
    words = [tuple(reversed(key)) for key in fam]
    assert S.check_prefix_free(words), "not prefix-free"
    S_sum = sum(np.exp(t * logb[w]) for w in words)
    print(f"extracted {len(words)} words, float sum = {S_sum:.9f}")
    print("words:", ["".join(map(str, w)) for w in sorted(words, key=len)])
    with open(out, "w") as fh:
        json.dump({"t": t, "sum_float": float(S_sum), "family_size": len(words),
                   "words": [{"word_application_order": list(w),
                              "b_float": float(np.exp(logb[w])),
                              "a_float": float(np.exp(good[w][1])),
                              "margin_float": float(good[w][2])}
                             for w in sorted(words, key=len)]}, fh, indent=1)
    print("wrote", out)


if __name__ == "__main__":
    main()
