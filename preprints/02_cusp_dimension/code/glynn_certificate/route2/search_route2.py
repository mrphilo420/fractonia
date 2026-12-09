"""Route 2: independent small-family search for the (3,2) crescent certificate.

We enumerate admissible words (all intermediate images in H, final image in X)
up to a depth N with float boundary sampling, build the outer-first trie
(key = reversed application word), and compute, for each exact word count k,
the maximum of sum b_w^t over outer-prefix-free families of k admissible
words (chosen from the enumerated candidate set).  The DP is exact over that
candidate set; certification is done separately in Arb by certify_route2.py.

Usage: python3 search_route2.py [N] [P]
Writes route2/candidates.json and route2/selected_<t>.json for several t.
"""
import itertools
import json
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import ifs_explore as E

S3 = np.sqrt(3)
C = 1.5 - 1j * 1.5 * S3
RIN = 3.48
ROUT = 3.5


def make_stats(B):
    def stats(word):
        Y = B
        L = np.zeros(len(B))
        Lmax = np.zeros(len(B))
        for k in word:
            if not E.inH(Y, margin=0.0):
                return None
            d = np.log(E.dpsi(Y))
            L = L + d
            Lmax = Lmax + d
            Y = E.psi(k, Y)
        m1 = RIN - np.abs(Y).max()
        m2 = (np.abs(Y - 2 * C) - ROUT).min()
        if m1 < 0 or m2 < 0:
            return None
        return float(L.min()), float(Lmax.max()), float(min(m1, m2))
    return stats


def explore(N, P):
    B = E.make_boundary(RIN, ROUT, P)
    stats = make_stats(B)
    good = {}
    t0 = time.time()
    for n in range(1, N + 1):
        for word in itertools.product(range(3), repeat=n):
            s = stats(word)
            if s is not None:
                good[word] = s
        print(f"depth {n}: cumulative admissible {len(good)} ({time.time()-t0:.1f}s)",
              flush=True)
    return good, B


def build_trie(keys):
    """Trie over tuples of outer-first letters.  children[p] = set of p+(k,)."""
    children = {(): set()}
    is_word = set(keys)
    for key in keys:
        for i in range(len(key)):
            pref = key[:i]
            children.setdefault(pref, set())
            children[pref].add(key[:i + 1])
        children.setdefault(key, set())
    return children, is_word


def dp_family(children, is_word, weight, K):
    """F[p][k] = max sum with exactly k words in subtree of p (prefix-free).

    Selecting p is allowed iff p is an admissible word; it then contributes
    weight[p] and blocks all descendants.  Returns root array and choices.
    """
    order = []
    stack = [()]
    seen = set()
    while stack:
        p = stack.pop()
        if p in seen:
            continue
        seen.add(p)
        order.append(p)
        stack.extend(children.get(p, ()))
    F = {}
    choice = {}
    for p in reversed(order):
        # merge children by max-plus convolution
        arr = [0.0] + [-np.inf] * K
        ch = sorted(children.get(p, ()))
        for q in ch:
            fq = F[q]
            new = [-np.inf] * (K + 1)
            for a in range(K + 1):
                if arr[a] == -np.inf:
                    continue
                for b in range(K + 1 - a):
                    if fq[b] == -np.inf:
                        continue
                    v = arr[a] + fq[b]
                    if v > new[a + b]:
                        new[a + b] = v
            arr = new[:K + 1]
        take = None
        if p in is_word:
            if weight[p] > arr[1]:
                arr[1] = weight[p]
                take = True
        F[p] = arr
        choice[p] = take
    return F[()], F, choice


def split_children(ch, F, k, K):
    """Allocate k words among children ch so the sum equals the max-plus
    convolution; returns [(child, count), ...] or None."""
    arr = [0.0] + [-np.inf] * K
    parent = []
    for q in ch:
        new = [-np.inf] * (K + 1)
        par = [None] * (K + 1)
        for a in range(K + 1):
            if arr[a] == -np.inf:
                continue
            for b in range(K + 1 - a):
                if F[q][b] == -np.inf:
                    continue
                v = arr[a] + F[q][b]
                if v > new[a + b]:
                    new[a + b] = v
                    par[a + b] = b
        parent.append(par)
        arr = new[:K + 1]
    out = []
    rem = k
    for i in range(len(ch) - 1, -1, -1):
        b = parent[i][rem]
        if b is None:
            return None
        out.append((ch[i], b))
        rem -= b
    if rem != 0:
        return None
    return out[::-1]


def extract(children, is_word, weight, F, p, k, out):
    """Reconstruct a family achieving F[p][k] (ties: prefer taking p)."""
    if k == 0:
        return True
    ch = sorted(children.get(p, ()))
    child_val = -np.inf
    if ch:
        arr = [0.0] + [-np.inf] * k
        for q in ch:
            new = [-np.inf] * (k + 1)
            for a in range(k + 1):
                if arr[a] == -np.inf:
                    continue
                for b in range(k + 1 - a):
                    if F[q][b] == -np.inf:
                        continue
                    v = arr[a] + F[q][b]
                    if v > new[a + b]:
                        new[a + b] = v
            arr = new[:k + 1]
        child_val = arr[k]
    if p in is_word and k == 1 and (weight[p] >= child_val - 1e-12):
        out.append(p)
        return True
    split = split_children(ch, F, k, k) if ch else None
    if split is None:
        if p in is_word and k == 1:
            out.append(p)
            return True
        return False
    for q, b in split:
        if b and not extract(children, is_word, weight, F, q, b, out):
            return False
    return True


def main():
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 9
    P = int(sys.argv[2]) if len(sys.argv) > 2 else 2000
    good, _ = explore(N, P)
    keys = [tuple(reversed(w)) for w in good]
    children, is_word = build_trie(keys)
    logb = {w: good[w][0] for w in good}
    print(f"words {len(good)}, trie nodes {len(children)}")

    cand = {
        "R_in": RIN,
        "R_out": ROUT,
        "pieces": P,
        "depth": N,
        "words": [
            {"word_application_order": list(w),
             "b_float": float(np.exp(good[w][0])),
             "a_float": float(np.exp(good[w][1])),
             "margin_float": float(good[w][2])}
            for w in good
        ],
    }
    with open("route2/candidates.json", "w") as fh:
        json.dump(cand, fh)
    print("wrote route2/candidates.json")

    K = 40
    for t in [1.01, 1.02, 1.05]:
        weight = {k: float(np.exp(t * logb[tuple(reversed(k))]))
                  for k in keys}
        Froot, F, choice = dp_family(children, is_word, weight, K)
        best = [(k, Froot[k]) for k in range(1, K + 1) if Froot[k] > -np.inf]
        kmin = next((k for k, v in best if v > 1.0), None)
        print(f"\nt={t}: max sum by count (first 15): "
              + ", ".join(f"k={k}:{v:.4f}" for k, v in best[:15]))
        print(f"t={t}: minimal k with sum>1 (candidate set) = {kmin}")
        if kmin is not None:
            out = []
            ok = extract(children, is_word, weight, F, (), kmin, out)
            fam = [tuple(reversed(k)) for k in out]
            S = sum(np.exp(t * logb[w]) for w in fam)
            print(f"  extracted {len(fam)} words, sum={S:.6f}, prefix-free check:",
                  check_prefix_free(fam))
            print("  words:", ["".join(map(str, w)) for w in sorted(fam, key=len)])
            with open(f"route2/selected_{t}.json", "w") as fh:
                json.dump({"t": t,
                           "sum_float": float(S),
                           "family_size": len(fam),
                           "words": [
                               {"word_application_order": list(w),
                                "b_float": float(np.exp(good[w][0])),
                                "a_float": float(np.exp(good[w][1])),
                                "margin_float": float(good[w][2])}
                               for w in sorted(fam, key=len)]}, fh, indent=1)
            print(f"  wrote route2/selected_{t}.json")


def check_prefix_free(words):
    keys = set(tuple(reversed(w)) for w in words)
    for key in keys:
        for i in range(1, len(key)):
            if key[:i] in keys:
                return False
    return True


if __name__ == "__main__":
    main()
