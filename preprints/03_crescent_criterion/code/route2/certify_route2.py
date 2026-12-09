"""Rigorous Arb certification of a small Route 2 family.

Reuses the exact Arb core of ../certify.py (128-bit ball arithmetic, same
boundary piece construction, same b_w/a_w machinery) and writes the family in
the schema of ../certified_family.json.

Usage:
  python3 route2/certify_route2.py route2/selected_1.01.json 1.01 \
      route2/small_family_8w_t101.json
"""
import hashlib
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import certify as C
from flint import arb

T_VALUES = [1.0, 1.01, 1.02, 1.05, 1.1]


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def main():
    src = sys.argv[1]
    t = float(sys.argv[2])
    dst = sys.argv[3]
    with open(src) as fh:
        data = json.load(fh)
    fam = [tuple(e["word_application_order"]) for e in data["words"]]
    print(f"source family: {src}")
    print(f"family size {len(fam)}")
    print("words (application order):", ["".join(map(str, w)) for w in fam])
    print("outer-prefix-free:", C.prefix_free_outer_first(fam))
    assert C.prefix_free_outer_first(fam), "family is not outer-prefix-free"

    res, failed = C.certify(fam, 2000, 700, verbose=False)
    print(f"certified {len(res)} failed {len(failed)}")
    if failed:
        print("failures (dropped):", failed)
    fam = [w for w in fam if w in res]
    assert fam, "no word certified"
    print(f"certified subfamily size {len(fam)}")
    print("outer-prefix-free after dropping failures:",
          C.prefix_free_outer_first(fam))
    assert C.prefix_free_outer_first(fam), "subfamily is not outer-prefix-free"

    safety = arb(1) - arb(10) ** (-12)
    print(f"{'word':>12} {'len':>3} {'b_lo':>20} {'a_up':>20} {'margin':>20}")
    for w in fam:
        b, a, m = res[w]
        print(f"{''.join(map(str, w)):>12} {len(w):>3} "
              f"{b:>20.15f} {a:>20.15f} {m:>20.15f}")

    sums = {}
    print("certified sums (stored doubles with 1-1e-12 safety factor):")
    for tt in T_VALUES:
        S = sum((arb(res[w][0]) * safety) ** arb(tt) for w in fam)
        sums[tt] = S
        print(f"  t={tt:<5} sum = {float(S.lower()):.15f}  > 1 : {bool(S > 1)}")
    S = sums[t]
    assert S > 1, f"sum at t={t} is not > 1"

    out = {
        "R_in": "87/25",
        "R_out": "7/2",
        "pieces_outer": 2000,
        "pieces_bite": 700,
        "precision_bits": 128,
        "t": t,
        "sum_lo": float(S.lower()),
        "words": [
            {
                "word_application_order": list(w),
                "b_lo": res[w][0],
                "a_up": res[w][1],
                "margin": res[w][2],
            }
            for w in fam
        ],
    }
    with open(dst, "w") as fh:
        json.dump(out, fh, indent=1)
        fh.write("\n")
    print(f"wrote {dst}")
    print(f"sha256({dst}) = {sha256(dst)}")
    print(f"max a_up = {max(res[w][1] for w in fam)}")
    print(f"min margin = {min(res[w][2] for w in fam)}")
    print(f"max length = {max(len(w) for w in fam)}")
    print(f"sum_lo(t={t}) = {float(S.lower()):.15f}")


if __name__ == "__main__":
    main()
