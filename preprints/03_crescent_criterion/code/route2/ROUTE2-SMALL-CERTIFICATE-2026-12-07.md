> **Packaging note.** This report is included for provenance. The runnable
> certifier, families, and transcripts are in this directory; paths below that
> mention `glynn_certificate/` refer to this package.

# Route 2: an 8-word certificate for \(\dim_H K_{c_M}>1.01\)

Date: 2026-12-07. Status: **PASS**.

A new selection search finds a **3566 → 8** reduction. The 8-word family
\[
  W_{8}=\{(0),(1),(1,2),(1,2,2),(1,2,2,2),(1,2,0,2,2),(1,2,2,2,2),(1,2,0,0,2,2)\}
\]
(application order) is outer-prefix-free, every word is admissible, and the
128-bit Arb certificate gives
\[
  \max_{w\in W_8} a_w = 0.8420010114 < 1,\qquad
  \sum_{w\in W_8} b_w^{1.01} \ge 1.002425343343132 > 1 .
\]
The word lengths are \(1,1,2,3,4,5,5,6\) (27 letters total; maximum length
6). The composition-IFS proposition (`prop:ifs` in
`glynn_certificate/certified_crescent_section.tex`) therefore gives
\[
  \dim_H K_{c_M} > 1.01 > 1 .
\]
This is the smallest family found; it is **not** a subfamily of the shipped
3566-word family (that family has words of length 6–10, while \(W_8\) has
lengths 1–6, and the two word sets are disjoint).

A slightly larger family is a better practical alternative: **39 words prove
\(\dim_H K_{c_M}>1.1\)** with a comfortable numerical margin
(\(\sum b_w^{1.1}\ge1.025396\), \(\max a_w=0.383542\),
\(\min\) margin \(=0.074686\)). All families are certified in the same Arb
core with the same domain \(X\); see the ladder in §1.

## 1. Certified ladder

| family | size | \(t\) | certified \(\sum b_w^t\) | \(\max a_w\) | min margin | max length |
|---|---:|---:|---:|---:|---:|---:|
| `route2/small_family_8w_t101.json`  | 8  | 1.01 | 1.002425343343132 | 0.8420010114 | 0.000588615 | 6 |
| `route2/small_family_10w_t102.json` | 10 | 1.02 | 1.009222934308958 | 0.8420010114 | 0.000588615 | 6 |
| `route2/small_family_20w_t105.json` | 20 | 1.05 | 1.043784444054775 | 0.8420010114 | 0.001257375 | 6 |
| `route2/small_family_39w_t110.json` | 39 | 1.10 | 1.025396412432195 | 0.3835417033 | 0.074685757 | 7 |

The 8-word family is the minimal count in the exhaustive length-\(\le 10\)
search at \(t=1.01\). The 39-word family is the robust choice: it proves the
stronger exponent \(1.1\), avoids the near-1 derivative bound of the single
letters, and has a containment margin of \(0.074686\). Both are far below the
3566-word proof of record for \(1.22\).

## 2. Why a tiny family exists

The key structural fact is stronger than the selection heuristic used for the
3566-word family. By Lemma `lem:branches`(ii),
\[
  |\psi_k'(w)|=\tfrac23\,|w-c|^{-1/3}
\]
is **independent of the branch label \(k\)**. For a word
\(w=(a_1,\dots,a_n)\),
\[
  |\psi_w'(x)|=\prod_{j=1}^{n}\tfrac23\,|y_{j-1}-c|^{-1/3},
  \qquad y_{j-1}=\psi_{a_1,\dots,a_{j-1}}(x),
\]
and the last factor depends only on \(y_{n-1}\), i.e. on the **stem**
\((a_1,\dots,a_{n-1})\), not on the last letter \(a_n\). Consequently
\[
  b_w \text{ and } a_w \text{ depend only on } (a_1,\dots,a_{n-1}).
\]
This is visible in the certificate: the words \(1222020,1222021,1222022\) in
the 39-word family all have the same \(b_{lo}=0.006785524802278\).

The two single-letter words are admissible:
\[
  \psi_0(X)\subset X,\qquad \psi_1(X)\subset X,\qquad \psi_2(X)\not\subset X,
\]
and each has
\[
  b_{(0)}=b_{(1)}=\tfrac23\,(6.48)^{-1/3}=0.35758866\ldots,
\]
the largest \(b\)-value in the enumeration. Two of them give
\(2\cdot 0.357589^{1.01}=0.7076<1\), so more words are needed; but
outer-prefix-freeness then forbids every other word whose outermost letter is
\(0\) or \(1\). All remaining words must end in \(2\) in application order
(outer-first first letter \(2\)). The best such words are the decaying chain
\[
  12,\ 122,\ 1222,\ 12222,\ \dots
\]
with \(b=0.1383,\,0.0689,\,0.0398,\,0.0205,\dots\), together with side
branches \(12022\) (\(b=0.0230\)) and \(120022\) (\(b=0.0124\)). The 8-word
family is exactly the top of this list; the 8th word crosses the threshold.

For larger \(t\) the optimum changes: the single letters lose relative value,
and the DP diversifies into the other outer sectors. The 20-word family keeps
one single letter \((0)\); the 39-word family drops both singles and uses
\(00,10,01,11,\dots\). This is the expected trade-off and explains why the
39-word family can reach \(1.1\) while the 8-word family cannot.

## 3. Search method

`route2/search_route2.py`:

1. Enumerates **all** words of length \(\le 10\) whose every intermediate
   image stays in \(H\) and whose final image is contained in \(X\), using the
   same float boundary sampling as `ifs_explore.py`. Result: **26,675
   admissible words** (lengths 1–10).
2. Builds the outer-first trie (key = reversed application word).
3. Runs an exact DP over the trie for the maximum of \(\sum b_w^t\) with
   **exactly \(k\)** words:
   \(F_p(k)=\max\bigl(\text{take }p\text{ if }p\text{ is a word},\
   \max\text{-plus convolution of the children}\bigr)\).
   Selecting a word blocks its descendants, which is exactly
   outer-prefix-freeness.
4. Extracts the maximizing family and re-checks outer-prefix-freeness.

At \(t=1.01\) the DP gives

| \(k\) | 1 | 2 | 3 | 4 | 5 | 6 | 7 | **8** | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| max \(\sum b^t\) | 0.3539 | 0.7079 | 0.8435 | 0.9107 | 0.9492 | 0.9716 | 0.9915 | **1.0036** | 1.0155 | 1.0267 |

so \(k=8\) is the first count above 1. The \(k=7\) value \(0.9915<1\) is a
*float upper bound* (the sampled \(b\) is the minimum over 2000 boundary
points, hence at least the true \(b\)), so no 7-word subfamily of the
enumeration satisfies the inequality at \(t=1.01\). This is minimality
**within the enumerated set**; no claim is made about words of length \(>10\).
The enumeration depth is not the obstruction: the length-10 run reproduces
the length-8 optimum exactly, and the top of the \(b\)-list is already
exhausted at length 6.

The search is selection only. It is not part of the proof; the proof is the
Arb certificate plus `prop:ifs`.

## 4. Arb certification

The certifier `route2/certify_route2.py` imports the **same Arb core** as
`certify.py` (128-bit `python-flint`, 2000 outer pieces, 700 bite pieces,
`DELTA=1e-9`), checks every word, and writes the family in the schema of
`certified_family.json` (`R_in="87/25"`, `R_out="7/2"`, `pieces_outer=2000`,
`pieces_bite=700`, `precision_bits=128`, and a `words` list with
`word_application_order`, `b_lo`, `a_up`, `margin`).

Exact command for the 8-word family:

```sh
cd glynn_certificate
python3 route2/certify_route2.py route2/selected_1.01.json 1.01 \
        route2/small_family_8w_t101.json
```

Transcript `route2/certify_8w_2026-12-07.out` (full text):

```text
source family: route2/selected_1.01.json
family size 8
words (application order): ['0', '1', '12', '122', '1222', '12022', '12222', '120022']
outer-prefix-free: True
certified 8 failed 0
certified subfamily size 8
outer-prefix-free after dropping failures: True
        word len                 b_lo                 a_up               margin
           0   1    0.357474901010335    0.842001011400453    0.001257375288298
           1   1    0.357474901010335    0.842001011400453    0.000588614641934
          12   2    0.138302683543669    0.383541703339794    0.211965999694355
         122   3    0.068894712668973    0.224312135693567    0.668030918035723
        1222   4    0.039575028153562    0.125199151831341    1.152778489980693
       12022   5    0.023039930596251    0.073180821809539    1.595524746996900
       12222   5    0.020488151182538    0.068995103437779    0.798448179331947
      120022   6    0.012445357356366    0.040144622556827    1.962206180530023
certified sums (stored doubles with 1-1e-12 safety factor):
  t=1.0   sum = 1.017695665521012  > 1 : True
  t=1.01  sum = 1.002425343343132  > 1 : True
  t=1.02  sum = 0.987455209027489  > 1 : False
  t=1.05  sum = 0.944270774760397  > 1 : False
  t=1.1   sum = 0.877631815674584  > 1 : False
wrote route2/small_family_8w_t101.json
sha256(route2/small_family_8w_t101.json) = 359b88ee683562450433afde2a13c513043a85fc4337be05614e9c4e2de4e45d
max a_up = 0.8420010114004535
min margin = 0.0005886146419341544
max length = 6
sum_lo(t=1.01) = 1.002425343343132
```

The package's own entry point also accepts the JSON:

```sh
cd glynn_certificate
python3 certify.py route2/small_family_8w_t101.json 2000 700
```

Transcript `route2/certify_via_certify_py_8w.out`:

```text
family size 8 prefix-free (outer-first): True
certified 8 failed 0 []
prefix-free after dropping failures: True
 t=1.0: certified sum b_lo^t = 1.01770  > 1 : True
 t=1.01: certified sum b_lo^t = 1.00243  > 1 : True
 t=1.05: certified sum b_lo^t = 0.94427  > 1 : False
 t=1.1: certified sum b_lo^t = 0.87763  > 1 : False
 t=1.15: certified sum b_lo^t = 0.81698  > 1 : False
 t=1.2: certified sum b_lo^t = 0.76163  > 1 : False
 t=1.22: certified sum b_lo^t = 0.74084  > 1 : False
max a_up: 0.8420010114004535  min margin: 0.0005886146419341544
```

### Rigour of the numerical bounds

- `certify.py` replaces every boundary arc by a chain of square boxes whose
  union contains the arc, applies the branch maps in 128-bit Arb ball
  arithmetic, and accepts a word only if the image box of every intermediate
  boundary lies strictly in \(H\) and the final image box lies in \(X\).
  This is the boundary criterion of Lemma `lem:boundary`.
- `b_lo` is the minimum over the boundary boxes of a rigorous lower bound for
  the derivative product; by the minimum modulus principle (Lemma
  `lem:modulus`) it is a lower bound for \(b_w=\min_X|\psi_w'|\). `a_up` is
  the corresponding upper bound.
- The stored doubles are nearest-rounded. The printed sums apply a
  \(1-10^{-12}\) relative safety factor, which dominates the \(2^{-53}\)
  double-rounding error, so the transcript's sum is a rigorous lower bound for
  the Arb product. Re-summing the stored JSON doubles with the same safety
  factor gives \(1.002425343343130\) at \(t=1.01\), still \(>1\) (the
  \(2\times10^{-15}\) difference from the transcript is double rounding in the
  last printed digits).
- Robustness: repeating the 8-word certification with 4000/1400 and
  8000/2800 pieces gives certified sums \(1.003014869752\) and
  \(1.003309718770\) at \(t=1.01\) (the bound improves, as it must, when the
  boxes shrink). An independent 400,000-point float boundary check reproduces
  every \(b_w\) to \(10^{-6}\) and every margin as positive; e.g.
  \(b_{(0)}=0.357588661\), \(b_{(1,2)}=0.138387629\),
  \(b_{(1,2,0,0,2,2)}=0.012681711\).
- The 8-word margin at 2000/700 is thin (\(0.24\%\)), but it is a certified
  Arb lower bound, not a sampling estimate. The 39-word family has a
  \(2.5\%\) sum margin and an absolute containment margin of \(0.074686\) at
  \(t=1.1\), so it is the recommended small certificate if numerical comfort
  matters.

## 5. Proof audit

### Hypothesis ledger for `prop:ifs`

| Hypothesis | Where checked | Value for \(W_8\) |
|---|---|---|
| \(W\) finite | list | 8 words |
| \(W\) outer-prefix-free | `prefix_free_outer_first` | keys \(0,1,21,221,2221,22021,22221,220021\); true |
| every \(w\) admissible | `certify.py` boundary criterion | 8/8 certified, 0 failed |
| \(a_w<1\) | `a_up` | \(\max=0.8420010114<1\) |
| \(\sum b_w^t>1\) | Arb sum at \(t=1.01\) | \(1.002425343343132>1\) |
| \(X\) compact, \(X=\overline{\Int X}\), \(\C\setminus X\) connected, \(X\subset H\) | Lemma `lem:crescent` (paper) | independent of \(W\) |
| Mauldin–Urbański cone/bounded-distortion hypotheses | proof of `prop:ifs` | independent of \(W\) |

The conclusion is \(\dim_H K_{c_M}>1.01\). If the \(J=K\) theorem is quoted,
also \(\dim_H J_{c_M}>1.01\). No upper bound, exact value, or McMullen-type
equality is claimed.

### Open-set condition: why it holds, and what is *not* assumed

The open-set condition is on \(U=\Int X\), exactly as in Mauldin–Urbański:

1. \(\psi_w(X)\subset X\) by admissibility, and \(\psi_w(\Int X)\) is open
   (injective holomorphic map); hence \(\psi_w(\Int X)\subset\Int X\).
2. Lemma `lem:disjoint` proves \(\psi_w(\Int X)\cap\psi_{w'}(\Int X)=\emptyset\)
   for distinct \(w,w'\in W\). The proof takes the outer-first readings, finds
   the first position \(r\) where they differ, and uses
   \(\psi_{x_r}(Z)\subset S_{x_r}\),
   \(\psi_{y_r}(Z')\subset S_{y_r}\) with \(S_0,S_1,S_2\) pairwise disjoint
   (Lemma `lem:branches`(iii)); the remaining maps are injective on \(H\).

This argument uses **only** outer-prefix-freeness, admissibility, and the
sector disjointness of the three branches. It does **not** use strong
separation of \(\psi_w(X)\), separation of "squares", or a numerical
pairwise-disjointness check. The scripts `sanity.py` and `disjoint_check.py`
are diagnostics for the 3566-word family; they are not hypotheses of the
proof. Our certifier likewise checks only prefix-freeness, admissibility,
\(a_w<1\), and the sum; geometric disjointness is a consequence of Lemma
`lem:disjoint`, not an extra numerical claim.

The neighbourhood \(V=N_\varepsilon(X)\) in the proof of `prop:ifs` is used
only to extend each \(\psi_w\) to an injective conformal contraction
\(V\to V\). The OSC itself is on \(\Int X\). This is the correction recorded
in `GLYNN-CERTIFICATE-AUDIT-2026-12-07.md`; no hidden strong-separation
assumption remains.

## 6. Relation to the earlier 264-word Route 2 note

`glynn_certificate/ROUTE-2-REPORT.md` records a 264-word *subfamily* of the
3566-word family that proves \(1.01\). That selection took the 264 largest
stored \(b_w\) from the shipped family; all its words have length 6–10 and
none of them is a single letter. It therefore missed the two admissible
single letters \((0),(1)\), whose \(b\)-values are 43 times larger than the
largest stored \(b_w\). The present search starts from the full admissible
word set and finds the 8-word family; it is both smaller (8 vs 264) and
independent of the shipped selection. The earlier note's statement that a
"genuinely tiny certificate would need a different domain or word search" was
correct about the need for a new search, but the search succeeds within the
same \(X\): the missing ingredient was the single-letter sector, not a new
domain.

The 1.22 certificate remains the proof of record for the strongest pointwise
lower bound. The 8-word/39-word families are smaller alternatives, not a
replacement.

## 7. Files and hashes

All paths relative to `glynn_certificate/`.

| file | SHA-256 |
|---|---|
| `route2/small_family_8w_t101.json` | `359b88ee683562450433afde2a13c513043a85fc4337be05614e9c4e2de4e45d` |
| `route2/certify_8w_2026-12-07.out` | `ac7a7417c99d6fdfbb33dc1fc1b3a9ef13445118a6ea37b6b144bb8bc90d4efb` |
| `route2/small_family_10w_t102.json` | `41458fa31fbde9b31f851f0c8997099cb49f2fe329e5874d24373e4def013732` |
| `route2/certify_10w_2026-12-07.out` | `4208ee7a909d41828def651a003f4f30578ba2e2018b076cdf69bd35ba44fb0f` |
| `route2/small_family_20w_t105.json` | `55c575c90e8e0b977e3dc45c4ef8af843733b382934b4d9a48bcd016d89616ec` |
| `route2/certify_20w_2026-12-07.out` | `1fc75353fd2496b94cc1b6eb8c4b0d0f3ec974f5bedcf3272eac3829a6737f1c` |
| `route2/small_family_39w_t110.json` | `c17eff166ea755d7b36a04832f8e17e1629201f1e4556c3b0b70a1c32a03cc36` |
| `route2/certify_39w_2026-12-07.out` | `ec65b8c43b6bb6995f609f3feea27c71cee7fd560fdd38599863b81973acdd80` |
| `route2/certify_via_certify_py_8w.out` | `41b2817ba0eb11201ed8819e4f8bbb534c36e15218df3f4f21e3b35fd44cd891` |
| `route2/search_route2.py` | `35cec0f51e57c4f0a0becbdbe17700a53947ed0c2153e3bd6a6cf9483cba7520` |
| `route2/certify_route2.py` | `6a62d3c48df584db0deb76734437b44612d384a95317fcb381ea10c849932d37` |
| `route2/extract_family.py` | `c7c70f79401660ad38b0a923a000b23d6aa301f72cf37827f94b621f7ce80071` |

The JSON files keep the `certified_family.json` schema (with the additional
`t` and `sum_lo` metadata fields). The 39-word JSON is the certified
subfamily after dropping one word of the 40-word float candidate that failed
the rigorous containment check; the transcript records the drop. Dropping a
word from an outer-prefix-free set preserves outer-prefix-freeness.

## 8. Reproduce

```sh
cd glynn_certificate

# selection (float, ~30 s; writes route2/candidates.json and selected_*.json)
python3 route2/search_route2.py 10 2000

# primary 8-word certificate
python3 route2/certify_route2.py route2/selected_1.01.json 1.01 \
        route2/small_family_8w_t101.json

# independent re-run through the package entry point
python3 certify.py route2/small_family_8w_t101.json 2000 700
```

The 10-, 20-, and 39-word variants use
`route2/selected_1.02.json`, `route2/selected_1.05_k20.json`, and
`route2/selected_1.1_k40.json` with the corresponding \(t\); the 20- and
39-word selections are extracted by
`python3 route2/extract_family.py T K OUT.json` from `route2/candidates.json`.

## 9. Scope and open items

- Proved: \(\dim_H K_{c_M}>1.01\) (8 words) and, with the 39-word family,
  \(\dim_H K_{c_M}>1.1\). Both via the same open-set/composition-IFS route as
  the 3566-word certificate.
- Not proved here: \(>1.22\) (the 3566-word certificate remains the proof of
  record), the upper bound, the exact value, or the McMullen-type equality.
- Minimality is asserted only within the exhaustive length-\(\le 10\)
  enumeration (26,675 words). A global minimality proof over all word lengths,
  or a lower bound showing that 7 words cannot work for any \(t>1\), is not
  attempted. The 8-word family's \(t=1.01\) margin is \(0.24\%\); the 39-word
  family is the numerically comfortable alternative.
- No changes were made to the flagship paper, the public preprints, or
  `certified_family.json`; all new work is under `glynn_certificate/route2/`.
