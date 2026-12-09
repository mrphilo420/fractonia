# Independent audit — `certify_43_cone_rational.py`

**Target:** `certify_43_cone_rational.py` (SHA-256
`25a7626b9688f710f000598bed28caba555a5e661691cbc42959eed22b8619a4`), with the
archived transcript `certify_43_cone_rational_output.txt` (SHA-256
`927b01d8cad7474061c79af19580d4a3c1bce795038ffa5b7a5b24e275271f8d`).
A later cosmetic change renamed the archived transcript from `.out` to
`_output.txt`; the audited mathematical content and all checks are unchanged.
The SHA-256 values above are for the current files. Diagnostics were written
under `/private/var/folders/4b/qnz23rvx12d56cpmhglt9f6h0000gn/T/opencode/cone_audit/`.

**Claim audited.** The script claims an exact-rational quadtree certificate for

```
t = 2,      cap = 39/40,    max_ratio ≈ 0.974945481190
t = 49/25,  cap = 499/500,  max_ratio ≈ 0.997991333967
```

for `R(w) = (L_t h)(w)/h(w)`, `h(w) = |w+8|^{-3/4} + (4/5)|w-8|^{-3/4}`,
`D = B(0, 161/20)`.

**Verdict: PASS.** For both pairs the certificate path is exact
`Fraction`/integer arithmetic; the exact comparison `max_ratio < cap` holds;
independent Arb and exact-rational point evaluations found **no violation** of
any reported box bound. No counterexample was found. The verdict is
"rigorous exact-rational proof" subject to the minor, non-blocking observations
in §8, none of which affects the present run.

---

## 1. Static exactness audit — **PASS**

### 1.1 Certificate path

The proof path is

```
certify()  ->  min_abs2 / box_upper / near_minus8_upper / near_plus8_upper
           ->  generic_bounds -> absU_range, U_range, reU_range, imU_range,
                                centered_sq_dist_lower, pow_hi/pow_lo,
                                sqrt_hi/sqrt_lo, nth_root_bounds, _iroot
audit()    ->  exact Fraction comparisons
```

All values passed through this path are `fractions.Fraction` or Python
integers. The exact roots are produced by `_iroot` (integer Newton) with
outward `(m, m+1)` scaling in `nth_root_bounds`; `_root_bounds` factors
`den = 2^k m`, takes the integer `m`-th root, then `k` outward square roots.
`pow_hi`/`pow_lo` reciprocate for negative exponents. No floating-point value
enters any bound, any box split, or any acceptance decision.

The acceptance test is exact:

```python
# certify(), lines 864-878
bound, tag = box_upper(box, cone)
if bound is not None and bound < cap:
    ...
    if max_ratio is None or bound > max_ratio:
        max_ratio = bound
```

The final audit comparison is exact:

```python
# audit(), lines 915-917
add("max_ratio < cap",
    result["max_ratio"] is not None and result["max_ratio"] < cap, ...)
```

`result["max_ratio"]` is one of the exact `Fraction` box bounds, not a rounded
decimal. The 24-decimal PASS line is display only: lines 1283-1288 compute
`scaled = ceil(max_ratio * 10^24)`, `disp = Fraction(scaled, 10^24)`, and
`assert disp >= max_ratio and disp < cap`. The proof comparison is
`max_ratio < cap`; the decimal is rounded **up** afterwards and is asserted
still below the cap.

### 1.2 Every float / Arb use

A full AST scan (`static_scan.py`) found:

| Line(s) | Use | Certificate path? | Assessment |
|---:|---|---|---|
| 827, 894 | `time.time()` for `elapsed` | No (stored, printed) | display/timing only |
| 1234, 1258 | `time.time()` for total runtime | No | display only |
| 1168, 1175 | `float(b) + 1e-12` in `_arb_crosscheck` near-singular test | No | test only |
| 994 | `from flint import arb, acb, ctx` inside `_arb_crosscheck` | No | lazy test import |
| 1002 | `arb.pi()` | No | test only |
| 155-158 | `ARB_REF_MAX` decimal strings via `Fraction("...")` | No | exact decimal Fractions, cross-check/summary only |
| 174 | `math.isqrt` | Yes | exact integer square root |
| 953-961 | `_fmt`: integer division / `divmod` | No | display only |
| 964-967 | `_fmt_box` | No | display only |
| 127-128 | `sys.set_int_max_str_digits` | No | printing only |

No `float()` call, float literal, `math` transcendental function, or
`flint` object occurs in `Cone.__init__`, `certify`, `box_upper`,
`generic_bounds`, `centered_sq_dist_lower`, or `audit`. The only float field
in the `certify` result is `"elapsed"`, which `audit` ignores.

**Result:** the proof path is exact; all float/Arb uses are test, timing, or
display only. `max_ratio` is compared to `cap` as an exact `Fraction`.

---

## 2. Independent box-bound validation — **PASS**

### 2.1 Method

`sample_boxes.py` wrapped `box_upper` and `min_abs2` at run time (without
editing the target) to capture every accepted leaf and its exact reported
bound. For both pairs it selected **279 / 278 accepted leaves**, including:

- all singular-branch leaves (2 near `-8`, 10 near `+8` for each pair);
- all leaves crossing the negative real axis (`w` real `< 0`);
- leaves crossing the positive real axis and the branch rays
  `Re((w+8)^3) = 0` / `Im((w+8)^3) = 0`;
- leaves within `0.1` of `±8`;
- the binding leaf, the 15 largest bounds, the 20 smallest cap margins;
- a random fill.

Each selected leaf received 229+ rational sample points: 4 corners, 4 edge
midpoints, the centre, a 10×10 interior grid, and 120 random interior
rationals. `R` was evaluated independently by

1. **Arb** (`arb_R`): the four roots of `u=(w+8)^3` are enumerated directly
   (principal fourth root times `i^j`); `R` is formed from the four `h` values
   and `|w+8|^{-t/4}`. This does **not** use the AXY identity.
2. **Exact rational** (`rat_R_bounds`): direct four-root enumeration with
   `rational_cone_arith.Iv` interval arithmetic (half-angle square roots,
   outward 80-bit rational enclosures). Also independent of AXY.

The exact evaluator was cross-checked against Arb on 542 points (disk, real
axis, all six rays): **0 discrepancies**.

### 2.2 Results

| Pair | selected leaves | Arb points | Arb violations | exact points | exact violations |
|---|---:|---:|---:|---:|---:|
| `t=2` | 279 | 63,891 | **0** | 2,511 | **0** |
| `t=49/25` | 278 | 63,662 | **0** | 1,080 | **0** |

Additional full-tree checks:

| Check | `t=2` | `t=49/25` |
|---|---:|---:|
| all accepted leaves, 9 key points | 37,908 pts, 0 viol. | 66,672 pts, 0 viol. |
| all accepted leaves, 20 random interior pts | 84,240 pts, 0 viol. | 148,160 pts, 0 viol. |
| worst `(R.upper - bound)` | `-1.539e-3` | `-1.153e-3` |
| worst margin `bound - R.upper` | `1.539e-3` | `1.153e-3` |

**Worst cases (smallest margins):**

- `t=2`: near-`-8` leaf
  `[-81949/10240, -163737/20480] × [0, 161/20480]`,
  point `(-163737/20480, 161/20480) ≈ (-7.994971, 0.007861)`,
  `R ≈ 0.263836424553`, reported bound `≈ 0.265375644535`;
  margin `1.539220e-3`.
- `t=49/25`: generic leaf
  `[-22701/4096, -1771/320] × [119623/20480, 14973/2560]`,
  point `(-22701/4096, 14973/2560) ≈ (-5.542236, 5.848828)`,
  `R ≈ 0.995593480314`, reported bound `≈ 0.996746607862`;
  margin `1.153128e-3`.

No sampled `R` exceeded its reported box bound. Representative tightest
generic samples are `≈ 0.99559` for `t=49/25` and `≈ 0.96619` for `t=2`,
both comfortably below the reported `max_ratio` (`0.997991`, `0.974945`);
this confirms the bounds are conservative. The smallest observed margins
occur at box corners, not at interior maxima, which is consistent with the
bounds being uniform box enclosures.

---

## 3. Mean-value sharpening (`centered_sq_dist_lower` / `generic_bounds`) — **PASS**

### 3.1 What the code claims

For `A=|U|^{1/2}`, `X=Re sqrt(U)≥0`, `B=sqrt((A+X)/2)`, `C=sqrt((A-X)/2)`,
the four squared distances are exactly the multiset

```
A+64-16B, A+64+16B, A+64-16C, A+64+16C.
```

`B` and `C` are the max/min of the four `L`-Lipschitz functions
`|Re z_j|`, `L=(3/4)|w+8|^{-1/4}`. On a box with centre `c`, half-diagonal
`rho`, and `L_box=(3/4)(min rc^2)^{-1/4}`:

```
B(w) ∈ [B(c)-L_box rho, B(c)+L_box rho],
C(w) ∈ [max(0,C(c)-L_box rho), C(c)+L_box rho].
```

The four distances are minimised over that rectangle with
`_min_sq_to_point`; the results are lower bounds, and `generic_bounds` takes
the maximum with the AXY interval lower bounds. This is a mean-value
enclosure, not point sampling.

### 3.2 Stress tests

`test_centered.py` and `test_centered_rays.py` recomputed `centered_sq_dist_lower`
with raw diagnostics and compared each `cd[i]` against the true distances
`A+64±16B`, `A+64±16C` at 400-600 sample points per box.

| Box family (both `t`) | boxes | cd violations | max observed Lipschitz ratio |
|---|---:|---:|---:|
| mixed: real axes, all six rays, near `±8`, near `U=0`, random | 168 | **0** | `0.992149` |
| all six rays, radii `0.01..7`, thickness `1e-8..1/20` | 272 | **0** | `0.016405` |
| generic-bound adversarial boxes | 207 | **0** (R violations) | — |
| generic-bound ray/thin boxes | 272 | **0** (R violations) | — |

Here a "cd violation" means some `cd[i]` exceeded the true distance at a
sampled point, which would make the resulting `R` bound too small; the
correct direction is `cd[i] <= |z-q_i|^2`. The Lipschitz ratio
`|B(w)-B(c)| / (L_box |w-c|)` never exceeded `0.992149` for mixed boxes (the
thin boxes give a smaller ratio because their `rho` is tiny). This confirms
the mean-value slack is a true uniform enclosure, not a point estimate.

The AXY `A-X` cancellation was stressed by boxes on/near the positive real
axis with thickness down to `1e-8` (where `C≈0`, `X≈A`). No `cd` violation
was found. The negative real axis (where `X=0`, `B=C`) and the branch rays
`arg(w+8)=±π/6, ±π/2, ±5π/6` (where `Re z_j` changes sign) were also
covered.

### 3.3 Clamp diagnostics

`centered_sq_dist_lower` and `generic_bounds` clamp a negative computed
`C^2` upper bound to zero as a safety net. This would be unsound if it ever
fired. In the audit:

- `c2_hi_raw = (a_hi - X_lo)/2` was **never negative**:
  minimum `1.355e-25` over the mixed boxes, `1.500e-7` over accepted and
  adversarial boxes; no `c2_hi_raw < 0`.
- `c2_lo_raw` was negative in 56 mixed boxes; clamping a **lower** bound to
  zero is valid and only weakens the lower bound.
- The first `generic_bounds` upper candidate `(a_hi-X_dn)/2` was nonnegative
  for all 4,210 / 7,406 checked accepted boxes and 166 adversarial boxes.

So the clamps did not trigger on any upper bound in the tested regions.

---

## 4. Near-singularity branches — **PASS**

### 4.1 Exact endpoint bounds

`_singular_hypotheses` and a direct recomputation give:

| Pair | near `-8`, `r=1/100` | `< cap` | margin |
|---|---:|---|---:|
| `t=2` | `0.270039695216327010719679` | `0.975` | `0.704960305` |
| `t=49/25` | `0.260870612941835625093572` | `0.998` | `0.737129387` |

| Pair | near `+8`, `r=1/4` | `< cap` | margin |
|---|---:|---|---:|
| `t=2` | `0.722320411302495146424675` | `0.975` | `0.252679589` |
| `t=49/25` | `0.751104289752070556397033` | `0.998` | `0.246895710` |

These are the exact `Fraction` bounds (floored for display); the real formulas
evaluated at 90 dps are `7.4e-22` to `9.5e-20` below them, so the exact
bounds are genuine upper bounds with ample rounding room.

### 4.2 Disk sampling

`test_singular.py` sampled the disks at radii
`1/1000, 1/100, 1/50, 1/20, 1/10, 1/4` (4096 angles × 4 radial fractions)
and evaluated `R` in Arb:

| Pair / disk | sampled max at `r=1/100` (near `-8`) | sampled max at `r=1/4` (near `+8`) |
|---|---:|---:|
| `t=2` | `0.268390992138` (bound `0.270039695`) | `0.677510383789` (bound `0.722320411`) |
| `t=49/25` | `0.259277890871` (bound `0.260870613`) | `0.704508619240` (bound `0.751104290`) |

Both sampled maxima are below the exact bounds, with margins
`1.649e-3` / `4.481e-2` (`t=2`) and `1.593e-3` / `4.660e-2` (`t=49/25`) at
the largest radii.

Random boxes inside the two disks (120 per pair/disk, 200 points each) gave
**0 violations**; worst margins:

| Pair | near `-8` boxes | near `+8` boxes |
|---|---:|---:|
| `t=2` | `3.117e-4` | `1.315e-2` |
| `t=49/25` | `5.010e-4` | `1.381e-2` |

The `t=49/25` sampled values reproduce the numbers in
`rational_cone_singular.md` §5 (e.g. `0.259277890871` at `r=1/100` and
`0.704508619240` at `r=1/4`), an independent cross-check of the evaluator.

---

## 5. Quadtree audit — **PASS**

`audit_quadtree.py` re-ran `certify` with wrappers recording all accepted and
pruned leaves, then reconstructed the tree from the leaf set.

| Property | `t=2` | `t=49/25` |
|---|---:|---:|
| nodes visited | 6,029 | 10,717 |
| accepted leaves | 4,212 | 7,408 |
| pruned leaves | 310 | 630 |
| total leaves | 4,522 | 8,038 |
| max depth | 11 | 11 |
| depth cap | 40 | 40 |
| branch counts | near-8 2, near+8 10, generic 4,200 | near-8 2, near+8 10, generic 7,396 |
| area sum | `25921/100` exact | `25921/100` exact |
| min prune margin (`min|w|^2 - R_D^2`) | `0.003955230713` | `0.001112408638` |
| min accept margin (`cap - bound`) | `0.000054518809` | `0.000008666033` |

Coverage and partition checks:

- Recursive reconstruction reached all 4,522 / 8,038 leaves exactly once;
  **0 missing child boxes, 0 overlaps**.
- 20,000 random points in the root box: **0** with no containing leaf,
  **0** with multiple containing leaves.
- 8,000 random points in `D`: **0** with no containing leaf, **0** whose
  containing leaf is pruned.
- 1,200 random points in `D` with `R` evaluated in Arb against the containing
  accepted leaf bound: **0 violations**; worst margins `5.403e-3` (`t=2`)
  and `2.656e-3` (`t=49/25`).
- Every pruned leaf was independently rechecked: `min|w|^2 > 25921/400`
  exactly, so no pruned leaf meets `D`.

The area sum alone would not prove coverage, but the recursion/point tests do:
the accepted leaves form a genuine partition of the root box and cover `D`,
and every point of `D` lands in an accepted leaf.

---

## 6. Reproduction of `--check` and rounding — **PASS**

### 6.1 Reproduction

To avoid overwriting the archived transcript, the byte-identical script was
copied to

```
/private/var/folders/4b/qnz23rvx12d56cpmhglt9f6h0000gn/T/opencode/cone_audit/repro/
```

and run there:

```console
$ cp certify_43_cone_rational.py \
     /private/var/.../cone_audit/repro/
$ cd /private/var/.../cone_audit/repro
$ python3 certify_43_cone_rational.py --check
...
RESULT: PASS (both pairs, exact rational, audit complete)
$ echo $?
0
```

The repo module was also run in-process with archiving disabled:

```console
$ python3 -c 'import importlib.util; ...; rc=m.run_check(archive=False); ...'
...
RESULT: PASS (both pairs, exact rational, audit complete)
RETURN_CODE 0
PROCESS_EXIT 0
```

A diff of the reproduced transcript against the archived `.txt`, ignoring
runtime lines, is **empty**. The exact `max_ratio` fractions and the 24-digit
PASS numerators match the archived file exactly.

### 6.2 Exact comparison and 24-decimal rounding

Parsing the archived `record:` lines and recomputing `certify` in-process:

| Pair | exact `max_ratio` | exact `< cap` | cap | margin |
|---|---|---:|---:|---:|
| `t=2` | `129626...717184 / 132957...083105` (≈ `0.9749454811905841162179635...`) | **True** | `39/40` | `5.451880941588378e-5` |
| `t=49/25` | `825323...0000000 / 826984...5906331` (≈ `0.9979913339670185423914081...`) | **True** | `499/500` | `8.66603298145760e-6` |

(The full exact fractions are printed verbatim on lines 118 and 120 of
`certify_43_cone_rational_output.txt`; the module's `certify` result was compared to
those Fractions for exact equality and matched.)

The PASS lines use `scaled = ceil(max_ratio * 10^24)`:

| Pair | floor 24 | printed (ceiling) | `disp >= max_ratio` | `(disp-1e-24) < max_ratio` | `disp < cap` |
|---|---|---:|---:|---:|---:|
| `t=2` | `0.974945481190584116217963` | `0.974945481190584116217964` | True | True | True |
| `t=49/25` | `0.997991333967018542391408` | `0.997991333967018542391409` | True | True | True |

So the displayed 24-decimal value is indeed rounded **up** from the exact
Fraction, and is still below the cap.

---

## 7. `t=2` singular branch — **PASS**

The B-agent formulas were written for `t=49/25`; the integration script
adapts them. Re-derivation for general `t`:

### 7.1 Near `-8`

For `|v|=|w+8|≤r`, all four preimages have modulus `|v|^{3/4}≤r^{3/4}`, so
`h(psi_j)≤(1+β)(8-r^{3/4})^{-3/4}` and `h(w)≥|v|^{-3/4}`. Hence

```
R ≤ 4(1+β)(3/4)^t r^{(3-t)/4}(8-r^{3/4})^{-3/4}.
```

The exponent is `(3-t)/4`; the log derivative is

```
((3-t)/4)/r + (9/16) r^{-1/4}/(8-r^{3/4}) > 0    (t < 3),
```

so the endpoint `r=1/100` is used. For `t=2` this is

```
B_-(r) = (81/20) r^{1/4} (8-r^{3/4})^{-3/4},
B_-(1/100) ≈ 0.2700396952163270 < 0.975.
```

### 7.2 Near `+8`

With `w=8+u`, `|u|≤r≤1/4`, `G=(16+u)^{3/4}`:

```
psi_inf |u| ≤ |G-8| ≤ M|u|,
psi_inf=(3/4)(65/4)^{-1/4},  M=(3/4)(63/4)^{-1/4},
h(w) ≥ β r^{-3/4},
S ≤ (1+β) psi_inf^{-3/4} r^{-3/4} + c0,
c0=(1+β)(2·10^{-3/4}+15^{-3/4}),
```

using `M r ≤ M/4 < 1/10`, `|G+8|>15`, `|iG±8|>10`. Hence

```
R ≤ (3/4)^t (63/4)^{-t/4}
    [ (1+β) psi_inf^{-3/4} + c0 r^{3/4} ] / β,
```

increasing in `r`, so the endpoint `r=1/4` is used. For `t=2`,

```
(3/4)^2 = 9/16,  (63/4)^{-1/2} = 2/√63,
B_+(1/4) ≈ 0.7223204113024951 < 0.975.
```

### 7.3 Constants and hypotheses (exact)

```
psi_inf = 0.37354929582701600003...
M       = 0.37647931865968442624...
M/4     = 0.09411982966492110656... < 1/10
c0      = 0.87633934816586385867...
```

`_singular_hypotheses` returns all checks `ok` for both pairs:
`M/4<1/10`, `8√2>10+M/4` (checked as `128>(101/10)^2`), `16-M/4>15`,
`(1/100)^{3/4}<8`, `t<3`, `0<psi_inf≤M`, and the 32-point monotonicity
sanity grids.

### 7.4 Numerical validation for `t=2`

Arb sampling of the two disks (4096 angles × 4 radii) gives

```
near -8, r=1/100: max R = 0.268390992138  < 0.270039695216 (bound)
near +8, r=1/4:   max R = 0.677510383789  < 0.722320411302 (bound)
```

and 120 random boxes inside each disk gave 0 violations (worst margins
`3.117e-4` near `-8`, `1.315e-2` near `+8`). The `t=2` adaptation is
therefore both algebraically correct and numerically consistent.

---

## 8. Counterexamples and minor observations

**Counterexamples: none.** No sampled point, box, branch-ray box, AXY-thin
box, near-singular box, or accepted leaf produced `R` above its reported
bound; no leaf-bound comparison produced `max_ratio ≥ cap`.

Non-blocking observations (none affects the present certificate):

1. **Near-`+8` endpoint edge.** `near_plus8_upper` uses
   `(63/4)^{-t/4}` as an upper bound for `(16-r)^{-t/4}`, valid for `r≤1/4`.
   The branch test is `rp2_hi≤1/16`, and `sqrt_hi` can in principle return
   `rp_hi` a few ulps above `1/4`. In the actual run the largest accepted
   near-`+8` radius is `0.2375886` (margin `1.24e-2` below `1/4`), so the
   derivation range is strictly respected. A future rerun that accepts a box
   at the exact cut should add an explicit `rp_hi≤1/4` guard.
2. **`c2_hi` clamp.** Both `centered_sq_dist_lower` and `generic_bounds`
   clamp a negative `C^2` upper bound to zero. This would be unsound if it
   fired; the audit found `c2_hi_raw>0` in every tested box (minimum
   `1.355e-25`). A debug assertion `c2_hi_raw >= 0` would make the safety
   net explicit.
3. **Precision plumbing.** `box_upper` calls `sqrt_hi(rc2_hi)` and
   `sqrt_hi(rp2_hi)` with the default 64-bit precision, not `cone.prec`.
   At the certificate's 64 bits this is consistent; for other
   `prec_bits` settings it remains an outward upper bound but may be
   slightly looser. Not a soundness issue.
4. **Monotonicity grid.** `_singular_hypotheses` checks the two branch
   bounds on a 32-point grid. That is a sanity check, not a proof of
   monotonicity; the analytic derivatives in the branch docstrings are
   positive, so monotonicity is proved independently. The grid is redundant.
5. **AXY wording.** The docstring writes `z0=B+iC` as a root; when
   `Im sqrt(U)<0`, `z0` is the conjugate root, not a root of `U`. The
   multiset identity used by the code (the four distances are
   `A+64±16B`, `A+64±16C`) is nevertheless correct; only the wording is
   loose.
6. **Arb cross-check.** `--check` includes an Arb recomputation and
   pointwise comparisons; these are test-only. If `flint` is unavailable the
   cross-check falls back to recorded comparisons, and the exact
   `certify`/`audit` path still passes. The exit status is a combined
   test/proof status, not a replacement for the exact audit.

---

## 9. Reproduction commands

Diagnostics are in
`/private/var/folders/4b/qnz23rvx12d56cpmhglt9f6h0000gn/T/opencode/cone_audit/`.

```console
# static scan
python3 static_scan.py

# exact root primitives
python3 test_roots.py
python3 test_pow2.py

# independent box sampling
python3 sample_boxes.py 2 260
python3 sample_arb_only.py 49/25 260
python3 exact_subset.py
python3 all_leaves_keys.py 2
python3 all_leaves_keys.py 49/25
python3 all_leaves_random.py 2
python3 all_leaves_random.py 49/25

# mean-value / AXY stress
python3 test_centered.py
python3 test_centered_rays.py
python3 test_generic_adversarial.py
python3 test_generic_rays.py
python3 check_c2hi.py

# near-singular branches
python3 test_singular.py
python3 check_singular_formulas.py

# quadtree
python3 audit_quadtree.py 2
python3 audit_quadtree.py 49/25

# reproduction and rounding
python3 check_rounding.py
```

Key output lines are quoted in §§2-7. The target `.py` and `.txt` were not
modified; the archived transcript's mtime and SHA-256 are unchanged.

---

## 10. Final verdict

**PASS.** `certify_43_cone_rational.py` is a rigorous exact-rational
certificate that

```
max_ratio(t=2, cap=39/40)    = 0.974945481190584...  < 39/40
max_ratio(t=49/25, cap=499/500) = 0.997991333967018... < 499/500,
```

with exact `Fraction` comparisons throughout the certificate path, a valid
quadtree partition of `D=B(0,161/20)`, valid near-`±8` branch bounds (including
the `t=2` adaptation), and a valid mean-value/AXY generic bound. Independent
Arb and exact-rational sampling of thousands of leaves and hundreds of
thousands of points found no violation. The only caveats are the
non-blocking edge-case/robustness notes in §8; none is realized in the
present run.
