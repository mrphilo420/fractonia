# Evidence Map — Paper 01

Dependency-ordered table of the Lean declarations this paper cites. The
declarations are kernel-checked; the paper reports them, it does not re-prove
them. The artifact contains 42 content modules, four standalone modules, and
eight `Transversality/` modules (55 source files).
The saved audits cover the Misiurewicz module
(`axiom-audit-misiurewicz.txt`, 72 declarations), the cusp module
(`axiom-audit-cusp.txt`), and the bounded-postcritical module
(`axiom-audit-postcritical-set.txt`); the remaining audited modules use the
direct `lean` route described in `lean/README.md`, and not every module has a
saved audit. The audited declarations depend only on
`[propext, Classical.choice, Quot.sound]`; there is no `sorryAx`.

Audit files: `axiom-audit-misiurewicz.txt` (72 declarations),
`axiom-audit-cusp.txt` (8), `axiom-audit-postcritical-set.txt` (6), and
`axiom-audit-dimension.txt` (58).

| Declaration | Module | Statement (informal) |
|---|---|---|
| `cM_cube`, `cMfixed_cube` | `Cusp/GlynnCusp` | \(c_M^3=\bar c_M^3=-27\) |
| `cMfixed_sub_cM_sq` | `Cusp/GlynnCusp` | \((\bar c_M-c_M)^2=-27\) |
| `norm_branch_sub` | `Cusp/GlynnCusp` | \(\lVert w-c_M\rVert=\lVert z\rVert^{3/2}\) on every branch |
| `escape_branch` | `Cusp/GlynnCusp` | \(4\le\lVert z\rVert\Rightarrow \lVert z\rVert+1\le\lVert w\rVert\) |
| `zero_mem_Filled32`, `cM_mem_Filled32`, `cMfixed_mem_Filled32` | `Cusp/GlynnCusp` | \(0,c_M,\bar c_M\in K_{c_M}\) |
| `not_mem_Filled32_of_four_le` | `Cusp/GlynnCusp` | no point of modulus \(\ge4\) is in \(K_{c_M}\) |
| `escaping_postcritical_not_mem` | `Cusp/GlynnCusp` | the escaping sibling is outside \(K_{c_M}\) |
| `branch_roots` | `Cusp/GlynnPostcritical` | the children of \(c_M,\bar c_M\) are \(\bar c_M\) and the escaping sibling |
| `forward_orbit_trichotomy` | `Cusp/GlynnPostcritical` | every bounded forward orbit of \(0\) stays in \(\{0,c_M,\bar c_M\}\) |
| `boundedPostcritical_eq` | `Cusp/GlynnPostcriticalSet` | the full bounded critical orbit is exactly \(\{0,c_M,\bar c_M\}\) |
| `postcritical_two` | `Cusp/GlynnMisiurewicz` | the nonzero bounded postcritical set is exactly \(\{c_M,\bar c_M\}\) |
| `boundedPostcritical_finite` | `Cusp/GlynnPostcriticalSet` | the full bounded critical orbit is finite |
| `boundedPostcritical_inter_filled` | `Cusp/GlynnPostcriticalSet` | its intersection with \(K_{c_M}\) is the same three points |
| `no_return_to_zero` | `Cusp/GlynnPostcriticalSet` | no forward orbit of \(0\) returns to \(0\) |
| `critical_orbit_strictly_preperiodic` | `Cusp/GlynnPostcriticalSet` | the critical orbit is strictly preperiodic to \(\bar c_M\) |
| `cMmult_gt_one` | `Cusp/GlynnPostcriticalSet` | the fixed-point multiplier has modulus \(3\sqrt3/2>1\) |
| `bounded_orbit` | `Cusp/GlynnMisiurewicz` | every bounded forward orbit from \(0\) is the unique one |
| `misiurewicz_point` | `Cusp/GlynnMisiurewicz` | the packaged Misiurewicz-point statement |
| `branchMap_repelling` | `Cusp/GlynnMisiurewicz` | \(\bar c_M\) is a repelling fixed point of the branch |
| `cMmult_im_ne_zero`, `cMmult_deriv_im_ne_zero` | `Dimension/GlynnDimension` | the multiplier is non-real |
| `cM_no_real_tangent` | `Dimension/GlynnDimension` | the exact multiplier has no nonzero real invariant line |

## Paper-only results

| Result | Status | Evidence |
|---|---|---|
| Theorem 5.6: Siqueira transversality at every minimal two-step Misiurewicz parameter of every coprime \((p,q)\) | PROVED | Section 5; explicit derivative \(w'(a)=r(r-1)(\omega-1)^2/\omega\ne0\); hand proof |
| Corollary 5.7: Multibrot-set similarity at these parameters | CITED | Siqueira 2025a, Theorem B, applied to Theorem 5.6 |
| Remark 5.8: general reduction \(w'(a)=(1-\lambda)G_z(\xi'(a)-1)\) | PROVED | Section 5; differentiating the Misiurewicz and fixed-point equations |
| Theorem 6.1: Siqueira transversality at every Misiurewicz parameter of every coprime \((p,q)\), all preperiods and cycle lengths | PROVED | Section 6; first-order \(p\)-adic valuation argument, \(v(w')=v(D_\ell)+v(\eta-1)>0\); hand proof, hostile-audited |
| Corollary 6.2: Multibrot-set similarity at every such parameter | CITED | Siqueira 2025a, Theorem B, applied to Theorem 6.1 |
| Remark 6.3: the naive \((\eta-1)^2\) unit factorization is false | REFUTED | Section 6; degenerate \((3,2)\), \((\ell,n)=(2,1)\) solution with \(\eta=1\) and \(w'=-81/16-27\sqrt3\,i/16\ne0\) |
| Remark 6.4: scope of the valuation argument | PROVED | Section 6; non-coprime \(p=2q\), \(\eta=-1\) is exactly where the strict comparison fails |

## Computational certificate

Status: **PROVED-COMPUTER-ASSISTED** for the \(p=11\) step; the
critical orbit and repelling multiplier are proved by hand in the paper.

| Claim | Certificate |
|---|---|
| Every \(c\in\mathcal T_{11,2}\) is a minimal Misiurewicz parameter | `code/verify_p11_depth2.py` with transcript `code/verify_p11_depth2.out`; 100-digit Arb; every sibling orbit escapes within two steps; minimum image margin \(0.11215\ldots\), minimum escape-radius gap \(0.08481\ldots\) |

The live audit is the `#print axioms` block at the bottom of the audited modules, plus
`lean/axiom-audit-*.txt`. The module names map to files through
`lean/MODULE_MAP.md`.
