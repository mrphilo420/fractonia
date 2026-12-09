# Evidence Map — Paper 04

Status labels: **PROVED** (analytic proof in the manuscript), **CERTIFIED**
(rigorous interval or exact-rational finite certificate, code included or
cited), **STANDARD** (standard theorem cited), **EXTERNAL** (cited input not
re-proved here), **CAVEAT** (scope limit stated in the text).

| Item | Statement | Status | Evidence |
|---|---|---|---|
| Theorem 1.1(1) | Zone 1: \(\overline B(0,r_*)\) forward invariant under every branch for \(|c|\le c_{\mathrm{sn}}\); \(\mathcal L^2(K_c)>0\), \(\dim_H K_c=2\); sharp on the positive real ray | PROVED | Section 2 |
| Theorem 1.1(2) | Zone 2: \(M_{p,q}\) compact, \(D_{p-q}\)-symmetric, inside \(\overline B(0,C_{\max})\); even-\(p\) horizon is the minimal-Misiurewicz family \(c^{p-q}=(-2)^q\), odd-\(p\) horizon empty | PROVED | Section 3; the bounded orbit is identified and the siblings escape |
| Theorem 1.1(3) | Zones 3–4: for \(|c|>C_{\mathrm{IFS}}\), \(J_c=K_c\) is a Cantor \(p\)-shift with \(\mathcal L^2(K_c)=0\) and \(\dim_H=\dim_P=\dim_B=t_c<2\) | PROVED | Lemma 4.1, Lemmas 4.2–4.3, and Section 4 |
| Theorem 1.1(4) | Zone 4: \(|c|-R_{\mathrm{esc}}>q^{p/(p-q)}\Rightarrow\dim_H J_c<1\); large-\(|c|\) asymptotic law | PROVED | Section 5 |
| Theorem 1.2(1)–(3) | Cantor brackets: \((3,2)\) \(c=4.65\): \([1.09,1.42]\); \((3,2)\) \(c=12.0\): \([0.75,0.96]\); \((5,2)\) \(c=2.10\): \([1.05,1.65]\) | CERTIFIED | Hand proof plus `code/verify_phase_transitions.py` (50-digit Arb) |
| Theorem 1.2(4) | Equiradial anisotropy at \((3,2)\), \(|c|=8.0\): \(\dim_H K_{-8}\le0.998<1<1.008\le\dim_H K_{+8}\) | CERTIFIED | 81-state depth-4 graph in `code/verify_phase_transitions.py` |
| Remark 1.3 | Sector-cover sharpening: \((3,2)\) \(c=4.65\): \([1.252914352,1.260878941]\); \((5,2)\) \(c=2.10\): \([1.250747498,1.255374092]\); \((3,2)\) \(c=12.0\): \([0.902622068,0.902713218]\) | CERTIFIED | `code/verify_phase_sharpening.py` (50-digit Arb, depths \(k=9,6,9\)) |
| Remark 2.1 | Coexistence of \(\dim_H K_c=2\) and \(\dim_H J_c<2\) for \(q^2<p\) near \(c=0\) | PROVED | Theorem 1.1(1) plus Siqueira (2023, Cor. 4.1.3) |
| Theorem 3.1(1) | Positive-real single-branch cutoff \(M_{p,q}^{\mathrm{prin}}\cap[0,\infty)=M_{p,q}^{\log}\cap[0,\infty)=[0,c_{\mathrm{sn}}]\) | PROVED | Section 3 |
| Theorem 3.1(2) | Critical \(2\)-cycle rosette: \(c^{p-q}=(-1)^q\) lies in \(M_{p,q}\) | PROVED | Section 3 |
| Theorem 3.1(3) | Even-\(q\) continuum trichotomy: \([0,1]\subset M_{p,q}\cap\mathbb R\) and correspondence-only points exist | PROVED | Section 3 |
| Theorem 3.1(4) | Three-class \texttt{EO}/\texttt{OE}/\texttt{OO} parity law | PROVED | Theorem 1.1(2), the elementary parity of \(-1\) in \(\mu_{p-q}\), and Theorem 3.1(3) |
| Theorem 3.2 | Exact-rational \((4,3)\) resonance at \(c=-8\): \(J=K\), area zero, \(1.20\le\dim_H K_{-8}\le1.96<2\) | CERTIFIED | Exact `Fraction` verifiers in this paper's `code/` |
| Lemma 4.1 | Strong separation above \(C_{\mathrm{IFS}}\): escape disk and sibling disks disjoint; \(p\) univalent inverse branches with disjoint sector images | PROVED | Section 4 |
| Lemma 4.2 | Bowen identification: \(J_c\) is a LEO hyperbolic repeller; the \(\mathbb C^2\)-extension projects homeomorphically onto \(J_c\); Siqueira's Bowen parameter \(t_c\) equals the IFS pressure zero \(t_*\) | PROVED + EXTERNAL | Section 4; Siqueira (2023, Theorem 3.3, Remark 3.2) for the pressure definition |
| Lemma 4.3 | Negative area pressure: \(P(2)<0\), hence \(t_c=t_*<2\) and \(\mathcal L^2(K_c)=0\) | PROVED + EXTERNAL | Section 4; Bowen formula and the Ruelle--Perron--Frobenius equilibrium state for the potential \(-2\log|f_c'|\) (Jacobian \(|f_c'|^2\)); Przytycki--Urba\'nski, Ch. 4 |
| Remark 4.4 | \(C_{\mathrm{IFS}}\) is exact for the centered-disk criterion, not asserted sharp for strong separation when \(q\ge3\) | CAVEAT | Scope statement in Section 4 |
| Remark 4.5 | Contraction is Poincaré, not Euclidean; no global Euclidean derivative bound claimed | PROVED | Schwarz--Pick step in Section 4 |
| Proposition 5.1 | Closed-form exterior dimension sandwich in terms of \(|c|\pm R_{\mathrm{esc}}\) | PROVED | Section 5 |
| Appendix A.1–A.5 | Arb enclosures for the five parameter rows, thresholds, and \(81\)-state anisotropy | CERTIFIED | `code/verify_phase_transitions.py`, transcript `code/verify_phase_transitions.out` |
| Appendix A.6 | Rational cone-metric quadtree and \(3\times3\) lower bound for \((4,3)\) | CERTIFIED | `code/certify_43_cone_rational.py`, `code/certify_43_rational.py` |

## Verification notes

- The transfer-matrix certificate uses the correct derivative factor
  \(|\psi_b'(w)|=\frac{q}{p}|w-c|^{-(p-q)/p}\), evaluated on the **parent**
  cylinder, not \(| \psi_b(w)-c|\). The paper's proof of Theorem 1.2 and the
  verifier agree on this point.
- The sharpening intervals in Remark 1.3 sit strictly inside the
  conservative brackets of Theorem 1.2; the manuscript reports the
  conservative brackets in the theorem and the sharpened intervals only in
  the remark, so no overclaim is made.
- No sharpness of \(C_{\mathrm{IFS}}(p,q)\) for the actual attractor is
  claimed. The theorem uses \(C_{\mathrm{IFS}}\) only as a sufficient
  exterior threshold (Remark 4.4).

## Trust boundary

The main numerical path uses `python-flint` `Arb`/`Acb` at `ctx.dps = 50`
with outward rounding; floating-point values are used only to choose
Collatz--Wielandt vectors and to guide bisection, never inside a certified
bound. The exact-rational \((4,3)\) path uses only `Fraction` and integer
arithmetic and is included in this paper's `code/`. The only external
mathematical inputs are Siqueira's hyperbolic theory of unicritical
correspondences and the standard thermodynamic formalism for strongly
separated conformal IFS (Bowen formula; existence and uniqueness of the
equilibrium state and its Jacobian, as used in Lemma 4.3).
