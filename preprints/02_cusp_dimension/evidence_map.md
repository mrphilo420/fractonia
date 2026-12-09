# Evidence Map — Preprint 02

Claim-by-claim status for

> Cuspidal Symmetry and Hausdorff Dimension for the \((3,2)\) Glynn
> Correspondence at an Explicit Misiurewicz Parameter

**Status legend**

| Tag | Meaning |
|---|---|
| **PROVED** | Complete human proof in the manuscript, possibly invoking a named external theorem. |
| **CERTIFIED** | A finite numerical enclosure produced by the 50-digit Arb/Acb script in `code/`, the 128-bit composition-IFS script in `code/glynn_certificate/`, or the 160-bit collision certificate in `code/collision/`; the paper supplies the transfer theorem that turns the enclosure into a mathematical bound. |
| **CITED** | An external theorem used as an input, not re-proved here. |
| **CONDITIONAL** | Stated under hypotheses that are not established in this paper and not used in the main theorem. |
| **ILLUSTRATIVE** | Figure or diagnostic; not used in any proof. |

Certificate transcript: `code/verify_v8_symmetry_certificates.out`, final line
`ALL V8 SYMMETRY-STRENGTHENED CERTIFICATES VERIFIED IN 50-DIGIT ARB: PASS`.

## Main theorem

**Theorem 1.1 (Main theorem at \(c_M\)).** At
\(c_M = \tfrac32 - \tfrac{3\sqrt3}{2}i\):

1. \(c_M\) is Misiurewicz, \(J_{c_M} = K_{c_M}\),
   \(\mathcal{L}^2(K_{c_M}) = 0\), \(\operatorname{Int}(K_{c_M}) = \emptyset\),
   \(\mathcal{H}^{1.71}_{\mathrm{Euc}}(K_{c_M}) = 0\),
   \[
     1.22 < \dim_H J_{c_M} = \dim_H K_{c_M} \le 1.71 < 2,
   \]
   and \(\mathcal{L}^2(f_{c_M}^{-n}(B(0,3.5))) \le C_0 (0.8200)^n\).
2. For every \(\mathbf{c} \in \overline{B(c_M, 10^{-3})}^{\mathbb{N}}\),
   \(\dim_H K_{\mathbf{c}} \ge 1.118 > 1\).
3. For every \(c \in \overline{B(c_M, 5\times10^{-3})}\),
   \(\dim_H K_c \ge 1.117 > 1\).
4. The one-step images \(S, W, L, R_{\mathrm{prin}}\) have the same Hausdorff
   dimension as \(K_{c_M}\), while
   \(K_{c_M}^{\mathrm{prin}} = \{0, c_M, \bar c_M, -3\}\) and
   \(0.669 \le \dim_H K_{c_M}^{\mathrm{log}}
   \le \dim_P K_{c_M}^{\mathrm{log}}
   \le \overline{\dim}_B K_{c_M}^{\mathrm{log}} < 0.9116 < 1\).
5. \(K_{c_M}\cap(2c_M-K_{c_M})=\{c_M\}\) (computer-assisted); the petals
   \(P_k=\psi_k(K_{c_M})\) satisfy \(P_k\cap P_l=\{0\}\) and
   \(f_{c_M,K}(P_k)=K_{c_M}\), the restriction \(f_{c_M,K}\) is single-valued,
   continuous, open, and \(3\)-to-\(1\) over \(K_{c_M}\setminus\{c_M\}\), and,
   modulo Siqueira's orbifold contraction theorem,
   \(f_{c_M}^n(U)\cap K_{c_M}=K_{c_M}\) for every relatively open nonempty
   \(U\subseteq K_{c_M}\) and some \(n\ge1\).

**Status: PROVED**, assembled from Lemma 3.1, Proposition 3.2, Corollary 4.5,
Theorem 5.5, Theorem 5.6, Theorem 5.7, Theorem 6.11, Theorem 7.1,
Proposition 7.3, Theorem 7.5, Proposition 8.1, Theorem 8.3, and
Theorem 8.4. The numerical inputs are certified separately; see the table
below. Part 5 is computer-assisted (Theorem 7.1) and its LEO clause is
conditional only on Siqueira 2025b Theorem 7.1 (Theorem 7.5).

## Claim table

| # | Claim | Status | Evidence / dependency |
|---|---|---|---|
| 2.1 | Global uniformization \(\phi_c(t) = (t^2, c+t^3)\); \(\mu_6 \cong \mu_3 \times \mu_2\) deck symmetry; cone forms \(\tfrac12|z|^{-1/2}|dz|\), \(\tfrac13|w-c|^{-2/3}|dw|\) | **PROVED** | Direct computation in the proof |
| 2.2 | Definitions of \(K_c\), \(J_c\), \(K_c^{\mathrm{prin}}\), \(K_c^{\mathrm{log}}\) | definition | — |
| 3.1 | Misiurewicz orbit \(0 \mapsto c_M \mapsto \bar c_M \mapsto \bar c_M\); escape radius \(3 < R < 3.4735\); collinear triad \(\{\bar c_M, c_M, w_-\}\); multiplier \(\tfrac{3\sqrt3}{2}e^{i\pi/6}\) | **PROVED** | Explicit integer/rational inequalities; \(R \approx 3.473402\) is a numerical label, the rigorous bracket is \(3 < R < 3.4735\) |
| 3.2 | Orbifold subhyperbolicity, weights \(\nu(0)=2\), \(\nu(c_M)=\nu(\bar c_M)=3\), and \(J_{c_M}=K_{c_M}\) | **PROVED + CITED** | Siqueira, Def.~2.6, Thm.~7.1, Thm.~7.3 |
| 4.1 | \(\mu_3\) fiber identities; symmetric twin-cusp majorant \(F_t\) | **PROVED** | Algebra, Apollonius, Cauchy--Schwarz |
| 4.2 | Super-solution \(\mathcal{L}_2 h_2 \le \gamma h_2\) implies zero area and area decay | **PROVED** | Change of variables and iteration |
| 4.3 | Cusp-weighted super-solution implies \(\mathcal{H}^t_{\mathrm{Euc}}(K_{c_M})=0\) | **PROVED** | Cone metric, path lifting, Lebesgue-number cover |
| 4.4 | \(\mathcal{L}_2 h_{\mathrm{sym}}/h_{\mathrm{sym}} < 0.8850\); \(\mathcal{L}_{1.85} < 0.9780\); \(\mathcal{L}_{1.82} < 0.9960\); \(\mathcal{L}_2 h_{17/20,7/10}/h < 0.8200\); \(\mathcal{L}_{1.71} h_{67/100,3/5}/h < 0.9950\) | **CERTIFIED** | Appendix A items 4A/4B; transcript lines for \(t=2.00,1.85,1.82\) and \(t=2.00,1.71\) |
| 4.5 | \(\mathcal{L}^2(K_{c_M})=0\), empty interior, \(\mathcal{H}^{1.71}=0\), \(\dim_H \le 1.71\), area decay \(O(0.8200^n)\) | **PROVED** | Theorems 4.2, 4.3, 4.4 and Proposition 3.2 |
| 4.6 | Exact cusp limits of the three-term weight \(h_{A,B,\alpha}=1+A|w-c_M|^{-\alpha}+B|w-\bar c_M|^{-\alpha}\): ratio \(\to0\) at \(c_M\) for \(\alpha>t/3\), and \(\to\frac{A+B}{B}L^{t-\alpha}\) at \(\bar c_M\), \(L=\frac23(3\sqrt3)^{-1/3}\) | **PROVED** | Local expansion; derivative moduli at the three preimages |
| 4.7 | \(\mathcal{L}_2 h_{11,10,1}/h_{11,10,1}\le0.93161\); \(\mathcal{L}_{1.8}h_{15,10,4/5}/h_{15,10,4/5}\le0.97602\) on \(D\) off the cusps | **CERTIFIED** | Independent mpmath interval certificate at 22 digits: boundary circle, far interior, two cusp annuli, cusp centers from 4.6 |
| 4.8 | Independent \(\mathcal{L}^2(K_{c_M})=0\) with decay \(O(0.93161^n)\), and \(\dim_H K_{c_M}\le1.8<2\) | **PROVED** | 4.7 with Theorems 4.2 and 4.3 |
| 5.1 | Crescent geometry: \(\overline{\Omega_0} \subset \widetilde\Omega \subset \mathbb{H}_c\); \(|\psi_k'| < 0.8383\); sector separation; reflected sibling escapes | **PROVED + CERTIFIED** | Explicit inequalities; item (3) sector-separation angles certified in 50-digit Arb (Appendix A item 7) |
| 5.2 | States \(V_j\), domains \(W_j\), transition matrix \(A\) | definition | Depends on the certified fixed point \(p\) (Appendix A item 1) |
| 5.3 | \(V_j \Subset W_j \subset \widetilde\Omega\); transition inclusions; edge \(0\to2\) omitted | **PROVED** | Maximum/minimum modulus plus Appendix A item 2 |
| 5.4 | Edge-refined constants \(c_{k,j}\) and \(\rho(B(1.119))>1\) | **CERTIFIED** | Appendix A item 3; rational Collatz--Wielandt vector |
| 5.5 | \(\dim_H J_{c_M} = \dim_H K_{c_M} \ge 1.119\) | **PROVED + CERTIFIED** | Koebe distortion, bounded multiplicity, Markov measure, mass distribution; certificate item 3 |
| 5.6 | \(\dim_H K_{\mathbf{c}} \ge 1.118\) on \(\overline{B(c_M,10^{-3})}^{\mathbb{N}}\) | **PROVED + CERTIFIED** | Same scheme with padded matrix \(B_\varepsilon(1.118)\); certificate item 3 |
| 5.7 | \(\dim_H K_c \ge 1.117\) on \(\overline{B(c_M,5\times10^{-3})}\) | **PROVED + CERTIFIED** | \(c\)-dependent crescent, edge matrix \(B_c(1.117)\), \(v=(1,1.973578,2.052436)\); certificate item 8 (all checks including \(W_2\) transversality in 50-digit Arb) |
| 6.1 | Certified composition-IFS lower bound \(\dim_H K_{c_M} > 1.22\) | **PROVED + CERTIFIED** | Section 6: 3566 words, 128-bit Arb, \(\sum b_w^{1.22}=1.0138>1\); transcript `code/glynn_certificate/certify_2026-12-07.out` |
| 6.2 | Smaller composition-IFS certificates: \(\dim_H K_{c_M}>1.01\) (8 words) and \(\dim_H K_{c_M}>1.1\) (39 words) | **PROVED + CERTIFIED** | Section 6, Remark 6.14: same lune \(X\) and Proposition 6.8; 128-bit Arb, \(\sum b_w^{1.01}\ge1.0024>1\) and \(\sum b_w^{1.1}\ge1.0253>1\); transcripts `code/glynn_certificate/route2/certify_8w_2026-12-07.out`, `code/glynn_certificate/route2/certify_39w_2026-12-07.out`; report `ROUTE2-SMALL-CERTIFICATE-2026-12-07.md`. Alternatives, not a replacement for 6.1 |
| 7.1 | Collision lemma \(K_{c_M}\cap(2c_M-K_{c_M})=\{c_M\}\) | **PROVED + CERTIFIED** | Theorem 7.1. M2: Kœnigs annulus, \(\delta\ge0.1538508336\), \(\eta\le0.0130918902\), \(\delta-\eta\ge0.1407589434\), \(r_0^{\mathrm{M2}}\ge0.0757523432\). M4: 123,685 balls, 111,995 coarse + 3,331 subdivision excluded, 8,359 kept, \(\delta_\sigma\ge0.0981090268\). Overlap \(0.0755<0.0757523432\). Transcript `code/collision/arb/run_arb.log`; report `code/collision/M2-M4-COLLISION-ATTACK-2026-12-07.md` |
| 7.3 | Petal structure: \(K=P_0\cup P_1\cup P_2\), \(P_k\cap P_l=\{0\}\); \(f_{c_M,K}(P_k)=K_{c_M}\) and \(f_{c_M,K}\vert_{P_k}\) is a homeomorphism; \(f_{c_M,K}\) is continuous, open, \(3\)-to-\(1\) over \(K_{c_M}\setminus\{c_M\}\) | **PROVED** | Proposition 7.3; uses Theorem 7.1 for disjointness and single-valuedness, and compactness for the homeomorphism |
| 7.4 | Orbifold contraction including the three cone points \(0,c_M,\bar c_M\) | **PROVED + CITED** | Lemma 7.4. Siqueira 2025b Theorem 7.1 away from \(R\); Lemma 7.1 normal form and Theorem B/Schwarz--Pick at the cone points |
| 7.5 | Local eventual onto-ness: for every relatively open nonempty \(U\subseteq K_{c_M}\) there is \(n\ge1\) with \(f_{c_M}^n(U)\cap K_{c_M}=K_{c_M}\) | **PROVED modulo Siqueira 2025b Theorem 7.1** | Theorem 7.5. Coding map \(\pi:\{0,1,2\}^{\mathbb N}\to K_{c_M}\) continuous and onto, \(f\circ\pi=\pi\circ\sigma\); full shift is LEO. Uses Theorem 7.1 for the Markov formulation, not for the coding descent |
| 8.1 | Six-set dimension equivalence; \(L=W=2c_M-W=R_{\mathrm{prin}}\cup(2c_M-R_{\mathrm{prin}})\) | **PROVED** | Bi-Lipschitz localization and \(\mu_3\)-sheet restoration |
| 8.2 | Sheet compatibility of \(F_{\mathrm{prin}}\) and \(\ell_{c_M}\) on \(\mathbb{H}_c\) | **PROVED** | Argument bookkeeping |
| 8.3 | \(K_{c_M}^{\mathrm{prin}} = \{0, c_M, \bar c_M, -3\}\) | **PROVED** | Arc--chord contraction \(\kappa = \pi\sqrt6/9 < 0.8551\); explicit two-step preimages |
| 8.4 | \(0.669 \le \dim_H K_{c_M}^{\mathrm{log}} \le \cdots < 0.9116\) | **PROVED + CERTIFIED** | Lower: four-map IFS and certificate item 5. Upper: four-step escape and certificate item 6 |
| 8.5 | Conditional Dinh–Sibony lower bound \(>1.0686\) | **CONDITIONAL** | Assumes support/invariance/entropy/Lyapunov hypotheses on \(\mu_F\); its collision hypothesis is now Theorem 7.1. Not used in Theorem 1.1 |
| Figs. 1–3 | Portraits and diagnostics | **ILLUSTRATIVE** | Captions state that the figures are not used in the proofs |

## Certificate inventory

Items 1--3, 4A, 4B, 5, 6, 7, and 8 (including the \(W_2\) transversality audit) are comparisons on `arb`/`acb` objects at
`ctx.dps = 50`; the script verifies each printed decimal is a strict outward
enclosure. Item 4C is an independent mpmath interval certificate at 22 digits. The
composition-IFS certificate of Section 6 is a separate \(128\)-bit Arb
computation (`code/glynn_certificate/certify.py`) and is not part of the 50-digit
transcript; the smaller Route 2 families use the same core through
`code/glynn_certificate/route2/certify_route2.py`. The collision certificates
of Section 7 are a separate 160-bit Arb computation in
`code/collision/arb/`, with its own transcript `run_arb.log`; they are not
part of the 50-digit transcript.

| Item | Content | Transcript result |
|---|---|---|
| 1 | Fixed point \(p\) of \(\psi_2\) by Banach contraction on \(\overline{B}(p_0,2\times10^{-29})\) | PASS; \(p\) enclosed to 8 decimals |
| 2 | Crescent boundary extrema, transverse crossings, \(W_2\) and \(W_2^\sharp\) invariance | PASS |
| 3 | Edge-refined \(3\times3\) GDMS, \(\rho(B(1.119))>1\), padded ball bound at \(1.118\) | PASS; all eight edge constants |
| 4A | Symmetric twin-cusp majorant \(F_t\) on \(D=B(0,3.5)\) | PASS; \(t=2.00,1.85,1.82\) |
| 4B | Balanced cone weights \(h_{\alpha,\beta}\) | PASS; \(t=2.00,1.71\) |
| 4C | Three-term weights \(h_{11,10,1}\) and \(h_{15,10,4/5}\) | PASS; independent mpmath interval (22 digits), \(0.93161\) at \(t=2\) and \(0.97602\) at \(t=1.8\) |
| 5 | Four-map logarithmic return IFS | PASS; Moran sum \(>1.0014\) |
| 6 | Four-step logarithmic escape and conditional Lyapunov ratio | PASS; \(<0.9116\) and \(>1.0686\) |
| 7 | Sector-separation angles in 50-digit Arb | PASS; \(|\phi|\le89.7957^\circ\) and \(89.7214^\circ\) |
| 8 | Autonomous \(5\times10^{-3}\) family: eight rings, 128 angular boxes, \(B_c(1.117)\), minimum CW \(1.000812421\) | PASS; all eight rings and \(W_2\) transversality audit in 50-digit Arb |
| Section 6 | Composition-IFS family of 3566 words; certified sums and \(t=1.22\) | PASS; 3566/3566 certified, \(\sum b_w^{1.22}=1.0138>1\), max \(a_w=0.02291\), min margin \(0.00548\) |
| Section 6 (Route 2) | Smaller composition-IFS families on the same lune \(X\): 8 words at \(t=1.01\), 39 words at \(t=1.1\) | PASS; 8/8 and 39/39 certified, \(\sum b_w^{1.01}=1.0024>1\), \(\sum b_w^{1.1}=1.0254>1\), max \(a_w=0.8420\) and \(0.3835\) |
| Section 7 (M2) | Local Kœnigs annulus: \(\delta\), \(\eta\), \(r_0^{\mathrm{M2}}\) | PASS; \(\delta\ge0.1538508336\), \(\eta\le0.01309189024\), \(\delta-\eta\ge0.1407589434\), \(r_0^{\mathrm{M2}}\ge0.0757523432\), 42,468 refined kept cells |
| Section 7 (M4) | Lens cover and reflection gap \(\delta_\sigma\) | PASS; 123,685 tested, 111,995 coarse + 3,331 subdivision excluded, 8,359 kept, \(\delta_\sigma\ge0.0981090268\) |
| Section 7 (LEO) | Cylinder-diameter diagnostic \(\diam\psi_w(T_{13-\lvert w\rvert})\) | Numerical consistency only; ratio \(\approx0.56\) per symbol; not used in the proof |

## Boundary of the claim

- The interval \([1.22, 1.71]\) is two-sided and unconditional relative to the
  cited Siqueira theorems and the Arb transcripts; it is **not** an exact
  dimension, and neither endpoint is claimed sharp.
- The paper does **not** claim the McMullen-type equality
  \(\dim_H J_{c_M}=t_{c_M}\) (numerically \(t_{c_M}\approx1.537\)) or any
  other closed form. McMullen's 2000 theorem is for geometrically finite
  rational maps, not for this correspondence.
- The lower bound \(1.22\) is strictly stronger than the conditional
  pointwise Lyapunov bound \(1.0686\); the latter is not used.
- The collision lemma is computer-assisted: the finite input is 160-bit Arb
  with zero uncertified escape decisions, and the analytic reductions
  (Kœnigs self-similarity, annulus reduction, lens confinement, assembly) are
  human proofs. It does not prove that \(K_{c_M}\) is a dendrite.
- Local eventual onto-ness is proved modulo Siqueira 2025b Theorem 7.1; the
  cone-point extension is Lemma 7.4. The claimed form is the containment
  \(f_{c_M}^n(U)\cap K_{c_M}=K_{c_M}\), equivalently \(f_{c_M,K}^n(U)=K_{c_M}\),
  not the plane-set equality \(f_{c_M}^n(U)=K_{c_M}\).
- The Dinh–Sibony proposition (8.5) still assumes its ergodic hypotheses;
  only its collision hypothesis is discharged, by Theorem 7.1.
- The figures are illustrative; no proof depends on them.
- The sector-separation angles of Lemma 5.1(3) are certified in Appendix A,
  item 7; the escape-radius label \(R\approx3.473402\) is bracketed by
  \(3<R<3.4735\).
- The autonomous family's clean, trap, edge-matrix, and \(W_2\)
  transversality inequalities are all certified in 50-digit Arb (Appendix A,
  item 8; `verify_32_w2_1117.out`): cut margin \(\ge 4.175\times10^{-7}\),
  transverse derivative \(\ge 1.109438\), and second-image bounds
  \(2.203233/3.789263\).
- Reproducibility requires `python-flint` (tested with 0.9.0). The saved
  transcript is the record of the run shipped with this version.

## Hashes

| File | SHA-256 |
|---|---|
| `code/verify_v8_symmetry_certificates.py` | `30385abd80375d989ccfaa5d9c59048d64428395ae97a7d53fe1870743919760` |
| `code/verify_v8_symmetry_certificates.out` | `3ee819117c6b996dd2b566430c5e3fa5edd545cb457824986ec897b23bba5fcc` |
| `manuscript.tex` | `83d9384d625204440ee2ceff48fdc1be66b8859e8daac490f3f94075bfc153d4` |
| `manuscript.pdf` | `ebb425d19eceab3b6747cac4098e5d0437b58dcef9d3d9e6ef80f2b31600e07d` |
| `code/transfer_boundary_certificate.py` | `fe52865a529918901fc36eee169d4c2a4013dc4012170cbb35d56eedb008ace6` |
| `code/transfer_interior_certificate.py` | `c932bd2f155fdab63663514e763cb3c64a48a8667462f59c3eb6920eddc03c63` |
| `code/transfer_cbar_annulus_certificate.py` | `e216f3d40b4bf5684634515ef934109cdb01b4dfaef048577877cc3343ef38d5` |
| `code/family-1.117/verify_32_cfamily_annulus_1117.py` | `0e6df09329d4b31ecb91408417161b91c1ffad17e01a771d8d5ebee1cd54b3fa` |
| `code/family-1.117/run_1117_rings.py` | `2ed324a6ea00eb5fa84ac5f62ff0fcaa069d63058e779fbaf24380247514d539` |
| `code/family-1.117/verify_32_w2_1117.py` | `6e2e4df79b98b1409ea0901da5cfa000cfe902fbf81df7060c1d3f1c2eed7cd9` |
| `code/glynn_certificate/certify.py` | `662be2ef1e9b52ec9324e93206c6d95b3ac85c8d3bce6678e4379e412b37c931` |
| `code/glynn_certificate/family_io.py` | `0d5a046fad1db597773cb8fe559b43892b09a6d52e5b0eebf863a151c1b75236` |
| `code/glynn_certificate/certified_family.json` | `70074cb9d626ddbdcd9daad310fec836ede94912e7a67078be87978ce1504954` |
| `code/glynn_certificate/certify_2026-12-07.out` | `c2320c56e789e402bd235a47974add26e4adf8bf1a31f3b4bc179b7b97874e9c` |
| `code/glynn_certificate/route2/small_family_8w_t101.json` | `359b88ee683562450433afde2a13c513043a85fc4337be05614e9c4e2de4e45d` |
| `code/glynn_certificate/route2/small_family_39w_t110.json` | `c17eff166ea755d7b36a04832f8e17e1629201f1e4556c3b0b70a1c32a03cc36` |
| `code/glynn_certificate/route2/certify_8w_2026-12-07.out` | `ac7a7417c99d6fdfbb33dc1fc1b3a9ef13445118a6ea37b6b144bb8bc90d4efb` |
| `code/glynn_certificate/route2/certify_39w_2026-12-07.out` | `ec65b8c43b6bb6995f609f3feea27c71cee7fd560fdd38599863b81973acdd80` |
| `code/collision/README.md` | `b89ebf88f07782174e37b6221f954b41dfbedb0dc4f3ebb6fd890117c8823697` |
| `code/collision/M2-M4-COLLISION-ATTACK-2026-12-07.md` | `31d6ab0c1adcd2104f57d9bd1a45c96a2bce206e83d64220ad4f41f44cc84d66` |
| `code/collision/arb/arb_common.py` | `cba92d510ad29f3d2d74f745dd5188ec26aecb804f43d304f595d298bd60ceb8` |
| `code/collision/arb/arb_m2.py` | `10201d3c9875d17466b4b760cd501cc0f22bdb611a4826260b7f1c2e1d30ecd5` |
| `code/collision/arb/arb_m4.py` | `a266f47c92bb614d6aec951e4ca4795f9971d927627ffb1d4087a330705361a7` |
| `code/collision/arb/recompute_refined.py` | `242effa30d77f697388ac1b21a3151f3058d7d7a010adf7a29f6bd46f5655e5a` |
| `code/collision/arb/verify_arb.py` | `c599de03951d03fe7859df7e7dcbab1ce233a52917e354dba75496fb178b1714` |
| `code/collision/arb/run_arb.log` | `90496c7ec48e75db9d2315c10b1f0dea4b5f630c235646bbedc1df2fb3abf3c6` |
| `code/collision/arb/arb_m2_refined.json` | `1ce76bd91fb3d6d3229a9a989d18b0df98664609096edfcf5c34a08fcfcb3ff4` |
| `code/collision/arb/arb_m4_refined.json` | `73eebace704c8a742123bdea4f5fdcec3414f328a43b7356c3eb1319cd5af337` |
| `code/leo/README.md` | `ecd3bcfa2abadb92c1d916394e658cfd80b54f0e3d900ee3a6a8391179e42f33` |
| `code/leo/LEO-THREE-PETAL-2026-12-07.md` | `903de272ceb6116ce6d2096361a1ba5ddc07f48687869994f925163fbe401c69` |
| `code/leo/cyl_diag.py` | `a790895bcf3a23d516be91bb36de5091f5c70b9621daf5500c0f65a472659353` |

Certificate paths are relative to the repository root; the other paths are
relative to this directory.
