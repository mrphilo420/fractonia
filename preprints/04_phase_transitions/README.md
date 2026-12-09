# Global Phase Architecture, Horizon Parity Dichotomy, and Super-Unit Cantor Julia Sets for Unicritical $(p, q)$ Correspondences

**Author:** Marco C. Mandap, Bulacan State University  
**Date:** 7 December 2026  
**Version:** 1.1 (7 December 2026)  
**Pages:** 13  
**Files:** `manuscript.pdf`, `manuscript.tex`, `code/`, `figures/`, `CITATION.bib`,
`paper_configuration_record.md`, `evidence_map.md`

## Abstract

For coprime integers \(p>q\ge2\), we establish the global four-zone
parameter-space architecture of the unicritical algebraic correspondence
\(f_c(z)=\{w\in\mathbb C:(w-c)^q=z^p\}\) across
\((p/q,c)\in\mathbb Q_{>1}\times\mathbb C\). Here \(K_c\) is the
*existential* filled Julia set, the set of points admitting at least one
bounded forward orbit; this convention is essential at the horizon
parameters, where only one branch remains bounded.

First (Zone 1), we prove that for every
\(|c|\le c_{\mathrm{sn}}(p,q):=\frac{p-q}{p}(q/p)^{q/(p-q)}\), a closed disk
\(\overline B(0,r_*)\) is forward invariant under every branch of \(f_c\), so
\(\mathcal L^2(K_c)\ge\pi r_*^2>0\) and \(\dim_H K_c=2\) (even when
\(q^2<p\), where \(\dim_H J_c<2\) near \(c=0\)), and this bound is sharp on
the positive real ray. Second (Zone 2), we prove that the critical-capture
locus \(M_{p,q}:=\{c\in\mathbb C:0\in K_c\}\) is compact,
\(D_{p-q}\)-symmetric, and contained in \(\overline B(0,C_{\max}(p,q))\) with
\(C_{\max}(p,q)=2^{q/(p-q)}\), obeying an exact *horizon parity dichotomy*:
when \(p=2m\) is even,
\(M_{2m,q}\cap\partial B(0,C_{\max})=\{c:c^{2m-q}=(-2)^q\}\) is a nonempty
family of minimal Misiurewicz parameters, whereas when \(p\) is odd,
\(\max_{c\in M_{p,q}}|c|<C_{\max}(p,q)\) strictly.

Third (Zones 3 and 4), we determine the exterior strong-separation threshold
for the centered-disk criterion,
\(C_{\mathrm{IFS}}(p,q):=(1+\sin(\pi/q))^{q/(p-q)}(\sin(\pi/q))^{-p/(p-q)}\)
(satisfying \(C_{\mathrm{IFS}}(p,2)=C_{\max}(p,2)\) and
\(C_{\mathrm{IFS}}(p,q)>C_{\max}(p,q)\) for \(q\ge3\)), proving that for all
\(|c|>C_{\mathrm{IFS}}(p,q)\), \(J_c=K_c\) is a Cantor set conjugate to the
one-sided \(p\)-shift with \(\mathcal L^2(K_c)=0\) and exact Bowen equality
\(\dim_H J_c=\dim_P J_c=\dim_B J_c=t_c<2\) (Siqueira's Bowen parameter
equals the zero of the IFS pressure), together with the
large-parameter asymptotic law
\[
  \dim_H J_c=\frac{p\log p}{(p-q)\log|c|+p\log(p/q)}
  +O\!\left(\frac{|c|^{-(p-q)/p}}{(\log|c|)^2}\right)
  \quad (|c|\to\infty).
\]
Finally, \(50\)-digit outward-rounded Arb interval arithmetic certifies
super-unit Cantor correspondence Julia sets in Zone 3
(\(1.09\le\dim_H K_{4.65}\le1.42\) for \((3,2)\) and
\(1.05\le\dim_H K_{2.10}\le1.65\) for \((5,2)\)) and sub-unit crossing in
Zone 4 (\(0.75\le\dim_H K_{12.0}\le0.96<1\) for \((3,2)\)).

## Status and scope

Preprint. All four zones of Theorem 1.1 and the parity dichotomy are proved
in the text. In Zone 3 the strict inequality \(t_c<2\) is proved for all
\(|c|>C_{\mathrm{IFS}}(p,q)\) by the negative area-pressure lemma
(Lemma 4.3), not only by the certificates. The numerical brackets are
rigorous \(50\)-digit Arb certificates; the annular-sector sharpening in
Remark 1.3 tightens the three Zone 3/Zone 4 brackets to
\([1.252914352,1.260878941]\), \([1.250747498,1.255374092]\), and
\([0.902622068,0.902713218]\).

Two scope limits are stated in the paper. The constant
\(C_{\mathrm{IFS}}(p,q)\) is exact for the centered-disk criterion, not for
strong separation of the actual attractor; strong separation may occur below
it when \(q\ge3\) (Remark 4.4). The exact-rational \((4,3)\) certificate at
\(c=-8\) is included in `code/` and is re-run here.

## Contents

- `manuscript.tex` / `manuscript.pdf` — `amsart` manuscript.
- `code/verify_phase_transitions.py` / `code/verify_phase_transitions.out` —
  \(50\)-digit outward-rounded `Arb`/`Acb` certificates for the Cantor
  brackets, the equiradial anisotropy, and the benchmark thresholds.
- `code/verify_phase_sharpening.py` / `code/verify_phase_sharpening.out` —
  invariant annular-sector cover and Collatz--Wielandt sharpening of the
  three brackets in Remark 1.3.
- `code/certify_43_rational.py`, `code/certify_43_cone_rational.py` —
  exact-rational \((4,3)\) verifiers (standard library only).
- `code/generate_phase_figures.py` — generates the two vector figures into
  `figures/`.
- `figures/fig1_global_phase_atlas.pdf`,
  `figures/fig2_cantor_sectors_32.pdf` — manuscript figures.
- `CITATION.bib`, `paper_configuration_record.md`, `evidence_map.md`.

## Build

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error manuscript.tex
```

## Verify

The verifiers need Python 3 with `python-flint` and NumPy; the figure
generator also needs Matplotlib.

```sh
cd code
python3 verify_phase_transitions.py > verify_phase_transitions.out
python3 verify_phase_sharpening.py > verify_phase_sharpening.out
MPLCONFIGDIR=/tmp/mpl python3 generate_phase_figures.py
```

Both verifiers exit with status \(0\) and print `PASS`. Running
`generate_phase_figures.py` from `code/` writes the figures to the sibling
`figures/` directory.

The exact-rational \((4,3)\) verifiers
(`certify_43_rational.py`, `certify_43_cone_rational.py`) are in this
paper's `code/` directory. They use only the Python standard library.

## Citation

See `CITATION.bib`.
