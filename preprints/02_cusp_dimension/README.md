# Cuspidal Symmetry and Hausdorff Dimension for the (3,2) Glynn Correspondence at an Explicit Misiurewicz Parameter

**Author:** Marco C. Mandap, Bulacan State University  
**Date:** 7 December 2026  
**Version:** 1.6 (9 December 2026)  
**Pages:** 37  
**Files:** `manuscript.pdf`, `manuscript.tex`, `figures/`, `code/`,
`generate_four_forms_examples.py`, `generate_fractonia_figures.py`

## Abstract

We study the \((3,2)\) unicritical Glynn correspondence \((w-c)^2=z^3\) at
the explicit algebraic Misiurewicz parameter
\(c_M=\tfrac32-\tfrac{3\sqrt3}{2}i\). Here \(q^2=4>3=p\), outside the range of
Siqueira's near-zero zero-area theorem. Organizing the dynamics around the
\(\mu_6\cong\mu_3\times\mu_2\) cuspidal symmetry of the correspondence and the
collinearity of the postcritical triad, we prove the unconditional dimension
interval
\[
  1.22 < \dim_H J_{c_M}=\dim_H K_{c_M}\le 1.71 < 2,
\]
together with \(\mathcal L^2(K_{c_M})=0\) and exponential area decay. The lower
bound is constructed inside a reflection crescent where the reflected sibling
escapes: a certified composition-IFS family of \(3566\) words gives \(>1.22\),
while an edge-refined graph-directed system gives the uniform bounds \(1.119\),
\(1.118\), and \(1.117\) on the stated parameter balls. The upper bound matches
the cusp singularity exponent of a singular cone metric to the \((3,2)\)
uniformizer exponent \(2/3\). A separate computer-assisted argument proves the
collision lemma \(K_{c_M}\cap(2c_M-K_{c_M})=\{c_M\}\); the three petals then
meet only at \(0\), and \(f_{c_M}|_{K_{c_M}}\) is single-valued, open, and
\(3\)-to-\(1\) off \(c_M\). Modulo Siqueira's orbifold contraction theorem,
\(f_{c_M}\) is locally eventually onto. Single-branch selections collapse: the
principal-root set is \(\{0,c_M,\bar c_M,-3\}\), and the logarithmic branch has
dimension in \([0.669,0.9116)\). An independent three-term weight gives a
second certified route to area zero and to \(\dim_H K_{c_M}\le1.8<2\). All
interval enclosures are certified in 50-digit Arb, with 128-bit and 160-bit
certificates for the composition IFS and the collision lemma. A transversality
remark at the end computes \(w'(\cM)=-9/4\ne0\), so Siqueira's Multibrot-set
similarity theorem applies at \(\cM\).

## Files

| Path | Contents |
|---|---|
| `manuscript.tex` | Manuscript source (AMS `amsart`, 37 pages) |
| `manuscript.pdf` | Compiled manuscript |
| `figures/` | Publication figures (PNG), including the four-forms examples |
| `generate_four_forms_examples.py` | Generates the four-forms Figure 1 at \(c=1\) and \(c=-1/5\) |
| `code/verify_v8_symmetry_certificates.py` | 50-digit Arb/Acb certifier |
| `code/verify_v8_symmetry_certificates.out` | Saved transcript of the certifier |
| `code/family-1.117/` | Eight-ring \(c\)-dependent family cover, \(W_2\) audit, and logs |
| `code/glynn_certificate/` | 128-bit Arb composition-IFS certificate, including the 3566-word family and the smaller `route2/` families |
| `code/collision/` | M2/M4 Arb collision certificates, JSON outputs, transcript, and the collision report |
| `code/leo/` | LEO proof note and the cylinder diagnostic |
| `generate_fractonia_figures.py` | Generates the \(c_M\) overview and crescent/spectral figures |
| `CITATION.bib` | Citation record |
| `paper_configuration_record.md` | Status, thesis, contributions, open items |
| `evidence_map.md` | Proved vs. certified status of each claim |

## Build

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error manuscript.tex
```

The manuscript uses only the standard `amsart` class and the packages listed
in its preamble; no journal class file is needed.

## Verification

```sh
cd code
python3 verify_v8_symmetry_certificates.py
```

Requires `python-flint` (tested with version 0.9.0). The script runs at
`ctx.dps = 50` and ends with the line

```
ALL V8 SYMMETRY-STRENGTHENED CERTIFICATES VERIFIED IN 50-DIGIT ARB: PASS
```

The saved transcript in `code/verify_v8_symmetry_certificates.out` records the
same run. The seven certificate groups correspond to Appendix A, items 1–7.

Appendix A, item 8 is the autonomous \(5\times10^{-3}\) family, reproduced
separately:

```sh
cd code/family-1.117
python3 run_1117_rings.py
python3 verify_32_w2_1117.py
```

The eight ring logs are `ann_1117_r0.out`–`ann_1117_r7.out`; the \(W_2\)
audit log is `verify_32_w2_1117.out`. The ring cover is 50-digit Arb; the
\(W_2\) audit is numerical.

The collision certificate of Section 7 is reproduced in \(160\)-bit Arb:

```sh
cd code/collision/arb
bash run_arb.sh
```

This takes about 90 seconds with `python-flint` and rewrites the `arb_*.json`
certificates and `run_arb.log`. The final inequalities are
\(\delta-\eta\ge0.1407589434>0\), \(\delta_\sigma\ge0.0981090268>0\), and
\(0.0755<0.0757523432\). The legacy double cross-check is
`bash run_all.sh` in `code/collision/`; it additionally needs `numpy`,
`scipy`, and `mpmath`. The LEO cylinder diagnostic is
`python3 code/leo/cyl_diag.py`; it is numerical and is not used in the
proof.

An independent `mpmath.iv` check of the finite inequalities is in
`code/verify_independent.py`; it is a second implementation, not a
replacement for the Arb disk subdivisions.

## Citation

See `CITATION.bib`.
