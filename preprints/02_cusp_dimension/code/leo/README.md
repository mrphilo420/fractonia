# LEO note and cylinder diagnostic

Supporting package for Section 7 of the manuscript.

* `LEO-THREE-PETAL-2026-12-07.md` is the proof note for local eventual
  onto-ness, reproduced verbatim. Its result is: for every relatively open
  nonempty \(U\subseteq K_{c_M}\) there is \(n\ge1\) with
  \(f^n(U)\cap K_{c_M}=K_{c_M}\), equivalently \(f_K^n(U)=K_{c_M}\) for the
  single-valued restriction \(f_K=f|_{K_{c_M}}\). The proof is unconditional
  modulo Siqueira's orbifold subhyperbolicity theorem
  (arXiv:2509.05682v2, Theorem 7.1) and uses the Arb-certified collision
  lemma for the three-petal Markov formulation. The note's scope header
  records the private research state at the time of writing.
* `cyl_diag.py` and `cyl_diag.out` are the numerical cylinder diagnostic:
  Euclidean diameters of the words \(P_w=\psi_w(K)\), with \(K\)
  approximated by the depth-13 backward tree of \(0\). The observed ratio is
  stable at about \(0.56\) per symbol.

Run the diagnostic with:

```sh
python3 cyl_diag.py
```

It needs `numpy` and takes a few seconds. The diagnostic is a consistency
check of the contraction picture; it is not used as an input to the proof.
