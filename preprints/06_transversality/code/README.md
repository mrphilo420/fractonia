# Certificate for paper 06

**Script:** `verify_transversality.py`  
**Transcript:** `verify_transversality.out`  
**Dependency:** `python-flint` >= 0.9 (Arb/Acb ball arithmetic)

## What is certified

The general theorem is proved by hand in the manuscript. The script certifies
only the explicit examples and identities of Section 7 and Appendix A:

1. the minimal two-step formula \(w'=r(r-1)(\omega-1)^2/\omega\) for seven
   coprime pairs, with \(|w'|>0\);
2. \((3,2)\), \(c_\star\): \(w'=-9/4\);
3. \((4,3)\), \(c=-8\): \(w'=-16/9\) and the 2-adic valuation identity;
4. \((3,2)\), \(\ell=2\), \(n=1\): interval Newton certifies a unique solution
   of the three orbit equations in a box around each parameter, and
   \(|w'|>0\);
5. the degenerate \((3,2)\), \((\ell,n)=(2,1)\) counterexample
   \(w'=-81/16-27\sqrt3\,i/16\ne0\).

## Branch-cut discipline

The derivative is computed from
\[
  D_j=\frac{r(z_j-a)}{z_{j-1}},
\]
which uses only field arithmetic. Fractional powers are never evaluated on a
ball, so branch cuts cannot enter the certificate.

## Reproduce

```sh
python3 verify_transversality.py
```

The script exits 0 on success and raises an `AssertionError` if any ball
contains zero or fails to contain its target.
