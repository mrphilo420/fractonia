# p = 11 two-step escape certificate

`verify_p11_depth2.py` certifies, in 100-digit Arb ball arithmetic, that
every parameter \(c\in\mathcal T_{11,2}\) has a sibling \(s=c(2-\omega)\)
whose forward orbit escapes within two steps (each first-step image either
lies outside the disk or has both second-step images outside it). Hence the critical point \(0\)
has a unique bounded orbit and \(c\) is a minimal Misiurewicz parameter.

Run from this directory:

```sh
python3 verify_p11_depth2.py
```

Expected final line:

```text
PASS: every sibling orbit escapes within two steps; 0 has a unique bounded orbit.
```

The script checks 90 distinct parameters and records the minimum
escape-radius gap and the minimum two-step image margin.
