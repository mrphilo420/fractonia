# Route 2 direct Moran certificates

The 8-word and 39-word families for the \((3,2)\) correspondence at
\(c_M=3/2-(3\sqrt3/2)i\), on the lune
\(X=\{w:|w|\le 87/25,\ |w-2c_M|\ge 7/2\}\).

Run from this directory:

```sh
python3 certify.py small_family_8w_t101.json 2000 700
python3 certify.py small_family_39w_t110.json 2000 700
```

The first prints \(\sum b_w^{1.01}\ge 1.00243>1\); the second prints
\(\sum b_w^{1.1}\ge 1.02540>1\). Both use 128-bit Arb ball arithmetic.
The 8-word margin is \(0.24\%\); the 39-word family is the numerically
comfortable choice. The 3566-word family remains the proof of record for
\(1.22\).
