# Certificate: dim_H K_{c_M} > 1.22 for the (3,2) correspondence (w-c)^2 = z^3, c = 3/2 - (3 sqrt3/2) i

Domain X = closed disc |w| <= 87/25 minus open disc |w-2c| < 7/2 (a crescent inside the half-plane H = {Re((w-c)/(-c)) > 0}).
Maps psi_k(w) = omega^k (w-c)^{2/3} (principal branch of the power of (w-c)/(-c), which has Re > 0 on H).

Pipeline
1. ifs_select.py   : float exploration; picks a prefix-free family of words (selection only, not part of the proof).
2. certify.py      : python-flint (Arb) ball arithmetic; for every word checks
                       (a) every intermediate image of the boundary of X lies in the open half-plane H,
                       (b) the image of the boundary lies in X,
                       (c) certified lower bound b_w and upper bound a_w for |psi_w'| on the boundary
                           (min/max modulus principle: psi_w' is holomorphic and nonvanishing).
   Words failing any check are dropped (a sub-antichain stays prefix-free).
3. sanity.py, disjoint_check.py : independent float checks (interior containment, derivative bounds, pairwise disjointness of images, Bowen dimension).
4. family_io.py     : loader for the shipped JSON family (and the legacy pickles).

Result: 3566 certified words, prefix-free in outer-first reading, max a_w = 0.0229, sum b_w^1.2 = 1.1499 > 1 (sum b_w^1.22 = 1.0139 > 1).
Run:  python3 ifs_select.py 3.48 3.50 10  (selection),  python3 certify.py certified_family.json 2000 700  (certification).

Small-family check (Route 2): the 264 largest words give 264 certified, 0
failed, max a_w = 0.022910590055907138, min margin = 0.05574980296811787, and
sum b_w^1.01 = 1.05107 > 1 in 3.2 s. This is a weaker second certificate, not
an independent method; the 1.22 family remains the proof of record. See
`ROUTE-2-REPORT.md`; run
`python3 certify.py small_family_101.json 2000 700`.
The optional 171-word checks in sanity.py and disjoint_check.py run only when the
legacy sel6.pkl file is present; the 3566-word checks use certified_family.json alone.
