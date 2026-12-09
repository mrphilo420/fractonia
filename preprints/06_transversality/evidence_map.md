# Evidence Map — Paper 06

Status labels follow the project convention: **PROVED** (hand proof),
**CERTIFIED** (outward-rounded Arb/Acb), **NUMERICAL**, **CITED**, **OPEN**,
**CAVEAT**. Lean claims are confined to the `Transversality/` modules.

## Main results

| Result | Status | Evidence |
|---|---|---|
| Theorem 1.1 / Theorem 4.5: \(w'(a)\ne0\) at every Misiurewicz parameter of every coprime \(p>q\ge2\), every minimal preperiod, every exact cycle length | **PROVED** | Section 4; valuation argument: integrality (Lemma 4.1), \(v(D_j)\ge v(p)\) (Lemma 4.2), \(V_j\equiv1\) (Lemma 4.3), cyclotomic prime (Lemma 4.4) |
| Proposition 2.4: \(w(c)=u_{\ell+n}(c)-u_\ell(c)\), \(w'(a)=V_{\ell+n}-V_\ell\) | **PROVED** | Section 2; \(g_c(c)=u_\ell(c)\), \(h_c(u_\ell(c))=u_{\ell+n}(c)\) |
| Lemma 3.1: \(\eta=z_{\ell+n-1}/z_{\ell-1}\in\mu_p\setminus\{1\}\), \(D_{\ell+n}=D_\ell/\eta\) | **PROVED** | Section 3; closure and minimality of \(\ell\) |
| Proposition 3.2: \(w'=(D_\ell/\eta)(V_{\ell+n-1}-\eta V_{\ell-1})\) | **PROVED** | Section 3; algebra |
| Lemma 4.1: \(v(a)\ge0\), \(v(z_j)\ge0\) | **PROVED** | Section 4.1; valuation recursion and closure contradiction |
| Lemma 4.2: \(v(D_j)=v(p)+\frac{p-q}{q}v(z_{j-1})\ge v(p)\) | **PROVED** | Section 4.2; \(\gcd(p,q)=1\), \(v(q)=0\) |
| Lemma 4.3: \(V_j\equiv1\pmod{\mathfrak p}\) | **PROVED** | Section 4.3; induction |
| Lemma 4.4: a prime \(\mathfrak p\mid p\) with \(v(\eta-1)<v(p)\) | **PROVED** | Section 4.4; cyclotomic norms and total ramification; exceptional \(d=2\), \(p\equiv2\pmod4\) repaired at an odd prime |
| Corollary 4.6: Siqueira's similarity theorem at every such parameter | **CITED** | Siqueira 2025a, Theorem B, applied to Theorem 4.5 |
| Proposition 5.1: the minimal-case cofactor \(r(r-1)/\eta\) is not a unit | **PROVED** | Section 5; \(v(r)=v(p)>0\) |
| Proposition 5.2: no algebraic \((\eta-1)^2\) factorization; exact degenerate \((3,2)\) counterexample | **PROVED** | Section 5; \(a=-3\omega\), \(z_1=a\omega\), \(z_2=z_1\), \(\eta=1\), \(w'=-81/16-27\sqrt3\,i/16\ne0\) |
| Proposition 6.1: the only non-coprime cases not covered are \(p=2q\), \(\eta=-1\) | **PROVED** | Section 6; comparison \(w_i(\eta-1)<k_i-l_i\) |
| Proposition 6.3: \((2q,q)\), \((\ell,n)=(2,1)\), \(\eta=-1\), \(w'(a)\ne0\) for every \(q\ge2\) | **PROVED** | Section 6; cubic \(C(u)\), derivative factorization, resultant \(\theta^2\xi^2(\theta^2+11\theta\xi-\xi^2)\), no root of unity satisfies \(\rho^2+11\rho-1=0\) |
| \((4,2)\) | **CITED** | Siqueira 2025a, Theorem 3.1 |
| \((6,3)\), \((\ell,n)=(2,1)\) numerical check | **NUMERICAL, cross-check** | Remark 6.2; superseded by Proposition 6.3 |
| General non-coprime \(p=2q\), \(\eta=-1\) beyond \((\ell,n)=(2,1)\) | **OPEN** | Section 6; leading-term cancellation at second order |
| Lean formalization of the valuation core | **LEAN, CONDITIONAL** | `lean/Transversality/{Core,Integrality,Main}.lean`; `transversality_core` is kernel-checked, conditional on `hprime` (cyclotomic prime); axioms `[propext, Classical.choice, Quot.sound]` |
| Lean formalization of Proposition 6.3 | **LEAN** | `lean/Transversality/P2QEtaMinusOne.lean`: `p2q_eta_minus_one_derivative_ne_zero`; axioms `[propext, Classical.choice, Quot.sound]` |
| Lean formalization of the cyclotomic-prime lemma | **LEAN** | `lean/Transversality/CyclotomicPrime.lean`: `cyclotomic_prime_valuation` covers every `d ∣ p`, `p > 2`, including the non-prime-power and `d=2` cases; `lean/Transversality/CyclotomicPrimeTransfer.lean`: `cyclotomic_prime_valuation_numberField` transfers it to any number field; axioms `[propext, Classical.choice, Quot.sound]` |

## Certified examples

Script: `code/verify_transversality.py`, `python-flint`, `ctx.dps = 80`.
Transcript: `code/verify_transversality.out`.

| Result | Status | Evidence |
|---|---|---|
| Minimal two-step \(w'=r(r-1)(\omega-1)^2/\omega\) for \((3,2),(5,2),(5,3),(7,3),(4,3),(7,4),(8,3)\) | **CERTIFIED** | Script §1; closed form vs direct branch multipliers; \(|w'|>0\) |
| \((3,2)\), \(c_\star\): \(w'=-9/4\) | **CERTIFIED** | Script §2; ball enclosure |
| \((4,3)\), \(c=-8\): \(w'=-16/9\), \(v_2(w')=v_2(D_1)+v_2(\eta-1)=4\) | **CERTIFIED** | Script §3; exact rational arithmetic |
| \((3,2)\), \(\ell=2\), \(n=1\): three parameters, unique-solution interval Newton, \(|w'|>0\) | **CERTIFIED** | Script §4; ball radii below \(4\times10^{-15}\) |
| Degenerate counterexample \(w'=-81/16-27\sqrt3\,i/16\ne0\) | **CERTIFIED** | Script §5 |

## Scope notes

- The certificate certifies examples, not the general theorem.
- The theorem proves a stronger formal statement for nondegenerate orbit
  solutions with \(\eta\ne1\); the paper states this in Section 6.
- The \((3,2)\) elimination polynomial \(P(a)\) is monic of degree 10; all three
  certified parameters are roots of \(P\).
