# LEO at \(c_M\) from the three-petal collision lemma

**Date:** 7 December 2026
**Scope:** private research note. No flagship paper, public preprint, or Lean file is
modified. Code and data: `_untracked/docs/research/collision/leo/`. No commits.
**Inputs read:** `M2-M4-COLLISION-ATTACK-2026-12-07.md` (Theorem 4.1, §5.5);
`K-COLLISION-LEMMA-2026-12-07.md` (Propositions 1.3–1.6, 2.2–2.6, §5.4);
`CONE-POINT-LEMMA-AUDIT-2026-12-07.md`; `TILING-CHECK-2026-12-07.md`;
`_untracked/docs/corpus/PROJECT-CORPUS.md` (D13, D16, D21, D23);
Siqueira 2025b (arXiv:2509.05682v2), §§2, 6, 7; Siqueira 2023 (arXiv:2006.16519v2), §§2–4.

---

## 0. Verdict

**PROVED**, modulo the cited orbifold subhyperbolicity theorem of Siqueira 2025b
(Theorem 7.1, arXiv:2509.05682v2), in the same sense in which the flagship's
`prop:j-k` is unconditional modulo Siqueira 2025b Theorem 7.3. The extension of
the contraction to the three cone points is proved below (Lemma 3.1); the
branch-cut issue is resolved by defining \(\psi_k\) on \(K\) as the inverse of
the homeomorphism \(f|_{P_k}\) (§3.3).

The collision lemma supplies exactly the missing structure: it makes \(f\) a
single-valued, open, \(3\)-to-\(1\) map of \(K\), and it turns the three petals
\(P_k=\psi_k(K)\) into a genuine Markov partition with the full (primitive) transition
matrix. The inverse branches are uniform contractions in the canonical orbifold
metric (Siqueira 2025b, Theorem 7.1), including at the three cone points
(Lemma 3.1 below). Hence the coding map
\(\pi:\{0,1,2\}^{\mathbb N}\to K\) is continuous and onto, and it semiconjugates
the full shift to \(f\). Since the full shift is LEO, so is \(f\). The dendrite
property of \(K\) is **not** needed and remains open.

The suggested route 1 is correct: the coding map
\(\pi:\{0,1,2\}^{\mathbb N}\to K\) is continuous, onto, and finite-to-one off
\(0\) (at most \(3\)-to-\(1\); the only ambiguity occurs when the forward orbit
hits \(0\)). The LEO descent uses only continuity and surjectivity.

---

## 1. Statement and conventions

Let
\[
  c=c_M=3e^{-i\pi/3}=\tfrac32-\tfrac{3\sqrt3}{2}i,\qquad
  \bar c=3e^{i\pi/3},\qquad \omega=e^{2\pi i/3},
\]
and let \(f=f_c\) be the \((3,2)\) correspondence
\[
  f(z)=\{w\in\mathbb C:(w-c)^2=z^3\},\qquad
  \psi_k(w)=\omega^k(w-c)^{2/3}\quad(k=0,1,2),
\]
with the principal \(2/3\) power. On \(K\) we also write \(\psi_k\) for the
inverse of the homeomorphism \(f|_{P_k}:P_k\to K\) (Proposition 2.1 below);
the two definitions agree on \(K\) minus the branch cut of the principal
power. Write \(K=K_c=J_c\) (Siqueira 2025b
Theorem 7.3), and
\[
  P_k:=\psi_k(K)\subseteq K,\qquad R:=\bigcup_{n\ge0}f^n(0)
  \quad(\text{postcritical set}).
\]
At \(c_M\), \(R=\{0,c,\bar c\}\cup R_{\rm esc}\), where \(R_{\rm esc}\) is the
escaping orbit of the sibling of \(\bar c\); \(R\cap K=\{0,c,\bar c\}\).

> **Theorem 1.1 (LEO).** For every relatively open nonempty \(U\subseteq K\)
> there exists \(n\ge1\) such that
> \[
>   f^n(U)\supseteq K,
> \qquad\text{equivalently}\qquad
>   f^n(U)\cap K=K .
> \]
> In the notation of Siqueira 2023 (Definition 2.4), \(f_c\) is locally
> eventually onto on \(K=J_c\).

**Remark 1.2 (equality vs. containment).** For \(z\in K\), \(f(z)\) has
exactly one element in \(K\) and possibly one element outside \(K\)
(Proposition 2.1). Hence \(f^n(U)\) always contains the escaping siblings and
cannot equal \(K\) as a plane set. The correct reading of the task's
"\(f^n(U)=K\)" is "the \(K\)-part of \(f^n(U)\) is \(K\)", i.e.
\(f^n(U)\cap K=K\), or equivalently \(f_K^n(U)=K\) for the single-valued
restriction \(f_K=f|_K:K\to K\). This is exactly Siqueira's "\(f_c^n(U)\)
contains \(\Lambda\)" (Siqueira 2023, Definition 2.4, lines 255–259).

---

## 2. The three-petal Markov structure

> **Proposition 2.1 (petal structure; collision lemma).** The following hold.
> 1. \(K=P_0\cup P_1\cup P_2\) and \(P_k\cap P_l=\{0\}\) for \(k\ne l\).
> 2. \(f(P_k)=K\) for each \(k\), and \(f|_{P_k}:P_k\to K\) is a homeomorphism
>    with inverse \(\psi_k\).
> 3. \(f:K\to K\) is a well-defined continuous open surjection, \(3\)-to-\(1\)
>    over \(K\setminus\{c\}\), and
>    \(f^{-1}(w)=\{\psi_0(w),\psi_1(w),\psi_2(w)\}\) for \(w\in K\).
> 4. The transition matrix is \(T_{kl}=1\) for all \(k,l\); it is primitive.

*Proof.* (1) is the petal form of the collision lemma
(`M2-M4-COLLISION-ATTACK-2026-12-07.md`, Theorem 4.1, lines 370–385;
`K-COLLISION-LEMMA-2026-12-07.md`, Proposition 1.3, lines 106–123). The
collision lemma gives \(K\cap(2c-K)=\{c\}\); the equivalence with
\(P_k\cap P_l=\{0\}\) is Proposition 1.3 of the same note. Note
\(0=\psi_k(c)\in P_k\) for every \(k\), so the intersection is exactly
\(\{0\}\).

(2) For \(w\in K\), \(\psi_k(w)\in P_k\) and \(f(\psi_k(w))\ni w\); since
\(f\) maps \(K\) into \(K\) (the unique bounded image of a point of \(K\) is in
\(K\)), \(f(P_k)\subseteq K\), hence \(f(P_k)=K\). The map
\(\psi_k:K\to P_k\) is a continuous bijection from the compact space \(K\) onto
the Hausdorff space \(P_k\), hence a homeomorphism; its inverse is
\(f|_{P_k}\).

(3) Well-definedness is Proposition 1.4 of `K-COLLISION-LEMMA` (lines
129–149): every \(z\in K\setminus\{0\}\) has exactly one forward image in
\(K\), and \(f(0)=\{c\}\). Continuity: the graph
\(\{(z,w)\in K\times K:(w-c)^2=z^3\}\) is closed (preimage of \(\{0\}\) under
a continuous map) and projects bijectively onto the compact space \(K\);
a closed graph with compact domain is the graph of a continuous function.
The description of \(f^{-1}(w)\) is the definition of \(\psi_k\). Openness:
for a relatively open \(U\subseteq K\),
\[
  f(U)=\bigcup_{k=0}^{2} f(U\cap P_k),
\]
and each \(f(U\cap P_k)\) is relatively open in \(K\) because
\(f|_{P_k}\) is a homeomorphism. (The sets \(P_k\setminus\{0\}\) are
relatively open in \(K\), since \(K\setminus(P_1\cup P_2)=P_0\setminus\{0\}\)
and \(P_1\cup P_2\) is closed.)

(4) Immediate from (2). \(\square\)

**Remark 2.2 (the collision lemma is used here).** Proposition 2.1 is the
only place where the collision lemma enters the LEO proof. It gives (i) the
disjointness of the petals, hence a genuine partition rather than an overlap;
(ii) the single-valuedness of \(f\) on \(K\); and (iii) the all-ones transition
matrix. The coding descent of §4 uses (ii) for the semiconjugacy
\(f\circ\pi=\pi\circ\sigma\) and (i)/(iii) for the Markov picture. Without the
collision lemma the three sets \(P_k\) overlap, \(f\) is multivalued, and the
statement "\(f^n(U)=K\)" has to be replaced by a multivalued one; the coding
argument below would still give containment, but the Markov formulation would
not be available. See §6 for the precise "proves-too-much" analysis.

---

## 3. The orbifold contraction

### 3.1 The canonical orbifold

Let \(({\mathbb C},\nu)\) be Siqueira's canonical orbifold of \(f\) at \(c_M\)
(Siqueira 2025b, Definition 2.6, lines 377–381):
\[
  \nu(0)=2,\qquad \nu(a)=3\quad(a\in R\setminus\{0\}),\qquad \nu=1
  \text{ elsewhere}.
\]
Its Euler characteristic is
\[
  \chi=1+\bigl(\tfrac12-1\bigr)+\sum_{a\in R\setminus\{0\}}
  \bigl(\tfrac13-1\bigr)=-\infty<0,
\]
so the orbifold is hyperbolic and has a regular branched cover
\(\varphi:\mathbb D\to({\mathbb C},\nu)\) (Siqueira 2025b, Theorem 2.1). Let
\(\rho\) be the orbifold metric: the unique conformal metric on
\({\mathbb C}\setminus R\) such that \(\varphi\) is a local isometry
(Siqueira 2025b, Definition 2.4, lines 358–366). The metric blows up at the
ramified points; it induces the Euclidean topology on \({\mathbb C}\)
(the distance from a cone point of order \(\nu\) to a point at Euclidean
distance \(\delta\) is \(\nu\delta^{1/\nu}\to0\)).

### 3.2 Uniform contraction, including the cone points

> **Lemma 3.1 (orbifold contraction).** There exist an open neighbourhood
> \(V\) of \(K\) and a constant \(\eta\in(0,1)\) such that, for every
> \(k\in\{0,1,2\}\) and every \(w\in V\),
> \[
>   \|\psi_k'(w)\|_\rho\le\eta,
> \]
> where the norm at \(w\in R\cap V=\{0,c,\bar c\}\) is the continuous
> extension of the orbifold norm (the orbifold derivative).

*Proof.* By Siqueira 2025b, Theorem 7.1 (lines 1069–1078), applied to the
compact set \(K\), there exist an open set \(V\supseteq K\) with
\(R\cap V=R\cap K=\{0,c,\bar c\}\) and a constant \(\eta_0\in(0,1)\) such that
for every univalent branch \(g\) of \(f^{-1}\) defined on a region \(W\subset V\)
and every \(w\in W\setminus R\),
\[
  \|g'(w)\|_\rho<\eta_0. \tag{3.1}
\]
Fix \(w\in V\setminus R\) and \(k\). Choose a small disk \(W\ni w\) contained
in \(V\), avoiding \(R\) and the branch cut of \(\psi_k\); on \(W\), \(\psi_k\)
is a univalent branch of \(f^{-1}\). Hence
\(\|\psi_k'(w)\|_\rho<\eta_0\). This gives (3.1) for all \(w\in V\setminus R\).

It remains to extend (3.1) to \(R\cap V\).

*At \(0\).* Lemma 7.1 of Siqueira 2025b (lines 1087–1105) gives, in a local
coordinate \(z\) with \(0\) at the origin and \(d=\nu(0)=2\),
\[
  \rho(z)=\frac{\rho_0(\sqrt z)}{|z|^{1/2}},\qquad
  \rho_0\ \text{smooth and positive}.
\]
The branch \(\psi_k\) is unramified at \(0\) and
\(\psi_k(0)=a_k:=\omega^k(-c)^{2/3}\notin R\). Hence
\[
  \|\psi_k'(w)\|_\rho
  =\frac{\rho(\psi_k(w))\,|\psi_k'(w)|}{\rho(w)}
  =O\bigl(|w|^{1/2}\bigr)\longrightarrow0
  \qquad(w\to0).
\]

*At \(c\) and \(\bar c\).* Let \(a\in\{c,\bar c\}\), \(d=\nu(a)=3\). Lemma 7.1
gives
\[
  \rho(w)=\frac{\rho_a((w-a)^{1/3})}{|w-a|^{2/3}},
  \qquad \rho_a\ \text{smooth and positive}.
\]
The branch \(\psi_k\) maps the cone point \(a\) to a cone point or an
unramified point; in either case the orbifold norm has a finite limit as
\(w\to a\). To identify the limit, use the global lift: by Siqueira 2025b,
Theorem B (lines 420–432), the branch \(\psi_k\) lifts to a global holomorphic
map \(F:\mathbb D\to\mathbb D\) with \(\varphi\circ F=\psi_k\circ\varphi\).
The orbifold norm of \(\psi_k\) at \(w\) equals the hyperbolic norm of
\(F'\) at the corresponding point of \(\mathbb D\). By Theorem B, \(F\) is
strictly contracting in the Poincaré metric, so \(\|F'\|_{\rm hyp}<1\) at
every point of \(\mathbb D\), in particular at the preimage of \(a\). Hence
the limit of the orbifold norm at \(a\) is \(<1\). (No injectivity or
surjectivity of \(F\) is needed for this conclusion.) Therefore
\[
  \lim_{w\to a}\|\psi_k'(w)\|_\rho<1.
\]

Thus the orbifold norm extends continuously to \(V\), with values
\(<\eta_0\) on \(V\setminus R\) and \(<1\) at the three points of
\(R\cap V\). The extended function is continuous on the compact set \(V\) and
is \(<1\) everywhere; hence its supremum is \(<1\). Choose
\(\eta\in(0,1)\) above that supremum. \(\square\)

**Remark 3.2 (why the cone points are not an obstruction).** The naive local
computation in the canonical coordinates gives \(u=\zeta v\), which looks
like an isometry; but the hyperbolic metric on the component
\(\widetilde D_1\) is the restriction of the metric of \(\mathbb D\), not the
hyperbolic metric of the disk in the \(v\)-coordinate. The Schwarz–Pick
factor is therefore strictly less than \(1\). This is the precise sense in
which the orbifold metric repairs the "isometry" of the flat canonical
coordinate (compare `TILING-CHECK-2026-12-07.md`, §0 and §4, where the flat
model has total overlap; the overlap is irrelevant here).

### 3.3 Diameter contraction and the branch cut

> **Lemma 3.3 (diameter contraction).** For every finite word
> \(w=(k_0,\dots,k_{m-1})\in\{0,1,2\}^m\) and all \(x,y\in K\),
> \[
>   d_\rho\bigl(\psi_w(x),\psi_w(y)\bigr)
>   \le \eta^m\,d_\rho(x,y),
> \qquad
>   \operatorname{diam}_\rho(P_w)\le\eta^m\operatorname{diam}_\rho(K),
> \]
> where \(\psi_w=\psi_{k_0}\circ\cdots\circ\psi_{k_{m-1}}\) and
> \(P_w=\psi_w(K)\).

*Proof.* By Lemma 3.1, each \(\psi_k\) is \(\eta\)-Lipschitz on \((V,\rho)\)
(integrate the norm bound along paths). Shrinking \(V\) if necessary, we may
assume \(\psi_k(V)\subseteq V\) for all \(k\): since \(\psi_k(K)\subseteq K\)
and \(\psi_k\) is uniformly continuous on a bounded neighbourhood of \(K\),
there is \(\varepsilon>0\) such that
\(\operatorname{dist}(\psi_k(w),K)<\varepsilon/2\) whenever
\(\operatorname{dist}(w,K)<\varepsilon\); then
\(V=\{w:\operatorname{dist}(w,K)<\varepsilon\}\) is invariant. Composing
gives the first inequality; the second follows by taking the supremum over
\(x,y\in K\).

**The branch cut.** In §1, \(\psi_k(w)=\omega^k(w-c)^{2/3}\) is the principal
branch on the slit plane. On \(K\), use instead the definition of Proposition
2.1: \(\psi_k:K\to P_k\) is the inverse of the homeomorphism
\(f|_{P_k}:P_k\to K\). This map is continuous on all of \(K\) and agrees with
the principal formula off the cut. The norm bound of Lemma 3.1 is local: at
every \(w\in K\setminus\{c\}\), \(\psi_k\) agrees with a holomorphic branch on
a small disk, so the bound applies; at \(c\) it is the orbifold derivative
bound. Hence the Lipschitz estimate holds for the continuous map
\(\psi_k:K\to P_k\), with no patching needed.

If one insists on the principal formula and a global cut, two standard
remedies are available, both harmless for the conclusion:

1. **Localisation.** Cover \(K\) by finitely many simply connected open sets
   \(U_1,\dots,U_N\), each avoiding \(R\) and contained in a single sheet of
   the cut (with small disks around the cut points, where the two one-sided
   branches differ by the \(\omega\)-rotation). On each \(U_i\), the relevant
   branch is single-valued and \(\eta\)-Lipschitz, so
   \(\operatorname{diam}_\rho(\psi_w(K\cap U_i))\le\eta^m
   \operatorname{diam}_\rho(K\cap U_i)\). Summing over the finite cover gives
   \(\operatorname{diam}_\rho(P_w)\le N\eta^m\operatorname{diam}_\rho(K)\).
   The constant \(N\) is irrelevant for the limit \(m\to\infty\).
2. **Limiting.** Approximate \(K\) by the compact sets
   \(K_\delta=K\setminus(\delta\text{-neighbourhood of the cut}\cup R)\);
   the estimate holds on each \(K_\delta\) with the same \(\eta\), and passes
   to the Hausdorff limit.

In the sequel we absorb the finite constant \(N\) into the notation and still
write the bound as \(C\eta^m\); the coding map only needs
\(\operatorname{diam}_\rho(P_w)\to0\) uniformly in \(w\). \(\square\)

**Remark 3.4 (compatibility of \(\rho\) and the Euclidean metric).** On
compact subsets of \({\mathbb C}\setminus R\) the two metrics are comparable.
Near a cone point of order \(\nu\), \(\rho\)-distance and Euclidean distance
are related by \(\delta\mapsto\nu\delta^{1/\nu}\), a homeomorphism. Hence the
identity \((K,\rho)\to(K,|\cdot|)\) is a homeomorphism; since \(K\) is compact,
it is uniformly continuous. Therefore the \(\rho\)-diameter bound of Lemma 3.3
implies a Euclidean diameter bound, uniformly in the word:
for every \(\varepsilon>0\) there is \(m_0\) such that every cylinder of
length \(m\ge m_0\) has Euclidean diameter \(<\varepsilon\).

---

## 4. The coding map and LEO

### 4.1 The coding map

Let \(\Sigma=\{0,1,2\}^{\mathbb N}\) with the product topology and the
left shift \(\sigma\). For \(w=(k_0,k_1,\dots)\in\Sigma\) put
\(w|m=(k_0,\dots,k_{m-1})\) and
\[
  P_{w|m}=\psi_{k_0}\cdots\psi_{k_{m-1}}(K).
\]
These sets are compact, nonempty, and nested:
\(P_{w|m+1}\subseteq P_{w|m}\), because
\(\psi_{k_m}(K)\subseteq K\).

> **Lemma 4.1 (coding map).** The map
> \[
>   \pi:\Sigma\to K,\qquad
>   \pi(w)=\bigcap_{m\ge1}P_{w|m},
> \]
> is well defined, continuous, surjective, and satisfies
> \[
>   f(\pi(w))=\pi(\sigma w)\qquad(w\in\Sigma). \tag{4.1}
> \]

*Proof.* **Well defined.** By Lemma 3.3 and Remark 3.4,
\(\operatorname{diam}P_{w|m}\to0\) uniformly in \(w\); a nested sequence of
nonempty compact sets with diameters tending to \(0\) has a single point
intersection.

**Continuous.** Let \(\varepsilon>0\). Choose \(m\) with
\(\operatorname{diam}P_{v}<\varepsilon\) for every word \(v\) of length \(m\)
(Remark 3.4). If \(w,w'\in\Sigma\) agree on the first \(m\) symbols, then
\(\pi(w),\pi(w')\in P_{w|m}\), so \(|\pi(w)-\pi(w')|<\varepsilon\). Hence
\(\pi\) is continuous (indeed uniformly continuous).

**Surjective.** For \(x\in K\) and \(m\ge1\), \(K=\bigcup_{|v|=m}P_v\) (induct
on \(m\) from \(K=\bigcup_kP_k\)), so there is a word \(v_m\) of length \(m\)
with \(x\in P_{v_m}\). The tree of words \(v\) with \(x\in P_v\) is infinite
and finitely branching; by König's lemma it has an infinite branch \(w\).
Then \(x\in P_{w|m}\) for every \(m\), so \(x=\pi(w)\).

**Semiconjugacy.** By construction,
\(\pi(w)=\psi_{k_0}(\pi(\sigma w))\). Since \(f\circ\psi_{k_0}={\rm id}\) on
\(K\) (Proposition 2.1(2)), (4.1) follows. \(\square\)

**Remark 4.2 (fibres).** The fibre \(\pi^{-1}(x)\) is the set of addresses of
\(x\): a sequence \(w\) with \(x=\psi_{k_0}\cdots\psi_{k_{m-1}}(f^m x)\) for all
\(m\). Since the petals are pairwise disjoint off \(0\)
(Proposition 2.1), each symbol \(k_j\) is uniquely determined by
\(f^j(x)\in P_{k_j}\), unless \(f^j(x)=0\). The orbit can hit \(0\) at most
once (after \(0\) it is \(0\mapsto c\mapsto\bar c\circlearrowleft\)), and at
that level all three symbols give the same point \(0\). Hence
\(\#\pi^{-1}(x)\le3\), with equality exactly when the forward orbit of \(x\)
meets \(0\). Off the backward orbit of \(0\), \(\pi\) is injective. In
particular \(\pi\) is finite-to-one off \(0\), as in the suggested route 1.

### 4.2 LEO

> **Theorem 4.3.** For every relatively open nonempty \(U\subseteq K\) there
> is \(n\ge1\) with \(f^n(U)\supseteq K\) (equivalently
> \(f^n(U)\cap K=K\)).

*Proof.* Let \(U\subseteq K\) be relatively open and nonempty. By Lemma 4.1,
\(\pi^{-1}(U)\) is a nonempty open subset of \(\Sigma\). The cylinders
\([v]=\{w\in\Sigma:w|\,|v|=v\}\) form a basis of the topology of \(\Sigma\);
choose a finite word \(v\) with \([v]\subseteq\pi^{-1}(U)\). Then
\(\pi([v])\subseteq U\). Put \(n=|v|\). Using (4.1) repeatedly,
\[
  f^n\bigl(\pi([v])\bigr)
  =\pi\bigl(\sigma^n([v])\bigr).
\]
But \(\sigma^n([v])=\Sigma\): for every \(u\in\Sigma\), the sequence
\(v\,u\) (concatenation) lies in \([v]\) and \(\sigma^n(v\,u)=u\). Hence
\[
  f^n(U)\supseteq f^n(\pi([v]))=\pi(\Sigma)=K.
\]
If \(n=0\) (i.e. \(v\) is the empty word), then \([v]=\Sigma\), so
\(\pi^{-1}(U)=\Sigma\), \(U=K\), and \(n=1\) works because \(f(K)=K\).
\(\square\)

**Remark 4.4 (the full shift is LEO).** The only property of \(\sigma\) used
is \(\sigma^{|v|}([v])=\Sigma\) for every finite word \(v\), which is
immediate from the definition of the one-sided full shift. This is the
"LEO descends from the full shift" step of route 1; no quotient or
finite-to-one hypothesis is needed.

**Remark 4.5 (why the collision lemma matters for the statement).** Without
Proposition 2.1, \(f\) is a multivalued relation on \(K\) and
\(f(\pi(w))\ni\pi(\sigma w)\) only as an inclusion. The argument of Theorem
4.3 would still give \(f^n(U)\supseteq\pi(\Sigma)=K\) for the multivalued
image, so LEO in Siqueira's "contains" sense would survive. What the
collision lemma adds is the *Markov partition*: the petals are pairwise
disjoint off \(0\), the transition matrix is all ones, and \(f\) is a genuine
open \(3\)-to-\(1\) map. This is the structure requested by route 2 and the
structure in which the result is stated.

---

## 5. Hypothesis ledger

| # | Claim | Hypothesis / input | Status | Where it could fail |
|---|---|---|---|---|
| 1 | \(K\cap(2c-K)=\{c\}\) | Arb-certified M2+M4 covers | **PROVED** (computer-assisted) | M2/M4 certificates |
| 2 | \(P_k\cap P_l=\{0\}\) | item 1, Proposition 1.3 | **PROVED** | none |
| 3 | \(f(P_k)=K\), \(f\vert_{P_k}\) homeomorphism | \(\psi_k\) injective, \(K\) compact | **PROVED** | branch cut (harmless) |
| 4 | \(f:K\to K\) single-valued continuous | item 1 (unique bounded image) | **PROVED** | none |
| 5 | \(f\) is open | item 3, \(P_k\setminus\{0\}\) clopen in \(K\setminus\{0\}\) | **PROVED** | none |
| 6 | \(K=J\), \(K=\overline{\bigcup f^{-n}(0)}\) | Siqueira 2025b Thm 7.3 | **CITED** | trust boundary |
| 7 | \(K=f^{-1}(K)\) (backward invariance) | definition of \(K\) | **PROVED** | none |
| 8 | canonical orbifold \((2,3,3,\dots)\), hyperbolic | Siqueira 2025b Def. 2.6, Thm 2.1 | **CITED** | trust boundary |
| 9 | orbifold contraction on \(V\setminus R\) | Siqueira 2025b Thm 7.1 | **CITED** | trust boundary |
| 10 | contraction extends to \(R\cap V=\{0,c,\bar c\}\) | Lemma 7.1 + Thm B + Schwarz–Pick | **PROVED** (§3.2) | none |
| 11 | \(\rho\) and Euclidean metrics compatible on \(K\) | Lemma 7.1 | **PROVED** | none |
| 12 | \(\operatorname{diam}_\rho(P_w)\le C\eta^{\vert w\vert}\) | items 9, 10, \(\psi_k\) as inverse homeomorphism on \(K\) | **PROVED** (§3.3) | finite cover constant |
| 13 | coding map \(\pi\) well defined, continuous, onto, finite-to-one off \(0\) | item 12 | **PROVED** (§4.1) | none |
| 14 | \(f\circ\pi=\pi\circ\sigma\) | item 4, \(f\circ\psi_k={\rm id}\) | **PROVED** | none |
| 15 | LEO | items 13, 14, full shift LEO | **PROVED** (§4.2) | none |

The only external mathematical inputs are Siqueira 2025b Theorems 2.1, B, 7.1
and 7.3 and Lemma 7.1 (cited), the Schwarz–Pick lemma, and the
computer-assisted collision lemma (items 1, from
`M2-M4-COLLISION-ATTACK-2026-12-07.md`, Theorem 4.1 and §5.5). Everything
else is proved in this note.

---

## 6. Proves-too-much and specialize tests

### 6.1 Proves-too-much

The theorem is **false** at \(c=0\) and at \(c=-1/5\), so any proof must use
the Misiurewicz structure at \(c_M\). Where the present proof uses it:

* **\(J=K\) and the hyperbolic orbifold.** At \(c=0\), \(K_0=\overline{\mathbb D}\)
  and the canonical orbifold has a single ramification point of order \(2\),
  hence \(\chi=1/2>0\): it is spherical, and there is no hyperbolic orbifold
  metric, no Theorem 7.1, and no uniform contraction. LEO also fails at
  \(c=0\): for \(U=D(0,\varepsilon)\), \(f^n(U)=D(0,\varepsilon^{(3/2)^n})\)
  shrinks to \(0\) and never covers the disk.
* **The collision lemma.** At \(c=0\), \(K_0\cap(-K_0)=\overline{\mathbb D}\),
  so the petals overlap totally. At \(c=-1/5\), \(K\) has interior and
  \(J\ne K\) (corpus D06/D12), the critical orbit is attracted, and the
  collision lemma fails. The proof uses the collision lemma in Proposition
  2.1 for the partition, the single-valuedness, and the all-ones transition
  matrix.
* **The Misiurewicz postcritical orbit.** The cone-point analysis of Lemma 3.1
  uses \(R\cap K=\{0,c,\bar c\}\), i.e. the strict preperiodicity of \(0\)
  (\(0\mapsto c\mapsto\bar c\circlearrowleft\)). At a non-Misiurewicz
  parameter, \(R\cap K\) is not finite and the argument does not apply.

A proof that used only \(K=\bigcup_k\psi_k(K)\), \(\mu_3\)-invariance,
connectedness, or "\(K\) is a dendrite" would prove too much. In particular,
the **dendrite hypothesis is not used and is not sufficient by itself**:
`K-COLLISION-LEMMA` §3.2 gives the semicircle counterexample, where a
dendrite is folded by \(z\mapsto z^2\) and the analogue of the collision
lemma fails.

The proof also does not use the exact resonance
\(-1=e^{-6i\pi/6}\) or the M2 Kœnigs self-similarity. That is not a
"proves-too-much" failure: the argument uses the Misiurewicz structure
(\(J=K\), finite \(R\cap K\), hyperbolic orbifold) and the collision lemma,
and the resulting statement "a subhyperbolic Misiurewicz correspondence with
uniform orbifold contraction is LEO" is true; it fails at \(c=0\) (spherical
orbifold) and at \(c=-1/5\) (not Misiurewicz). The resonance is what makes
the *collision lemma* hard, not what makes LEO hard.

One statement that the proof does **not** make: it does not prove that \(K\)
is a dendrite. The coding map is a continuous surjection from a Cantor set;
it gives no local connectivity of \(K\).

### 6.2 Specialize

At \(c_M\):

* the three petals have equal diameter \(4.299\) (numerical, depth-13 backward
  tree; `_untracked/docs/research/collision/leo/cyl_diag.out`, level \(m=1\)),
  and their pairwise intersections are \(\{0\}\) by the collision lemma;
* the postcritical orbit is \(0\mapsto c\mapsto\bar c\circlearrowleft\),
  with multiplier \((3\sqrt3/2)e^{i\pi/6}\), modulus \(2.598>1\);
* the coding cylinders shrink numerically with ratio \(\approx0.56\) per
  symbol (§8), consistent with the uniform contraction of Lemma 3.1;
* the backward orbit of \(0\) is dense in \(K\) (Siqueira 2025b Theorem 7.3,
  closure reading), the same backward-invariance that gives
  \(K=\bigcup_{|v|=m}P_v\) and the surjectivity of \(\pi\);
* no contradiction with the collision lemma, the reflection-gap numerics of
  `K-COLLISION-LEMMA` §4, or the tiling failure of `TILING-CHECK` appears.
  The tiling failure concerns the six lifted disk branches and the flat
  canonical coordinate; the present proof uses the three plane branches and
  the singular orbifold metric, where the relevant statement is the strict
  contraction of Lemma 3.1.

---

## 7. First genuine gap and trust boundary

The proof is complete as a mathematical argument. The first *non-elementary*
ingredient is the orbifold subhyperbolicity theorem:

> **Siqueira 2025b, Theorem 7.1** (lines 1069–1078). There exist \(V\supseteq K\)
> and \(\eta\in(0,1)\) such that every univalent inverse branch contracts
> \(\rho\) by \(\eta\) on \(V\setminus R\).

This is a cited theorem, not a gap in the present note. The only point
that is not literally in the published statement is the extension of the
contraction to the three cone points \(R\cap V=\{0,c,\bar c\}\). That
extension is proved in Lemma 3.1 by the local normal form (Lemma 7.1) and
Schwarz–Pick; it is the one new analytic lemma of this note.

The branch cut is resolved in Lemma 3.3 by defining \(\psi_k\) on \(K\) as the
inverse of the homeomorphism \(f|_{P_k}:P_k\to K\); the principal formula is
used only locally, where it is a holomorphic branch. The finite-cover patching
described there is an alternative, not a gap: it costs at most a finite
constant \(N\), and the coding map only needs the diameters to tend to \(0\).

If one refuses the computer-assisted collision lemma, then Proposition 2.1
(and hence the Markov formulation) is conditional on the Arb certificates of
`M2-M4-COLLISION-ATTACK-2026-12-07.md` §5.5. The coding descent of §4 would
still give LEO in the "contains" sense for the multivalued relation, because
it only uses the IFS contraction and the semiconjugacy inclusion
\(f(\pi(w))\ni\pi(\sigma w)\). Thus the LEO conclusion is *more robust* than
the collision lemma: it is unconditional modulo Siqueira 2025b Theorem 7.1.
This is worth recording, because it means the LEO route does not add a new
dependency on the Arb certificates.

**What is not proved here.** The exact value of \(\dim_H K\), the
McMullen-type equality \(\dim_H J=t_c\), the dendrite property of \(K\), and
the non-hyperbolic extension of Siqueira 2023 Theorem 4.1 needed for the
pressure bound are all outside the scope of this note. LEO alone does not give
the dimension equality; see `CONE-POINT-LEMMA-AUDIT-2026-12-07.md` §2.6 and
§4.5.

---

## 8. Numerical consistency check

The proof does not use the following numbers; they are a consistency check of
the contraction and the coding picture. The script is
`_untracked/docs/research/collision/leo/cyl_diag.py`; output in
`cyl_diag.out`. It approximates \(K\) by the depth-13 backward tree of \(0\)
(\(1\,594\,323\) points) and computes the Euclidean diameter of
\(\psi_w(T_{13-m})\) for words of length \(m\).

| \(m\) | max diameter over all \(3^m\) words | ratio to \(m-1\) |
|---|---|---|
| 1 | \(4.2990\) | — |
| 2 | \(2.3980\) | \(0.5578\) |
| 3 | \(1.3381\) | \(0.5580\) |
| 4 | \(0.7505\) | \(0.5609\) |
| 5 | \(0.4238\) | \(0.5646\) |
| 6 | \(0.2362\) | \(0.5575\) |
| 7 | \(0.1333\) | \(0.5641\) |
| 8 | \(0.0739\) | \(0.5548\) |

The worst words at depth \(8\) are of the form \((0,2,0,2,2,2,2,2)\),
i.e. they end in a long block of \(2\)'s. The ratio is stable at
\(\approx0.56\), the multiplier of the fixed point \(p_2=0.9533-1.0291i\) of
\(\psi_2\) (numerically \(|\psi_2'(p_2)|=0.5629\)). The constant-word rates
are \(0.3849\) (\(0\)), \(0.4559\) (\(1\)), \(0.5629\) (\(2\)), matching the
three fixed-point multipliers. The Euclidean decay is therefore consistent
with a uniform contraction, as required by Lemma 3.1. It is not a proof of
the contraction (the orbifold metric is not the Euclidean metric), and it is
not used as an input.

---

## 9. File and line references

| Fact | Reference |
|---|---|
| Collision lemma \(K\cap(2c-K)=\{c\}\) | `_untracked/docs/research/M2-M4-COLLISION-ATTACK-2026-12-07.md`, Theorem 4.1, lines 370–385 |
| Arb certificate for the collision lemma | same file, §5.5, lines 425–646; final inequalities lines 557–563 |
| Petal equivalence \(P_k\cap P_l=\{0\}\) | `_untracked/docs/research/K-COLLISION-LEMMA-2026-12-07.md`, Proposition 1.3, lines 106–123 |
| Unique bounded image | same file, Proposition 1.4, lines 129–149 |
| \(K=f^{-1}(K)\), \(W=K\cup\sigma(K)\) | same file, Proposition 2.3, lines 266–286 |
| Exact local conjugacy at \(c\) | same file, Proposition 2.5, lines 303–314 |
| Kœnigs self-similarity / resonance (context, not used) | same file, Proposition 2.6, lines 323–360 |
| LEO definition | `_untracked/docs/research/sources/Siqueira2023.txt`, Definition 2.4, lines 255–259 |
| Full shift LEO / expanding map | same file, Theorem 3.1, lines 303–313; Theorem 4.1, lines 471–473 |
| Orbifold definition and metric | `_untracked/docs/research/sources/Siqueira2025b.txt`, Definition 2.4, lines 358–366; Definition 2.6, lines 377–381 |
| Contracting lifts (Theorem B) | same file, lines 420–432 |
| Uniform contraction on \(V\setminus R\) (Theorem 7.1) | same file, lines 1069–1078 |
| Local normal form at a cone point (Lemma 7.1) | same file, lines 1087–1105 |
| \(J=K\) and backward density (Theorem 7.3) | same file, lines 1137–1141 |
| Path lifting to \(0\) (Lemma 7.2; context, not used) | same file, lines 1158–1201 |
| Tiling failure of the six disk branches | `_untracked/docs/research/TILING-CHECK-2026-12-07.md`, §0 lines 12–42, §4.1 lines 310–323 |
| Dendrite intersection theorem (not used) | `lean/Companions/Dendrite.lean`, `IsDendrite.isPreconnected_inter` |
| Numerical cylinder diagnostics | `_untracked/docs/research/collision/leo/cyl_diag.py`, `cyl_diag.out` |
| Corpus status \(J=K\), dimension interval | `_untracked/docs/corpus/PROJECT-CORPUS.md`, D13 (line 81), D16 (line 84), D21 (line 89), D23 (line 91) |

---

## 10. One-paragraph summary

The collision lemma makes \(f_{c_M}\) a single-valued, open, \(3\)-to-\(1\) map of
\(K_{c_M}\), with the three petals \(P_k=\psi_k(K)\) pairwise disjoint off \(0\)
and \(f(P_k)=K\) for each \(k\); the transition matrix is all ones. Siqueira's
canonical orbifold metric \(\rho\) (cone points of order \(2\) at \(0\) and
\(3\) at \(c_M,\bar c_M\)) makes every inverse branch \(\psi_k\) a uniform
\(\eta\)-contraction on a neighbourhood of \(K\), including at the cone points
(where the contraction is strict by Schwarz–Pick, not an isometry). Hence the
coding map \(\pi:\{0,1,2\}^{\mathbb N}\to K\) is continuous and onto and
satisfies \(f(\pi(w))=\pi(\sigma w)\). For a relatively open \(U\subseteq K\),
\(\pi^{-1}(U)\) contains a cylinder \([v]\), and
\(f^{|v|}(U)\supseteq\pi(\sigma^{|v|}[v])=\pi(\Sigma)=K\). Therefore \(f_{c_M}\)
is LEO on \(K_{c_M}=J_{c_M}\). The proof is unconditional modulo Siqueira 2025b
Theorem 7.1 (and the Arb-certified collision lemma for the Markov formulation);
the dendrite property of \(K\), the exact dimension, and the McMullen-type
equality are not used and remain open.
