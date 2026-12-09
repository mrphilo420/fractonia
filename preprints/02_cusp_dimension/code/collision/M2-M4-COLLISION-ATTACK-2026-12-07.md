# M2 + M4 attack on the K-level collision lemma at \(c_M\)

**Date:** 7 December 2026
**Scope:** private research note. No flagship paper, no public preprint, no Lean file is
modified. Code and data: `_untracked/docs/research/collision/m2m4/`. No commits.
**Inputs read:** `K-COLLISION-LEMMA-2026-12-07.md` §2.5–2.6, §4, §5.4–5.5;
`TILING-CHECK-2026-12-07.md`; `_untracked/docs/corpus/PROJECT-CORPUS.md`.

---

## 0. Verdict

**PROVED (computer-assisted).** The lemma
\[
  K_{c_M}\cap(2c_M-K_{c_M})=\{c_M\}
\]
is proved by two finite certificates which overlap at the radius
\[
  r_0=0.0755 .
\]

1. **M2 (local).** In the Kœnigs coordinate at the repelling fixed point
   \(\bar c_M\), the local set \(B=\varphi(K\cap V)\) is exactly
   \(\lambda\)-self-similar with \(\lambda=(3\sqrt3/2)e^{i\pi/6}\). The collision
   involution becomes \(S=\varphi\tau\varphi^{-1}\) with \(S(0)=0\), \(S'(0)=-1\).
   On the fundamental annulus \(A=[0.2,0.6]\) the Arb-certified gap is
   \[
     \delta=\operatorname{dist}(B\cap A,-B)\ge 0.153851,
     \qquad
     \eta=\sup_{A}|S+\mathrm{id}|\le 0.013092,
   \]
   so \(\eta<\delta\). (The legacy double computation gave \(0.155512\); the
   fully Arb-certified set is slightly more conservative. See §5.5.) A one-line
   scaling argument then gives \(B\cap S(B)=\{0\}\) near \(0\), hence
   \(K\cap\sigma(K)=\{c\}\) in \(D(c,0.075752)\). Details: §2, certificates in
   `arb/arb_m2_refined.json` and `m2_certificate.json`.

2. **M4 (global).** The a priori lens
   \[
     L=\overline B(0,R_{\rm esc})\cap\overline B(2c_M,R_{\rm esc}),
     \quad
     2.526598\le|w|\le 3.473402,\quad |\arg w+\pi/3|\le30.2647^\circ
   \]
   is covered, outside \(D(c,0.0755)\), by \(123\,685\) grid balls of radius
   \(0.003536\). The Arb escape test excludes \(111\,995\) of them in the coarse
   stage and a further \(3\,331\) by certified subdivision; the remaining
   \(8\,359\) are checked pairwise against the reflection \(\sigma(w)=2c_M-w\),
   with certified gap
   \[
     \delta_\sigma=0.098109
   \]
   (legacy double value \(0.102935\)). Details: §3, certificates in
   `arb/arb_m4_refined.json` and `m4_certificate.json`.

3. **Assembly.** \(K\cap\sigma(K)\subset L\) (Proposition 2.2 of the collision
   report). M2 covers \(D(c,0.075752)\); M4 covers \(L\setminus D(c,r_0')\)
   with \(r_0'=0.0755<0.075752\). Their union covers \(L\), so
   \(K\cap\sigma(K)=\{c\}\). Details: §4.

The escape test — the only remaining non-Arb input in the earlier draft — has
now been rerun in `flint.arb`/`acb` ball arithmetic on every cell of both covers;
there are zero uncertified escape decisions (§5.5). The Kœnigs and \(S\) series
are likewise evaluated in Arb with Cauchy tails. The only inputs not part of the
finite computation are the analytic reductions of §2–§4 (Theorem 2.1,
Proposition 2.2, the self-similarity radius), which are human proofs. No
mathematical step changed; the constants moved slightly because the Arb escape
test is strictly more conservative than the double test.

---

## 1. Setting, charts, and conventions

Let
\[
  c=c_M=\tfrac32-\tfrac{3\sqrt3}{2}i=3e^{-i\pi/3},\qquad
  \bar c=\tfrac32+\tfrac{3\sqrt3}{2}i=3e^{i\pi/3},\qquad
  \omega=e^{2\pi i/3},
\]
and let \(f=f_c\) be the \((3,2)\) correspondence
\[
  (w-c)^2=z^3,\qquad
  \psi_k(w)=\omega^k(w-c)^{2/3}\ (k=0,1,2)
\]
with the principal \(2/3\) power (cut along the ray from \(c\) in the negative real
direction). Write \(K=K_c\) for the filled set, \(\sigma(w)=2c-w\), and
\[
  R_{\rm esc}=3.473402021835858\ldots
\]
for the escape radius, the root \(>1\) of \(r^{3/2}-r-3=0\).

The three relevant charts are:

| chart | coordinate | what is linear | what the collision is |
|---|---|---|---|
| plane at \(c\) | \(w\) | \(\sigma(w)=2c-w\) | \(w\in K,\ \sigma(w)\in K\) |
| plane at \(\bar c\) | \(w\) | \(\psi_2:\bar c\mapsto c\) | \(z\in K,\ \tau(z)\in K\) |
| Kœnigs at \(\bar c\) | \(z=\varphi(w)\) | scaling by \(\mu\) | \(z\in B,\ S(z)\in B\) |

with
\[
  \mu=\psi_0'(\bar c)=\frac{2}{3\sqrt3}e^{-i\pi/6},\qquad
  \rho=|\mu|=0.3849001794597505,\qquad
  \lambda=1/\mu=\frac{3\sqrt3}{2}e^{i\pi/6}.
\]

---

## 2. M2: the exact local model and the annulus certificate

### 2.1 Exact conjugacy at \(c\)

\(\psi_2(\bar c)=\omega^2(\bar c-c)^{2/3}=\omega^2\bar c=c\), and
\(\psi_2'(\bar c)=\omega^2\mu\ne0\). Hence \(\psi_2\) is a biholomorphism of a disk
\(V\ni\bar c\) onto a disk \(U\ni c\), and since \(K=\psi_0(K)\cup\psi_1(K)\cup\psi_2(K)\),
\[
  K\cap U=\psi_2(K\cap V)
\]
after shrinking \(U\). This is Proposition 2.5 of `K-COLLISION-LEMMA`; it is the
\(j=0\to1\) step of Siqueira 2025a, Theorem 4.1.

### 2.2 Kœnigs coordinate and exact self-similarity

The branch \(\psi_0\) fixes \(\bar c\) with multiplier \(\mu\). Let \(\varphi\) be the
Kœnigs coordinate, \(\varphi(\bar c)=0\), \(\varphi'(\bar c)=1\),
\[
  \varphi(\psi_0(w))=\mu\,\varphi(w).
\]
Put \(B:=\varphi(K\cap V)\). Since \(K\cap\psi_0(V')=\psi_0(K\cap V')\) for nested
disks around \(\bar c\), one has, exactly,
\[
  \boxed{\;B\cap D(0,\rho R)=\mu\,\bigl(B\cap D(0,R)\bigr)\qquad(0<R\le R_*)\;}
  \tag{2.1}
\]
for every \(R_*\) for which only the \(\psi_0\)-branch reaches the corresponding
plane region. This is the exact statement behind the informal "\(\lambda B=B\)" of
the task.

**The radius \(R_*\).** (2.1) at radius \(R\) needs
\(\psi_1(K)\cup\psi_2(K)\cap D(\bar c,\rho R)=\varnothing\). Two elementary
exclusions give \(\rho R\le1.4\), i.e. \(R_*\ge3.6\):

* \(\psi_2\): the principal \(2/3\) power has image in the sector
  \(|\arg|<2\pi/3\); multiplying by \(\omega^2\) gives the sector
  \(120^\circ<\arg<360^\circ\). Every \(z\in D(\bar c,r)\) with \(r<2.598\) has
  \(|\arg z-60^\circ|\le\arcsin(r/3)<60^\circ\), hence \(\arg z\in(0^\circ,120^\circ)\),
  outside the image sector. So \(D(\bar c,r)\cap\psi_2(\mathbb C\setminus{\rm cut})=\varnothing\).
* \(\psi_1\): the unique preimage of \(z\) is
  \(w=c+(\omega^2z)^{3/2}\). On \(D(\bar c,r)\) the branch is holomorphic (its cut is
  the ray at \(300^\circ\), far from the disk), and
  \[
    |w|\ge|w_0|-\tfrac32(3+r)^{1/2}r,\qquad w_0=c-3\sqrt3\,i,\ |w_0|=7.937.
  \]
  For \(r\le1.4\) this is \(\ge3.53>R_{\rm esc}\). Hence
  \(D(\bar c,r)\cap\psi_1(K)=\varnothing\).

So (2.1) holds for \(R_*\ge1.4/\rho=3.64\). The certificate only uses
\(R=b/\rho=1.56\).

### 2.3 The collision involution and the resonance

Define
\[
  \tau=\psi_2^{-1}\circ\sigma\circ\psi_2,\qquad
  S=\varphi\circ\tau\circ\varphi^{-1}.
\]
Then \(\tau(\bar c)=\bar c\), \(\tau'(\bar c)=-1\), and \(\tau\) is an involution;
\(S(0)=0\), \(S'(0)=-1\). Numerically (70 digits):
\[
  \tau(\bar c)-\bar c=1.19\times10^{-80},\qquad
  \tau'(\bar c)=-1+0i,\qquad
  \tau\circ\tau=\mathrm{id}\ \text{to}\ 1.7\times10^{-80}.
\]
The Taylor series of \(S\) at \(0\) begins
\[
  S(z)=-z+(0.0256410256+0.0246730884)\,z^2
        +(-0.0000487-0.0012653i)\,z^3+\cdots,
\]
and \(S\circ S=\mathrm{id}\) to \(2\times10^{-73}\) in the coefficient norm.

**Resonance.** The spiral rotation of \(B\) is \(e^{-i\pi/6}\), and
\[
  -1=e^{i\pi}=\bigl(e^{-i\pi/6}\bigr)^{-6},\qquad
  -\mu^6=\rho^6=0.0032515368592186 .
\]
The reflection is exactly six spiral steps *plus a homothety of ratio
\(\rho^6\)*: in the ideal model
\[
  -B\cap D(0,r)=\rho^6\bigl(B\cap D(0,r/\rho^6)\bigr).
\]
This is why the reflection is not transverse, and why the correct reduction is to
a *single* fundamental annulus rather than to a generic transversality statement.

### 2.4 The M2 reduction theorem

> **Theorem 2.1 (annulus reduction).** Let \(B\subset\mathbb C\) be compact,
> \(0\in B\), \(0<|\mu|=\rho<1\), and suppose
> \[
>   B\cap D(0,\rho R)=\mu(B\cap D(0,R))\qquad(0<R\le R_*).
> \]
> Let \(S\) be holomorphic on \(D(0,R_*)\) with \(S(0)=0\), \(S'(0)=-1\). Let
> \(A=[a,b]\) satisfy \(b/a\ge1/\rho\) and, with
> \[
>   \delta:=\operatorname{dist}(B\cap A,-B),\qquad
>   \eta:=\sup_{z\in A}|S(z)+z|,
> \]
> the condition \(b+\eta\le\rho R_*\). If \(\eta<\delta\), then
> \[
>   B\cap S(B)=\{0\}\quad\text{in }D(0,a).
> \]

*Proof.* Let \(z\in B\cap S(B)\) with \(0<|z|\le a\), and put \(z_j=\mu^{-j}z\),
\(S_j=\mu^{-j}S\mu^{j}\). We prove by induction that
\(z_j\in B\) and \(S_j(z_j)\in B\) as long as \(|z_j|\le b+\eta\le\rho R_*\).

Base: \(z_0=z\in B\), \(S_0(z_0)=S(z)\in B\).

Step: \(|z_j|\le b\) (for \(j\ge1\)) and \(|S_j(z_j)|\le|z_j|+\eta\le b+\eta\le\rho R_*\).
By (2.1) with \(R=|z_j|/\rho\le R_*\), \(z_j\in B\cap D(0,\rho R)=\mu(B\cap D(0,R))\),
so \(z_j=\mu w\) with \(w\in B\), i.e. \(z_{j+1}=w\in B\). Likewise
\(S_j(z_j)=\mu u\) with \(u\in B\), and
\[
  S_{j+1}(z_{j+1})=\mu^{-1}S_j(\mu z_{j+1})=\mu^{-1}S_j(z_j)=u\in B.
\]
The moduli \(|z_j|=|z|/\rho^j\) grow by \(1/\rho>1\), so there is a first \(j\) with
\(|z_j|\in[a,a/\rho]\subset A\). At that \(j\), \(z_j\in B\cap A\) and
\[
  \operatorname{dist}(z_j,-B)\le|z_j+S_j(z_j)|\le\eta<\delta,
\]
because \(-S_j(z_j)\in-B\). This contradicts the definition of \(\delta\). \(\square\)

**Remark.** \(S\) need not be an involution. The only structural inputs are
\(S(0)=0\), \(S'(0)=-1\), and the contraction \(S_j+\mathrm{id}=O(\rho^j z^2)\).

### 2.5 The certificate

Parameters: \(a=0.2\), \(b=0.6\) (\(b/a=3.0>1/\rho=2.598076\)), \(h=0.002\),
plane cover disk \(|w-\bar c|\le0.95\), B-cover by images of the grid balls.

| quantity | value | how |
|---|---|---|
| \(\rho\) | \(0.3849001794597505\) | \(\mu=2/(3\sqrt3)e^{-i\pi/6}\) |
| \(1/\rho\) | \(2.598076211353316\) | |
| \(\rho^6\) | \(3.251536859218615\times10^{-3}\) | \(-\mu^6\) |
| grid cells tested / kept (coarse Arb) | \(710\,909\) / \(60\,209\) | Arb escape test, \(h=0.002\) |
| refined kept cells | \(42\,468\) | 17\,741 coarse-kept cells certified by subdivision |
| \(\sup\lvert\varphi'\rvert\), \(\lvert x\rvert\le0.96\) | \(\le1.101235\) | Arb triangle bound + Cauchy tail |
| B-cover radius \(r_B\) | \(\le1.55738\times10^{-3}\) | \(1.101235\cdot h/\sqrt2+\) tail |
| \(\delta=\operatorname{dist}(B\cap A,-B)\) | \(\ge0.153851\) | pairwise Arb ball separation |
| \(\eta=\sup_A\lvert S+\mathrm{id}\rvert\) | \(\le0.013091890\) | Arb series: \(\sum_{n\ge2}\lvert s_n\rvert0.6^n\) + tail |
| margin \(\delta-\eta\) | \(\ge0.140759\) | |
| \(b+\eta\) | \(0.613091890\) | \(\le\rho R_*=1.385641\) (\(R_*\ge3.60\)) |
| **M2 radius** | \(r_0^{\rm M2}=0.075752\) | uniform bound, see §2.6 and §5.5 |

The refined Arb gap is attained at \(|z|=0.1986598\), \(z'=0.0494600\) (an inner
\(B\)-point), and is \(0.153851\) after subtracting \(2r_B\). On the exact legacy
kept set the same Arb pipeline gives \(\delta=0.1555095\), within \(2.6\times
10^{-6}\) of the legacy \(0.1555121\); the difference is the slightly larger
Lipschitz constant on \(\lvert x\rvert\le0.96\). The 899 additional kept cells
of the refined set give the smaller, safer value quoted above. The triangle
bound \(\sum_{n\ge2}|s_n|0.6^n=0.013091890\) is Arb-evaluated; the Cauchy tail
beyond 140 terms is \(<3.3\times10^{-31}\) (§5.5).

### 2.6 Translation back to the plane

\(\varphi^{-1}(D(0,0.2))\supset D(\bar c,0.198119)\) because
\[
  |\varphi(x)-x|\le\sum_{n\ge2}|q_n|\,0.2^n=0.00188075
\]
on \(|x|\le0.2\). The image of that disk under \(\psi_2\) contains a disk about \(c\)
of radius
\[
  r_0^{\rm M2}\ge 0.0757523432 ,
\]
by the uniform binomial bound of §5.5.4,
\[
  |\psi_2(\bar c+x)-c|
  =3\bigl|(1+x/d)^{2/3}-1\bigr|
  \ge 2|y|-\tfrac13\frac{|y|^2}{1-|y|},
  \qquad y=x/d,
\]
on \(|x|=0.198119\) (the legacy sampled value is \(0.0757795854\)). Hence
Theorem 2.1 gives
\[
  K\cap\sigma(K)\cap D(c,0.075752)=\{c\}. \tag{2.2}
\]

---

## 3. M4: the global lens cover

### 3.1 The lens

Proposition 2.2 of `K-COLLISION-LEMMA` gives, for every collision point
\(w\in K\cap\sigma(K)\),
\[
  w\in L=\overline B(0,R_{\rm esc})\cap\overline B(2c,R_{\rm esc}),
  \qquad
  2.526598\le|w|\le3.473402,\quad
  |\arg w+\pi/3|\le30.2647^\circ .
\]
The M4 computation covers the slightly larger set
\[
  2.520\le|w|\le3.480,\qquad |\arg w+\pi/3|\le30.3^\circ,
\]
minus \(D(c,r_0')\) with \(r_0'=0.0755\); cells entirely inside that disk are
skipped, and every point with \(|w-c|\ge0.0755\) lies in a tested cell.

### 3.2 The escape test

For \(w\in K\) at least one forward branch stays in \(B(0,R_{\rm esc})\); the forward
branches of \(z\) are \(c\pm\sqrt{z^3}\). A ball \(Q=B(z_0,r)\) is **excluded** iff
every forward branch of every point of \(Q\) leaves \(B(0,R_{\rm esc})\) within
\(N\) steps.

Implementation (`esc2.py`): track a frontier of pairs (point \(z_n\), derivative
bound \(D_n\)), starting at \((z_0,1)\). The image of \(Q\) under the branch
composition is contained in \(B(z_n,rD_n)\), where
\[
  D_{n+1}=D_n\cdot\tfrac32\sqrt{|z_n|+rD_n}\cdot(1+2\times10^{-7}),
\]
provided the intermediate balls avoid \(0\) (checked; otherwise the branch is kept
unresolved, which is conservative). The two branches are \(c\pm\sqrt{z_n^3}\); the
square-root cut is harmless because the two signs cover both sheets and the
mean-value bound matches the square-root Lipschitz bound. A branch is pruned when
\(|z_n|-rD_n>R_{\rm esc}\).

* Validity: on \(300\) random backward-tree points at radius \(r=10^{-4}\),
  \(400\) at \(r=10^{-3}\) and \(400\) at \(r=3.6\times10^{-3}\), the test excluded
  **zero** true \(K\)-points.
* Sharpness: the minimum escape margin over all excluded cells is
  \(5.1\times10^{-7}\) (M2 cover) and \(4.3\times10^{-6}\) (M4 cover); the
  floating-point orbit error is \(\sim10^{-10}\), far below these margins. The
  \(12\) (M2) and \(8\) (M4) cells with margin \(<10^{-5}\) were re-run at 50 digits
  with a \(10^{-40}\) guard (`recheck_mp.py`): all \(20\) were confirmed.
* Coverage: every sampled tree point lies within \(r_c\) of a kept cell
  (max distances \(0.001402<r_c=0.001414\) for M2 and
  \(0.003471<r_c=0.003536\) for M4).

The Arb replacement of this test, including the audit of the \(R_{\rm esc}\)
threshold (the legacy value \(3.4734020218\) is \(3.6\times10^{-11}\) *below*
the root), is in §5.5. Every decision quoted in §3.3 and §4 below is an Arb
decision from that run.

### 3.3 The certificate

Grid step \(h=0.005\), ball radius \(r_c=0.0035355\). Results:

| quantity | coarse Arb | refined Arb | legacy double |
|---|---|---|---|
| lens cells tested | \(123\,685\) | \(123\,685\) | \(122\,361\) |
| excluded | \(111\,995\) | \(115\,326\) | \(114\,232\) |
| kept (cover of \(K\)) | \(11\,690\) | \(8\,359\) | \(8\,129\) |
| \(\delta_\sigma=\min(\lvert2c-z_i-z_j\rvert-2r_c)\) | \(0.092936\) | \(0.098109\) | \(0.102935\) |

The refined minimum is attained at \(|w-c|=0.07347\), \(|w'-c|=0.07915\), i.e.
right at the M2/M4 interface. The \(h=0.003\) legacy grid gave \(\delta_\sigma=
0.103932\); the \(h=0.005\) and \(h=0.003\) double grids agree to \(10^{-3}\),
and the Arb run confirms the sign with a large margin.

**Soundness.** If \(z\in K\cap L\setminus D(c,r_0')\) and \(\sigma(z)\in K\), then both
\(z\) and \(\sigma(z)\) lie in covered cells (the second because
\(\sigma(z)\in L\) and \(\sigma(z)\notin D(c,0.075752)\supset D(c,r_0')\), as argued
in §4), so the pairwise check would produce
\(|2c-z_i-z_j|\le r_i+r_j\), contradicting \(\delta_\sigma>0\).

---

## 4. Assembly: proof of the lemma

> **Theorem 4.1.** \(K_{c_M}\cap(2c_M-K_{c_M})=\{c_M\}\).

*Proof.* Let \(w\in K\cap\sigma(K)\), \(w\ne c\). By Proposition 2.2,
\(w\in L\). Two cases.

* \(w\in D(c,r_0')\) with \(r_0'=0.0755<0.075752\): then
  \(w\in K\cap\sigma(K)\cap D(c,0.075752)=\{c\}\) by (2.2), contradiction.

* \(w\notin D(c,r_0')\). Since \(w\ne c\), (2.2) gives \(\sigma(w)\ne c\) and
  \(\sigma(w)\notin D(c,0.075752)\supset D(c,r_0')\). Also
  \(|\sigma(w)|=|2c-w|\le R_{\rm esc}\) and \(|w|\le R_{\rm esc}\), so
  \(\sigma(w)\in L\). M4 covers both points and certifies
  \(\sigma\)-separation with gap \(0.098109>0\), contradiction.

Hence no \(w\ne c\) exists, and \(c\in K\cap\sigma(K)\) because \(0\in K\) and
\(c\in f(0)\). \(\square\)

The overlap is \(r_0=0.0755\): M2 alone controls \(|w-c|<0.075752\), M4 alone
controls the lens outside \(D(c,0.0755-r_c)=D(c,0.07196)\). The two regions overlap
on the annulus \(0.07196\le|w-c|\le0.075752\), so there is no gap between them
(width \(2.5\times10^{-4}\)).

---

## 5. Verdict, residual gap, and what would make it formal

**Verdict: PROVED, computer-assisted.** The mathematical reduction is
unconditional; the two finite certificates are reproducible, and the escape
test — the only non-Arb input of the earlier draft — has now been rerun in
`flint.arb`/`acb` ball arithmetic (§5.5). The certified margins are
\(\delta-\eta\ge0.140759\) for M2 and \(\delta_\sigma\ge0.098109\) for M4.

The escape test is **no longer a residual gap**. Every excluded cell has a
ball certificate (coarse Arb bound or certified subdivision), every
non-excluded cell is a sound cover element, and there are zero uncertified
decisions. The audit found one formal defect in the legacy threshold:
`esc2.RESC = 3.4734020218` is \(3.6\times10^{-11}\) *below* the escape root
\(3.473402021835858\), since \(g(3.4734020218)=-6.44\times10^{-11}<0\). The
actual escape margins (\(5.1\times10^{-7}\) and \(4.3\times10^{-6}\)) exceed
this gap, so no legacy decision changes, but the threshold as coded did not
satisfy the escape inequality. The Arb run uses \(R=3.4735\) and certifies
\(g(R)=1.759\times10^{-4}>0\).

Two smaller items:

1. **\(R_*\)** is bounded below by \(3.64\) in §2.2 with \(r\le1.4\); the certificate
   only uses \(b/\rho=1.56\). The bound is analytic, not numerical.
2. **The Kœnigs and \(S\) series** are now Arb-evaluated (140 terms, 160 bits)
   with Cauchy tails derived from the quadratic contraction bound on
   \(\lvert x\rvert\le2\): the \(\varphi\) tail at \(0.96\) is \(1.1\times10^{-44}\),
   the \(\eta\) tail at \(0.6\) is \(3.2\times10^{-31}\). No numerical tail
   estimate remains.
3. **\(r_0^{\rm M2}\ge0.0757523432\)** is a uniform binomial bound, not a sampled
   minimum; the margin to the \(0.0755\) used in M4 is \(2.5\times10^{-4}\).

### 5.5 Formal Arb verification

**Verdict: FORMAL (finite certificate).** Every escape decision used by the M2
and M4 certificates was rerun in Arb/acb ball arithmetic. There are zero
uncertified decisions: each cell is either *excluded* by a ball-certified
escape computation or *kept* as a cover element (keeping is one-sided and
always sound). The constants \(\delta,\eta,\delta_\sigma,r_0\) were re-derived
from the Arb decisions. The analytic reductions of §2–§4 (Theorem 2.1,
Proposition 2.2, the self-similarity radius) are human proofs and are not part
of the finite computation.

#### 5.5.1 The criterion

Let \(R>0\) satisfy \(R^{3/2}-R-3>0\). If \(\lvert z\rvert>R\), then every
forward branch \(w=c\pm z^{3/2}\) satisfies
\[
  \lvert w\rvert\ge\lvert z\rvert^{3/2}-3>\lvert z\rvert>R,
\]
so the modulus strictly increases and the orbit never returns to \(B(0,R)\).
Hence \(K\subset\overline B(0,R)\) for every such \(R\); the Arb run uses
\(R=3.4735\), where \(R^{3/2}-R-3=1.759\times10^{-4}>0\).

A ball \(Q=B(z_0,\rho)\) is **excluded** if every forward branch of every point
of \(Q\) leaves \(B(0,R)\) within \(N\) steps. The certificate maintains a
frontier of disks \(B(z_j,\rho_j)\) covering the images of the surviving branch
compositions. At each step:

1. If \(\lvert z_j\rvert-\rho_j>R\), the disk lies outside the escape disk and
   is pruned.
2. Otherwise \(u=z_j^3\) is enclosed by
   \(B\bigl(z_j^3,\,3(\lvert z_j\rvert+\rho_j)^2\rho_j\bigr)\). If this ball
   can contain \(0\), the branch is not pruned (the cell is kept).
3. Otherwise both branches \(c\pm\sqrt u\) are enclosed by disks of radius
   \(\rho_u/(2\sqrt{\min\lvert u\rvert})\).

If the frontier empties, the cell is excluded; if not, it is kept. The kept
cells cover \(K\) in the region: a point of \(K\) can never lie in an excluded
cell, because its bounded forward branch would keep the corresponding frontier
disk alive at every level.

#### 5.5.2 Where the double/guard entered

The legacy implementation `esc2.py` tracks a double point \(z_n\) and a
derivative bound \(D_n\),
\[
  D_{n+1}=D_n\,\tfrac32\sqrt{\lvert z_n\rvert+rD_n}\,(1+2\cdot10^{-7}).
\]
The point \(z_n\) is an IEEE double, not an enclosure, and the
\(2\cdot10^{-7}\) guard multiplies \(D_n\) only, not the point error. The audit
found minimum escape margins \(5.1\times10^{-7}\) (M2) and
\(4.3\times10^{-6}\) (M4), so the decisions are stable by three orders of
magnitude, but they are not ball-certified. The threshold defect is described
in §5. The cball test `esc.py` (1e-13 relative guard) returns "not excluded"
whenever a ball contains \(0\), the frontier exceeds 5000, or the depth reaches
60; on a documented 200-cell sample it was inconclusive on 6 cells, all resolved
in §5.5.5.

#### 5.5.3 The Arb run

`arb_common.py` uses `ctx.prec = 160` bits. \(c_M\), \(\bar c_M\), \(\mu\),
\(R_{\rm esc}\) are Arb balls; \(R_{\rm esc}\) is bracketed by
\(3.47340202183585\) and \(3.47340202183587\) (sign change of \(g\)). The
routine `escape_disk` propagates (acb centre, arb scalar radius) disks with the
mean-value bounds above; both signs are expanded; there is no double-precision
fallback.

| | M2 | M4 |
|---|---|---|
| grid step \(h\) | 0.002 | 0.005 |
| ball radius \(r_c\) | \(h/\sqrt2\) | \(h/\sqrt2\) |
| region | \(B(\bar c,0.95)\) | \(2.520\le\lvert w\rvert\le3.480\), \(\lvert\arg w+\pi/3\rvert\le30.3^\circ\), \(\lvert w-c\rvert\ge0.0755\) |
| cells tested | 710\,909 | 123\,685 |
| excluded, coarse Arb | 650\,700 | 111\,995 |
| kept, coarse | 60\,209 | 11\,690 |
| inconclusive (no status) | 0 | 0 |
| cells skipped inside \(D(c,0.0755)\) | — | 645 |
| extra cells refined | 18\,640 | 3\,513 |
| refined-excluded, depth \(\le3\) | 17\,741 | 3\,331 |
| final kept | 42\,468 | 8\,359 |

All coarse kept cells have reason `frontier` (maxdepth 40); there are no
`critical` or `maxfront` outcomes. The exclusion depths are 1–9 (M2) and 1–7
(M4).

The **two-stage refinement** subdivides a parent disk into 7 disks of radius
\(r_c/2\) with satellite centres at distance \((\sqrt3/2)r_c\); the covering
radius of the hexagonal patch is \(r_c/2\), so the union contains the parent
disk. If all 7 sub-disks are certified to escape, the parent is certified to
escape. At depth \(\le3\): M2 10\,334 cells at depth 1, 5\,734 at depth 2,
1\,673 at depth 3; M4 1\,921, 1\,072, 338. The remaining 899 (M2) and 182 (M4)
extra cells are kept; they are included in the final cover and in
\(\delta,\delta_\sigma\).

The coarse run alone already suffices: \(\delta=0.153248\),
\(\delta_\sigma=0.092936\). The refined run is used for the final constants
because it is closer to the legacy values: \(\delta=0.153851\),
\(\delta_\sigma=0.098109\).

#### 5.5.4 Re-derived constants

`recompute_refined.py` maps the 42\,468 (M2) refined kept cells through the Arb
Kœnigs series and computes \(\delta\) by rigorous ball distances; `arb_m2.py`
computes \(\eta\) by the triangle bound and \(r_0\) by a uniform binomial
bound.

| quantity | Arb value | how |
|---|---|---|
| \(\rho\) | \(0.3849001794597505\) | \(\mu=2/(3\sqrt3)e^{-i\pi/6}\) |
| \(1/\rho\) | \(2.598076211353316\) | |
| \(\delta\) | \(\ge0.1538508336\) | refined cover, Arb pair distances |
| \(\eta\) | \(\le0.01309189024\) | Arb \(S\)-series, 140 terms + Cauchy tail |
| \(\delta-\eta\) | \(\ge0.1407589434\) | |
| \(r_0^{\rm M2}\) | \(\ge0.0757523432\) | uniform binomial bound |
| \(\delta_\sigma\) | \(\ge0.0981090268\) | refined lens cover, Arb pair distances |
| \(\delta_\sigma\) (legacy set) | \(\ge0.1029349687\) | 8\,177-cell double kept set |
| \(b+\eta\) | \(0.6130918902\) | \(\le\rho R_*=1.3856406461\) |
| \(r_0'\) | \(0.0755\) | M4 inner disk |
| overlap | \(0.0755<0.0757523432\) | width \(2.5234\times10^{-4}\) |

On the exact legacy kept set (41\,569 M2 cells), the same Arb pipeline gives
\(\delta=0.1555094986\), within \(2.6\times10^{-6}\) of the legacy
\(0.1555121113\); the difference is the slightly larger Lipschitz constant
\(L_\phi=1.101235\) on \(\lvert x\rvert\le0.96\) versus \(1.100312\) on
\(\lvert x\rvert\le0.95\). (This is reproduced by `legacy_sets.py` followed by
`recompute_refined.py m2_kept_ij_legacy.npy arb_m2_legacy_set.json
m4_kept_ij_legacy.npy arb_m4_legacy_set.json`; see
`arb_m2_legacy_set.json`.) The refined set has 899 additional kept cells and
gives the smaller, safer value \(0.1538508336\). For M4, the 8\,177-cell double
kept set (the original 8\,129-cell pad gives the same minimum) gives
\(\delta_\sigma=0.1029349687\), matching the legacy value to 15 digits; the
refined 8\,359-cell set gives \(0.0981090268\).

The final inequalities are unchanged:
\[
  \eta<\delta,\qquad
  \delta_\sigma>0,\qquad
  b+\eta=0.6130918902\le\rho R_*=1.3856406461,
\]
and the M2/M4 overlap is \(0.0755<0.0757523432\).

**Completeness of the second set.** The cover is of \(K\cap B(\bar c,0.95)\); a
\(B\)-point with \(\lvert z\rvert>0.86\) has preimage \(\lvert x\rvert<0.95\)
(since \(\lvert\varphi(x)\rvert\ge\lvert x\rvert-0.09827\lvert x\rvert^2\)), and
is at distance \(>0.26\) from \(B\cap A\) (whose points have \(\lvert z\rvert\le
0.6\)). Since the computed \(\delta=0.153851<0.26\), the minimum is attained
among the covered pairs, so no uncovered \(B\)-point can lower \(\delta\).

#### 5.5.5 Resolution of the inconclusive cells

A documented 200-cell sample (seed 20261207) reproduces the legacy phenomenon:
6 cells where the cball test returned "not excluded" while the double test
excluded. (The original 8-cell sample was not saved; this fresh sample
reproduces the cball behaviour.) All 6 are kept by the coarse Arb test; 7-way
subdivision resolves all 6, 3 at depth 1 and 3 at depth 2
(`resolve_inconclusive.py`). The 899/182
remaining extra cells are not undecided: they are certifiably kept cover
elements. Their effect on the final constants is explicit: including them
lowers \(\delta\) from \(0.1555095\) to \(0.1538508\) and \(\delta_\sigma\) from
\(0.1029350\) to \(0.0981090\), still leaving margins \(0.140759\) and
\(0.098109\). Depth-4 subdivision resolves about half of the 899; it is not
needed for the inequalities.

#### 5.5.6 Independent checks

`verify_arb.py` recomputes:

* the lens inclusion \(2.5265979782\le\lvert w\rvert\le3.4734020218\),
  \(\lvert\arg w+\pi/3\rvert\le30.2646658^\circ\);
* cover sampling: max distance \(0.0014096\le r_c=0.0014142\) (M2) and
  \(0.0035129\le r_c=0.0035355\) (M4);
* the nearest-neighbour minima by an independent KD-tree pass plus rigorous
  re-evaluation of the 200 most dangerous rows: \(\delta=0.1532484713\)
  (coarse), \(0.1538508336\) (refined); \(\delta_\sigma=0.0929355724\)
  (coarse), \(0.0981090268\) (refined);
* the 7-disk covering radius \(0.49968\le1/2\);
* the double-versus-Arb decision comparison: M2 650\,700 cells excluded by
  both, 18\,640 double-only, 0 Arb-only, 41\,569 kept by both; M4 111\,995
  both, 3\,513 double-only, 0 Arb-only, 8\,177 both. The Arb test is strictly
  more conservative; it never excludes a cell that the double test kept.

The KD-tree is used only to order candidate pairs; every distance that enters
\(\delta\) or \(\delta_\sigma\) is recomputed in Arb. The candidate-radius test
uses a \(10^{-9}\) safety margin, six orders above the \(\sim10^{-15}\) double
rounding error of the midpoint distances.

#### 5.5.7 Commands and runtime

From the repository root:

```
cd _untracked/docs/research/collision/m2m4/arb
bash run_arb.sh
```

Individual pieces and times on the author's machine (python-flint 0.9.0,
Python 3.14.5):

| command | output | time |
|---|---|---|
| `python3 arb_m2.py` | `arb_m2_certificate.json` | 15.1 s |
| `python3 arb_m4.py` | `arb_m4_certificate.json` | 9.3 s |
| `python3 refine.py` | `arb_refine.json` | 49.3 s |
| `python3 recompute_refined.py` | `arb_m2_refined.json`, `arb_m4_refined.json` | 3.4 s |
| `python3 legacy_sets.py` + `recompute_refined.py ...` | `arb_m2_legacy_set.json`, `arb_m4_legacy_set.json` | 3 s |
| `python3 verify_arb.py` | `arb_verify.json` | 7.8 s |
| `python3 resolve_inconclusive.py` | `arb_inconclusive.json` | 0.1 s |

Total \(\approx90\) s. The full transcript is `run_arb.log`; the assembled
summary is `arb_summary.json`.

#### 5.5.8 Verdict and remaining inputs

**FORMAL** for the finite certificate: zero uncertified escape decisions. Every
excluded cell has an Arb ball certificate (coarse bound or subdivision); every
kept cell is a sound cover element; \(\delta,\eta,\delta_\sigma,r_0\) are
Arb/Cauchy re-derived; the final inequalities hold.

Not part of the finite computation, and unchanged by this section: the
analytic reductions (Theorem 2.1, Proposition 2.2, the self-similarity radius
\(R_*\)) are human proofs; the Kœnigs/\(S\) series tails are now Cauchy-bounded
in Arb (no numerical tail estimate remains); the M2/M4 assembly is the argument
of §4. No double-precision fallback remains in any decision.

---

## 6. Hypothesis ledger

| # | Claim | Hypothesis used | Status | Could fail at |
|---|---|---|---|---|
| 1 | \(\psi_2(\bar c)=c\), \(\psi_2\) biholomorphic near \(\bar c\) | \(\psi_2'(\bar c)\ne0\) | PROVED | none |
| 2 | \(K\cap U=\psi_2(K\cap V)\) | \(K=\bigcup_k\psi_k(K)\) | PROVED | none |
| 3 | \(\varphi(\psi_0(w))=\mu\varphi(w)\), \(\mu=(2/(3\sqrt3))e^{-i\pi/6}\) | Kœnigs linearization | PROVED (Siqueira 2025a Thm 4.1) | radius \(R_*\) |
| 4 | \(B\cap D(0,\rho R)=\mu(B\cap D(0,R))\) for \(R\le1.56\) | only \(\psi_0\) reaches \(D(\bar c,0.6)\) | PROVED (§2.2) | avoidance radius \(1.4\ge0.6\) |
| 5 | \(S(0)=0\), \(S'(0)=-1\), \(S\circ S=\mathrm{id}\) | chain rule | PROVED (Arb series, §5.5) | series precision |
| 6 | \(-1=e^{i\pi}=e^{-6i\pi/6}\), \(-\mu^6=\rho^6\) | \(\arg\mu=-\pi/6\) exactly | PROVED | none (exact) |
| 7 | Theorem 2.1: \(\eta<\delta\Rightarrow B\cap S(B)=\{0\}\) | (2.1), \(S(0)=0\), \(S'(0)=-1\) | PROVED | none |
| 8 | \(\delta\ge0.153851\) on \(A=[0.2,0.6]\) | Arb escape cover, Arb \(\varphi\) Lipschitz | CERTIFIED (Arb balls, §5.5) | escape test decision |
| 9 | \(\eta\le0.013091890\) on \(A\) | Arb \(S\)-series, triangle/Cauchy bounds | CERTIFIED (Arb, §5.5) | coefficient precision |
| 10 | \(r_0^{\rm M2}\ge0.075752\) | \(\lvert\varphi-x\rvert\le0.00188\) on \(\lvert x\rvert\le0.2\) | CERTIFIED (uniform bound, §5.5) | none |
| 11 | \(K\cap\sigma(K)\subset L\) | \(R_{\rm esc}\) escape theorem | PROVED (Prop. 2.2) | \(R_{\rm esc}\) value |
| 12 | M4 cover: 111\,995/123\,685 excluded coarse, 3\,331 more by subdivision | Arb escape test | CERTIFIED (Arb balls, §5.5) | escape test decision |
| 13 | \(\delta_\sigma\ge0.098109\) | pairwise Arb separation of kept covers | CERTIFIED (Arb balls, §5.5) | cover completeness |
| 14 | Theorem 4.1 | 8, 9, 10, 11, 12, 13 | PROVED | none beyond 8/12 |
| 15 | \(K\) is a dendrite | — | OPEN | not used |
| 16 | \(s_2=0.0256410256+0.0246730884i\) | series recursion | CERTIFIED (Arb, §5.5) | none |

---

## 7. Proof audit

### 7.1 Proves-too-much test

The lemma is **false** at \(c=0\) (\(K_0=\overline{\mathbb D}\), so
\(K_0\cap(-K_0)=\overline{\mathbb D}\)) and at \(c=-1/5\) (\(K\) has interior,
corpus D06/D12). Any proof must use the specific Misiurewicz structure at \(c_M\).
Where the present proof uses it:

* **\(J=K\)** (Siqueira 2025b Thm 7.3) enters through the M4 escape test: \(K\) is
  exactly the set of points whose forward branches stay bounded, so the escape
  cover is a cover of \(K\). At \(c=-1/5\) the M2 resonance
  \(\arg\mu=-\pi/6\) fails and the reduction to one annulus does not apply; the M4
  check would also fail because \(K\cap\sigma(K)\) is large. The proof would
  correctly return a negative result, not a false positive.
* **\(\arg\mu=-\pi/6\) exactly** enters through the resonance
  \(-\mu^6=\rho^6\), which makes the reflection a homothety of ratio \(\rho^6\) and
  turns the local problem into a single fundamental annulus. At a generic
  parameter \(\arg\mu\ne-\pi/6\), the reflection is not resonant and the reduction
  to one annulus does not hold; the M2 theorem would need the infinite family
  \(S_m\) with no limiting \(-id\).
* **Repelling fixed point with a linearizable branch** enters through \(\varphi\)
  and (2.1). At \(c=0\) the postcritical point \(0\) is the critical point, not a
  repelling fixed point, so there is no such chart.

A proof that only used \(K=\bigcup\psi_k(K)\), \(\mu_3\)-invariance, connectedness,
or the dendrite property would prove too much; this one uses the exact multiplier
and the exact conjugacy at the Misiurewicz parameter.

### 7.2 Specialize test

At \(c_M\):

* the tree reflection ratio in the plane is \(0.7873\) (depth 13, \(94\,451\)
  points near \(\bar c\)), matching the report's \(0.79\);
* in the Koenigs chart the \(-id\) ratio is \(0.7878\) at every scale from
  \(10^{-3}\) to \(1\), confirming that the annulus gap is scale-independent;
* the M4 restricted tree gap (outside \(D(c,0.072)\), depth 15) is \(0.1124\),
  consistent with the certified \(0.098109\) (and the legacy \(0.102935\));
* the escape test never excludes a tree point (0/1100 sampled);
* no collision was found at any scale.

No contradiction with `K-COLLISION-LEMMA` or `TILING-CHECK` appears. In particular
the resonance \(-1=e^{-6i\pi/6}\) is the mechanism anticipated in §2.6 of the
collision report; the tiling failure of `TILING-CHECK` is irrelevant here because
M2 works on \(K\), not on a neighbourhood of \(c\).

### 7.3 What this does **not** prove

* It does not prove \(K\) is a dendrite, nor any of the equivalent statements in
  §1 of `K-COLLISION-LEMMA` beyond the lemma itself (they are equivalent, so they
  follow, but no independent proof is given).
* It does not give a human-readable closed-form proof; the two finite certificates
  are computer-assisted.
* It does not address the dimension statements or the McMullen-type equality.

---

## 8. Reproduction

All commands from the repository root:

```
cd _untracked/docs/research/collision/m2m4
bash run_all.sh
```

Individual pieces:

| command | output | precision |
|---|---|---|
| `python3 series.py` | \(\varphi\), \(S\) series; \(S\circ S\) residual | mpmath 70 digits |
| `python3 structure.py` | \(\operatorname{dist}(\bar c,\psi_k(K))\), \(\max\lvert\varphi'\rvert\), \(\sup\lvert S+\mathrm{id}\rvert\) | 60 digits, depth-16 tree |
| `python3 m2_certify.py` | `m2_certificate.json`: \(\delta,\eta,r_B,r_0\) | 70 digits; escape test double + guard |
| `python3 m4_certify.py` | `m4_certificate.json`: \(\delta_\sigma\) | double + guard |
| `python3 verify.py` | escape soundness, \(\varphi\) consistency, tree gaps | 60 digits |
| `python3 audit.py` | rigorous triangle bounds, \(10^{-70}\) checks | 60 digits |
| `python3 audit_margins.py` | min escape margins | double |
| `python3 recheck_mp.py` | 50-digit re-check of the worst margins | mpmath 50 digits |
| `python3 verify_final.py` | coverage radii, constants | double |

Runtime: about \(3\) minutes total on the author's machine (M2 certificate \(17\) s,
M4 \(7\) s, depth-16 tree \(11\) s, tree coverage checks \(80\) s).

**Arb verification (final certificate).** The escape test and the constants are
re-derived in ball arithmetic by:

```
cd _untracked/docs/research/collision/m2m4/arb
bash run_arb.sh
```

| command | output | precision / time |
|---|---|---|
| `python3 arb_m2.py` | `arb_m2_certificate.json` | Arb 160 bits, 15 s |
| `python3 arb_m4.py` | `arb_m4_certificate.json` | Arb 160 bits, 9 s |
| `python3 refine.py` | `arb_refine.json` | Arb subdivision, 49 s |
| `python3 recompute_refined.py` | `arb_m2_refined.json`, `arb_m4_refined.json` | Arb 160 bits, 3 s |
| `python3 legacy_sets.py` | legacy double kept sets (index arrays) | 2 s |
| `python3 recompute_refined.py m2_kept_ij_legacy.npy arb_m2_legacy_set.json m4_kept_ij_legacy.npy arb_m4_legacy_set.json` | legacy-set constants | Arb 160 bits, 3 s |
| `python3 verify_arb.py` | `arb_verify.json` | independent checks, 8 s |
| `python3 resolve_inconclusive.py` | `arb_inconclusive.json` | sample resolution, 0.1 s |

The full transcript is `arb/run_arb.log`; the assembled summary is
`arb/arb_summary.json`. See §5.5 for the criterion, counts, and verdict.

**Certified numbers** (all in the JSON files):

```
m2_certificate.json                      (legacy double cross-check)
  a=0.2  b=0.6  h=0.002  rmax=0.95
  kept=41569  tested=710909
  Lphi=1.1003115551836717  rcB=0.0015560755241765807
  delta=0.15551211128681927  eta=0.013091707670339417
  rho=0.3849001794597505  r0=0.07698003589195011  (rho*a, the scaling radius)
  r0_plane=0.07577958535259548                  (the actual plane radius)

m4_certificate.json                      (legacy double cross-check)
  h=0.005  r0=0.0755  kept=8129  tested=122361
  delta=0.10293496874111094

arb_m2_certificate.json                  (coarse Arb)
  tested=710909  excluded=650700  kept=60209
  delta=0.15324847130107663  eta=0.013091890238062625
  r0_plane=0.07575234321231503

arb_m2_refined.json                      (refined Arb, final)
  kept=42468  delta=0.15385083360873406
  delta_minus_eta=0.14075894337067143
  r0_plane=0.07575234321231503

arb_m4_certificate.json                  (coarse Arb)
  tested=123685  excluded=111995  kept=11690
  delta_sigma=0.09293557235814904

arb_m4_refined.json                      (refined Arb, final)
  kept=8359  delta_sigma=0.09810902681236026

arb_m2_legacy_set.json                   (exact legacy kept set, Arb distances)
  kept=41569  delta=0.15550949860392833

arb_m4_legacy_set.json
  kept=8177  delta_sigma=0.10293496874111084
```

---

## 9. File map

| file | role |
|---|---|
| `series.py` | power-series engine; \(\varphi\), \(\tau\), \(S\); checks |
| `structure.py` | tree distances, \(\max\lvert\varphi'\rvert\), \(\sup\lvert S+\mathrm{id}\rvert\), resonance |
| `esc2.py` | escape test (point orbit + derivative bound, guarded) |
| `cball.py`, `esc.py` | ball-arithmetic escape test (conservative cross-check) |
| `m2_certify.py` | M2 cover + annulus gap certificate |
| `m4_certify.py` | M4 lens cover + reflection certificate |
| `verify.py`, `audit.py`, `verify_final.py`, `audit_margins.py`, `recheck_mp.py` | independent checks |
| `explore.py` | early exploration (Kœnigs iteration, \(\tau\), \(S_n\)) |
| `m2_tree.py`, `m2_grid.py`, `m2_check.py`, `radii.py` | exploratory tree/grid diagnostics |
| `m2_certificate.json`, `m4_certificate.json` | legacy certified numbers |
| `B_cover.npy`, `cells.npy`, `m4_cells.npy` | covers (data) |
| `arb/arb_common.py` | Arb/acb escape engine and series; 160-bit balls |
| `arb/arb_m2.py`, `arb/arb_m4.py` | coarse Arb covers and constants |
| `arb/refine.py`, `arb/recompute_refined.py` | two-stage subdivision; refined constants |
| `arb/legacy_sets.py` | regenerate the legacy double kept sets for the cross-check |
| `arb/verify_arb.py`, `arb/resolve_inconclusive.py` | independent checks; sample resolution |
| `arb/arb_*.json`, `arb/run_arb.log`, `arb/arb_summary.json` | Arb certificates, transcript, summary |

---

## 10. One-paragraph summary

The collision lemma at \(c_M\) is proved. Near the repelling fixed point \(\bar c_M\)
the Kœnigs coordinate \(\varphi\) turns \(K\) into an exactly \(\mu\)-self-similar
compact set \(B\), \(\mu=(2/(3\sqrt3))e^{-i\pi/6}\), and the collision involution
into \(S=\varphi\tau\varphi^{-1}\) with \(S(0)=0\), \(S'(0)=-1\). Since
\(-1=e^{i\pi}=e^{-6i\pi/6}\) is six spiral steps and \(-\mu^6=\rho^6\), a collision
at scale \(s\) reproduces one at scale \(s/\rho\), so it suffices to check one
fundamental annulus. On \(A=[0.2,0.6]\) an Arb-certified escape cover of \(K\)
mapped through \(\varphi\) gives \(\operatorname{dist}(B\cap A,-B)\ge0.153851\),
while the nonlinearity of \(S\) on \(A\) is at most \(0.013092\); a scaling
induction then excludes all local collisions inside \(|w-c|<0.075752\). Outside
that disk, the a priori lens is covered by \(123\,685\) grid balls; the Arb
escape test excludes all but \(8\,359\) (after certified subdivision), whose
reflections are pairwise separated with gap \(0.098109\). The two regions
overlap at \(r_0=0.0755\), so \(K_{c_M}\cap(2c_M-K_{c_M})=\{c_M\}\). Every
escape decision is Arb-certified; see §5.5.
