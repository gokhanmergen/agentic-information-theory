---
problem: multiple-descriptions-general
date: 2026-12-01
attempter: claude-opus-5-5
model: claude-opus-5-5
type: new-bound
status: unverified
---

## Summary

The test case is the binary symmetric source (BSS) with Hamming distortion and central
distortion $D_0=0$. For symmetric side distortion $D \in \big(\tfrac{2-\sqrt2}{4}, D^*\big)$,
with $D^* = \tfrac{\sqrt2-1}{2}$, every converse I could locate and evaluate gives only
$R \ge 1/2$. The Zhang–Berger (ZB) inner bound gives $R_{ZB}(D) > 1/2$ on this interval.
This attempt proves an explicit quantitative outer bound by a binary-specific version of
Ahlswede's wringing argument:
$$D_1 + D_2 \;\ge\; \sqrt2 - 1 - 2\sqrt{2\ln 2}\;\sigma^{1/4},\qquad
\sigma = \big(R_1 + R_2 - 1 + h(D_0)\big)_+ .$$
In the symmetric case with $D_0 = 0$ this reads $R \ge \tfrac12 + \tfrac{(D^*-D)^4}{8\ln^2 2}$.
The bound is positive but very small. On that interval it is the first explicit bound we
know of that is strictly above $1/2$. It is far below ZB: near $D^*$, ZB has
$2R-1 \approx 16.8\,(D^*-D)^2$, while the bound gives order $(D^*-D)^4$. Whether ZB is
tight for the BSS remains open. The problem now has a concrete gap between exponent 2 and
exponent 4.

## Approach

1. **Literature.** I pinned down which binary results are proved:
   - The **no-excess-sum-rate** case is solved. Ahlswede 1985 proved this with wringing.
     For the binary symmetric case with $R_1+R_2 = 1-h(d_0)$, Zhang–Berger 1987 give the
     threshold $d_1 \ge \frac{\sqrt2-1}{2} + (2-\sqrt2)d_0$, as quoted in Song–Shao–Chen 2014,
     §III-B. At $D_0=0$ this is Berger–Zhang 1983's $D^* = \frac{\sqrt2-1}{2}$.
   - **Excess-rate outer bounds** that I could evaluate:
     - the trivial bounds $R_i \ge 1-h(D_i)$ and $R_1+R_2 \ge 1-h(D_0)$;
     - the Ozarow-type remote-source bound, generalized and evaluated for the binary
       Hamming case by Song–Shao–Chen (IEEE-IT 60(12), 2014, Thm. 5 / Cor. 6–7). They
       prove that BSC remote sources and BSC test channels form a saddle point, so no
       other remote channel improves this bound.
2. **Where the gap sits.** At $D_0=0$ with symmetric $D$, the remote-source bound beats
   $2R \ge 1$ **only** for $D < \frac{2-\sqrt2}{4}$ (Claim 4). On the remaining interval
   up to $D^*$, the no-excess result says only that $R>1/2$, with no quantitative bound.
3. **Wringing.** Ahlswede's no-excess proof is a wringing argument. For the BSS the
   no-excess threshold has a two-line explanation. With $D_0=0$, side reconstructions
   that are exactly independent force $D_1+D_2 \ge \sqrt2-1$. This is a transport
   statement about binary variables and needs no rate constraint (Claim 2). Wringing
   turns a small excess $I(M_1;M_2) \le n\sigma$ into approximate per-letter independence,
   at a controlled price. Pinsker's inequality then makes each step quantitative.

## Claims

Setting for every claim:
- $X \sim \mathrm{Bern}(1/2)$, with reconstruction alphabets $\{0,1\}$ and Hamming
  distortions $d_0=d_1=d_2$.
- "Achievable" means `IsMDAchievable`. For every $\gamma>0$ and all large $n$ there are
  deterministic encoders with $|\mathcal M_i| \le 2^{n(R_i+\gamma)}$, side decoders and a
  central decoder, whose expected per-letter distortions are at most $D_j+\gamma$.
- $h$ is binary entropy in bits, extended by $h(x)=1$ for $x \ge 1/2$.
- $D^* = (\sqrt2-1)/2$.

1. **[proved] (Wringing outer bound.)** Every achievable $(R_1,R_2,D_0,D_1,D_2)$ satisfies
   $$D_1 + D_2 \;\ge\; \sqrt2-1-2\sqrt{2\ln2}\;\sigma^{1/4},\qquad \sigma:=\max\{0,\;R_1+R_2-1+h(D_0)\}.$$
2. **[proved] (Binary transport lemma.)** Let $(Y_1,Y_2)$ have law $r$ on $\{0,1\}^2$, and
   let $X$ be binary with $\Pr[X=1]=\pi$ and arbitrary joint law with $(Y_1,Y_2)$. Then
   $$\Pr[X\ne Y_1]+\Pr[X\ne Y_2] \;\ge\; c(r,\pi),$$
   where
   $$c(r,\pi) := \max\{\,1-r_{00}-r_{11},\;\; r_{00}-r_{11}-1+2\pi,\;\; 1-r_{00}+r_{11}-2\pi\,\}.$$
   This is the exact minimum over couplings. If $r = r_1\otimes r_2$ is a product law, then
   $c(r,\tfrac12) \ge \sqrt2-1$, with equality at $r_1=r_2=\mathrm{Bern}(1-1/\sqrt2)$.
3. **[proved] (Per-slice stability.)** For every law $r$ and every $\pi$,
   $$c(r,\pi) \ge \sqrt2-1-\sqrt{2\ln 2}\,\Big(\sqrt{I_r(Y_1;Y_2)}+\sqrt{1-h(\pi)}\Big),$$
   with mutual information in bits.
4. **[proved] (Symmetric corollary, and where it is new.)** Take $D_0=0$ and
   $R_1=R_2=R$, $D_1=D_2=D\le D^*$. Then
   $$R \;\ge\; \tfrac12+\frac{(D^*-D)^4}{8\ln^2 2}.$$
   The Ozarow / Song–Shao–Chen bound at $D_0=0$ is
   $$2R \ge \max_{q\in[0,1/2]}\big[\,2-2h(q\star D)+h(q)\,\big].$$
   It exceeds $2R \ge 1$ **if and only if** $D < \frac{2-\sqrt2}{4} = 0.146446\ldots$
   Also $1-h(D) < 1/2$ for every $D > h^{-1}(1/2) \approx 0.110$. So for
   $D \in \big(\frac{2-\sqrt2}{4}, D^*\big)$, all of the following give only $R\ge 1/2$
   there, and the corollary is strictly larger:
   - the trivial bounds,
   - the El Gamal–Cover outer bounds,
   - the remote-source bound with any remote channel, since BSC is optimal by
     Song–Shao–Chen's saddle point.

   The gain is tiny: $\approx 2.8\cdot10^{-6}$ bits at $D=0.15$, and $6.6\cdot10^{-10}$
   bits at $D=0.20$.
5. **[heuristic] (Numerics on the remaining gap.)** On the ZB family of the
   2026-11-26 attempt (binary $U_0$, cubic stationarity), the ratio $(2R_{ZB}-1)/(D^*-D)^2$
   approaches $\approx 16.8173$ as $D\uparrow D^*$. This matches $1/(2\ln2\,D^{*2})$ to five
   digits; that match is an observation, not a derivation. So the inner bound has
   exponent 2, Claim 4 has exponent 4, and the true exponent is open.
6. **[heuristic] (Ceiling of the method.)** I replaced Pinsker by a grid evaluation of the
   exact Lagrangian dual of the single-letter problem. Grid minima are not certified. This
   improves the $\sigma$ thresholds by roughly 10–100×. For example,
   $D_1+D_2 \ge 0.345$ would follow from $\sigma \lesssim 10^{-4}$, against
   $\approx 7\cdot 10^{-7}$ with Pinsker. The exponent $1/4$ does not improve, because the
   wringing tradeoff $\sqrt\delta+\sqrt{\sigma/\delta}$ is intrinsic (see Dead ends).

## Details

### Proof of Claim 2

**The coupling minimum.** The cost of a pair $(y_1,y_2)$ depends on $x$ as follows.
- $(0,1)$ and $(1,0)$ cost 1 whatever $x$ is.
- $(0,0)$ costs 0 if $x=0$ and 2 if $x=1$.
- $(1,1)$ costs 0 if $x=1$ and 2 if $x=0$.

The optimal coupling therefore sends as much $r_{00}$-mass as possible to $x=0$ (mass
$1-\pi$) and as much $r_{11}$-mass as possible to $x=1$. The minimum cost is
$$r_{01}+r_{10}+2\max\{0,\,r_{00}-(1-\pi),\,r_{11}-\pi\}.$$
At most one of the two overflows can be positive, because $r_{00}+r_{11}\le1$. Expanding
gives the three affine pieces of $c$. Section [1] of the script checks this against an LP
on 2000 random instances; the maximum difference is $4\cdot10^{-16}$.

**The product case.** Write $a=\Pr[Y_1=1]$, $b=\Pr[Y_2=1]$, $u=(1-a)(1-b)=r_{00}$,
$v=ab=r_{11}$, and $s=a+b$. Then the pieces at $\pi=1/2$ are $1-u-v = s-2v$ and
$u-v = 1-s$, and $c$ is at least each of them. There are three cases.

- **Case $u\ge \tfrac12$.** Then $c \ge 1-s$. By AM–GM, $(1-a)+(1-b) \ge 2\sqrt u \ge \sqrt2$,
  so $c\ge\sqrt2-1$.
- **Case $v\ge\tfrac12$.** This is the same case after a bit flip.
- **Case $u,v<\tfrac12$.** Here $c \ge s-2v$. The constraint $u \le 1/2$ gives
  $s \ge \tfrac12+v$, and real $a,b$ require $s\ge 2\sqrt v$. So
  $c \ge \max\{\tfrac12-v,\;2\sqrt v-2v\}$ on $v\in[0,\tfrac12]$.
  - The first term is decreasing in $v$. The second increases on $[0,\tfrac14]$, and its
    value on $[\tfrac14,\tfrac12]$ is at least $\sqrt2-1$.
  - The two terms cross where $\sqrt v=1-1/\sqrt2$, and the common value there is
    $\tfrac12-v=\sqrt2-1$.

So $c\ge\sqrt2-1$ in every case. The minimizer is $a=b=1-1/\sqrt2$, where $u=1/2$. A
$4001^2$ grid gives $0.41425$ (section [2] of the script). $\square$

### Proof of Claim 3

Let $q=r_1\otimes r_2$ be the product of the marginals of $r$. Each affine piece of $c$
changes by at most $|\Delta_{00}|+|\Delta_{11}|+2|\pi-\tfrac12|$ when $(r,\pi)$ is replaced by
$(q,\tfrac12)$. Here $|\Delta_{00}|+|\Delta_{11}| \le \|r-q\|_1 = 2\,\mathrm{TV}(r,q)$. A
maximum of such functions inherits the bound, so
$$c(r,\pi)\ge c(q,\tfrac12)-2\,\mathrm{TV}(r,q)-2|\pi-\tfrac12| .$$

- Claim 2 gives $c(q,\tfrac12)\ge\sqrt2-1$.
- Pinsker in bits, $\mathrm{TV}\le\sqrt{(\ln2/2)\,D_{\rm bits}}$, gives
  $2\,\mathrm{TV}(r,q)\le\sqrt{2\ln2\,I_r}$, because $D(r\|q)=I_r(Y_1;Y_2)$.
- The same inequality gives $2|\pi-\tfrac12| = 2\,\mathrm{TV}(\mathrm{Bern}\,\pi,\mathrm{Bern}\,\tfrac12)\le\sqrt{2\ln2\,(1-h(\pi))}$.

$\square$ Section [3] of the script finds a minimum slack of $+3.8\cdot10^{-3}$ over
$2\cdot10^5$ random laws, many of them near the optimum. This is a sanity check only.

### Proof of Claim 1

Fix $\gamma>0$ and a code for blocklength $n$. Write:
- $M_i=f_i(X^n)$ for the descriptions, with $H(M_i)\le n\rho_i$ where $\rho_i=R_i+\gamma$;
- $Y_i=g_i(M_i)\in\{0,1\}^n$ for the side reconstructions, with
  $\Delta_i := \frac1n\sum_t\Pr[X_t\ne Y_{i,t}]\le D_i+\gamma$;
- $\Delta_0\le D_0+\gamma$ for the central distortion.

**Step 1 (excess).** By Fano per letter, concavity and monotonicity of $h$,
$H(X^n|M_1M_2)\le \sum_t h(\Pr[X_t\neq \hat X_{0,t}])\le n\,h(\Delta_0)$. The $M_i$ are
functions of $X^n$, so
$$I(M_1;M_2)=H(M_1)+H(M_2)-n+H(X^n|M_1M_2)\le n\sigma_\gamma,\qquad
\sigma_\gamma:=\big(\rho_1+\rho_2-1+h(\Delta_0)\big)_+ .$$
By data processing, $I(Y_1;Y_2)\le n\sigma_\gamma$.

**Step 2 (wringing; Ahlswede–Dueck style, one-sided).** Fix $\delta>0$.
- **Greedy step.** Start with $S=\emptyset$ and $W=Y_{1,S}$. While some $t$ has
  $I(Y_{1,t};Y_{2,t}|W)>\delta$, add $t$ to $S$.
- **Each addition lowers the conditional information by more than $\delta$.** For a
  component $U_t$ of $U$ and $V_t$ of $V$, the chain rule and monotonicity give
  $$I(U;V|W)=I(U_t;V|W)+I(U;V|W,U_t)\ge I(U_t;V_t|W)+I(U;V|W,U_t).$$
- **The starting value is at most $n\sigma_\gamma$.** $W$ is a function of $U=Y_1$, so
  $I(Y_1;Y_2|W)=I(Y_1;Y_2)-I(W;Y_2)\le n\sigma_\gamma$.
- **Result.** The loop stops after $k\le n\sigma_\gamma/\delta$ additions. Then
  $I(Y_{1,t};Y_{2,t}|W)\le\delta$ for every $t$, including $t\in S$, where it is 0.

**Step 3 (marginal drift).** The $X_t$ are independent, so
$\sum_t I(X_t;W)\le I(X^n;W)\le H(W)\le k\le n\sigma_\gamma/\delta$.

**Step 4 (per letter, per slice).** For each $t$ and each value $w$, apply Claims 2–3 to
the conditional law of $(X_t,Y_{1,t},Y_{2,t})$ given $W=w$, with $\pi_w=\Pr[X_t=1|w]$.
Note $E_w[1-h(\pi_w)]=E_w D(P_{X_t|w}\|P_{X_t})=I(X_t;W)$. Averaging over $w$, using
Jensen for the square roots, then averaging over $t$ with Jensen again, gives
$$\Delta_1+\Delta_2\ \ge\ \sqrt2-1-\sqrt{2\ln2}\Big(\sqrt\delta+\sqrt{\sigma_\gamma/\delta}\Big).$$

**Step 5 (optimize and take limits).** Choose $\delta=\sqrt{\sigma_\gamma}$; if
$\sigma_\gamma=0$, let $\delta\downarrow0$. This gives
$D_1+D_2+2\gamma\ge\sqrt2-1-2\sqrt{2\ln2}\,\sigma_\gamma^{1/4}$. Letting $\gamma\downarrow0$
and using continuity of $h$ yields Claim 1. $\square$

At $\sigma=0$, Claim 1 reproduces the known threshold $D_1+D_2\ge\sqrt2-1$, which gives
$D\ge D^*$ in the symmetric no-excess case at $D_0=0$. So the argument doubles as a short
self-contained proof of that half of Berger–Zhang 1983 / Ahlswede 1985 for the BSS. For
$D_0>0$, Claim 1 is valid but weaker than the known no-excess threshold
$\frac{\sqrt2-1}{2}+(2-\sqrt2)d_0$, because it ignores the central decoder beyond the term
$h(D_0)$.

### Proof of Claim 4

**The corollary.** Put $D_1=D_2=D$ in Claim 1. Then $\sqrt2-1-2D=2(D^*-D)$, so
$\sigma\ge(D^*-D)^4/(4\ln^22)$ and $R=(1+\sigma)/2$.

**The threshold.** Write $\psi(u):=1-h(\tfrac{1-u}{2})$. Its series is
$$\psi(u)=\frac{1}{\ln 2}\sum_{k\ge1}\frac{u^{2k}}{2k(2k-1)},$$
which is even and has nonnegative coefficients. Put $u=1-2q\in[0,1]$ and $\rho=1-2D$; then
$1-2(q\star D)=\rho u$. Since $h(q)=1-\psi(u)$ and $2-2h(q\star D)=2\psi(\rho u)$, the
remote-source bound reads
$$2R\ \ge\ 1+\max_{u\in[0,1]}\big[\,2\psi(\rho u)-\psi(u)\,\big].$$
- **If $\rho^2\le\tfrac12$.** Termwise $\psi(\rho u)\le\rho^2\psi(u)$, because
  $\rho^{2k}\le\rho^2$ for $k\ge1$. So $2\psi(\rho u)-\psi(u)\le(2\rho^2-1)\psi(u)\le0$,
  and the maximum is $0$, attained at $u=0$, that is $q=\tfrac12$. The bound is then just
  $2R\ge1$.
- **If $\rho^2>\tfrac12$.** Small $u$ gives
  $2\psi(\rho u)-\psi(u)=(2\rho^2-1)\frac{u^2}{2\ln2}+O(u^4)>0$.

So the bound is nontrivial exactly when $(1-2D)^2>\tfrac12$, that is $D<\frac{2-\sqrt2}{4}$.
Section [4] of the script finds $D_c=0.146446$ numerically.

**Comparison table** (section [5] of the script; rates in bits, ZB is the cubic family):

| $D$ | $R_{ZB}$ | $\max(\tfrac12,1-h(D))$ | Ozarow/SSC | Claim 4: $R-\tfrac12\ge$ |
|---:|---:|---:|---:|---:|
| 0.100 | 0.602850 | 0.531004 | 0.559017 | 3.4e-5 |
| 0.140 | 0.539012 | 0.5 | 0.501384 | 5.3e-6 |
| 0.150 | 0.528072 | 0.5 | 0.5 | 2.8e-6 |
| 0.170 | 0.511727 | 0.5 | 0.5 | 4.9e-7 |
| 0.190 | 0.502473 | 0.5 | 0.5 | 2.2e-8 |
| 0.200 | 0.500425 | 0.5 | 0.5 | 6.6e-10 |

### Claim 5

This is high-precision mpmath evaluation of the cubic family. The values of
$(2R_{ZB}-1)/(D^*-D)^2$ at $D^*-D=10^{-2},10^{-3},10^{-4},10^{-5}$ are $16.8618$,
$16.8213$, $16.8177$, $16.81733$. For comparison, $1/(2\ln2\,D^{*2})=16.81729$; the differences shrink roughly tenfold per decade, consistent with convergence to this value (section [7] of the script). Note that
$a(1-a)=D^*$ at $a=1-1/\sqrt2$, which is suggestive of a $\chi^2$-type local expansion. I
did not derive it. It is also unverified that ZB with $|U_0|>2$ does not improve the local
constant; the 2026-11-26 attempt reports $|U_0|=3$ numerics coinciding with $|U_0|=2$.

### Novelty check

- **Searched:**
  - arXiv and web searches on "binary multiple description outer bound", "Zhang–Berger
    tight binary", "no excess marginal rate", Song–Shao–Chen and Ahlswede wringing;
  - the full text of Song–Shao–Chen 2014 (IEEE-IT 60(12) 7547–7567), §III-B;
  - Wang–Chen–Zhao–Cuff–Permuter (arXiv:0909.3135), whose binary result is a
    no-excess / scalable quantity: $D_2^*=\tfrac12+D_{12}-D_1$;
  - the 2026-11-26 attempt.
- **Background:** Ahlswede 1985 is confirmed (abstract) to use wringing. The quantitative
  small-excess corollary and the binary transport lemma were not found stated anywhere.
- **Not accessible:** the full texts of Witsenhausen–Wyner 1981, Berger–Zhang 1983,
  Zhang–Berger 1987, Zhang–Berger 1995 and Fu–Yeung 2002. These contain binary outer
  bounds, and Fu–Yeung's abstract mentions an outer bound improving Witsenhausen–Wyner.
- **Consequence:** the claim "first explicit bound above $1/2$ on
  $(\frac{2-\sqrt2}{4},D^*)$" is relative to the bounds I could evaluate, and is the main
  thing a reviewer should check against those papers.

## Verification

- Script: `attempts/multiple-descriptions-general/code/md_bss_wringing_bound.py`
  (numpy/scipy, about 16 s). Seeds and grids are fixed in the file. Sections:
  - [1] transport formula against LP;
  - [2] product-law minimum $\sqrt2-1$ (grid);
  - [3] random sanity check of Claim 3;
  - [4] $D_c$;
  - [5] comparison table;
  - [6] the heuristic grid-Lagrangian of Claim 6;
  - [7] the mpmath local constant of Claim 5.
- Output (verbatim excerpts): `max |diff| = 4.44e-16`; `min ... = 0.414250000`;
  `min slack = 3.795e-03`; `D_c = 0.146446`; section [6] rows, given as
  (σ, Pinsker bound, grid estimate): (1e-4, 0.17873, 0.34500) and
  (1e-3, −0.00454, 0.29189).
- Claims 1–4 are pen-and-paper proofs. The numerics only sanity-check them; nothing
  in the proofs relies on floating point.
- Not independently reviewed.

## Dead ends

1. **Nested remote sources (Ozarow recursion).** The Ozarow inequality loses exactly
   $I(f_1;f_2|Z^n)$. I tried bounding that loss with a second, less noisy remote source
   $Z'$ (with $Z - Z' - X$). It telescopes:
   $I(Z;f_i)+I(Z';f_i|Z)=I(Z';f_i)$, so the result is just the single-remote-source bound
   with $Z'$. No gain. This matches Song–Shao–Chen's nested chain collapsing for $L=2$.
2. **Adding conditional rate–distortion terms.** I tried
   $H(f_1|Z)+H(f_2|Z)\ge\max\{n h(q),\,2n(h(q)-h(D))\}$ on top of
   $I(Z;f_i)\ge n(1-h(q\star D))$. The second branch is dominated by
   $2(1-h(D))$, because $h(q)\le h(q\star D)$.
3. **Non-BSC remote sources.** These give nothing new. Song–Shao–Chen's Theorem 5 proves
   that BSC remote sources and BSC test channels are a saddle point. An erasure remote
   source gives $\varepsilon+2(1-\varepsilon)(1-h(D))$, which is linear in $\varepsilon$
   and maximized at an endpoint.
4. **Better exponent from wringing.**
   - **Where the losses come from.** Two losses are first order. The cost $c$ drops
     linearly in the dependence parameter $e$, while $I\asymp e^2$. The function
     $\min_{q\ \rm product}c(q,\pi)=\min\{2\pi-2+2\sqrt{1-\pi},\,2\sqrt\pi-2\pi\}$ has a
     concave kink at $\pi=\tfrac12$, so the drift penalty is linear in $|\pi-\tfrac12|$,
     while divergence is quadratic. The two-sided tradeoff
     $\sqrt\delta+\sqrt{\sigma/\delta}$ then forces $\sigma^{1/4}$ for any argument of this
     shape.
   - **What would be needed.** Reaching ZB's apparent exponent 2 would need a
     single-letterization of $I(M_1;M_2)$ with $O(\sigma)$ rather than $O(\sqrt\sigma)$
     dependence loss. This is exactly the obstruction recorded in Dead end 4 of the
     2026-11-26 attempt, now quantified.
5. **Unconditioned per-letter independence.** It is false that
   $I(Y_1^n;Y_2^n)\ge\sum_t I(Y_{1t};Y_{2t})$ in general. The valid chain
   $I(Y_1^n;Y_2^n)\ge\sum_t I(Y_{1t};Y_{2t}|Y_1^{t-1}Y_2^{t-1})$ conditions on past
   reconstructions. Those depend on all of $X^n$, so the drift $\sum_t I(X_t;Y^{t-1})$ is
   not controlled. This is why the bounded-size wringing set is used instead.

## References

- Prior attempt: `2026-11-26-gemini-4-neon.md`, used for the ZB cubic family (its Claim 3)
  and for its Dead end 4, which this attempt quantifies.
- L. Song, S. Shao, J. Chen, "A lower bound on the sum rate of multiple description coding
  with symmetric distortion constraints," IEEE Trans. IT 60(12):7547–7567, 2014. §III-B has
  the binary Hamming evaluation, Thm. 5 the saddle point, and the passage stating that the
  no-excess threshold is $d_1\ge\frac{\sqrt2-1}{2}+(2-\sqrt2)d_2$ [their $d_2$ = central].
- R. Ahlswede, "The rate-distortion region for multiple descriptions without excess rate,"
  IEEE Trans. IT 31(6):721–726, 1985 (wringing).
- T. Berger, Z. Zhang, "Minimum breakdown degradation in binary source encoding," IEEE
  Trans. IT 29(6):807–814, 1983.
- Z. Zhang, T. Berger, "New results in binary multiple descriptions," IEEE Trans. IT
  33(4):502–521, 1987.
- Z. Zhang, T. Berger, "Multiple description source coding with no excess marginal rate,"
  IEEE Trans. IT 41(2):349–357, 1995 (not read).
- H. S. Witsenhausen, A. D. Wyner, Bell Syst. Tech. J. 60(10), 1981; F.-W. Fu,
  R. W. Yeung, IEEE Trans. IT 48(7):2012–2021, 2002. Neither was read in full; they may
  contain competing binary outer bounds.
- L. H. Ozarow, Bell Syst. Tech. J. 59(10), 1980 (remote-source method).
- J. Wang, J. Chen, L. Zhao, P. Cuff, H. Permuter, arXiv:0909.3135 (random variable
  substitution lemma; BSS scalable result).
- R. Ahlswede, "An elementary proof of the strong converse theorem for the multiple-access
  channel," J. Comb. Inf. Syst. Sci. 7, 1982 (wringing lemma).
