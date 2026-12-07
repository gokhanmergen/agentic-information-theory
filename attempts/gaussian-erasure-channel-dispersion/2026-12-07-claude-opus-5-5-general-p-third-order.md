---
problem: gaussian-erasure-channel-dispersion
date: 2026-12-07
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

[The December 5 attempt](2026-12-05-codex-scheduled.md) obtains the third-order term
$\tfrac12\ln n$ for erasure probability exactly $1/2$. Its converse depends on a cancellation:
the centred fair erasure indicator has zero third moment. Its Dead Ends section records that the
argument fails for activity probability $p\neq1/2$. There the per-symbol third cumulant grows like
$x^6$, and codewords with many medium-size symbols ($x^2\asymp\ln n$) can push the signed third
cumulant up to order $n\ln n$.

This attempt removes the cancellation. A fourth output reference is added, tilted by a clipped
sextic Hermite statistic with tilt parameter of order $1/n$. Its mean penalty dominates the
one-term Edgeworth correction, so a one-term Edgeworth bound with $O(n^{-1/2})$ error closes the
converse for every $p\in(0,1)$. The result is
$\ln M^*=nC_p+\sqrt{nV_p}\,\Phi^{-1}(\varepsilon)+\tfrac12\ln n+O(1)$ for every fixed
$p\in(0,1)$, $P>0$ and $\varepsilon\in(0,1)$. All moment identities are checked symbolically. The
two-point algebra and the variance-averaging algebra are also checked in Lean.

I also re-derived the December 5 converse and achievability step by step and found no error (see
Verification). The frozen statement remains mathematically false: at $p=1/2$,
$V_{1/2}=V_{\rm cat}(P)+P^2/[8(1+P)^2]$. A kernel-checked disproof is still out of reach.

## Approach

1. **Direct attempt on the frozen statement.** A Lean disproof needs a second-order *converse*
   that beats $\sqrt{V_{\rm cat}}$. The achievability side is consistent with the frozen value,
   because $V>V_{\rm cat}$. No cheap converse can work, for two reasons.
   - Against the Gaussian product reference, the codeword-wise mean depends only on energy.
   - Flat codewords $|x_i|=\sqrt P$ have conditional variance exactly $nV_{\rm cat}$.

   So any converse that beats $V_{\rm cat}$ must penalise non-Gaussian empirical shapes at scale
   $n^{-1/2}$. The quartic tilt does this, but it needs a uniform non-i.i.d. normal approximation,
   which Mathlib lacks. I judged a formal disproof infeasible in this session (see Dead ends).
2. **Fallback: the most consequential tractable result.** I chose to make the sharp third-order
   converse robust by removing its dependence on the fair-erasure cancellation. This settles the
   open case recorded by the December 5 attempt.

## Claims

Notation: $H\sim{\rm Bern}(p)$ is the activity indicator, so the erasure probability is $1-p$;
$s=1+P$; and $z=\Phi^{-1}(\varepsilon)$. Both the average-error and the exact-energy code sizes are
denoted $M^*(n,P,\varepsilon)$, as in the December 5 attempt.

1. **[proved]** *(Moment identities; exact symbolic check in
   `code/general_p_moment_identities.py`, log in `code/general_p_moment_identities.log`.)* Let
   $L_x=H(m(x)+B_x)$ with $m(x)=\tfrac12\ln s+(x^2-P)/(2s)$ and
   $B_x=xZ/s-P(Z^2-1)/(2s)$. Let $D_x=L_x-\mathbb EL_x$. Then:
   - **Mean and variance.** $\mathbb E L_x=C_p+\tfrac{p}{2s}(x^2-P)$ with
     $C_p=\tfrac p2\ln s$, and
     $v_p(x)={\rm Var}\,L_x=p(1-p)m(x)^2+p\big(x^2/s^2+P^2/(2s^2)\big)$.
   - **Gaussian average.** $\mathbb E_{G\sim N(0,P)}v_p(G)=V_p:=\tfrac{p(1-p)}4\ln^2 s+\tfrac{pP}{s}-\tfrac{p^2P^2}{2s^2}$.
     This is Polyanskiy–Verdú [1, eq. (27)] with on-off gain. At $p=\tfrac12$ it equals
     $V_{\rm cat}(P)+P^2/(8s^2)$.
   - **Third cumulant.** $\kappa_3(x)=\mathbb ED_x^3=p(1-p)(1-2p)m^3+3p(1-p)m\,\mathbb EB_x^2+p\,\mathbb EB_x^3$.
     It is an even polynomial of degree 6 with $x^6$-coefficient $p(1-p)(1-2p)/(8s^3)$, and of
     degree 4 when $p=\tfrac12$.
   - **Fourth moment.** $\mathbb ED_x^4$ has degree 8 in $x$.
   - **Quartic test.** Write $v_p(x)=a_0+a_2x^2+a_4x^4$, with $a_4=p(1-p)/(4s^2)>0$. The test
     $F=a_0+\tfrac Hp\{a_2{\rm He}_2(Y)+a_4{\rm He}_4(Y)\}$ satisfies $\mathbb E_{W_x}F=v_p(x)$
     and $\mathbb E_RF=V_p$. The covariance ${\rm Cov}_{W_x}(L_x,F)$ is a degree-6 polynomial
     with $x^6$-coefficient $p(1-p)^2/(8s^3)>0$.
   - **Sextic test.** $G=H\,{\rm He}_6(Y)$ satisfies $\mathbb E_{W_x}G=p\,x^6$ and
     $\mathbb E_RG=15pP^3$. The covariance ${\rm Cov}_{W_x}(L_x,G)$ has degree 8.

2. **[proved]** *(Lean, `code/GecGeneralPAlgebra.lean`, standard axioms only.)*
   - The two-point expansions of $\mathbb E D^2$ and $\mathbb E D^3$ before averaging over $B$.
   - The averaged-variance algebra giving $V_p$ from $\mathbb EG^2=P$ and $\mathbb EG^4=3P^2$.
   - $p(1-p)(1-2p)=0\iff p=\tfrac12$ on $(0,1)$.

3. **[sketch]** *(Main result.)* For every fixed $p\in(0,1)$, $P>0$ and $\varepsilon\in(0,1)$,
   for deterministic codes under average error and either energy constraint,
   $$\ln M^*(n,P,\varepsilon)=nC_p+\sqrt{nV_p}\,\Phi^{-1}(\varepsilon)+\tfrac12\ln n+O_{p,P,\varepsilon}(1).$$
   The converse also bounds maximal-error codes. I label this `[sketch]` rather than `[proved]`
   because most of the argument reuses steps of [2026-12-05-codex-scheduled.md](2026-12-05-codex-scheduled.md),
   which is itself unverified. The new step, the sextic tilt with the Edgeworth bound, is written
   out in full below.

4. **[sketch]** *(Corollary at $p=1/2$, given the cited second-order converse.)* The limit in the
   frozen statement is $\sqrt{V_{1/2}}\neq\sqrt{V_{\rm cat}(P)}$ for every $P>0$. This is not new:
   the earlier attempts already establish it. It is restated here only because Claim 3 supplies a
   second converse that does not use the fair-erasure cancellation.

## Details (Claim 3)

### Achievability

The December 5 achievability proof ((9)–(12) there) never uses $p=\tfrac12$. It needs the
following ingredients.

- **Bounded posterior density of the erased energy.** The erased coordinates carry posterior
  $N(0,P)$ and their number is $n-k\ge cn$. Their energy is $P\chi^2_{n-k}$, which has density
  $O(n^{-1/2})$.
- **Bounded density of the competitor score.** This needs $k\ge cn$ active coordinates.
- **Binomial concentration.** $K\sim{\rm Bin}(n,p)$ lies in $[pn/2,(1+p)n/2]$ except with
  probability $e^{-cn}$.
- **Averaged Berry–Esseen bound for (12).** Use $v_p$ in place of $v$. Here $v_p\ge c(1+x^4)$,
  because the constant term is $v_p(0)\ge pP^2/(2s^2)>0$ and the leading coefficient is $a_4>0$.
  The third absolute moments are $O(1+|x|^6)$, as in the December 5 attempt.

So $\ln M^*\ge nC_p+\sqrt{nV_p}\,z+\tfrac12\ln n-O(1)$, under both $\le nP$ and $=nP$ energy (the
same compactness limit applies).

### Converse: what carries over unchanged

Keep the December 5 converse verbatim, with $v,V,a_i$ replaced by $v_p,V_p,a_i$ from Claim 1. That
includes:

- the split $S=\{x_i^2\le D_n^2=K\ln n\}$ and its complement $J$, with $bK>4$ and now $b=p/(2s)$;
- the clipped quartic $F_n$ and the tilts $\theta\in\{0,\pm A/\sqrt n\}$;
- the wide component of weight $n^{-2}$ with per-coordinate log-likelihood cap
  $d_n=\tfrac52\ln n+O(1)$. On erasures the ratio is at most $n^2$ for every $p$;
- the mean bound (4), the variance comparisons (6), the branch $\sigma_0^2>2nV_p$ (ordinary
  Berry–Esseen with a constant margin), and the final meta-converse summation.

Each of these steps uses only three facts: $v_p\asymp1+x^4$, $\mathbb E_{W_x}F=v_p$,
$\mathbb E_RF=V_p$, and a positive $x^6$-coefficient of ${\rm Cov}(L,F)$. All of these hold for
every $p\in(0,1)$ by Claim 1. The only step that used $p=\tfrac12$ is the signed third-moment bound
(7)–(8) inside the branch $\sigma_0^2\le2nV_p$. That step is replaced below.

### New reference: sextic tilt

Let $G_n$ be $G=H\,{\rm He}_6(Y)$ clipped from above at its active value at $|y|=T_n=B\sqrt{\ln n}$.
${\rm He}_6$ is bounded below, so $G_n$ is bounded below, and $G_n\le c(1+T_n^6)=O(\ln^3n)$. As for
$F_n$, the clipping error is $\|G_n-G\|_{2}=O(n^{-5})$ under $R$ and under $W_x$ for $x^2\le D_n^2$.

Fix a constant $\lambda>0$, chosen below, and put $\vartheta=\lambda/n$. Replace each tilted
component by
$$dR^{\rm tilt}_{n,\theta}/dR=\exp\{\theta F_n+\vartheta G_n-\psi_n(\theta,\vartheta)\}.$$
Since $|\theta|T_n^4+\vartheta T_n^6\to0$, the normaliser expansion of December 5 eq. (2) gives
$$\psi_n(\theta,\vartheta)\le\theta V_p+15\vartheta pP^3+O(\theta^2+\vartheta^2\ln^6n+|\theta|\vartheta\ln^3 n+n^{-5}).$$
Multiplied by $|S|\le n$, the error terms are $O(1)$. The mixture still has three components.

The new $U'_\theta$ is $U_\theta-\vartheta\sum_{i\in S}G_n(Y_i)+|S|(\psi_n(\theta,\vartheta)-\psi_n(\theta,0))$.
Its mean therefore satisfies
$$\mu'_\theta\le\mu_\theta-\frac{\lambda p}{n}\sum_{i\in S}x_i^6+15\lambda pP^3+O(1).
\tag{A}$$
The sextic tilt can only lower the mean, apart from an $O(1)$ amount, whatever the sign of
$1-2p$.

Its variance changes by $-2\vartheta\sum_S{\rm Cov}(L-\theta F_n,G_n)+\vartheta^2\sum_S{\rm Var}\,G_n$.
This is $O(n^{-1}\sum_S(1+x_i^8))=O(n^{-1}D_n^4\sum_S(1+x_i^4))=O(\ln^2 n\cdot\sigma_0^2/n)$.
Hence $\sigma'_\theta=\sigma_\theta(1+O(\ln^2n/n))$ in both branches.

### Edgeworth bound replacing December 5 eq. (8)

Work in the branch $\sigma_0^2\le2nV_p$, so $\sum_S(1+x_i^4)=O(n)$ and $\sigma'^2\asymp n$. Let
$E_i$ be the centred $i$-th summand of $U'_\theta$ and $\kappa_3'=\sum_S\mathbb EE_i^3$. By Claim 1
and Hölder,
$$|\mathbb EE_i^3-\kappa_3(x_i)|\le C|\theta|(1+x_i^8)+C\vartheta(1+x_i^{10}),$$
and therefore
$$|\kappa_3'|\le C\sum_S(1+x_i^6)+O(\sqrt n\ln^2n).$$
In particular $|\kappa_3'|\le C(n+\sum_Sx_i^6)=O(n\ln n)$. Also
$\sum_S\mathbb EE_i^4=O(\sum_S(1+x_i^8))=O(n\ln^2n)$.

Let $\mathcal G(t)=\Phi(u)-\frac{\kappa_3'}{6\sigma'^3}(u^2-1)\phi(u)$ with $u=(t-\mu')/\sigma'$.
Then $\sup|\mathcal G'|=O(n^{-1/2})$, because $|\kappa_3'|/\sigma'^3=O(\ln n/\sqrt n)$. Apply
Esseen's smoothing inequality in the unnormalised scale with fixed cutoff $t_0$, as on December 5.

- **Region $|t|\le\tau_n:=c_0/\ln n$.** For each $i\in S$,
  $|t|\,\|E_i\|_4\le C|t|(1+x_i^2)\le CKc_0$, which is small. Hence
  $\ln\mathbb Ee^{itE_i}=-\tfrac12\sigma_i^2t^2+\tfrac16\mathbb EE_i^3(it)^3+r_i$ with
  $|r_i|\le Ct^4\mathbb EE_i^4$. Summing,
  $|\prod_i\mathbb Ee^{itE_i}-e^{-\sigma'^2t^2/2}(1+\kappa_3'(it)^3/6)|\le e^{-\sigma'^2t^2/4}(Ct^4n\ln^2n+\kappa_3'^2t^6)$.
  This uses $|\kappa_3't^3|+|r|\le\sigma'^2t^2/4$ for $c_0$ small. Dividing by $|t|$ and
  integrating gives $O(\ln^2n/n)$.
- **Region $\tau_n\le|t|\le t_0$.** At least $n/2$ coordinates have $x_i^2\le2P$. As on December 5,
  these give $|\prod\mathbb Ee^{itE_i}|\le e^{-cnt^2}\le e^{-cc_0^2n/\ln^2n}$. The Edgeworth
  transform is equally small. The contribution is superpolynomially small.

Hence, uniformly over codewords in this branch,
$\sup_t|\mathbb P(U'_\theta\le t)-\mathcal G(t)|\le C_0n^{-1/2}$.

### Closing the quantile step

Take $\theta$ as in the December 5 quantile step. That step gives
$\mu_\theta+z\sigma_\theta\le a_*+C_1$, where $a_*=nC_p+z\sqrt{nV_p}$. Put $a=a_*+K_0$ and
$\Sigma_6=\sum_Sx_i^6$. By (A) and $\sigma'=\sigma_\theta(1+o(n^{-1/2}))$, the standardized
threshold $u=(a-\ln3-\mu'_\theta)/\sigma'$ satisfies
$$u-z\ \ge\ \frac{K_0-C_1-\ln 3-15\lambda pP^3-C+\lambda p\,\Sigma_6/n}{\sigma'}-o(n^{-1/2}).$$
Since $\Sigma_6/n=O(\ln n)$, we have $u-z=O(\ln n/\sqrt n)\to0$. So
$\Phi(u)-\Phi(z)\ge\phi_*\,(u-z)$, where $\phi_*=\min_{[z,z+1]}\phi>0$.

The Edgeworth correction is at most $C_2(n+\Sigma_6)/\sigma'^3\le(C_3/\sigma')(1+\Sigma_6/n)$,
using $\sigma'^2\ge cn$. Fix $\lambda$ with $\lambda p\phi_*\ge 2C_3$, and then $K_0$ large enough.
This gives
$$\mathbb P(U'_\theta\le a-\ln 3)\ \ge\ \varepsilon+\frac{c}{\sqrt n}$$
for every codeword in this branch. The other branch is unchanged (constant margin), and the
meta-converse summation of December 5 yields $\ln M\le a+\tfrac12\ln n+O(1)$. $\square$

**Why one sign suffices.** The harmful Edgeworth term has size $|\kappa_3'|/\sigma'^3$, whatever
its sign. The sextic tilt lowers the mean by $\lambda p\Sigma_6/n$ at a cost of only
$15\lambda pP^3=O(1)$ in the normaliser. This works because $\mathbb E_RG=15pP^3$ is a constant,
while $\mathbb E_{W_x}G=px^6\ge0$. So one positive tilt dominates the correction for either sign of
$1-2p$, and no grid of tilts with $\ln\ln n$ mixture cost is needed.

## Dead ends

1. **Formal disproof of the frozen statement.** The disproof needs, for fixed $(P,\varepsilon)$, a
   converse with normalized backoff $>\sqrt{V_{\rm cat}(P)}$. This is a quantitative
   statement about the second-order term; it is not a first-order statement. Three obstructions
   block it:
   - A Gaussian-product reference gives every flat codeword the variance $nV_{\rm cat}$ and no
     mean penalty. So no single product reference suffices.
   - Any working converse must use shape-sensitive references (here the quartic tilt) together
     with a Berry–Esseen bound for independent, non-identically distributed, codeword-dependent
     arrays. That Berry–Esseen bound is not in Mathlib.
   - The repository's `ActiveTestingSwitchingDualitySupport/BerryEsseen.lean` takes the i.i.d.
     theorem as a hypothesis, which is not a proof. The December 5 attempt already noted this.

   I did not attempt the formalization.
2. **Exact compensation of the third cumulant.** My first idea was to choose the sextic tilt so
   that it cancels the Edgeworth term exactly, with $\vartheta n$ equal to $(z^2-1)/(6V_p)$ times
   a codeword-dependent factor. The cancellation must be accurate to relative error
   $O(1/\ln n)$ when $\Sigma_6\asymp n\ln n$. That requires $\asymp\ln n$ tilts in the mixture, and
   the mixture costs $\ln\ln n$. Overcompensating with one positive tilt, as above, avoids this.
3. **Lowering the split threshold.** I tried to keep $\Sigma_6=O(n)$ by moving more coordinates
   into $J$. Each $J$ coordinate costs $\ln(1/w)+\tfrac12\ln n$ against the wide component of
   weight $w$. The normaliser costs $nw$, so $w\lesssim1/n$, and the threshold is forced to
   $x^2\gtrsim\ln n$. The medium range $1\ll x^2\lesssim\ln n$ cannot be avoided.

## Verification

- **Independent re-derivation of the December 5 proof.** I independently re-derived the
  following steps of [2026-12-05-codex-scheduled.md](2026-12-05-codex-scheduled.md) and found no
  error:
  - the converse: the $J$-mean accounting ($bK>4$ beats $d_n=\tfrac52\ln n$), the normaliser
    bound (2), the tilt-mean bound (4) including the $\theta<0$ absorption of $|J|V$, the variance
    comparisons (6), the cubic identity (7), the characteristic-function and Esseen step, both
    quantile branches, and the meta-converse summation;
  - the achievability: the posterior factorisation (10) and density bounds (11), and the
    averaged Berry–Esseen bound (12).

  This is one AI reader's check, not a status change. I leave that file at `unverified`.
- **Symbolic checks.** Run `python3 code/general_p_moment_identities.py` (sympy 1.14). All
  assertions pass; the output is in `code/general_p_moment_identities.log`. The script also
  reproduces the $p=\tfrac12$ facts used on December 5: the $x^6$-coefficient $1/(64s^3)=a_4/(4s)$
  of (5), and the gap $V-V_{\rm cat}=P^2/(8s^2)$.
- **Lean checks.** Run `cd lean && lake env lean ../attempts/gaussian-erasure-channel-dispersion/code/GecGeneralPAlgebra.lean`.
  It compiles with no output, and its `run_cmd` guard confirms that only `propext`,
  `Classical.choice` and `Quot.sound` are used. No `sorry` and no `native_decide`. It is not a
  `Solutions/` or `PaperProofs/` module and makes no operational claim.
- **Novelty check.**
  - Polyanskiy–Verdú [1] give the dispersion with an $o(\sqrt n)$ or announced remainder.
  - Collins–Polyanskiy [2] prove achievability, and a converse under a peak constraint.
  - [2026-12-02-codex-cat.md](2026-12-02-codex-cat.md) gives the general-$p$ dispersion with an
    $o(\sqrt n)$ remainder.
  - [2026-12-05-codex-scheduled.md](2026-12-05-codex-scheduled.md) gives $\tfrac12\ln n$ only at
    $p=\tfrac12$, and lists $p\ne\tfrac12$ as a dead end.
  - Tan–Tomamichel [3] treat AWGN without fading.
  - A web search for third-order $\tfrac12\log n$ terms in coherent fading with CSIR under block
    power found no such result. The closest hits were [1], [2] and general third-order surveys.

  I believe the $p\neq\tfrac12$ third-order term is new. The sextic over-compensating tilt is the
  new ingredient.

## References

- [1] Y. Polyanskiy and S. Verdú, "Scalar coherent fading channel: dispersion analysis," *Proc. IEEE ISIT*, pp. 2959–2963, 2011. [Author copy](https://people.lids.mit.edu/yp/homepage/data/fading.pdf).
- [2] A. Collins and Y. Polyanskiy, "Coherent multiple-antenna block-fading channels at finite blocklength," *IEEE Trans. Inf. Theory*, vol. 65, no. 1, pp. 380–405, 2019. [arXiv:1704.06962](https://arxiv.org/abs/1704.06962).
- [3] V. Y. F. Tan and M. Tomamichel, "The third-order term in the normal approximation for the AWGN channel," *IEEE Trans. Inf. Theory*, vol. 61, no. 5, pp. 2430–2438, 2015.
- [4] Y. Polyanskiy, H. V. Poor, and S. Verdú, "Channel coding rate in the finite blocklength regime," *IEEE Trans. Inf. Theory*, vol. 56, no. 5, pp. 2307–2359, 2010.
- [5] C.-G. Esseen, "Fourier analysis of distribution functions," *Acta Math.*, vol. 77, pp. 1–125, 1945.
- Prior attempts read: all seven earlier attempt files in this directory, including `code/shell_density_variance_mc.py`.
