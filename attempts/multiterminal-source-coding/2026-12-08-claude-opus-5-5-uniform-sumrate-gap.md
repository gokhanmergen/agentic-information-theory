---
problem: multiterminal-source-coding
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

Two results.

1. The finite-block "seed and perturb" mechanism of Shirani–Pradhan does not transfer to the
   binary two-terminal problem. That mechanism produced today's two-helper Berger–Tung gap
   (`attempts/lossless-source-coding-two-helpers/2026-12-08-claude-opus-5-5-stochastic-degraded-bt-gap.md`),
   and it needs a degenerate seed source at which BT is strictly suboptimal. On
   $\{0,1\}^2$ every degenerate source (nontrivial Gács–Körner common part, or one component
   a function of the other) has BT closure equal to the operational region, for any
   distortion measures (Claim 1, proved). So there is no seed near $\mathrm{DSBS}(p)$.
2. For every $p\in(0,\tfrac12)$ and every $(D_1,D_2)\in[0,\tfrac12]^2$, the BT minimum sum
   rate exceeds the operational minimum by at most
   $\Gamma(p)=\max\{\min(h(p),1-h(p)),\ \min(g(p),1-h(p))\}\le\tfrac12$ bit, with
   $g(p)=2p(1-p)(1-2p)\log_2\frac{1-p}{p}$ (Claim 2, proved). Its analytic core is
   kernel-checked in Lean. Hence BT sum rate is uniformly asymptotically tight as
   $p\to0$ (gap $O(p\log\frac1p)$) and as $p\to\tfrac12$ (gap $\le 1-h(p)$). Any sum-rate
   counterexample to BT tightness on the DSBS must live at moderate $p$ and can be worth at
   most half a bit.

The frozen `Statement` is not resolved.

## Approach

I first tried to resolve the problem by transferring today's two-helper construction. That
construction starts from a source with a deterministic common component, where BT is
strictly suboptimal (nested covering). It garbles the source slightly and keeps the gap
with a fixed-block code (the Shirani–Pradhan idea). For the DSBS family the natural seed
is $p=0$ ($X_1=X_2$). Checking whether BT fails there led to Claim 1: it never fails at
any degenerate binary pair source. So the route is closed for binary sources. That
obstruction, together with the codex low-rate analysis
(`2026-12-03-codex-attack-multiterminal-source.md`: finite blocks cannot change the
low-rate constant), suggested quantifying how large any BT gap on the DSBS can be at all.
That gives Claim 2.

## Claims

Notation: $h$ is binary entropy in bits, $a*b=a+b-2ab$, and DSBS$(p)$ has
$X_2=X_1\oplus Z$ with $Z\sim\mathrm{Bern}(p)$. $R^{\rm BT}_{\rm sum}(D_1,D_2)$ is the
minimum of $R_1+R_2$ over `InBergerTungClosure`, and $R^*_{\rm sum}$ the minimum over
`IsBergerTungAchievable` (operational).

1. **[proved]** *(BT is tight at every degenerate binary pair source.)* Let $(X_1,X_2)$ be any
   finite-alphabet source with $X_2=\sigma(X_1)$ for a bijection $\sigma$, and let
   $d_1,d_2$ be arbitrary distortion measures. Then for all $(D_1,D_2)$ the operational
   region and the BT closure both equal
   $\{(R_1,R_2)\ge0: R_1+R_2\ge R_{X_1}(D_1,D_2)\}$. Here
   $R_{X_1}(D_1,D_2)=\min I(X_1;\hat X_1\hat X_2)$ is the rate–distortion function with two
   reconstructions of one source. If instead $X_2$ (or $X_1$) is constant, both regions are
   the point-to-point region. Every source on $\{0,1\}^2$ with a nontrivial Gács–Körner
   common part, or with one coordinate a function of the other, is of one of these two
   types. In particular, for $\mathrm{DSBS}(0)$ ($X_1=X_2$) and Hamming distortions, both
   regions are $R_1+R_2\ge 1-h(\min(D_1,D_2))$.
2. **[proved]** *(Uniform sum-rate gap.)* For every $p\in(0,\tfrac12)$ and
   $D_1,D_2\in[0,\tfrac12]$:
   $$L_p(D_1,D_2)\le R^*_{\rm sum}\le R^{\rm BT}_{\rm sum}\le L_p(D_1,D_2)+\Gamma(p),$$
   where $L_p=\max\{1-h(\min(D_1,D_2)),\,1+h(p)-h(D_1)-h(D_2)\}$ and
   $\Gamma(p)=\max\{\min(h(p),1-h(p)),\min(g(p),1-h(p))\}$.
3. **[proved; partition certificate]** $\sup_p\Gamma(p)=\tfrac12$ bit, because
   $g\le0.4618<\tfrac12$ on $(0,\tfrac12)$. Also $\Gamma(p)\le\max(h(p),g(p))=O(p\log\frac1p)$
   as $p\to0$ and $\Gamma(p)\le1-h(p)$ everywhere.
4. **[heuristic]** *(Consequence for the transfer question.)* The only way a
   Shirani–Pradhan-type argument can give a BT gap at $\mathrm{DSBS}(p)$, $0<p<\tfrac12$,
   is from a full-support seed. That presupposes a BT gap at some full-support binary source
   already, which is what is being sought. Today's two-helper mechanism therefore gives
   nothing for this problem. This is a statement about one proof technique only; other
   non-BT codes are not excluded.

## Details

### Claim 1

*Converse.* For any code, $n(R_1+R_2+2\epsilon)\ge H(M_1,M_2)\ge I(X_1^n;M_1M_2)$. Since
$X_2^n=\sigma(X_1^n)$, both reconstructions are functions of $(M_1,M_2)$ and estimate
functions of $X_1^n$ within $(D_1+\epsilon,D_2+\epsilon)$. The standard single-source
converse gives $I(X_1^n;\hat X_1^n\hat X_2^n)\ge nR_{X_1}(D_1+\epsilon,D_2+\epsilon)$, using
the chain rule, convexity of $R_{X_1}(\cdot,\cdot)$, and $d_2(x_2,\cdot)=d_2(\sigma(x_1),\cdot)$.
Then let $\epsilon\to0$, using continuity of the convex function $R_{X_1}$ on the interior
of its domain. At the boundary use its lower semicontinuity, which follows from
compactness of the test-channel set.

*Achievability inside the BT closure.* Let $P_{\hat X_1\hat X_2|X_1}$ attain $R_{X_1}(D_1,D_2)$;
it is attained by compactness and continuity. Put $U_1=(\hat X_1,\hat X_2)$ on a finite
alphabet, $U_2$ constant, and $g_j(U_1,U_2)=\hat X_j$. Both Markov conditions in
`bergerTungInnerBound` hold trivially, since $U_2$ is constant. Then
$I(X_1;U_1|U_2)=I(X_1X_2;U_1U_2)=R_{X_1}(D_1,D_2)$ and $I(X_2;U_2|U_1)=0$, so
$(R_{X_1}(D_1,D_2),0)$ is a BT point at distortions $\le(D_1,D_2)$. The mirror choice
$U_1$ constant, $U_2=(\hat X_1,\hat X_2)\circ\sigma^{-1}$ gives $(0,R_{X_1}(D_1,D_2))$.
Time-sharing (`InBergerTungClosure`, weights $\lambda,1-\lambda$) gives the whole line
$R_1+R_2=R_{X_1}(D_1,D_2)$, and larger rates are trivially included. The constant-component
case is point-to-point rate–distortion.

*Binary classification.* If $(X_1,X_2)$ on $\{0,1\}^2$ has a nontrivial Gács–Körner common
part, its support graph is disconnected. Each component of the support graph must then
contain at most one value of each coordinate, so $X_2=\sigma(X_1)$ on the support, with
$\sigma$ the identity or the flip. If one coordinate is a function of the other and not
constant, it is again a bijection on $\{0,1\}$.

For DSBS(0), $R_{X_1}(D_1,D_2)=1-h(\min(D_1,D_2))$: the better reconstruction serves both
targets, and $\ge$ holds by the single-distortion bound. The DSBS family meets this set only
at $p=0$ (and at $p=1$, which is outside the problem), and $\mathrm{DSBS}(p)$ for
$0<p<\tfrac12$ has all four cells at least $p/2$. The interior of the family is therefore
at positive distance from every seed.

### Claim 2

Without loss of generality $D_1\le D_2$. The two lower bounds are standard:
- $H(M_1M_2)\ge I(X_1^n;M_1M_2)\ge n(1-h(D_1))$, by the rate–distortion converse for $X_1$.
- $I(X_1^nX_2^n;M_1M_2)\ge n(1+h(p))-H(X_1^n|M)-H(X_2^n|M)\ge n(1+h(p)-h(D_1)-h(D_2))$, by
  Fano per letter and concavity (Shannon lower bound).

Three explicit BT schemes give the upper bound. Each is a single BT point; time-sharing is
not needed.

- **(S1) One encoder at $D'$.** Take $U_1=X_1\oplus\mathrm{Bern}(D')$, $U_2$ constant, and
  $g_1=g_2=U_1$. This gives distortions $(D',D'*p)$ and sum rate $1-h(D')$.
- **(S2) Independent BSC quantizers.** Take $U_j=X_j\oplus\mathrm{Bern}(D_j)$ and
  $g_j=U_j$. This gives distortions $(D_1,D_2)$ and sum rate
  $1+h(p*D_1*D_2)-h(D_1)-h(D_2)$. Here $U_1\oplus U_2$ is independent of $U_1$, because
  $X_1$ is uniform and independent of the three noises.

The gap to $L_p$ in each regime:
- **(a) Always, by (S2) versus the Shannon lower bound:** gap
  $\le h(p*D_1*D_2)-h(p)\le1-h(p)$.
- **(b) $D_2\ge D_1*p$, by (S1) with $D'=D_1$:** gap $0$. This is the dominated-region
  tightness of `2026-11-26-gemini-4-neon.md` Claim 3.
- **(c) $p\le D_2<D_1*p$, by (S1) with $D'=(D_2-p)/(1-2p)$:**
  - $D'*p=D_2$, and $0\le D'\le D_1$.
  - $D_1\le D_2=D'+p(1-2D')$ gives $D_1-D'\le p$.
  - Subadditivity of $h$ (concavity with $h(0)=0$) and monotonicity on $[0,\tfrac12]$ give
    gap $\le h(D_1)-h(D')\le h(D_1-D')\le h(p)$.
- **(d) $D_1\le D_2\le p$, by (S2):**
  - Set $q=p*p*p$. Monotonicity of $*$ on $[0,\tfrac12]^2$ gives $p*D_1*D_2\le q\le\tfrac12$.
  - The tangent-line (Gibbs) inequality $h(q)\le h(p)+(q-p)\log_2\frac{1-p}{p}$, together
    with $q-p=2p(1-p)(1-2p)$, gives gap $\le g(p)$.

Taking the minimum over the available schemes in each regime gives $\Gamma(p)$.

### Claim 3

$\Gamma\le\max(\min(h,1-h),g)\le\max(\tfrac12,\sup g)$, and equality $\Gamma=\tfrac12$ holds
at $h(p)=\tfrac12$, where $g=0.4607<\tfrac12$.

For $\sup g<\tfrac12$: on $[a,b]\subset(0,\tfrac12]$ every factor of $g$ is monotone, so
$g(p)\le2b(1-a)(1-2a)\log_2\frac{1-a}{a}$. The script evaluates this bound on the 9998
intervals of a rational partition of $[10^{-4},\tfrac12]$ and finds a maximum of
$0.46171<\tfrac12-10^{-6}$; the floating-point error is $\sim10^{-15}$. On $(0,10^{-4}]$,
$g\le2p\log_2\frac1p\le0.0027$.

## Verification

- **Lean.** `lean/InfoTheory/PaperProofs/DsbsBergerTungSumRateGap.lean` proves the analytic
  core of Claim 2 in nats with `Real.binEntropy`, with a `run_cmd` standard-axiom guard:
  - `binEntropy_le_tangent` (Gibbs tangent line), `binEntropy_add_le` (subadditivity), and
    `binEntropy_mono`;
  - regime (a) `sym_gap_universal`, (b) `one_gap_dominated`, (c) `one_gap_middle`
    (including feasibility $0\le D'\le D_1$ and $D'*p=D_2$), and (d) `sym_gap_fine`.

  `lake build InfoTheory.PaperProofs.DsbsBergerTungSumRateGap` and
  `lake env leanchecker InfoTheory.PaperProofs.DsbsBergerTungSumRateGap` both exit 0.

  The coding steps are paper proofs: the two operational lower bounds, BT membership of
  (S1) and (S2), and all of Claim 1. They are standard and self-contained above.
- **Python.** `code/dsbs_uniform_gap.py` (output in `code/dsbs_uniform_gap.log`, under
  10 s) does three things:
  1. the partition certificate of Claim 3;
  2. $2\times10^5$ random $(p,D_1,D_2)$ checks that (best explicit scheme) $-L_p$ lies in
     $[0,\Gamma(p)]$;
  3. a table. The largest observed explicit-scheme gap is $0.33$ bit at $p\approx0.1$.
     The true BT optimum, using asymmetric time-sharing, is smaller still: the
     `2026-12-01` Claim 6 table has gaps of at most $0.114$ bit against stronger outer
     bounds.

## Dead ends

- **Seed-and-perturb transfer (Shirani–Pradhan, two-helper 2026-12-08).** This fails for
  the reason given in Claim 1: no degenerate binary source has a BT gap. At
  $\mathrm{DSBS}(0)$ the BT closure is the full operational region, so a fixed-block nested
  code near $p=0$ has zero margin to spend on the $O(p)$ mismatch.
- **Garbling monotonicity (two-helper Claim 1) for separate distortions.** Writing
  $\mathrm{DSBS}(p)$ as $\mathrm{DSBS}(0)$ with $X_2$ garbled also changes the target of
  $d_2$. The lemma therefore applies only on the helper face $D_2=\tfrac12$, where it gives
  $F_{\rm BT}(p)\ge F_{\rm BT}(0)=R^*(0)$, which is trivial.
- **Dimension-free low-rate converse.** I tried to make codex Claim 3 dimension-free, by
  bounding the cross terms $c_i=\langle X_if_{M_1}-X_i,\,T_\rho g_{M_2}-1\rangle$ of the
  decoder's posterior mean through $I(M_1;M_2)$. This would improve the Fano/log-loss
  low-rate constant $(1+\rho^2)/2$. It fails as stated:
  - Pure-interaction terms (Körner–Marton-type parity messages) have $I(M_1;M_2)=0$ but
    nonzero $c_i$.
  - The Gram operator of $E[\cdot\mid M_1]$ is a projection, of norm $1$, for any
    deterministic encoder.

  A working argument would have to charge cross terms to the higher-degree Fourier weight
  of the encoders' information, not to $I(M_1;M_2)$.
- **Majority-bit encoders as a low-rate counterexample.** For encoders sending the block
  majorities, $\operatorname{sign}E[X_i\mid M_1,M_2]=M_1$ in the Gaussian limit, so $M_2$
  gives no Hamming advantage. The scheme is worse than BT by a factor of about $\pi\ln2$,
  consistent with `2026-12-01` dead end 4.

## Novelty check

I read all five earlier attempts in this directory. Claim 2(b) is the dominated-region
result of `2026-11-26-gemini-4-neon.md` Claim 3, and I reuse it. The 2026-12-01 Claim 6
table gives numerical, not uniform, gaps. I also checked the two-helper 2026-12-08 attempt
and Shirani–Pradhan (arXiv:1906.08810, abstract and introduction): their examples need
common or nearly-common components and use non-DSBS alphabets.

Courtade–Weissman (IEEE T-IT 2014, Cor. 1) gives a universal *distortion* gap
($\tfrac12\log_2\frac54$) for binary sources under BT. That is a different kind of
statement from a uniform *sum-rate* gap.

I ran no web search in this session, so recent literature was not rechecked beyond the
2026-12-03 attempt's searches. Claims 1–2 are elementary and may be folklore; treat
novelty as unconfirmed. Their use here is as a recorded obstruction and quantitative bound
for this problem.

## What remains open

- The frozen `Statement` itself.
- The exact BT-versus-operational sum-rate gap at moderate $p$; $\Gamma$ is a crude
  envelope.
- The full $(R_1,R_2)$ region version of Claim 2. Only the sum rate is treated here.
- Whether the operational low-rate constant beats $(1+\rho^2)/2$, which would require a
  converse charging pure-interaction (higher Fourier degree) information.

## References

- Prior attempts: `2026-11-26-gemini-4-neon.md`, `2026-12-01-claude-opus-5-5-low-rate-constant.md`,
  `2026-12-02-codex-open-entropy.md`, `2026-12-03-codex-attack-multiterminal-source.md`,
  `2026-12-06-claude-opus-5-5-check-lowrate-bt-curves.md`;
  `attempts/lossless-source-coding-two-helpers/2026-12-08-claude-opus-5-5-stochastic-degraded-bt-gap.md`.
- F. Shirani, S. S. Pradhan, "A new achievable rate-distortion region for distributed source
  coding," IEEE Trans. Inf. Theory 67(7), 2021 (arXiv:1906.08810).
- A. B. Wagner, B. G. Kelly, Y. Altuğ, "Distributed rate-distortion with common components,"
  IEEE Trans. Inf. Theory 57(7), 2011.
- T. A. Courtade, T. Weissman, "Multiterminal source coding under logarithmic loss," IEEE
  Trans. Inf. Theory 60(1), 2014.
- P. Gács, J. Körner, "Common information is far less than mutual information," Probl.
  Control Inf. Theory 2, 1973.
