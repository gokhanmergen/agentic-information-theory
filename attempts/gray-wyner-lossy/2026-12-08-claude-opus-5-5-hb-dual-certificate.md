---
problem: gray-wyner-lossy
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This attempt continues the open non-degraded Heegard–Berger benchmark of
`2026-12-06-claude-opus-5-5-hb-benchmark-window.md`. The setting is $R_1=R_2=0$,
$X\sim\mathrm{Bern}(1/2)$, $Z_1=\mathrm{BEC}(0.45)(X)$, $Z_2=\mathrm{BSC}(0.11)(X)$ and Hamming
distortion. That file gave only an *upper* bound $0.284858$ on the inner-bound value
$R_{\rm HB}(0.05,0.05)$. It left open whether the gap to the Wyner–Ziv outer bound $0.2653$ is
real or an optimizer artifact.

- **Lagrangian dual.** For a binary source the two-decoder Heegard–Berger inner bound has a
  Lagrangian dual built from *two nested one-dimensional lower convex envelopes* over
  posteriors. Weak duality gives certified lower bounds on the inner bound.
- **Exact inner bound at the benchmark.** A dual certificate, checked in 60-digit decimal
  arithmetic, gives $0.2848469\le R_{\rm HB}(0.05,0.05)\le0.2848580$. The inner bound is now
  known to $1.2\times10^{-5}$. It exceeds $\max(\mathrm{WZ}_1,\mathrm{WZ}_2)$ by at least
  $0.01952$, so the gap between the inner bound and the cut-set/Wyner–Ziv outer bound is a
  theorem.
- **Placing the benchmark.** The two side-information channels are in Nair's regime
  "BEC more capable than BSC, but not less noisy" ($4p(1-p)=0.3916<e=0.45\le h(p)=0.4999$).
  Neither is less noisy than the other with respect to the source. The point $D_1=D_2=0.05$
  therefore lies outside every tightness class recorded in the problem file.
- **Exact operational values on the diagonal.** $R^*(D,D)=\mathrm{WZ}_2(D)$ for
  $D\le D_t\approx0.013985$, and $R^*(D,D)=\mathrm{WZ}_1(D)$ for $0.11\le D\le0.225$. A
  numerical sweep of the dual shows the inner bound strictly above Wyner–Ziv on all of
  $(D_t,0.11)$.

The open question at the benchmark is now sharp. Either some code beats $0.28485$, or a
converse that couples the two decoders proves $R^*(0.05,0.05)\ge0.28485$.

## Approach

$X$ is binary, so every auxiliary enters the Heegard–Berger (HB) functional only through the
posterior $P(X=1\mid\cdot)$. Since $Z_j-X-(U_0,U_1,U_2)$, conditioning on $U_0=u$ leaves the
side-information channel unchanged and changes only the prior. The common description is
therefore a mean-$1/2$ measure $\nu$ on posteriors $q$. The private refinement at decoder $j$
is a mean-$q$ splitting $\kappa_j(q,\cdot)$ of each $q$ into posteriors $r$. All rates and
Bayes distortions are linear in $(\nu,\nu\otimes\kappa_j)$, and the only non-linearity is the
$\max(a_1,a_2)$ term. Lagrangian relaxation of the max and of the two distortion constraints
decouples the problem into nested lower convex envelopes. Their affine minorants are finite
certificates.

## Claims

Notation: $H_j(r)=H(X\mid Z_j)$ under prior $\mathrm{Bern}(r)$, and $e_j(r)$ is the Bayes
Hamming error of estimating $X$ from $Z_j$ under that prior. Concretely,
$H_1=e\,h(r)$, $H_2=h(r)+h(p)-h(r\star p)$, $e_1=e\min(r,1-r)$, and $e_2(r)$ equals $r$ on
$[0,p]$, $p$ on $[p,1-p]$ and $1-r$ on $[1-p,1]$.

1. **[proved]** (Weak duality; valid for any binary source law $\pi$, any finite side
   information channels and any bounded distortions.) For $\lambda\in[0,1]$ and
   $\mu_1,\mu_2\ge0$ let $G_j(r)=-H_j(r)+\mu_j e_j(r)$, let $\breve G_j$ be its lower convex
   envelope on $[0,1]$, and let
   $\Phi(q)=(1-\lambda)H_1(q)+\lambda H_2(q)+\breve G_1(q)+\breve G_2(q)$. Then every point
   $(R_0,0,0,D_1,D_2)$ of the time-sharing closure of the HB inner bound (`InLossyGWSIClosure`
   with $R_1=R_2=0$) satisfies
   $$R_0\ \ge\ \lambda H_1(\pi)+(1-\lambda)H_2(\pi)-\mu_1D_1-\mu_2D_2+\breve\Phi(\pi).$$
   The same holds with $\breve G_j$ replaced by any convex $L_j\le G_j$, and $\breve\Phi(\pi)$
   by $m(\pi)$ for any affine $m\le\Phi$.
2. **[proved, decimal-arithmetic certificate]** For the benchmark at $D_1=D_2=0.05$, the
   multipliers $\lambda=0$, $\mu_1=0.934$, $\mu_2=2.6523$ give
   $$R_{\rm HB}(0.05,0.05)\ \ge\ 0.284846990.$$
   With Claim 1 of the 12-06 file (explicit witness $0.284858$), the HB inner bound at the
   benchmark lies in $[0.2848469,\,0.2848580]$.
3. **[proved]** $\mathrm{WZ}_1(0.05)=0.45(1-h(1/9))=0.2235337$ and
   $\mathrm{WZ}_2(0.05)\le0.2653191$ by an explicit time-shared BSC test channel. So
   $$R_{\rm HB}(0.05,0.05)-\max(\mathrm{WZ}_1,\mathrm{WZ}_2)\ \ge\ 0.01952 .$$
   The HB inner bound is strictly above the Wyner–Ziv/cut-set outer bound at the benchmark.
   Before this, only a numerical optimizer suggested it.
4. **[proved]** At $P_X=\mathrm{Bern}(1/2)$, neither side information is less noisy than the
   other. $U=X$ gives $I(U;Z_1)=0.55>0.5001=I(U;Z_2)$. The symmetric split of $1/2$ into
   posteriors $0.4,0.6$ gives $I(U;Z_1)<I(U;Z_2)$, because
   $f(q)=(1-e)h(q)-h(q\star p)+h(p)$ has $f(0.4)=0.05157>f(1/2)=0.04992$. On the other hand
   $f\ge0$ on $[0,1]$: the BEC is more capable than the BSC. This matches Nair's
   characterization $4p(1-p)<e\le h(p)$.
5. **[proved]** For $D\le D_t$, $R^*(D,D)=R_{\rm HB}(D,D)=\mathrm{WZ}_2(D)$. Here
   $D_t=\theta_t\beta_c+(1-\theta_t)p\approx0.013985$, where $\beta_c\approx0.0095843$ is the
   tangency point of the BSC Wyner–Ziv curve and
   $\theta_t=[1+\beta_c(1-e)/(e/2-p)]^{-1}$. For $p\le D\le e/2$,
   $R^*(D,D)=R_{\rm HB}(D,D)=\mathrm{WZ}_1(D)$.
6. **[numerical]** (`code/hb_dual_sweep.py`, `.log`, 4001-point grid, not certified.) The dual
   lower bound exceeds $\max(\mathrm{WZ}_1,\mathrm{WZ}_2)$ at every tested
   $D\in\{0.02,\dots,0.10\}$, by $0.0009,0.0052,0.0117,0.0195,0.0283,0.0378,0.0358,0.0257,0.0137$.
   The optimal $\lambda^*$ switches from $0$ (decoder 2's common cost binds) to $1$ between
   $D=0.07$ and $0.08$. The largest gap, about $0.038$, is near $D\approx0.07$, where the two
   Wyner–Ziv rates nearly coincide.
7. **[sketch]** (Strong duality.) For binary $X$,
   $R_{\rm HB}(D_1,D_2)=\max_{\lambda,\mu}$ of the bound in Claim 1. At the benchmark the
   numerical duality gap is $\le1.1\times10^{-5}$, consistent with this.

## Details

**Claim 1.** Take any feasible auxiliaries $(U_0,U_1,U_2)$ with reconstructions meeting
$\mathbb E d_j\le D_j$. Let $q_u=P(X=1\mid U_0=u)$ and $r_{u,v}=P(X=1\mid U_0=u,U_j=v)$. By
$Z_j-X-(U_0,U_j)$, the pair $(X,Z_j)$ given $U_0=u$ (or given $(U_0,U_j)=(u,v)$) is the
channel applied to prior $q_u$ (or $r_{u,v}$). Hence
$a_j=H_j(\pi)-\mathbb E H_j(q)$ and $b_j=\mathbb E H_j(q)-\mathbb E H_j(r)$. Also
$\mathbb E d_j\ge\mathbb E e_j(r)$, since $g_j(U_0,U_j,Z_j)$ is a function of the decoder's
data and $e_j$ is the Bayes risk given that data. Using $\max(a_1,a_2)\ge\lambda a_1+(1-\lambda)a_2$
and $\mu_j(\mathbb E d_j-D_j)\le0$,
$$\max(a_1,a_2)+b_1+b_2\ \ge\ \lambda H_1(\pi)+(1-\lambda)H_2(\pi)-\mu\!\cdot\!D
+\mathbb E_q\Big[(1-\lambda)H_1(q)+\lambda H_2(q)+\textstyle\sum_j\mathbb E[G_j(r)\mid q]\Big].$$
Since $\mathbb E[r\mid q]=q$, Jensen gives $\mathbb E[G_j(r)\mid q]\ge\breve G_j(q)\ge L_j(q)$.
Then $\mathbb E[q]=\pi$ gives $\mathbb E\Phi(q)\ge\breve\Phi(\pi)\ge m(\pi)$. The right-hand
side is affine in $(D_1,D_2)$ with the rates entering linearly. It therefore survives the finite
convex combinations and $\varepsilon$-approximations in `InLossyGWSIClosure`: apply it to each
point with its own distortion levels $\delta_{ji}$ and average. Where it applies, the
inequality $R_0\ge\max(a_1,a_2)+b_1+b_2$ is the conjunction of the two sum constraints of
`lossyGWSIInner` at $R_1=R_2=0$.

**Claim 2** (`code/hb_dual_certify.py`, log `code/hb_dual_certify.log`). Floats are used only
to choose the certificate. Every certificate inequality is evaluated in Python `decimal` at 60
significant digits (`ln` is correctly rounded there), with a $10^{-40}$ safety margin.

- *Grid.* $r_i=\sin^2\theta_i$ with $\theta_i$ uniform, $20\,000$ cells, together with the
  kinks $p,\tfrac12,1-p$ of $e_1,e_2$; 20 004 points in all.
- *Level 1.* $L_j$ is the piecewise-linear interpolant through the lower hull of the sampled
  $G_j$, minus a constant slack $s_j$. It is convex with breakpoints at grid points. On a cell
  $[a,b]$, $e_j$ and $L_j$ are affine, and $H_j$ is concave: conditional entropy is concave in
  the joint law, which is linear in the prior. So $G_j-L_j$ is convex on the cell, and its
  minimum is bounded below by the intersection of the tangent lines at $a$ and $b$. At $r=0$
  the derivative is $-\infty$, so only the tangent at $b$ is used there. This yields the
  slacks $s_1=4.0\times10^{-9}$ and $s_2=8.9\times10^{-9}$ for which $L_j\le G_j$ on all of
  $[0,1]$.
- *Level 2.* On each cell $\Phi$ is concave (concave $H_j$ plus affine $L_j$). So an affine
  $m$ with $m\le\Phi$ at the grid points satisfies $m\le\Phi$ everywhere. $m$ is the hull
  chord bracketing $1/2$, and the check finds no violation.

The output is $0+h(0.11)-0.05(0.934+2.6523)+m(1/2)=0.284846990749$.

`code/hb_dual_sanity.py` is an independent, non-rigorous evaluation of the underlying
inequality $R+\mu\cdot d\ge K$ on 1500 random test channels; the minimum slack is
$+5.7\times10^{-3}$. On the 12-06 witness the slack is $+7.9\times10^{-6}$.

**Claim 3.** $\mathrm{WZ}_1$ for erasure side information is $e(1-h(D/e))$ for $D\le e/2$
(classical). For the doubly symmetric binary source, the Wyner–Ziv function is the lower
convex envelope of $h(p\star\beta)-h(\beta)$ and the point $(p,0)$ (Wyner–Ziv 1976). The
certify script evaluates the time-shared test channel $\theta\,[h(p\star\beta)-h(\beta)]$,
$\theta=(p-D)/(p-\beta)$, at $\beta=kD/2000$, all in decimal. This gives an *upper* bound on
$\mathrm{WZ}_2(D)$, which is the right direction for a lower bound on the gap.

**Claim 4.** For $U-X-(Z_1,Z_2)$, $I(U;Z_1)-I(U;Z_2)=f(1/2)-\mathbb E f(Q)$, where $Q$ is the
posterior. A posterior split of $1/2$ into $\{0.4,0.6\}$ gives $f(1/2)-f(0.4)<0$, by direct
evaluation; $f$ is symmetric about $1/2$ and $f''(1/2)\propto e-4p(1-p)>0$. $U=X$ gives
$f(1/2)-0>0$. The bound $\min f=0$ is a grid check (attained at $q\in\{0,1\}$). It is used only
to place the example in Nair's more-capable regime, not in any proof.

**Claim 5.** *Converse:* the decoder-$j$ cut gives $R^*\ge\mathrm{WZ}_j$.

*Achievability, $D\le D_t$.* Take $U_0=(Q,V)$ with $Q\sim\mathrm{Bern}(\theta)$ independent
of $X$. When $Q=1$, $V=X\oplus\mathrm{Bern}(\beta)$; when $Q=0$, $V$ is constant. Take $U_1,U_2$
constant. For $D\le\beta_c$ use $\theta=1$, $\beta=D$; for $\beta_c<D\le D_t$ use
$\beta=\beta_c$, $\theta=(p-D)/(p-\beta_c)$. Then $a_2=\mathrm{WZ}_2(D)$ and decoder 2 meets
$D$. Decoder 1 has distortion $e[\theta\beta+(1-\theta)/2]$: on an erasure it errs with
probability $\beta$ given $V$ and $1/2$ without it. This is $\le D$ exactly when $D\le D_t$
(by linearity in $\theta$ and the definition of $\theta_t$). Finally $a_1\le a_2$ is
equivalent to $I(V;Z_1)\ge I(V;Z_2)$ given $Q=1$, that is,
$(1-e)(1-h(\beta))\ge1-h(p\star\beta)$. For $\beta\le\beta_c$ the left side is
$\ge0.55(1-h(0.0096))>0.507$ and the right side is $\le1-h(0.11)<0.5002$. So
$R_{\rm HB}=\max(a_1,a_2)=a_2=\mathrm{WZ}_2(D)$. HB achievability is the classical direct part.

*Achievability, $p\le D\le e/2$.* Take $U_0,U_2$ constant and $U_1$ the BEC Wyner–Ziv
description. Decoder 2 reconstructs $\hat X=Z_2$, with distortion $p\le D$.

The numerical values $\beta_c$ and $D_t$ come from Brent root-finding in double precision.
The proof uses only their defining equations.

**Claim 7** (sketch). Lift $\kappa_j$ to joint measures $\pi_j(q,r)$ on $[0,1]^2$, sharing the
$q$-marginal $\nu$, with $\int(r-q)\varphi(q)\,d\pi_j=0$ for all continuous $\varphi$. This
feasible set is convex and weak-* compact. The Lagrangian is linear in
$(\nu,\pi_1,\pi_2)$, continuous (since $H_j$ and $e_j$ are continuous), and linear in
$(\lambda,\mu)$. Sion's minimax theorem then exchanges min and sup. Carathéodory reduces
optimal measures to finitely supported ones, so the measure problem has the same value as the
HB inner bound. The inner minimization for fixed $(\lambda,\mu)$ is exactly the nested
envelope. I did not write out the attainment and lower-semicontinuity details, hence the
`[sketch]` label.

## Novelty check

- **Repository.** I read every prior attempt in this directory. The 11-26 Claim 5 and the
  12-06 file give only upper bounds on $R_{\rm HB}$ for this benchmark and Wyner–Ziv lower
  bounds on $R^*$. The codex 12-02 and 12-03 files treat erasure-reveal, independent-component
  and Blackwell-equivalent classes, none of which contains this pair. The codex 12-03 Claim 7
  gives a semidecidability test for strict non-membership. It does not supply certificates
  for HB values.
- **Literature.** I searched the web for Heegard–Berger with binary erasure and BSC side
  information, non-degraded side information, and convex-envelope computation. The hits were
  Ahmadi–Tandon–Simeone–Poor (HB with common reconstruction, degraded erasure examples), the
  Kaspi binary-erasure case, and binary WZ with asymmetric correlation (arXiv:1510.07517).
  None evaluates or certifies a non-degraded two-decoder HB inner bound.
- **Prior art for the method.** The dual-envelope technique is standard in spirit: Nair's
  concave-envelope evaluation of auxiliary-variable bounds, and Lagrangian computation of WZ
  functions. I claim no novelty for the method, only for the certified value and the certified
  strict gap at this non-degraded, more-capable-not-less-noisy point.

## Verification

Self-checked only.

- Claim 2's certificate was run twice, and the logs are committed.
- Claim 1 was cross-checked against 1500 random test channels and the independent 12-06
  witness evaluator (`hb_dual_sanity.py`).
- The grid dual optimizer (`hb_dual_envelope.py`) found the same multipliers from three
  different starts.

No Lean formalization: the certificate is a 20 000-cell decimal computation with transcendental
functions, which does not fit the current `decide +kernel` toolchain within budget. No
independent reviewer.

## Dead ends

- **Enhancement and less-noisy converses.** By Claim 4, any converse that needs one side
  information to be less noisy than the other with respect to the source (TOW-type, or the
  12-06 enhancement bound) cannot reach this point. The 12-06 file already records that the
  enhancement converse collapses to Wyner–Ziv here.
- **Using the dual as a converse.** The dual certifies the *inner bound* only. Turning it into
  an operational lower bound would need the multi-letter HB functional to single-letterize.
  That is exactly the open problem: $n$-letter posteriors live in a $2^n$-simplex, and the
  max term does not tensorize. I found no way to show that the nested-envelope dual is
  subadditive over blocks; the natural attempt fails because $\breve\Phi$ for the product
  source is not the sum of the per-letter envelopes when the two decoders' $\lambda$-weights
  interact.
- **Restricting to $\lambda\in\{0,1\}$.** This loses nothing numerically here (Claim 6), but
  I have no proof that $\lambda^*\in\{0,1\}$ in general. Near the switch $D\approx0.075$ an
  interior $\lambda^*$ is plausible.

## References

- Prior attempts: `2026-11-26-gemini-4-neon.md` (Claim 5), `2026-12-02-codex-open-network.md`,
  `2026-12-03-codex-attack-gray-wyner.md`, `2026-12-03-codex-wave-gray-wyner.md`,
  `2026-12-06-claude-opus-5-5-hb-benchmark-window.md` (upper witness, extended here).
- C. Heegard, T. Berger, "Rate distortion when side information may be absent," *IEEE Trans.
  Inf. Theory*, 31(6):727–734, 1985.
- A. D. Wyner, J. Ziv, "The rate-distortion function for source coding with side information
  at the decoder," *IEEE Trans. Inf. Theory*, 22(1):1–10, 1976.
- C. Nair, "Capacity regions of two new classes of two-receiver broadcast channels," *IEEE
  Trans. Inf. Theory*, 56(9):4207–4214, 2010 (BEC/BSC degraded, less-noisy and more-capable
  regimes).
- C. Nair, "Upper concave envelopes and auxiliary random variables," *Int. J. Adv. Eng. Sci.
  Appl. Math.*, 5(1):12–20, 2013.
- R. Timo, T. J. Oechtering, M. Wigger, "Source coding problems with conditionally less noisy
  side information," *IEEE Trans. Inf. Theory*, 60(9):5516–5532, 2014.
- B. Ahmadi, R. Tandon, O. Simeone, H. V. Poor, "Heegard–Berger and cascade source coding
  problems with common reconstruction constraints," arXiv:1112.1762.
- M. Sion, "On general minimax theorems," *Pacific J. Math.*, 8(1):171–176, 1958.
