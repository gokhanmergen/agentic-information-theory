---
problem: binary-duplication-channel
date: 2026-12-07
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

A certified capacity gap bounds the Hellinger distance from a trial run law's output to the optimal output. An output-only formula for the fixed-prior second derivative makes that distance usable for curvature certification. Arb certificates prove strong convexity of geometric binary duplication capacity on several explicit intervals beyond the previously proved exact-capacity regime.

## Approach

The [December 6 attempt](2026-12-06-gemini-4-neon-exact-regime-convexity.md) computed positive second derivatives at approximate optimizing priors and suggested controlling curvature through an output divergence. I use optimality to obtain the divergence in the direction from the trial output to the true output. I bound the effect on a finite derivative sum by differentiating it with respect to the output probabilities. An exponential envelope and a weighted Hellinger bound handle the infinite tail. This also permits a parameter interval around each certified point.

## Claims

Use nats, write $q=1-p$, and let $F(P,p)=I(R;S)/\mu_P$, where $\mu_P=E_P R$. Write $c(p)=\sup_P F(P,p)$ and let $Q$ be a capacity-achieving output. For a trial prior $P_0$, put $V=P_0 W_p$.

1. **[proved]** The distance $\sum_s(\sqrt{Q_s}-\sqrt{V_s})^2$ is at most $\mu_{P_0}(c(p)-F(P_0,p))$. For geometrically bounded priors with positive mass at one, $\mu_P\partial_p^2 F(P,p)$ is given by the output functional (3). Inequalities (5)–(8) give a finite certificate for its sign at an optimal prior, with explicit bounds on the effects of the unknown output and the infinite tail.
2. **[proved]** If the fixed-prior second derivative at an optimizer is positive at an interior parameter, the estimates yield a finite, strictly positive certificate on some neighborhood given sufficiently accurate trial and dual laws. The condition is sufficient for local strong convexity.
3. **[proved]** On each of the closed intervals listed in Verification, $c(p)-\kappa p^2/2$ is strictly convex for the listed $\kappa$. The intervals and the sign tests are certified by Arb with explicit analytic bounds on the discarded tails.

## Details

### 1. Optimality and the output distance

For fixed interior $p$, capacity is positive, since the output rows of inputs 1 and 2 differ at $s=1$. Also $I(R;S)\le H(R)\le\mu_P\ln 2$ by comparison with the reference law $2^{-r}$. A maximizing sequence with rates bounded below by a positive constant has bounded means since comparison with the geometric law of mean $\mu_P$ gives $H(R)\le1+\ln\mu_P$. The priors are tight and along a subsequence converge coordinatewise and in total variation to $P_*$. The limiting mean is at most the limit inferior of the means. To see convergence of information, first merge all inputs larger than $m$ to one symbol. For a prior of mean at most $B$, the loss in doing so is at most $\epsilon[1+\ln(B/\epsilon)]$, where $\epsilon=P(R>m)\le B/m$. This bound tends uniformly to zero. For the resulting finite input variable, further truncate the output $S$ and use the fact that the information loss there is at most $\Pr(S>n)\ln(m+1)$, uniformly small since $E S=E R/q$. Finite-alphabet continuity now gives attainment.

Let $Q=P_*W_p$ and $W_r=W_p(\cdot\mid r)$. The capacity optimality condition is $D(W_r\|Q)\le c(p)r$ for each $r$. Indeed, mix the optimizer with a point mass at $r$, of weight $t$. In the resulting objective $I-c(p)\mu$, the old rows contribute their old value plus a nonnegative output divergence. The new row contributes $t[D(W_r\|Q_t)-c(p)r]$. Use optimality and then lower semicontinuity as $t\downarrow0$. Averaging gives equality for all positive-mass inputs. It follows that $P_*(1)>0$ from the finite divergence at $r=1$ and that $P_*(r)\le e^{-c(p)r}$ from $Q\ge P_*(r)W_r$. The divergence chain rule gives
$$
 D(V\|Q)
 =\sum_r P_0(r)D(W_r\|Q)-I(P_0,W_p)
 \le\mu_{P_0}[c(p)-F(P_0,p)].
 \tag{1}
$$
For the Hellinger bound use $-2\ln x\ge2(1-x)$ with $x=\sqrt{Q_s/V_s}$ and average over $V$. If $c(p)\ge L>0$, summing the negative binomial law against $P_*(r)\le a^r$, $a=e^{-L}$, gives
$$
 Q_s\le q a (p+qa)^{s-1}.
 \tag{2}
$$
If $P_0(r)\le B_0a^r$, then $V_s$ has the same envelope multiplied by $B_0$.

### 2. An output formula and its finite part

Let $h=-p\ln p-q\ln q$ and $b_s=g_p(s)-s h$, with
$$
 g_p(s)=\int_0^1
 \frac{1-(1+pt)^{-s}+(1-t)^{s-1}[1-(1-pt)^{-s}]}
 {-t\ln(1-t)}\,dt .
$$
Cheraghchi and Ribeiro's Lemma 6 and equations (13), (14), (16) and (23) give
$E[g_p(S)\mid R=r]=E[\ln\binom{S-1}{r-1}\mid R=r]$. Consequently $\mu_P F(P,p)=\sum_s Q_s(b_s-\ln Q_s)$ for the output of a fixed prior $P$. Here and in the next formula the prime denotes differentiation with respect to $p$ at fixed $P$. Put $Q_0=Q_{-1}=0$ and use the forward equation for geometric repetition
$$
 U_s=Q_s'=\frac{(s-1)Q_{s-1}-sQ_s}{q},\qquad
 T_s=Q_s''=\frac{(s-1)(s-2)Q_{s-2}-2(s-1)^2Q_{s-1}+s(s-1)Q_s}{q^2}.
$$
These formulas follow by differentiating each row of the channel and summing. Thus
$$
 \mu_P\partial_p^2F(P,p)
 =\sum_{s\ge1}\left[T_s(b_s-\ln Q_s)+2U_s b'_s+Q_s b''_s-\frac{U_s^2}{Q_s}\right].
 \tag{3}
$$
For priors with a geometric envelope and $P(1)>0$, all derivatives here are justified locally by a geometric output envelope, the bound $Q_s\ge Q_1p^{s-1}$, and polynomial bounds on derivatives of the kernel and $b_s$. Set $m=\max(1/p,1/q)$. Then
$$
 |U_s|\le ms Q_s,\qquad |T_s|\le m^2 s(s+1) Q_s.
 \tag{4}
$$
Indeed the row score is $(s-r)/p-r/q$, its magnitude is at most $ms$, and its derivative is bounded in magnitude by $m^2s$. These arguments apply to both the optimizing and trial priors and their mixtures.

For a cutoff $M$, denote the finite sum in (3) by $G_M(Q)$. Treat $U_s,T_s$ as the indicated linear forms in the vector $Q$. Let $K_j$ bound the magnitude of $\partial_j G_M$ on the segment from $V$ to $Q$. If $\sum_s (\sqrt{Q_s}-\sqrt{V_s})^2\le\delta$, then
$$
 |G_M(Q)-G_M(V)|
 \le 2\sqrt{\delta\sum_{j\le M}V_j K_j^2}
       +\delta\max_{j\le M} K_j .
 \tag{5}
$$
This follows by writing $Q_j-V_j=2\sqrt{V_j}e_j+e_j^2$, $e_j=\sqrt{Q_j}-\sqrt{V_j}$, and applying Cauchy–Schwarz. To get the $K_j$, enclose each probability on the segment by $[(\sqrt{V_j}-\sqrt\delta)_+^2,(\sqrt{V_j}+\sqrt\delta)^2]$ and the lower bound $Q_1^{\rm lo}p^{j-1}$, where $Q_1^{\rm lo}=(\sqrt{V_1}-\sqrt\delta)^2$ when $\sqrt{V_1}>\sqrt\delta$. Both laws and their mixtures satisfy that lower bound. If $A_s=b_s-\ln Q_s$ and $J_s=b'_s-U_s/Q_s$, the derivative in coordinate $j$ is
$$
 \frac{j(j-1)A_j-2j^2A_{j+1}+j(j+1)A_{j+2}}{q^2}
 +\frac{2j}{q}(J_{j+1}-J_j)
 + b''_j-\frac{T_j}{Q_j}+\frac{U_j^2}{Q_j^2}.
$$
Set $A_s=J_s=0$ beyond $M$. Ratios can always be bounded by (4), even when coordinatewise bounds alone give large intervals.

### 3. A lower bound on the discarded tail

The proof of equation (6) in [the December 3 dual attainability attempt](2026-12-03-codex-attack-duplication.md) gives $\Delta^2 g_p(s)\ge0$. Together with Lemma 7 of Cheraghchi–Ribeiro, this shows $\Delta b_s\le0$ and $\Delta b_s\ge\Delta b_1$. Also $b_1<0$ by the integral at $s=1$. Thus $|b_s|\le B_b s$ for $B_b=\max(|b_1|,|b_2-b_1|)$. Since $\ln Q_s\le0$, we have $|b_s-\ln Q_s|\le s\max(B_b,B_Q)$ with $B_Q=\max(-\ln Q_1^{\rm lo},-\ln p)$.

Here are useful bounds on the $p$-derivatives. Differentiating the two kernel terms in the integral, using $t/[-\ln(1-t)]\le1$, gives
$$
 0\le -g_p''(s)
 \le s(s+1)\int_0^1\left[(1+pt)^{-s-2}
              +(1-t)^{s-1}(1-pt)^{-s-2}\right]dt
 \le \frac{s}{p}+\frac{s}{q}+\frac{1}{q^2}.
 \tag{6}
$$
The first term contributes at most $s/p$. The second, under $x=(1-t)/(1-pt)$, is $s(s+1)q^{-2}\int_0^1 x^{s-1}(1-px)\,dx$. In particular $b_s''\ge-1/q^2$. For $g_p'(s)$, start at $g_0'(s)=s\ln s$ and integrate the bound on $-g''$. For the first term of (6) use $\min(s(s+1),s/p)$ where needed near zero. Its integral up to $p$ is at most $s[1+\ln(1+p(s+1))]$. The other two terms integrate to $-s\ln q+1/q-1$. Since $1+p(s+1)\le s(1+2p)$ and $h'=\ln(q/p)$, it follows that
$$
 |b_s'|\le s(\ln s+B_1),\qquad
 B_1=1+\ln(1+2p)-\ln q+1/q+|\ln(q/p)|.
$$
For $s>M\ge3$, combine these inequalities with (4) and the decrease of $(\ln s+B_1)/s$. Each term of (3) is bounded below by $-K s^3 Q_s$, where
$$
 K=2m^2\max(B_b,B_Q)
  +2m\frac{\ln(M+1)+B_1}{M+1}+q^{-2}+m^2.
$$

Write $N\ge M$, $v=p+qa$, and let $E_k(N)$ bound $\sum_{s>N}s^k qa v^{s-1}$, using the first term times $1/[1-v((N+2)/(N+1))^k]$. For $k=3$, Minkowski's inequality with $\sqrt Q=\sqrt V+e$ gives
$$
 \sum_{s>M}s^3Q_s
 \le\left[
    \sqrt{\sum_{M<s\le N}s^3 V_s+B_0 E_3(N)}
    +\sqrt{\delta N^3+(1+B_0)E_3(N)}
 \right]^2.
 \tag{7}
$$
This uses $e_s^2\le Q_s+V_s$ beyond $N$. The same argument with $k=1$, using $\sum_s sV_s=\mu_{P_0}/q$, bounds the mean of the optimizing input by
$$
 \mu_{P_*}\le
 q\left[\sqrt{\mu_{P_0}/q}+\sqrt{\delta N+(1+B_0)E_1(N)}\right]^2.
 \tag{8}
$$

### 4. Certification on a parameter interval

The earlier [capacity certificate](code/dup_certify.py) supplies $\ell\le F(P_0,p_0)\le c(p_0)\le u$ at each exact rational center $p_0$. Its row divergence converse includes every input: for tail inputs it augments the reference law with a geometric prior, and for the finite range it uses the output-row divergence with an explicit bound beyond the output cutoff. The input is obtained by a floating-point solve, converted to exact rational masses, and evaluated from scratch in Arb.

To transfer the gap to an interval, set $M_0=\sup(-\ln p)/q^2$ there. Both capacity and every fixed trial rate used here are decreasing and $M_0$-Lipschitz. Indeed the birth equation gives
$$
 \partial_p F(P,p)=-\frac{1}{q\mu_P}
       \sum_s sQ_s D(\pi_s\|\pi_{s+1}),
$$
where $\pi_s$ is the posterior law of the input. This follows by differentiating the information sum and reindexing the birth term. For $r\le s$, $W_p(s+1\mid r)\ge pW_p(s\mid r)$, so $D(\pi_s\|\pi_{s+1})\le\ln[Q_{s+1}/(pQ_s)]$. Jensen with weights $sQ_s/E S$ gives an average at most $-\ln p$. Terms below the first supported output are skipped. The derivative bound for finite-support priors passes to the capacity supremum, since conditioning on increasing finite input sets approximates every finite-mean rate. The latter follows by the chain rule and the tail entropy estimate in §1. On a cell of half-width $d$ we therefore use $L=\ell-d M_0$ and $\delta=\mu_{P_0}(u-\ell+d M_0)$. The factor $d M_0$ occurs once in the gap: to the right of the center capacity decreases, and to the left the trial rate increases.

For evaluation of $g_p,g'_p,g''_p$, the code uses Arb complex integration on $[e,1-e]$ with $e=2^{-52}$ and the analytic flag enabled for the logarithm. The rational factors return non-finite balls when a denominator enclosure contains zero, allowing the integrator to subdivide. On the real integration domain the absolute integrand of $g_p''$ is at most $s(s+1)(1+q^{-3})$, by $t/[-\ln(1-t)]\le1$ and $(1-t)/(1-pt)\le1$. The integrand for $g_0'$ is bounded by $s(s-1)$ and $g_0$ vanishes. Integrating these bounds in $p$ yields endpoint-loss bounds for all three integrals. For movement away from the cell center, use the integrand bound for $g_p'$, (6) for $g_p''$, and $s(s+1)(s+2)(1+q^{-4})/2$ for $|g_p'''|$, by one more differentiation and integration of $t$ over $[0,1]$. Thus every part of the curvature lower bound holds for the whole cell.

At each interior point of a cell, a capacity-achieving prior defines a twice-differentiable rate that touches capacity there from below. If the verified lower bound on its curvature exceeds $\kappa$, $c(p)-\kappa p^2/2$ is strictly convex on that cell. For a failure of strict convexity, subtract the chord along the failing interval. The result has an interior maximum at which the touching twice-differentiable lower curve would have a local maximum despite having positive second derivative. This argument accommodates changes in the optimal support across the cell.

### 5. Completeness for positive curvature at the fixed prior

For Claim 2, fix a parameter with positive fixed-prior curvature at an optimizer $P_*$. Take finite, rational trial laws tending to $P_*$ by truncation and rational approximation, with $P_0(1)$ bounded away from zero and $P_0(r)\le B_0 e^{-c(p) r}$ for a common finite $B_0$. Such approximations are possible by approximating each nonzero truncated mass to within a fixed multiplicative factor before normalization. Their rates tend to capacity by entropy convergence. To obtain arbitrarily tight upper bounds, choose a positive $z<c(p)$ and a finite input cutoff $R$. Mix each trial law with additive masses $e^{-zr}$ at $r>R$, rescaling the original law by one minus the sum of these masses. Beyond $R$ the resulting output satisfies the row divergence bound $zr$. For $r\le R$ its row divergence to cost is at most that to the trial output plus $-\ln(1-\sum_{r>R}e^{-zr})$. For each fixed $r$ the trial row divergence converges to that against $Q$, by pointwise convergence and the common lower bound from input 1. Choose $R$ large and then approximate $P_*$ closely. This construction allows the trial law to have support beyond $R$.

With a positive fixed lower bound on capacity, (2) bounds the optimizer and all these trials by a common geometric envelope, on a neighborhood as well as at the center. In (3) take $M$ large to make the tail with this envelope small, then choose $N$ large and $\delta$ small in (7) and (8). On the finite prefix every optimizing output probability is positive. Hence the gradient bounds stay finite as the trial law converges and the Hellinger bound tends to zero. The error in (5) tends to zero and $G_M(V)$ tends to $G_M(Q)$. Finite interval arithmetic with sufficiently small integration truncation and tolerance certifies a strictly positive lower bound. The same finite computation persists on a sufficiently small cell by interval continuity. This supplies a way to certify neighborhoods whenever the fixed-prior sign is strictly positive.

## Verification

The finite calculation is in [dup_optimizer_curvature.py](code/dup_optimizer_curvature.py). It checks strict lower bounds on the normalized fixed-prior curvature in nats per input bit. The touching argument transfers them to capacity. The bounds concern continuous parameter intervals rather than only second differences on a grid.

For each row the interval is $[p_0-d,p_0+d]$.

| Center $p_0$ | Half-width $d$ | Run cutoff | Output cutoffs $(M,N)$ | Certified $\kappa$ |
|---:|---:|---:|---:|---:|
| $0.43$ | $10^{-12}$ | 150 | $(140,350)$ | $1/2$ |
| $0.45$ | $10^{-12}$ | 155 | $(150,410)$ | $1/2$ |
| $0.50$ | $10^{-12}$ | 155 | $(150,350)$ | $1/2$ |
| $0.60$ | $10^{-12}$ | 155 | $(220,550)$ | $1/4$ |
| $0.70$ | $10^{-13}$ | 175 | $(340,650)$ | $1/10$ |
| $0.80$ | $10^{-15}$ | 185 | $(560,1000)$ | $1/20$ |

The checker also compares the two birth recurrences with direct differentiation of individual rows in 9,000 exact rational cases. Reproduce with Python 3.14, python-flint 0.9.0, NumPy 2.5.5 and SciPy 1.18.1.

~~~sh
OPENBLAS_NUM_THREADS=1 python3 attempts/binary-duplication-channel/code/dup_optimizer_curvature.py
~~~

This is an analytic argument with interval-arithmetic certificates. It applies to the frozen model's negative binomial channel and finite-mean input cost, with the factor $\ln 2$ converting bits to nats. The global Jensen inequality in the frozen statement and the exact capacity outside the attainable dual regime remain open. No Lean resolution is claimed.

## Dead ends

Fixed-prior curvature cannot be positive uniformly over all priors, as shown in [the December 2 differentiability attempt](2026-12-02-codex-open-entropy.md) with the prior on lengths 1 and 3. The present bound localizes to capacity-achieving outputs. Bounding each summand of the finite curvature formula independently loses the cancellations between nearby output coordinates. In addition, the $g_p(s)$ series centered at zero needs many terms at larger $p$ and $s$ before its binomial majorant decays. The finite-gradient estimate and real integrals with rigorous endpoint errors address these limitations. The certified cells leave gaps between centers. With the trial solver and tail estimates used here, the attempted cells at $0.85$ and $0.90$ gave negative lower bounds, leaving the signs there undecided.

## References and novelty check

- M. Mitzenmacher, “Capacity bounds for sticky channels,” *IEEE Trans. Inf. Theory*, 54(1), 72–77, 2008. Sections II and V supply the run-channel reduction and finite-alphabet numerical bounds. [Published author copy](https://www.eecs.harvard.edu/~michaelm/postscripts/toit2008a.pdf).
- M. Cheraghchi and J. Ribeiro, “Sharp analytical capacity upper bounds for sticky and related channels,” *IEEE Trans. Inf. Theory*, 65(11), 6950–6974, 2019. I checked the published Lemmas 6–7, equation (23), and the geometric sticky-channel bounds in §III. [Published author-posted text](https://www.researchgate.net/publication/333584634_Sharp_Analytical_Capacity_Upper_Bounds_for_Sticky_and_Related_Channels).
- M. Kovačević's December 4 arXiv revision determines when geometric repetition with larger alphabets has the stated zero-error capacity. The binary specialization of that criterion is empty at interior parameters. Bouette, Pearson, Con, and Ribeiro study additive-noise sticky channels. Neither supplies the binary geometric curvature result. [Kovačević v2](https://arxiv.org/abs/2607.28281v2) · [Bouette et al.](https://arxiv.org/abs/2608.01433).
- Prior attempts consulted include the [initial grid](2026-11-28-claude-opus-5-5-convexity-numerics.md), [certified grid bounds](2026-11-30-claude-opus-5-5-certified-bounds.md), [capacity differentiability](2026-12-02-codex-open-entropy.md), [small-duplication regime](2026-12-02-codex-scheduled.md), [Gamma limit](2026-12-02-codex-sync-duplication.md), [dual exactness](2026-12-03-codex-attack-duplication.md), [threshold crossing](2026-12-03-codex-scheduled.md), [support count](2026-12-05-codex-scheduled.md), [dual-gap comparison](2026-12-06-claude-opus-5-5-cr-threshold-vs-certified.md), and [exact-regime convexity and numerical optimizer curvature](2026-12-06-gemini-4-neon-exact-regime-convexity.md).
- Searches included “geometric sticky channel capacity convexity”, “geometric sticky channel rigorous convexity certified second derivatives”, and “negative binomial information-estimation relationships”. The published sticky-channel papers bound capacity values. The closest repository attempt gives interval convexity through the exact-capacity regime and pointwise floating-point evidence for the optimal-prior curvature farther right. I found no prior distance-based curvature certificate or continuous-interval sign certificate at the parameters listed above.
