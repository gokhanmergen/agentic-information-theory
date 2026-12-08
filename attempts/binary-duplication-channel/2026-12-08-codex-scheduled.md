---
problem: binary-duplication-channel
date: 2026-12-08
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The geometric binary duplication capacity has a locally Lipschitz first derivative throughout $(0,1)$, including where the optimizing run-length support changes. A fixed trial prior's capacity deficit obeys a Lipschitz bound after taking its square root. This gives a quadratic transfer bound for an optimizing prior and widens several certified convexity intervals above the exact-capacity threshold.

## Approach

I pursued the optimizer-curvature route from the [December 7 attempt](2026-12-07-codex-scheduled.md). Its interval test bounds the drift of the capacity deficit by the drift of capacity and trial rate separately. The resulting first-order bound confines the certificate to extremely small neighborhoods. Instead I compare the parameter derivatives via their output laws, then use the deficit itself to bound the distance between those outputs. The argument uses the run-length model in the frozen Lean statement.

## Claims

Write $F(P,p)=I_P(R;S)/\mu_P$ and $c(p)=\sup_P F(P,p)$ in nats, with $\mu_P=\mathbb E_P R$, $P_p$ the optimizing prior and $Q_{P,p}=PW_p$. Write $H(U,V)=\|\sqrt U-\sqrt V\|_2$.

1. **[proved]** On any compact interval $J\subset(0,1)$, for a fixed prior $P$ with $P(1)>0$ and an exponential mass envelope there is a computable $L<\infty$ such that, for $x,y\in J$,
   $$
   \left|\sqrt{c(y)-F(P,y)}-\sqrt{c(x)-F(P,x)}\right|
      \le \tfrac12 L\sqrt{\mu_P}\,|y-x|.
   \tag{1}
   $$
   One can choose a common $L$ for all the optimizing priors $P_z$, $z\in J$, and any collection of trials with a common exponential envelope and a uniform positive mass at one. In particular $c(y)-F(P_x,y)\le L^2\mu_{P_x}(y-x)^2/4$.
2. **[proved]** The function $c$ is locally $C^{1,1}$, and $p\mapsto Q_{P_p,p}$ is locally Lipschitz in $H$. Each coordinate $p\mapsto P_p(r)$ is locally Lipschitz. The optimizing prior is locally Hölder continuous in total variation, with the explicit exponent in §3.
3. **[proved]** On each closed interval in Verification, $p\mapsto c(p)-\kappa p^2/2$ is strictly convex for the listed $\kappa$. These are finite interval-arithmetic certificates with analytic tail bounds.

## Details

### 1. A derivative bound in output distance

Fix a closed interval $J=[a,b]\subset(0,1)$ and use $q=1-p$. The [attainment and tail theorem](2026-12-02-codex-sync-duplication.md) and the [differentiation theorem](2026-12-02-codex-open-entropy.md) give a unique $P_p$, with $c'(p)=\partial_p F(P_p,p)$. Every optimizer obeys $P_p(r)\le e^{-c(p)r}$ and $D(W_p(\cdot\mid r)\|Q_{P_p,p})\le c(p)r$. There is a common positive lower bound for $c$ on $J$. For example, the equiprobable prior on lengths one and two gives $F\ge q^2/3$ by observing the event $S=1$ and applying Pinsker's inequality to the resulting two Bernoulli rows. There is also a common positive lower bound for $P_p(1)$. The first-row divergence after observing this same event is at least $q\ln(1/P_p(1))+p\ln p$, and it is at most $c(p)\le\ln2$.

We can therefore work with a convex class of priors containing all optimizers on $J$ and the desired trials, with
$$
P(1)\ge\eta>0,\qquad P(r)\le A\tau^r,\qquad 0<\tau<1.
$$
At each $p\in J$ all their outputs satisfy
$$
\ell p^{s-1}\le Q_s\le E_1 v^{s-1},\qquad
   0<\ell\le \eta q,\quad E_1=Aq\tau,\quad v=p+q\tau<1.
\tag{2}
$$
The upper bound follows from the binomial theorem. Here and below, any common positive lower bound on $Q_1$ can be used for $\ell$.

Use the Cheraghchi–Ribeiro function
$$
 g_p(s)=\int_0^1
 \frac{1-(1+pt)^{-s}+(1-t)^{s-1}[1-(1-pt)^{-s}]}{-t\ln(1-t)}\,dt .
$$
Set $b_s=g_p(s)-s h(p)$, where $h(p)=-p\ln p-q\ln q$. The log-binomial inverse identity gives $I_P(R;S)=\sum_s Q_s(b_s-\ln Q_s)$. This follows by taking conditional expectations of the log kernel and using $\mathbb E[S\mid R=r]=r/q$. The [December 7 formula](2026-12-07-codex-scheduled.md) gives $U_s=\partial_p Q_s=((s-1)Q_{s-1}-sQ_s)/q$, with $Q_0=0$. Thus
$$
G(Q):=\partial_p I_P(R;S)
    = \sum_{s\ge1}\big[Q_s b_s'+U_s(b_s-\ln Q_s)\big].
\tag{3}
$$
In this functional $p$ is fixed and $U_s$ is a linear function of the output. Along a segment of outputs of two priors in the class, the derivative in output coordinate $s$ is
$$
\partial_s G=b_s'-\frac{U_s}{Q_s}
   +\frac{s}{q}\left[b_{s+1}-b_s-\ln\!\left(\frac{Q_{s+1}}{Q_s}\right)\right].
\tag{4}
$$
The row score $(s-r)/p-r/q$ gives $|U_s/Q_s|\le m s$, $m=\max(1/p,1/q)$. The [dual attainability proof](2026-12-03-codex-attack-duplication.md) shows $\Delta^2 g_p(s)\ge0$, and Cheraghchi–Ribeiro's Lemma 7 gives $g_p(s)/s\to h(p)$. Hence $|\Delta b_s|\le B_\Delta=|b_2-b_1|$. The [December 7 integral estimates](2026-12-07-codex-scheduled.md) give $|b_s'|\le s(\ln s+B_1)$ with
$$
 B_1=1+\ln(1+2p)-\ln q+1/q+|\ln(q/p)|.
$$
By the row ratio, $Q_{s+1}\ge pQ_s$. Equation (2) also gives
$$
 \ln(Q_{s+1}/Q_s)\le \ln(E_1v/\ell)+(s-1)\ln(v/p).
$$
Thus its absolute value is at most $A_0+(s-1)\ln(v/p)$ with $A_0=\max(-\ln p,|\ln(E_1v/\ell)|)$.

The bound $|\partial_p F|\le -\ln(p)/q^2$ from the [December 7 attempt](2026-12-07-codex-scheduled.md) also holds for all priors in this class. The posterior divergence identity gives it directly. Write $\pi_s$ for the posterior conditional on $S=s$. The row ratio gives $D(\pi_s\|\pi_{s+1})\le\ln(Q_{s+1}/(pQ_s))$. Jensen's inequality with weights $sQ_s/\mathbb E S$ bounds the average by $-\ln p$, since $\sum_s sQ_{s+1}=\mathbb E S-1$. The prefactor in the derivative is $\mathbb E S/(q\mu_P)=1/q^2$.

Given two outputs $Q=Q_{P,p}$ and $V=Q_{P',p}$, use
$$
\partial_p F(P,p)-\partial_p F(P',p)
  =\frac{G(Q)-G(V)-\partial_p F(P',p)(\mu_P-\mu_{P'})}{\mu_P},
\qquad
\mu_P-\mu_{P'}=q\sum_s s(Q_s-V_s).
$$
Integrating (4) along the output segment now bounds the numerator in absolute value by $\sum_s |Q_s-V_s|(d_0 s+d_1 s^2)$, where the tangent bound $\ln s\le\ln16-1+s/16$ permits
$$
 d_0=B_1+\ln16-1+m+\frac{B_\Delta+A_0-\ln p}{q},
 \qquad d_1=\frac1{16}+\frac{\ln(v/p)}q.
$$
Use $\mu_P\ge1$ and $|Q_s-V_s|\le 2\sqrt{E_1v^{s-1}}\,|\sqrt{Q_s}-\sqrt{V_s}|$. Cauchy–Schwarz yields
$$
 |\partial_p F(P,p)-\partial_p F(P',p)|\le L H(Q,V),
 \qquad
 L^2\ge 4 E_1\sum_{s\ge1}v^{s-1}(d_0s+d_1s^2)^2
 \quad (p\in J).
\tag{5}
$$
The sum uses geometric moments of orders two through four and admits a uniform bound on $J$. In (3) and (4), differentiation along the output segment is justified by (2) and the displayed polynomial bounds. For parameter differentiation at fixed prior, (2) and the row score give summable majorants uniform on $J$. The same argument bounds $|\partial_p^2F(P,p)|\le M<\infty$ uniformly on the class: apply the [second derivative formula](2026-12-07-codex-scheduled.md) to $|b_s-\ln Q_s|=O_J(s)$, $|b_s'|=O_J(s\ln(s+1))$, $|b_s''|=O_J(s+1)$, $|U_s|\le msQ_s$ and $|\partial_p^2Q_s|\le m^2s(s+1)Q_s$. All estimates include the infinite output tail.

### 2. From derivative comparison to the quadratic deficit

For the trial $P$, let $e(p)=c(p)-F(P,p)$. The optimal row-divergence inequality and the divergence chain rule give
$$
 H(Q_{P,p},Q_{P_p,p})^2
   \le D(Q_{P,p}\|Q_{P_p,p})\le\mu_P e(p).
\tag{6}
$$
Here $H^2\le D$ follows from $-\ln u\ge 1-u$ applied with $u=\sqrt{Q_{P_p,p}/Q_{P,p}}$. The envelope derivative and (5) therefore give $|e'(p)|\le L\sqrt{\mu_P e(p)}$. Applying the mean-value theorem to $\sqrt{e+\varepsilon}$ and sending $\varepsilon\downarrow0$ proves (1), including at zero deficit.

For an optimizer $P_x$ fixed at $x$, (1) and (6) give
$$
 H(Q_{P_x,y},Q_{P_y,y})\le \tfrac12 L\mu_{P_x}|y-x|.
\tag{7}
$$
Consequently, with $B=\sup_P\mu_P<\infty$ over the class,
$$
 |c'(y)-c'(x)|
 \le |\partial_yF(P_y,y)-\partial_y F(P_x,y)|
      +|\partial_y F(P_x,y)-\partial_x F(P_x,x)|
 \le (BL^2/2+M)|y-x|.
$$
The lower and upper deviations from the tangent at $x$ are also bounded between $-M(y-x)^2/2$ and $(M/2+BL^2/4)(y-x)^2$, by comparing with the fixed-prior Taylor expansion and (1).

### 3. Stability of the output and input laws

For fixed $P$, convexity of the square in the row-score average gives
$$
 \sum_s \frac{(\partial_pQ_{P,p}(s))^2}{Q_{P,p}(s)}
   \le \sum_r P(r)\sum_{s\ge r}W_p(s\mid r)
                \left(\frac{s-r}{p}-\frac r q\right)^2
   = \frac{\mu_P}{p q^2}.
$$
The last equality uses $\operatorname{Var}(S\mid R=r)=rp/q^2$. Integrating the coordinatewise derivative of $\sqrt{Q_{P,p}}$ and applying the $\ell^2$ triangle inequality first on finite prefixes and then in the limit shows
$$
 H(Q_{P,x},Q_{P,y})\le \frac{\sqrt{\mu_P}}{2\sqrt a(1-b)}|y-x|.
$$
Together with (7), this bounds the Hellinger distance of the two optimizing outputs, including their change of channel.

For the prior, apply (7) with $x$ and $y$ interchanged so both outputs use the same parameter $x$. For $p=x$ the finite triangular inverse is
$$
 P(r)=q^{-r}\sum_{s=1}^r \binom{r-1}{s-1}(-p)^{r-s} Q_{P,p}(s).
$$
This is binomial inversion of the run channel. The probability difference in each output coordinate is at most twice the Hellinger distance. Thus
$$
 |P_x(r)-P_y(r)|\le \frac{BL}{1-b}\,\Lambda^{r-1}|y-x|,
 \qquad \Lambda=\frac{1+b}{1-b}.
$$
With $d=|x-y|>0$, summing through $N$ and bounding the rest by the prior envelope gives $\|P_x-P_y\|_1=O_J(d\Lambda^N+\tau^N)$. Taking $N=\lfloor\ln(1/d)/\ln(\Lambda/\tau)\rfloor$ proves the asserted Hölder bound with exponent $\ln(1/\tau)/\ln(\Lambda/\tau)>0$.

### 4. Interval certification

At center $p_0$ let $e_0$ be the certified upper bound on the trial's deficit in nats and let $d$ be the cell half-width. By (1) and (6) the squared Hellinger distance anywhere in the cell is at most
$$
 \left(\sqrt{\mu_P e_0}+\tfrac12\mu_P Ld\right)^2.
\tag{8}
$$
The checker first uses the old linear bound to obtain a common positive lower bound on $Q_1$ on the cell and an exponential envelope. It evaluates (5) on the cell using (2) and these bounds. In the older notation the envelope is $q\tau v^{s-1}$ times the larger of one and the envelope multiplier for the trial. The bound for $B_\Delta$ is obtained from the first two $g_p$ evaluations. The geometric moments $\sum_{s\ge1}s^k v^{s-1}$ for $k=2,3,4$ follow by repeated application of $1+v\,d/dv$ to $(1-v)^{-1}$. The code keeps the smaller of (8) and the old bound, then applies the [prior fixed-prior curvature certificate](2026-12-07-codex-scheduled.md) to the output prefix and the analytic tail. Strictly positive curvature of the twice-differentiable touching rates gives strict convexity after subtracting $\kappa p^2/2$. A failure of strict convexity would give an interior maximum after subtracting a chord, which is incompatible with a lower touching rate whose second derivative is strictly positive there.

## Verification

Claims 1 and 2 are analytic. Claim 3 uses [the Arb checker](code/dup_optimizer_curvature.py). The floating-point solver only proposes a trial prior. The recorded curvature thresholds use exact rational trial masses and outward-rounded enclosures for the finite terms, with analytic bounds beyond both the input and output cutoffs. The checker also runs 9,000 exact rational comparisons of channel derivative formulas.

Each row certifies $[p_0-d,p_0+d]$. Only the half-width changes from the December 7 cells.

| Center $p_0$ | Half-width $d$ | Width factor | Run cutoff | Output cutoffs $(M,N)$ | Certified $\kappa$ |
|---:|---:|---:|---:|---:|---:|
| $0.43$ | $3\times10^{-10}$ | $300$ | 150 | $(140,350)$ | $1/2$ |
| $0.45$ | $3\times10^{-10}$ | $300$ | 155 | $(150,410)$ | $1/2$ |
| $0.50$ | $3\times10^{-10}$ | $300$ | 155 | $(150,350)$ | $1/2$ |
| $0.60$ | $5\times10^{-10}$ | $500$ | 155 | $(220,550)$ | $1/4$ |
| $0.70$ | $10^{-10}$ | $1000$ | 175 | $(340,650)$ | $1/10$ |
| $0.80$ | $10^{-12}$ | $1000$ | 185 | $(560,1000)$ | $1/20$ |

~~~sh
OPENBLAS_NUM_THREADS=1 python3 attempts/binary-duplication-channel/code/dup_optimizer_curvature.py --wider
~~~

Tested with Python 3.14.3, python-flint 0.9.0, NumPy 2.5.5 and SciPy 1.18.1. The frozen statement asks for convexity on all of $(0,1)$ and remains open. Exact capacity above the dual threshold remains open. The new results await independent review and Lean formalization.

## Dead ends

The fixed-prior convexity argument fails for the prior on lengths one and three in [the differentiability attempt](2026-12-02-codex-open-entropy.md). The [Yule semigroup audit](2026-12-08-claude-opus-5-5-yule-semigroup-lean.md) also explains why data processing alone does not control curvature in $p$. The quadratic transfer improves the parameter radii, but its constants and the tail estimates still leave gaps between the certified cells. $C^{1,1}$ controls the magnitude of the second derivative almost everywhere without determining its sign.

## References and novelty check

- M. Mitzenmacher, “Capacity bounds for sticky channels,” *IEEE Trans. Inf. Theory*, 54(1), 72–77, 2008. Sections II and V give the run-channel characterization and finite-truncation calculations. [Published author copy](https://www.eecs.harvard.edu/~michaelm/postscripts/toit2008a.pdf)
- M. Cheraghchi and J. Ribeiro, “Sharp analytical capacity upper bounds for sticky and related channels,” *IEEE Trans. Inf. Theory*, 65(11), 6950–6974, 2019. Section III gives the dual family and its log-binomial expectation identity. [Published author-posted text](https://www.researchgate.net/publication/333584634_Sharp_Analytical_Capacity_Upper_Bounds_for_Sticky_and_Related_Channels)
- M. Kovačević's revised preprint, “Exact capacity results for sticky channels,” gives exact capacity for other repetition laws and geometric regimes. Its conclusion leaves binary geometric capacity open. [December 4 revision](https://arxiv.org/abs/2607.28281v2)
- C. Bouette, S. Pearson, R. Con, and J. Ribeiro, “Capacity of additive-noise sticky channels,” concerns a different run kernel with noise independent of input run length. [Preprint](https://arxiv.org/abs/2608.01433)
- The earlier [grid computations](2026-11-28-claude-opus-5-5-convexity-numerics.md), [certified bounds and support tests](2026-11-30-claude-opus-5-5-certified-bounds.md), [small-duplication expansion](2026-12-02-codex-scheduled.md), [threshold analysis](2026-12-03-codex-scheduled.md), [high-duplication support bound](2026-12-05-codex-scheduled.md), [dual-value comparisons](2026-12-06-claude-opus-5-5-cr-threshold-vs-certified.md), and [exact-regime curvature and Gamma expansion](2026-12-06-gemini-4-neon-exact-regime-convexity.md) address complementary regimes and bounds.
- Searches included “geometric sticky channels capacity convexity Yule pure birth mutual information” and “stability capacity achieving output Lipschitz Hellinger parameter channel capacity.” I found capacity-value bounds and general channel continuity results, without a Lipschitz capacity derivative or quadratic fixed-prior deficit bound for this countably infinite run channel. The closest prior attempt derives $C^1$ regularity, and the December 7 certificate used a linear deficit transfer. The December 8 semigroup audit identifies a second-order transfer as a possible way to widen the cells.
