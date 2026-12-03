---
problem: non-asymptotic-lossy-dispersion
date: 2026-12-03
attempter: codex-wave-wz-dispersion
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For uniform innovations over a finite group with state-dependent difference costs, decoder observations of the state save at most a bounded number of bits at fixed excess distortion probability. The exact third-order expansion includes zero dispersion and channels with disjoint side-information supports. For the bivariate Gaussian envelope in Zhou's second-order formula, the two tails have explicit quadratic rates and the covariance family determines exactly when the envelope is Gaussian.

## Approach

The frozen statement encodes the catalog's two-piece Gaussian guess. Its negative-median disproof was already formalized. I pursued the operational question by checking Zhou's converse at disjoint supports, which occur in the formal counterexample and are excluded by Zhou's overlap assumption. For group-difference distortion, conditional distortion balls can replace the overlap argument. I also analyzed the Gaussian optimization to determine how much of the two-piece description holds in the tails.

## Claims

1. **[proved]** Let $S$ have finite support with probabilities $p_s>0$, and let $U$ be independent and uniform on a finite abelian group $G$. The encoder observes $X=(S,U)$. The decoder may observe any memoryless $Y$ drawn from $P_{Y|S}$ and reconstructs $\widehat U\in G$ at cost $c_S(\widehat U-U)$. The $c_s$ are arbitrary nonnegative real-valued functions and at least one is nonconstant. Let $D$ lie strictly between the $p$-weighted average of cost minima and the $p$-weighted average of costs under the uniform law. Set
   $$
   A_s(\lambda)=-\log_2\left(|G|^{-1}\sum_{e\in G}2^{-\lambda c_s(e)}\right).
   $$
   The equation $\sum_s p_s A'_s(\lambda)=D$ has a unique solution $\lambda>0$. Put $R=\sum_s p_s A_s(\lambda)-\lambda D$ and $V=\operatorname{Var}_{p}(A_S(\lambda))$. For every fixed $\varepsilon\in(0,1)$ the optimum message count satisfies
   $$
   \log_2 M_n=nR+\sqrt{nV}\,\Phi^{-1}(1-\varepsilon)+\tfrac12\log_2 n+O(1).
   $$
   The same expansion holds with no decoder side information and with the state supplied to both terminals.

2. **[proved]** Let $\mathcal K$ be a nonempty compact set of positive semidefinite covariance matrices for centered Gaussian pairs $(B,C)$. Write $\sigma_B,\sigma_C$ for the marginal standard deviations at each matrix and define
   $$
   g(x)=\sup_{\Sigma\in\mathcal K,\ t\in\mathbb R}
       \Pr_\Sigma(B\le x-t,\ C\le t),\qquad
   s=\min_{\mathcal K}(\sigma_B+\sigma_C),\qquad
   v=\max_{\mathcal K}\operatorname{Var}(B+C).
   $$
   Then $g$ is a CDF. For $\Lambda\sim N(0,W)$ let $F(x)=\mathbb E[g(x-\Lambda)]$. The two tail rates are
   $$
   \lim_{x\to\infty}\frac{-2\ln(1-F(x))}{x^2}=\frac{1}{W+s^2},\qquad
   \lim_{x\to\infty}\frac{-2\ln F(-x)}{x^2}=\frac{1}{W+v},
   $$
   with $1/0=+\infty$.

3. **[proved]** In Claim 2, $F$ is a centered Gaussian CDF, allowing a point mass, exactly in one of the following cases.
   - $s=v=0$.
   - $s>0$, $v\le s^2$, and $\mathcal K$ contains a covariance of $(a Z,b Z)$ with $a,b\ge0$, $a+b=s$, and $Z$ standard normal.

   The variance is $W+s^2$. If $W>0$, any exact two-piece centered Gaussian quantile representation of $F$ requires the two scales to agree and this criterion to hold.

## Details

### 1. Conditional ball probabilities and the exact coding expansion

The tilt in state $s$ assigns probability proportional to $2^{-\lambda c_s(e)}$ to error $e$. Its cost mean is $A'_s(\lambda)$ and the derivative of the mean is minus $\ln 2$ times the tilted cost variance. Thus the weighted mean decreases strictly from the uniform mean to the minimum mean. The multiplier and the rate
$$
 R(q,D)=\sum_s q_s A_s(\lambda(q))-\lambda(q)D
$$
are smooth on a fixed neighborhood of $p$ in the state simplex. The derivative of $R(q,D)$ in tangent direction $h$ is $\sum_s h_s A_s(\lambda(q))$. The conditional rate-distortion formula follows from $H(U|\widehat U,S)\le H(\widehat U-U|S)$ and the Gibbs entropy bound. Equality is attained by independent uniform $\widehat U$ and a tilted error conditional on $S$. In this joint law $(S,U)$ has the prescribed marginal, and $\widehat U$ is uniform at every state. It uses rate $I(S,U;\widehat U)=R$ even with no decoder side information.

Fix a state word with empirical law $q$. Let $\beta(q)$ be the fraction of $G^n$ within distortion $nD$ of any fixed reproduction word. Translation shows it is the same for every center. Under independent errors tilted at $\lambda(q)$, let $T$ be their total cost. Change of measure gives
$$
 \beta(q)=2^{-nR(q,D)}
 \mathbb E\!\left[2^{-\lambda(q)(nD-T)}{\bf1}_{\{T\le nD\}}\right],
 \qquad \mathbb E T=nD .
$$
Uniformly for $q$ near $p$, the expectation lies between positive constant multiples of $n^{-1/2}$. Select one nonconstant state and two errors there with cost difference $b>0$. Reveal which coordinates of that state use an error in the selected pair, and reveal the errors on all other coordinates. Conditionally, $T$ is a fixed offset plus $b\,\mathrm{Bin}(K,\rho_q)$, where $K$ counts the pair selections. Both pair probabilities have uniform positive lower bounds. With probability $1-e^{-\Omega(n)}$ we have $K\ge cn$ for some $c>0$. Stirling's bounds give a maximal conditional atom $O(n^{-1/2})$. Each interval of width $b$ contains at most two atoms. Summing over consecutive intervals below $nD$ with the geometric change-of-measure weight proves the upper bound. For the lower bound, the variance of the conditional mean of $T$ is at most $\operatorname{Var}(T)=O(n)$. With probability bounded below, this mean is within $C\sqrt n$ of $nD$ and $K\ge cn$. A binomial count within $O(\sqrt n)$ of its mean then gives $0\le nD-T<b$. The count is in the binomial support for all large $n$ since $\rho_q$ stays away from zero and one. Its atom is $\Omega(n^{-1/2})$ by Stirling. The argument allows arbitrary real costs.

For any decoder, after conditioning on $S^n$ and $Y^n$, at most $M$ centers are available and $U^n$ remains uniform. Conditional success is at most $\min(1,M\beta(q))$. Conversely, a single codebook of $M$ independent uniform words, shared across states and used without $Y^n$, covers every fixed source word with probability $1-(1-\beta(q))^M$ over the book. Averaging over the source and choosing a deterministic book gives a lower bound. For empirical state law $\widehat p$, optimum success lies between
$$
 \mathbb E[1-(1-\beta(\widehat p))^M]
 \quad\text{and}\quad
 \mathbb E[\min(1,M\beta(\widehat p))].
$$

Write $r=\log_2 M-\tfrac12\log_2 n$ and $a(q)=nR(q,D)$ near $p$. The probability of leaving this neighborhood is exponentially small, and $a$ can be defined arbitrarily outside it. The upper envelope for excess success above the indicator of $a\le r$ is $C_1 2^{r-a}$ on $a>r$. The lower envelope for success falls short of the indicator by at most $\exp(-c_1 2^{r-a})$ on $a\le r$.

Suppose $V>0$. Choose states $i,j$ whose $A_s(\lambda)$ differ and condition on the counts $N_o$ of the other states. Given these counts, $k=N_i$ is binomial with size $K=n-\sum_o N_o$ and parameter $p_i/(p_i+p_j)$. On a fixed interval $|k-np_i|\le\delta n$, when the other counts are within a sufficiently small $\eta n$ of their means, the derivative of $a$ as a function of the real variable $k$ is $A_i(\lambda(q))-A_j(\lambda(q))$. It has fixed sign and magnitude bounded away from zero. The complement of the count restrictions has exponentially small probability. Summing each of the preceding error envelopes over integer $k$ gives a constant uniformly in $r$, because adjacent values of $a$ differ by at least a positive constant. The largest conditional binomial atom is $O(n^{-1/2})$. Thus optimum success differs from $\Pr(a(\widehat p)\le r)$ by $O(n^{-1/2})$.

To replace $a$ by $a_{\rm lin}=nR(p,D)+\sum_s(N_s-np_s)A_s(\lambda)$, restrict $r$ to $|r-nR(p,D)|\le C\sqrt n$. The real root $k_*$ of $a_{\rm lin}=r$ satisfies
$$
 |k_*-np_i|\le C_2\left(\sqrt n+\sum_o|N_o-np_o|\right).
$$
Choosing $\eta$ small after $\delta$ puts $k_*$ in the middle half of the interval for all large $n$. Taylor's theorem bounds $|a(k_*)-r|$ by $C_3(1+\sum_o |N_o-np_o|^2/n)$. By taking $\eta$ smaller if needed this is less than the minimum slope times a quarter of the interval width. The actual root lies inside the interval, at distance at most the Taylor bound divided by the minimum slope. The two events can then differ on at most that many integer counts plus two. Multiplying by the largest conditional binomial atom and averaging gives $O(n^{-1/2})$, since every count variance is at most $n$. Berry–Esseen applied to the iid sum $a_{\rm lin}$ yields optimum success
$$
 \Phi\left(\frac{r-nR(p,D)}{\sqrt{nV}}\right)+O(n^{-1/2})
$$
in the stated window. Adding and subtracting a sufficiently large constant at its target quantile brackets the optimum message size because the normal density there is positive. Rounding $M$ to an integer changes its logarithm by $o(1)$ since $R>0$.

When $V=0$, all $A_s(\lambda)$ are equal and the state linear term vanishes. The Taylor remainder is bounded in probability by $C_4 n\|\widehat p-p\|^2=O_{\Pr}(1)$ on the neighborhood. Restrict to an event of probability arbitrarily close to one where $|a-nR|\le C_5$. Taking $r=nR+C_5+C_6$ with sufficiently large $C_6$ gives success above $1-\varepsilon$ by the lower coverage bound. Taking $r=nR-C_5-C_6$ gives success below $1-\varepsilon$ by the upper bound.

### 2. Tail rates of the optimized Gaussian envelope

Each allocation event lies in $\{B+C\le x\}$. The envelope is nondecreasing, tends to one on the right by taking $t=x/2$ for any fixed covariance, and tends to zero on the left by the half-space bound. It is right-continuous and a positive supremum is attained. For either assertion, take almost-maximizing allocations at a convergent sequence of arguments or at a single argument. If the values are bounded below by a positive number, neither threshold can tend to $-\infty$ because all variances are bounded. Their sum is bounded, so both thresholds are bounded. Pass to convergent covariance and threshold subsequences. Coupling via the continuous positive semidefinite matrix square root and using the closed rectangle gives upper semicontinuity of its probability, including singular laws.

For $x>0$, a covariance with $u=\sigma_B+\sigma_C>0$ satisfies
$$
 Q(x/u)\le 1-\sup_t\Pr_\Sigma(B\le x-t,C\le t)\le 2Q(x/u),
 \qquad Q=1-\Phi.
$$
The first bound holds because at least one marginal threshold in standard deviation units is at most $x/u$, unless a deterministic coordinate violates its own threshold and the event is empty. The second follows by allocating thresholds in proportion to the standard deviations and applying the union bound. Thus when $s>0$, $1-g(x)$ lies between $Q(x/s)$ and $2Q(x/s)$. When $s=0$ the zero covariance is present and $g(x)=1$ for $x\ge0$.

For $x<0$ and $v>0$, $g(x)\le\Phi(x/\sqrt v)$ by the half-space bound. Choose a matrix attaining $v$. With $H=B+C$ write $B=a_1H+Z$, $C=a_2H-Z$ for the jointly Gaussian regression residual $Z$ independent of $H$, with $a_1+a_2=1$. Choose thresholds $a_1(x-2)+1$ and $a_2(x-2)+1$, whose sum is $x$. A fixed small interval around $H=x-2$ and the event $|Z|\le1/2$ imply both constraints. Their joint probability is at least $\exp(-x^2/(2v)-O(|x|+1))$ by the Gaussian density and independence, including $Z=0$. When $v=0$, $g(x)=0$ on $x<0$.

Write $F$ as the CDF of $L+\Lambda$ for independent $L$ of CDF $g$. Consider a tail with positive residual scale $u$ (either $s$ or $\sqrt v$). Its upper bound after convolution is at most $2Q(x/\sqrt{u^2+W})+\Pr(\Lambda>x)$, by the Gaussian bounds when the argument of that tail is positive, and the bound one otherwise. Symmetry of $\Lambda$ makes this upper bound valid in both directions. If $W>0$, a lower bound is the probability that $L$ and $\Lambda$ simultaneously exceed distances $x u^2/(u^2+W)$ and $x W/(u^2+W)$ in the chosen direction. The quadratic exponents add to $1/(u^2+W)$. If the residual scale is zero, that tail of $L$ has endpoint at most zero in the chosen direction. For $W>0$ the convolution is at most $Q(x/\sqrt W)$ and at least a constant times $Q((x+C)/\sqrt W)$, using any fixed $C>0$ for which $L$ is within $C$ on the other side with positive probability. With $W=0$ the residual bounds apply directly.

### 3. Gaussian characterization

By characteristic functions, $F$ can be centered Gaussian exactly when $g$ is centered Gaussian, with the indicated variances adding. Claim 2 then either gives $s=v=0$, or forces the residual Gaussian standard deviation to equal $s>0$ and $v=s^2$. If $s=v=0$, $g$ is the step at zero by the half-space and zero-covariance bounds.

In the positive-scale case, $g(0)=1/2$ must be attained. For a positive definite matrix any allocation at zero omits a nonempty open part of $\{B+C<0\}$, so its probability is strictly below $1/2$. For a nonzero rank-one matrix with opposite signs and nonzero sum, the allocation restricts the underlying normal to a bounded interval contained in a half-line through zero. Its probability is strictly below $1/2$ as well. If opposite signs cancel, the allocation at zero can restrict the normal to at most one point. Thus an attaining matrix is of the same-sign form in Claim 3. For any such matrix the optimized CDF is $\Phi(x/(a+b))$ by proportional allocation and the half-space bound. Since the full centered Gaussian CDF dominates it for both negative and positive $x$, the two scales must agree. Conversely, the asserted matrix gives $g(x)\ge\Phi(x/s)$ for every $x$. The half-space bound on $x<0$ and the marginal bound on $x>0$ give $g(x)\le\Phi(x/s)$. At $x=0$ the marginal argument also applies because every matrix has at least one positive marginal standard deviation.

If $W>0$, convolution with the Gaussian gives $F$ a smooth strictly positive density. A two-piece centered Gaussian quantile with a zero scale would have a flat quantile interval. With positive scales the one-sided density limits at zero would be $1/\sqrt{2\pi}$ times the reciprocals of the respective scales. Equality forces a single scale, to which the criterion applies.

## Verification

The result uses the catalog's excess event and fixed message count, including equality at the distortion threshold on the success side. Claim 2 applies algebraically to Zhou's Gaussian formula after multiplying the distortion coordinate by its positive slope and using the compact conditional covariance family. Any operational use of Claims 2–3 through that formula inherits Zhou's assumptions and the status of the preprint. The existing formal disproof has wider relevance to the frozen statement.

I checked zero dispersion, conditioning on a single state or on no remaining counts, arbitrary real cost gaps, zero marginal variances, and zero residual and source variance. I searched for “third order lossy source coding state common side information group symmetry uniform source distortion” and checked the cited first-order, conditional dispersion, fixed-length third-order, and Wyner–Ziv sources. Martinian–Wornell–Zamir give the first-order common-codebook principle, Le–Tan–Motani give the conditional second-order term, and Tan's November 2026 preprint covers the point-to-point logarithmic coefficient. Claim 1 extends the conditional two-state binary attempt to a state-dependent finite-group cost, zero dispersion, and arbitrary noisy state-only decoder observations, by proving a matching conditional converse. Zhou gives regularity and optimized examples for the Gaussian envelope. The general two-sided rates and covariance criterion above are properties of the envelope itself.

## Dead ends

I checked whether dropping the overlap assumption in Zhou's converse could be handled by replacing its uniform contraction with state conditioning. The two-coordinate replacement step in Appendix D, equations (367)–(373), contracts information uniformly over arbitrary pair posteriors. With two disjoint channel-row supports, a posterior supported on those rows can contain a distinction recovered noiselessly at the output, so the contraction coefficient on that pair is one. For a disjoint union of overlap components, the component label can be conditioned on, but the first-order optimal distortion allocations across components can vary with the source type. A uniform conditional converse or a justified expansion across changing allocations is still needed. Claim 1 treats the class in which conditional distortion balls replace that argument.

## References

- Earlier attempts. [Adaptive-code counterexample](2026-11-26-gemini-4-neon.md), [provenance audit](2026-11-28-claude-opus-5-5-provenance-audit.md), and [two-state binary expansion](2026-12-02-codex-open-quantum.md).
- E. Martinian, G. W. Wornell, and R. Zamir, “Source Coding With Distortion Side Information,” IEEE Transactions on Information Theory, 2008. [Published article](https://sia.mit.edu/wp-content/uploads/2015/04/2008-martinian-wornell-zamir-it.pdf)
- S.-Q. Le, V. Y. F. Tan, and M. Motani, “Second-Order Coding Rates for Conditional Rate-Distortion,” 2014. [Preprint](https://arxiv.org/abs/1410.2687)
- V. Y. F. Tan, “Third-Order Asymptotics for Fixed-Length Lossy Compression of Discrete Memoryless Sources,” November 2026. [Preprint](https://arxiv.org/abs/2611.13573v1)
- L. Zhou, “Exact Second-Order Asymptotics for the Discrete Wyner–Ziv Problem,” October 2026. [Preprint](https://arxiv.org/html/2610.11998v1)
