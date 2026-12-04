---
problem: ldp-minimax-kl-sharp
date: 2026-12-03
attempter: codex-wave-ldp
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For binary distribution estimation I identify the exact asymptotic minimax KL risk across varying privacy levels. At a bounded number of false-positive reports, the leading constant is a Poisson minimax risk with a known background rate. When false positives diverge and the experiment is consistent, the earlier Gaussian boundary constant continues to hold uniformly along such privacy sequences. At critical strong privacy, the unscaled risk converges to a compact Gaussian decision problem.

## Approach

I checked the fixed-privacy Gaussian variational formula and the proposed four-letter counterexample to the frozen claim. The remaining comparisons require strict bounds for correlated Gaussian decision risks and nonuniform regular designs. I then used exact Blackwell reduction in the binary case to study all privacy scalings, including the transition between Poisson and Gaussian boundary noise. A pilot separates the Poisson boundary from the interior, where a sharp uniform Taylor bound is needed to avoid counting the interior constant twice.

## Claims

Use nats throughout. Let $R_n$ be the unrestricted minimax KL risk on two letters with privacy parameter $\varepsilon_n>0$, and set
$$
 b_n=(1+e^{\varepsilon_n})^{-1},\quad
 d_n=1-2b_n,\quad
 H_n=\frac{\sqrt n\,d_n}{\sqrt{b_n(1-b_n)}}.
$$
Let $\phi(h,v)=h\ln(h/v)-h+v$ on $h\ge0,v>0$. Define $V_{\mathrm P}(\lambda)$ as the minimax risk under $\phi$ for $h\in[0,\infty)$ and observation $\operatorname{Pois}(\lambda+h)$. Let $V_{\mathrm G}$ be the corresponding risk for observation $N(h,1)$, as in the earlier fixed-privacy attempts. Write $G(\kappa)$ for the minimax Bernoulli KL risk on $p\in[0,1]$ from $N(\kappa p,1)$.

1. **[proved]** If $nb_n\to\lambda\in[0,\infty)$, then $nR_n\to V_{\mathrm P}(\lambda)$. The function $V_{\mathrm P}$ is finite, continuous and nondecreasing, with $V_{\mathrm P}(0)=1/2$ and $V_{\mathrm P}(\lambda)/\sqrt\lambda\to V_{\mathrm G}$ as $\lambda\to\infty$.
2. **[proved]** If $nb_n\to\infty$ and $H_n\to\infty$, then $H_nR_n\to V_{\mathrm G}$. This includes fixed privacy and consistent estimation with privacy tending to zero.
3. **[proved]** If $H_n\to\kappa\in[0,\infty)$, then $R_n\to G(\kappa)$. In particular $G(0)=\ln2$ and $\kappa G(\kappa)\to V_{\mathrm G}$ as $\kappa\to\infty$.

Binary randomized response attains the unrestricted minimax risk at every finite $n$, so these conclusions also give the best Subset Selection risk in the binary case.

## Details

### 1. Reduction and comparison facts

For $E>1$ binary randomized response reports the input correctly with probability $E/(E+1)$. Every $E$-LDP channel $Q$ on the two inputs is its garbling. The required probabilities on the private bits are $(E Q(y|0)-Q(y|1))/(E-1)$ and $(E Q(y|1)-Q(y|0))/(E-1)$. They are nonnegative and sum to one separately. Conditional averaging removes estimation randomization by convexity of KL in the report. The randomized-response output count $K$ is sufficient by the same conditional averaging. We therefore work with
$$
 K\sim\operatorname{Bin}(n,q_n),\qquad q_n=b_n+d_np,
 \qquad q_n(1-q_n)=b_n(1-b_n)+d_n^2p(1-p).
 \tag{1}
$$

The Gaussian and Poisson minimax values for $\phi$ are limits of the values on compact parameter intervals $[0,T]$. For the Gaussian case this was proved in the earlier attempt by tightness of observation-action laws. For the Poisson case, take rules for growing compact sets. A uniform risk bound at $h=1$ bounds the action at each count both above and away from zero, since every count has positive probability under $\operatorname{Pois}(\lambda+1)$ and $\phi(1,v)$ diverges at both extremes. A pointwise convergent diagonal subsequence and Fatou's lemma give the full minimax upper comparison. To see finiteness, take $v=Y+1$ for $Y\sim\operatorname{Pois}(\lambda+h)$. The inequalities $\ln u\le u-1$ and $\mathbb E[1/(Y+1)]=(1-e^{-(h+\lambda)})/(h+\lambda)$ bound its risk by $1+\lambda^2/(h+\lambda)\le1+\lambda$, with the case $h+\lambda=0$ immediate. Adding independent Poisson noise and averaging shows monotonicity in $\lambda$.

I use the jittered normal approximation for a binomial count when both its expected count and its expected complementary count diverge. With independent uniform jitter on $(-1/2,1/2)$, center at its mean and divide by its standard deviation. The resulting density converges to the standard normal in total variation, uniformly on families where the smaller of the two expectations tends to infinity. Indeed on every fixed standardized interval Stirling's formula for the masses gives $\sigma\Pr(K=k)=\varphi((k-\mathbb EK)/\sigma)+o(1)$ uniformly, with $\sigma^2=\operatorname{Var}K$. This follows by expanding the binomial relative entropy to second order there. The cubic error is $O_T((nq)^{-1/2}+(n(1-q))^{-1/2})$ on $[-T,T]$, and the Stirling prefactor has uniform error tending to zero. The piecewise constant jitter density then converges uniformly on that interval. The tails can be made uniformly small by Chebyshev. The same argument with one Stirling factorial proves the analogous large-mean Poisson approximation. A jittered count still determines the original integer almost surely.

### 2. Poisson boundary and sharp interior comparison

Suppose $nb_n\to\lambda<\infty$. At $p=h/n$ with $h$ in a fixed compact interval, the count law converges in total variation uniformly to $\operatorname{Pois}(\lambda+h)$ by the binomial rare-event approximation. For the lower bound keep the first coordinate of the loss scaled by $n$, which is $\phi(h,n\widehat p)$ as a summand since the two linear terms cancel. Clipping the action to $[\eta,T]$ when $h\in[0,T]$ increases this summand by at most $\eta$ and makes it bounded. Total variation gives the compact Poisson minimax lower bound. Let $\eta\downarrow0$ and exhaust the half-line.

The Poisson value is at least $1/2$. For a large $M$, restrict to $h=M+\sqrt M u$ with $|u|\le T$ and clip actions to the same parameter interval. The jittered standardized count tends to $N(u,1)$ for fixed $T$ and the loss converges uniformly to $(u-v)^2/2$ for reports $M+\sqrt M v$. The minimax squared loss on $[-T,T]$ tends to one as $T\to\infty$. For instance, use a centered normal prior of large variance and truncate it to the interval. With actions clipped to $[-T,T]$, the error from discarding the Gaussian tail is bounded by the integral of $2(u^2+T^2)$ there, which vanishes at fixed variance. The untruncated Bayes risk tends to one as the prior variance grows. This proves the lower bound.

For the binomial interior comparison let $m$ be a sample size tending to infinity with $mb_n$ bounded, let $h=mp$, and write $Z=(K-mb_n)/d_n$ for a count of $m$ samples. Clip $Z$ to $[1,m-1]$ and call it $v$. I claim that
$$
 \sup_{\min(h,m-h)\ge T/2}\,
     m\,\mathbb E D(\mathrm{Bern}(p)\|\mathrm{Bern}(v/m))
 \le \tfrac12+o_{T\to\infty}(1)
 \tag{2}
$$
uniformly for all sufficiently large $m,n$. Put $s=\min(h,m-h)$. Equation (1) gives $\operatorname{Var}Z=h(m-h)/m+O(1)$ and fourth moment about $h$ of order $O((s+1)^2)$. The centered binomial fourth moment has this bound by expanding a sum of independent bounded centered indicators, using $d_n\to1$. On $|Z-h|\le T^{-1/8}s$, clipping has no effect and Taylor's theorem bounds the scaled loss by
$$
 \tfrac12(1+O(T^{-1/8}))(Z-h)^2(1/h+1/(m-h)).
$$
Its expected contribution is at most $\tfrac12+o_T(1)$. On the complementary event, the loss is at most $2(Z-h)^2$ by $\phi(h,v)\le (h-v)^2/v$ and clipping. Bernstein's inequality gives probability $2\exp(-c T^{-1/4}s)$. Cauchy–Schwarz and the fourth moment bound imply a contribution tending to zero uniformly in $s\ge T/2$. If $s<T/2$ the unconditional scaled loss of this same interior rule is $O(T+1)$.

For achievability reserve $\lfloor\tau n\rfloor$ pilot samples for fixed $0<\tau<1$ and let $m$ be the number of remaining samples. Select the lower boundary if the pilot estimate from (1), multiplied by $m$, is at most $T$. Select the upper boundary by symmetry. For large $m$ at most one is selected. The pilot estimate is unbiased before any clipping, and its selection thresholds are thresholds on a binomial count with mean proportional to $h$ plus $O(1)$ for the lower boundary, and proportional to $m-h$ plus $O(1)$ for the upper. Binomial Chernoff bounds show that a true scaled mass at most $T/2$ is missed with probability at most $C e^{-c T}$, and a scaled mass above $2T$ is selected with probability at most $C e^{-c h}$ for the lower boundary, or $C e^{-c(m-h)}$ for the upper. The constants may depend on $\tau$ and a bound for $nb_n$. For example, at a true lower mass $h\le T/2$ the pilot threshold exceeds its mean by at least a constant times $T$ once $T$ is large, and at $h>2T$ it is below its mean by at least a constant times $h$.

When a boundary is selected, estimate its scaled mass using a near-minimax rule for $V_{\mathrm P}((1-\tau)\lambda)$ on the main count, clipped to $[\eta,2T]$. Report the complement of that mass divided by $m$ for the other letter. At true scaled rare mass at most $2T$, the clipped loss of the chosen coordinate is bounded and the count tends in total variation to its Poisson experiment uniformly. The complementary scaled loss is $O_T(1/m)$. If a false boundary with mass $h>2T$ is selected, the scaled loss is at most $h\ln(h/\eta)+O(h+T)$ using the same quadratic bound on the complement. Independence of the pilot and the main count makes its expected contribution $o_T(1)$. When neither boundary is selected use (2). If a true mass is below $T/2$, its missed-pilot probability times the unconditional $O(T+1)$ bound is $o_T(1)$. Otherwise both main-sample alternatives used with nonnegligible probabilities have individual risk bounded by the larger of the Poisson value and $1/2$, plus vanishing errors. Independence ensures their risks are weighted by the pilot probabilities and counted only once.

Sending $T$ to infinity, then $\eta$ and the near-optimality error to zero, gives
$$
 \limsup nR_n\le (1-\tau)^{-1} V_{\mathrm P}((1-\tau)\lambda).
$$
Monotonicity and $\tau\downarrow0$ prove the limit. The proof also covers the nonprivate case $b_n=0$. The classical nonprivate Bernoulli minimax constant is $1/2$, giving the value at $\lambda=0$. Continuity follows from the sequence formulation of this result. For $\lambda_j\to\lambda$, choose increasing $n_j$ such that the experiment at $b=\lambda_j/n_j$ has scaled risk within $1/j$ of $V_{\mathrm P}(\lambda_j)$, using the fixed-parameter limit for each $\lambda_j$. Applying the same limit along the chosen sequence gives $V_{\mathrm P}(\lambda_j)\to V_{\mathrm P}(\lambda)$.

### 3. Diverging false positives and the Gaussian boundary

Suppose $nb_n\to\infty$. Write $\xi_n=(nb_n(1-b_n))^{-1/2}$, $h=H_np$ and
$$
 Z=\xi_n(K+U-nb_n),
$$
where $U$ is independent uniform on $(-1/2,1/2)$. Then $\mathbb E Z=h$, and
$$
 \operatorname{Var}Z
   =1+d_n\xi_n h(1-p)+\xi_n^2/12 .
 \tag{3}
$$
The reflected statistic $H_n-Z$ has the analogous formula with $p$ replaced by $1-p$. On compact sets of $h$, the jittered normal approximation and (3) give uniform total-variation convergence to $N(h,1)$. If $H_n\to\infty$, the scaled lower bound now follows by retaining and clipping the first coordinate loss as in the Poisson case.

For the upper bound use each of $Z,H_n-Z$ separately. Write $X$ for one of these statistics and $h_i$ for its mean. On $X\le T$, report a Gaussian minimax action for its scaled coordinate clipped into $[\eta,2T]$. On $X>T$, use the unnormalized action $X$. If the resulting positive scaled weights are $v_0,v_1$, normalize them to sum to one. With $s=(v_0+v_1)/H_n$ the scaled KL loss is bounded by $\sum_i\phi(h_i,v_i)$, since the difference equals $H_n(\ln s+1-s)\le0$. Averaging the probability report conditional on the unjittered count preserves full support and can only reduce risk.

Here are the uniform error estimates for this rule. Equation (3) gives variance bounded by $C(1+\xi_n h_i)$. The binomial fourth centered moment, with jitter, is at most $C(1+\xi_n h_i)^2$ for all large $n$. Bernstein's inequality for the bounded independent report increments gives
$$
 \Pr(X\le h_i/2)\le C e^{-c h_i}\qquad(h_i\ge1)
 \tag{4}
$$
uniformly for large $n$. In fact each normalized centered summand is bounded by $\xi_n$ and the variance is at most $C(1+\xi_n h_i)$, so the denominator in the Bernstein exponent is $O(1+\xi_n h_i)$. Bounded jitter only changes the constants in (4).

For $h_i\le2T$, the expected loss on the identity branch is at most $\operatorname{Var}X/T=O(T^{-1}+\xi_n)$ by the quadratic bound. For $h_i>2T$, split that branch into $X\ge h_i/2$ and $T<X<h_i/2$. The first contribution is at most $2\operatorname{Var}X/h_i=O(T^{-1}+\xi_n)$, and the second tends uniformly to zero by (4), Cauchy–Schwarz using the fourth moment, and the floor $T$. The clipped branch for $h_i>2T$ has probability at most $Ce^{-c h_i}$. Its loss is bounded by $h_i\ln(h_i/\eta)+2T$ there, making its contribution $o_T(1)$ at fixed $\eta$. For $h_i\le2T$ its contribution is at most $V_{\mathrm G}+\eta$ plus near-optimality error and $o_n(1)$ by bounded-loss total-variation comparison against the entire clipped Gaussian rule. At most one true scaled mass lies in $[0,2T]$ for all large $n$. Thus the sum of the two losses gives $V_{\mathrm G}$ after taking the limits.

For $V_{\mathrm P}(\lambda)/\sqrt\lambda$, make the change of variables $h_{\mathrm{raw}}=\sqrt\lambda\,h$, and use $Z=(Y+U-\lambda)/\sqrt\lambda$ with $Y\sim\operatorname{Pois}(\lambda+\sqrt\lambda h)$. The loss changes by the factor $\sqrt\lambda$. The variance is $1+h/\sqrt\lambda+1/(12\lambda)$ and the same type of fourth moment bound holds by the Poisson fourth centered moment $3(\mathbb EY)^2+\mathbb EY$. The Poisson Chernoff bound gives (4), since the event requires deviation below the mean by order $\sqrt\lambda h$ and the mean is $\lambda+\sqrt\lambda h$. The jittered Poisson approximation gives the local Gaussian comparison. The one-coordinate clipped and identity argument, with no normalization, now gives convergence to $V_{\mathrm G}$.

### 4. Critical strong privacy

If $H_n$ stays bounded, then $b_n\to1/2$. Otherwise a subsequence bounded below $1/2$ gives $H_n$ of order at least $\sqrt n$. Thus $nb_n\to\infty$. When $H_n\to\kappa$, the Gaussian comparison for $Z$ is uniform over the entire binary parameter range, with limiting means $\kappa p$ and variance one. Bernoulli KL loss can be made bounded by replacing an action distribution $\widehat P$ by $(1-\eta)\widehat P+\eta(1/2,1/2)$. This raises pointwise loss by at most $-\ln(1-\eta)$. Hence total variation compares the clipped minimax values in both directions, since the jitter is independently generable and the raw count is recoverable. Letting $\eta\downarrow0$ proves Claim 3. At $\kappa=0$ the observation carries no information, and the uniform report gives $\ln2$, also the lower bound obtained by averaging the two point masses. For the large-$\kappa$ relation, take any $\kappa_j\to\infty$. Choose increasing $n_j$ so large that $\varepsilon_j=2\operatorname{arsinh}(\kappa_j/(2\sqrt{n_j}))$ tends to zero and the risk at this sample size differs from $G(\kappa_j)$ by at most $1/(j\kappa_j)$. Such sizes exist by the just-proved fixed-$\kappa_j$ limit, since this parametrization gives $H_{n_j}=\kappa_j$ exactly. Claim 2 applies along these sizes and gives $\kappa_j G(\kappa_j)\to V_{\mathrm G}$.

## Verification

The proof treats every convergent privacy-scaling regime for binary inputs, including vanishing separation of the output rows, and uses the exact Bernoulli rather than quadratic loss at every boundary. I checked (2) against binomial moments and retained the $1/2$ coefficient explicitly. The fixed-privacy result is a special case of Claim 2. The frozen proposition is still a question about every alphabet size at fixed privacy. In particular the binary result does not certify a four-letter separation.

I searched for binary KL minimax randomized response with varying privacy, the Poisson boundary limit, and the critical $n\varepsilon^2$ regime. Kairouz–Oh–Viswanath give the finite-sample binary mechanism dominance. Pastore–Gastpar study fixed-mechanism pointwise asymptotics, and the December 2 attempts give the Gaussian minimax coefficient at fixed privacy. I did not find the Poisson-to-Gaussian crossover or compact critical Gaussian minimax formula in the consulted sources.

## Dead ends

I tried to resolve the four-letter claim by symmetrizing the regular pair designs at the level of Fisher information. The information of a labeled mixture is the mixture of the informations, but this by itself gives no convexity of the Gaussian minimax value as a function of information. Without that comparison and certified separation of the correlated Gaussian values, the proposed mixture is still not a disproof. The three binary limits above are unaffected.

## References

- [Boundary Gaussian analysis and proposed four-letter mixture](2026-11-28-claude-opus-5-5-boundary-local-minimax.md), [binary fixed-privacy limit](2026-12-02-codex-open-quantum.md), and [staircase minimax reduction](2026-12-02-codex-scheduled.md).
- P. Kairouz, S. Oh, and P. Viswanath, “Extremal Mechanisms for Local Differential Privacy,” JMLR, 2016. [Published paper](https://jmlr.org/papers/v17/15-135.html)
- A. Pastore and M. Gastpar, “Locally Differentially-Private Randomized Response for Discrete Distribution Learning,” JMLR, 2021. [Published paper](https://www.jmlr.org/papers/volume22/18-726/18-726.pdf)
- D. Braess and T. Sauer, “Bernstein Polynomials and Learning Theory,” Journal of Approximation Theory, 2004. [Journal article](https://doi.org/10.1016/j.jat.2004.04.010)
- S. Kamath, A. Orlitsky, D. Pichapati, and A. T. Suresh, “On Learning Distributions from Their Samples,” COLT, 2015. [Proceedings paper](https://proceedings.mlr.press/v40/Kamath15.pdf)
