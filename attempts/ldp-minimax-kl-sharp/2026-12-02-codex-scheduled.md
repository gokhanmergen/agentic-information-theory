---
problem: ldp-minimax-kl-sharp
date: 2026-12-02
attempter: codex-scheduled
model: gpt-6.2
type: partial-result
status: unverified
---

## Summary

At fixed alphabet size and privacy level, the sharp minimax KL constant is the minimum of a boundary Gaussian risk over a compact polytope of staircase channels. The same formula gives the Subset Selection constant by restricting the polytope to single-layer designs, including the regular nonuniform designs allowed by the Lean predicate. The proof supplies the uniform achievability and the lower bound for varying designs missing from the earlier attempt. It also gives an exact comparison for symmetric staircase channels at alphabet size three and proves that the proposed four-letter mixture has its worst boundary risk at a vertex.

## Approach

Estimate which input masses are small using an independent pilot sample. On those coordinates, apply a bounded Gaussian decision rule to an efficient affine estimate. For the remaining coordinates, a lower floor gives a uniform quadratic bound on KL loss. A normalization inequality lets both estimates contribute their separate coordinate losses. The converse uses a likelihood expansion that remains valid when some channel output weights tend to zero.

## Claims

1. **[proved]** For $k\ge2$, suppose $Q$ is a finite-output channel with each used output positive on every input. At fixed $Q$, the minimax KL risk $R_n(Q)$ in nats satisfies
   $$
   \lim_{n\to\infty}\sqrt n\,R_n(Q)=C(Q),\qquad
   C(Q):=\sup_{p_0\in\partial\Delta_k}V\big(C_{Z(p_0)}(p_0,Q)\big)
   $$
   if $Q$ identifies the input distribution. Here $Z(p_0)=\{i:p_{0,i}=0\}$, $C_Z$ is the marginal efficient covariance for estimating the coordinates in $Z$, and $V$ is the Gaussian minimax value defined below. Set $C(Q)=+\infty$ for a nonidentifying channel. Then the same limit holds in the extended sense.
2. **[proved]** Put $E=e^\varepsilon>1$, and let $\mathcal U$ be the polytope of nonnegative numbers $\mu_S$ indexed by $S\subseteq[k]$ with $\sum_S\mu_S E^{\mathbf1_{\{i\in S\}}}=1$ for every $i$. Let $Q_\mu(S\mid i)=\mu_S E^{\mathbf1_{\{i\in S\}}}$, and let $\mathcal U_s$ be the part of the polytope supported on subsets of size $s$. For $k\ge2$ the two risks in the frozen statement, converted to nats, have limits
   $$
   \lim_n\sqrt n\,R_n^{\mathrm{LDP}}
     =\min_{\mu\in\mathcal U}C(Q_\mu),\qquad
   \lim_n\sqrt n\,R_n^{\mathrm{SS}}
     =\min_{1\le s<k}\min_{\mu\in\mathcal U_s}C(Q_\mu).
   $$
   The two minima displayed above are finite, strictly positive, and attained. The fixed-$k,\varepsilon$ instance of the frozen statement is equivalent to equality of these two minima.
3. **[proved]** At $k=3$, uniform singleton randomized response minimizes $C(Q_\mu)$ among permutation-invariant staircase weights, for every $E>1$. It also attains the Subset Selection limit in Claim 2. For the proposed four-letter $11/20$-singleton, $9/20$-pair mixture at $E=41/25$, the boundary supremum is attained at the vertices. These comparisons use exact inequalities.

## Details

### 1. Gaussian risk and the fixed-channel constant

Take $k\ge2$ and use natural logs. Write
$\phi(h,v)=h\log(h/v)-h+v$ for $h\ge0,\ v>0$, with $\phi(0,v)=v$. At $v=0$ use the lower semicontinuous extension, equal to $+\infty$ for $h>0$ and zero for $h=0$. The function is convex in the action, nonnegative, and positively 1-homogeneous. We use
$\phi(h,v)\le (h-v)^2/v$, from $\log x\le x-1$.
For a positive-definite $d\times d$ covariance $\Sigma$, set
$$
 V(\Sigma)=\inf_g\sup_{h\in[0,\infty)^d}
   \mathbb E_{X\sim N(h,\Sigma)}\sum_{i=1}^d\phi(h_i,g_i(X)),
$$
with measurable, finite, positive actions. The value for an empty set of coordinates is zero. Averaging a randomized action decreases risk by convexity. Adding independent Gaussian noise shows that $V$ is increasing in the positive-semidefinite order. Scaling the parameter, observation and action gives $V(c\Sigma)=\sqrt c\,V(\Sigma)$. The rule $g_i(x)=\max(1,x_i)$ gives finite risk, by the quadratic bound and
$\lvert g_i(X)-h_i\rvert\le |X_i-h_i|+1$. The order and scale properties imply continuity on the positive-definite cone by sandwiching nearby matrices between multiplicative perturbations of one another.

**Compact parameter sets.** Write $V_T(\Sigma)$ for the problem restricted to $[0,T]^d$. For these parameters clipping actions to $[\eta,T]^d$ increases risk by at most $d\eta$ for $0<\eta<T$. The upper clip decreases loss and raising $v<\eta$ increases it by at most $\eta$. Also $V_T\uparrow V$. Indeed take rules approaching the compact values as $T\to\infty$. Under $N(0,\Sigma)$ the expected sum of their actions is bounded by their risk at zero, so the joint laws of observation and action are tight on $\mathbb R^d\times[0,\infty)^d$. Take a weak limit and disintegrate it into a rule given the observation. At each fixed $h$, multiply the nonnegative lower semicontinuous loss by the continuous positive likelihood ratio relative to $N(0,\Sigma)$. Portmanteau bounds the limit rule's risk by $\lim_T V_T$ at every $h$. Its actions have finite first moments under the baseline, and actions equal to zero on a set of positive baseline probability would give infinite loss at an all-positive $h$. Conditional averaging gives an admissible deterministic rule, after redefining it on a Gaussian null set.

Let $V_1=V([1])$. We will use
$$
 V(cI_d)=d\sqrt c\,V_1,\qquad V(\Sigma)\le V_1\sum_i\sqrt{\Sigma_{ii}}.
$$
The upper bounds use coordinatewise rules and scaling. For the product lower bound, the one-dimensional $V_1$ is the supremum of Bayes risks for finite priors on $[0,\infty)$. First restrict $h$ to $[0,T]$ and actions to $[\eta,T]$. The clipped loss is bounded and uniformly continuous on these compact sets, and the Gaussian laws vary continuously in total variation. The risk functions of all clipped rules thus share a uniform modulus of continuity. A finite mesh approximates their maximum risks uniformly. On a finite mesh the closure of the attainable randomized risk vectors is compact convex, and finite-dimensional minimax against the simplex of prior weights gives the Bayes representation there. Removing the action clip lowers Bayes risk by at most $\eta$. Let the mesh become dense, then take $\eta\downarrow0$ and $T\to\infty$. Taking products of finite priors gives the independent Gaussian lower bound, since the posterior factors and the losses add. Finally, $V_1>0$. For equally weighted parameters $0$ and $a>0$, the pointwise minimum of the average loss is $a\log2/2$, attained at action $a/2$. Integrating against the smaller of the two Gaussian densities gives a positive lower bound.

**Efficient covariance.** Fix a matrix $A$ whose columns form a basis of the tangent space $\{v:\sum_i v_i=0\}$. Put $q(t)=Qt$, $B=QA$, $D(t)=\operatorname{diag}(q(t))$, and
$$
 I(t)=B^\top D(t)^{-1}B,\qquad C(t,Q)=A I(t)^{-1}A^\top.
$$
If $Q$ is identifying and unused outputs are removed, $I(t)$ is uniformly positive definite on the simplex. $C_Z(t,Q)$ denotes the principal block of $C(t,Q)$ on $Z$. It is positive definite for each proper nonempty $Z$, since no nonzero vector supported there is orthogonal to the tangent space. These quantities are continuous on the closed simplex.

**Uniform upper bound.** Fix a pilot fraction $0<\tau<1$. Use $\lfloor\tau n\rfloor$ observations to obtain the pilot $t$, by projecting a fixed unbiased affine inverse of the empirical output law onto the simplex. The remaining sample has size $m=n-\lfloor\tau n\rfloor$. Hoeffding's inequality and nonexpansivity of projection give, for constants $a,b>0$ depending on $Q,\tau$ and all sufficiently large $n$,
$$
 \Pr_p\big(\sqrt m\|t-p\|_\infty>x\big)\le a e^{-b x^2}
 \quad\text{uniformly in }p,x\ge0.
$$
For the main sample let $\widetilde q$ be its empirical output law with independent uniform $(-1/2,1/2)$ jitter added to all but the last count before dividing by $m$, compensating in the last coordinate so the sum remains one. Define
$$
 \widetilde p=t+A I(t)^{-1}B^\top D(t)^{-1}(\widetilde q-q(t)).
$$
Conditionally on the pilot its mean is $p$. The coefficient is a left inverse on tangent changes and the jitter is centered. Its conditional coordinate mean squared errors are bounded by $K/m$ for a constant $K$ independent of $t,p$. The coefficient matrix is continuous and bounded in $t$, and empirical frequencies plus jitter have second moments about their mean of order $1/m$. Without jitter the scaled covariance at $p=t$ is $C(t,Q)$, since $B^\top\mathbf 1=0$ and the frequency covariance scaled by $m$ is $D(t)-q(t)q(t)^\top$.

Use fixed cutoffs $T\ge1$, $0<\eta<1$, and let $h_i=\sqrt m\,p_i$. The pilot selects $Z=\{i:\sqrt m\,t_i\le T\}$. For $m>k^2T^2$, $Z$ is proper. For a nonempty $Z$, form $t^0$ by setting $t_Z=0$ and scaling the complementary coordinates to sum to one. Its zero set is exactly $Z$. Use a rule within $\eta$ of the Gaussian value at $C_Z(t^0,Q)$, clipped to $[\eta,2T]^Z$, on $\sqrt m\,\widetilde p_Z$. Use its actions $v_Z$ as preliminary scaled weights. There are only finitely many pilot outcomes for each $n$, so choosing these rules requires no measurable selection over covariances. For $i\notin Z$, use $v_i=\max(T/2,\sqrt m\,\widetilde p_i)$. Report $\widehat p_i=v_i/\sum_jv_j$. For $w_i=v_i/\sqrt m$ and $s=\sum_iw_i$,
$$
 D(p\|\widehat p)=\sum_i\phi(p_i,w_i)+\log s+1-s
       \le\sum_i\phi(p_i,w_i).
$$
The report has full support. Averaging the report given the samples removes jitter by convexity.

On the pilot event $\sqrt m\|t-p\|_\infty\le T/2$, all selected $h_i$ are at most $3T/2$, and $p,t,t^0$ differ by $O_k(T/\sqrt m)$ since the erased pilot mass is at most $kT/\sqrt m$. For fixed $T$, the conditional law of the selected main statistic has total variation distance $o(1)$ from $N(h_Z,C_Z(t^0,Q))$, uniformly on this event. All output laws lie in a fixed compact subset of the strictly positive output simplex. Ouimet's Lemma 3.1 compares the jittered multinomial count vector in total variation to the Gaussian with the same unjittered count mean and covariance, uniformly on this compact set. Applying the affine estimate and taking coordinates preserves this bound. Its Gaussian covariance is the continuous function of $t,p$ obtained by multiplying $D(p)-q(p)q(p)^\top$ by the estimate's coefficient and its transpose. At $p=t=t^0$ it is $C(t^0,Q)$. The proper marginal blocks of $C(t^0,Q)$ are uniformly positive definite by compactness. The covariance error thus gives $o(1)$ in total variation, uniformly, since the means agree. For $h_Z\in[0,2T]^Z$ the clipped loss is bounded uniformly. The selected conditional risk on the pilot event is at most $C(Q)+(k+1)\eta+o(1)$, with zero loss when $Z$ is empty.

For the complementary pilot event, a selected coordinate with $h_i\le 2T$ contributes at most $2T\log(2T/\eta)+2T$ times that event's probability. A coordinate with $h_i>2T$ can be selected only on an event of probability at most $a e^{-b(h_i-T)^2}$. Its loss on selection is at most $h_i\log(h_i/\eta)+2T$. Summed over coordinates these bounds give $o_{T\to\infty}(1)$ at fixed $\eta,\tau$, uniformly in $p$ and large $n$. For unselected coordinates with $h_i\ge T/2$, flooring decreases or preserves the distance from $h_i$, and the conditional quadratic bound gives at most $2K/T$ per coordinate. If $h_i<T/2$ and $i$ is unselected, this pilot event has probability at most $a e^{-b T^2/4}$, and the conditional quadratic bound with the floor gives at most $4K/T+T$. These bounds include the regimes between fixed positive masses and the $n^{-1/2}$ boundary scale. The limsup scaled by $\sqrt m$ is at most $C(Q)+(k+1)\eta+o_{T\to\infty}(1)+2kK/T$. Take $T\to\infty$, then $\eta\downarrow0$, and finally $\tau\downarrow0$ to restore the factor $\sqrt n$.

### 2. Lower bound and optimization over channels

The lower bound works for a fixed positive-on-used-outputs channel, as in Claim 1, and for a sequence $Q_{\mu_n}$ with $\mu_n\to\mu$, as in Claim 2. Fix $p_0$ and take $A$ to have columns $e_i-e_j$ for $i\ne j$, choosing $p_{0,j}>0$. In local coordinates, $p_n=p_0+A\theta/\sqrt n$, and the rare coordinates of $\theta$ are the corresponding scaled input masses $u=\theta_Z$. The other $k-1-|Z|$ coordinates $v$ are unrestricted on any fixed bounded set for sufficiently large $n$.

Write $w_S(i)=E^{\mathbf1_{\{i\in S\}}}$. The score for one output $S$ under the baseline $p_0$ is $l(S)=A^\top w_S/(w_S^\top p_0)$, independent of $\mu_n$ on used outputs. Its expectation is zero because $\sum_S\mu_{n,S}w_S=\mathbf1$. It is bounded even when weights tend to zero. For a fixed channel, use its output vectors in place of $w_S$ and unit weights, omitting unused outputs. Let $I_n$ be the baseline score covariance and $I_*=\lim_n I_n$, which exists by continuity of the finite sum. The normalized score $S_n=n^{-1/2}\sum_{i=1}^n l(Y_i)$ converges under the baseline to $N(0,I_*)$ by the bounded triangular-array central limit theorem. For each fixed local parameter $\theta$ the exact likelihood ratio is
$$
 L_n(\theta)=\prod_{i=1}^n\left(1+\frac{\theta^\top l(Y_i)}{\sqrt n}\right),\qquad
 \log L_n(\theta)=\theta^\top S_n-\tfrac12\theta^\top I_n\theta+o_{\Pr}(1).
$$
The expansion uses a bounded cubic remainder and the variance bound for the empirical second moment of bounded scores. The likelihood ratios are uniformly integrable, since
$\mathbb E_0 L_n(\theta)^2=(1+\theta^\top I_n\theta/n)^n$
is bounded for each fixed $\theta$.

Suppose the limit channel identifies the distribution, so $I_*$ is positive definite. For $u\in[0,T]^Z$ and $v\in[-M,M]^{k-1-|Z|}$, retain only the rare terms of the scaled loss and clip their actions $\sqrt n\,\widehat p_Z$ to $[\eta,T]^Z$. The scaled KL loss equals the sum of $\phi$ over all scaled coordinates, and clipping increases the retained loss by at most $|Z|\eta$. Along a subsequence realizing the liminf of the scaled worst-case risk, the joint baseline laws of the score and clipped actions have a weakly convergent further subsequence by tightness. The same joint limit works for every fixed local parameter. Multiply by the likelihood ratio, use the displayed expansion and joint weak convergence with the score, then use uniform integrability. Thus under each alternative the limit action is the same baseline conditional kernel given the Gaussian score, with the score law shifted to $N(I_*\theta,I_*)$. To pass expectations, first truncate the likelihood ratio at a fixed level and then use its second moment bound to remove the truncation. The clipped losses are bounded and continuous in the action. The liminf of the scaled worst-case risk therefore bounds the risk of this limit rule at every local parameter up to $|Z|\eta$.

Multiplying the limit score by $I_*^{-1}$ gives observation $(X_Z,X_{\mathrm{other}})$ of mean $(u,v)$ with fixed covariance $I_*^{-1}$. Its rare marginal has covariance $C_Z(p_0,Q_*)$ because the anchor $j$ lies outside $Z$. Average $v$ under a centered Gaussian with covariance $\sigma^2 I$, truncated to the box $[-M,M]^{k-1-|Z|}$. For the untruncated prior divide $X_{\mathrm{other}}$ by $\sigma$. The joint law is then Gaussian and converges in total variation, uniformly in $u$, to the product of the rare Gaussian and independent standard noise. The nonsingular covariance converges to block diagonal and the mean is $(u,0)$ for both laws. For fixed $\sigma$, truncation changes total variation by at most the discarded prior mass. With no nuisance coordinates the marginal comparison is immediate. For a prescribed small error choose $\sigma$, then $M$, since the clipped loss is bounded at fixed $T,\eta$. The independent noise only randomizes the Gaussian rule, so its maximal risk over $[0,T]^Z$ is at least $V_T(C_Z(p_0,Q_*))$. Let the comparison error and $\eta$ tend to zero and use compact exhaustion as $T\to\infty$. This proves the lower bound by the Gaussian value at each $p_0$.

**Singular limit.** If $Q_*$ does not identify the distribution, choose a nonzero tangent vector $b$ killed by $Q_*$. At a vertex $e_j$, choose $j$ so that some rare coordinate $i\ne j$ has $b_i\ne0$. Write the rare part of $b$ as the difference of its positive and negative parts. Taking these parts times any fixed $L>0$ as the respective rare local parameters gives two tangent shifts with difference $Lb$. The difference of their log likelihood ratios tends to zero in probability because the score projection in that direction has limiting variance zero and the limiting quadratic terms agree. Their likelihood ratios are tight, so their difference tends to zero in probability and then in $L^1$ by the second moment bounds. Hence the two alternatives at sample size $n$ have total variation distance tending to zero. At coordinate $i$ the scaled parameters are $0$ and $L|b_i|$. Integrating the mean coordinate loss against the smaller of the two alternative laws gives the scaled worst-case lower bound $(L|b_i|\log2/2)(1-\mathrm{TV})$, by the scalar two-point calculation above. Sending $L\to\infty$ proves divergence of the scaled risk. This also covers a fixed nonidentifying channel.

**Mechanism reduction.** Each nonzero output vector of an LDP mechanism, divided by its minimum entry, lies in $[1,E]^k$, the convex hull of the staircase vectors $w_S$. Decompose the vector as $\sum_S\lambda_{y,S}w_S$ with nonnegative weights, and put $\mu_S=\sum_y\lambda_{y,S}$. Stochastic normalization gives $\mu\in\mathcal U$, and the original channel is a garbling of $Q_\mu$ by drawing $y$ with probabilities $\lambda_{y,S}/\mu_S$ after observing $S$. Averaging the simulated estimator conditionally on the staircase outputs improves KL risk by convexity and retains full support. This proves exact finite-sample reduction for arbitrary LDP channels, with no bound needed on their original output size.

For the frozen Subset Selection predicate, aggregate duplicate outputs for each $s$-subset. Conditional on that subset the duplicate index is uniform and independent of the input, so merging preserves minimax risk. If $f_S$ is the fraction of all original outputs of type $S$, the constraints are
$$
 \sum_{S:\,i\in S} f_S=s/k,\qquad
 \sum_S f_S=1,\qquad
 \mu_S=\frac{f_S}{1+(E-1)s/k}.
$$
Any rational point of this regular-design polytope is a multiset of admissible outputs after taking a common denominator. Rational points are dense because the defining polytope in $f$ has rational vertices and rational convex combinations of those vertices are dense.

The Gaussian objective is continuous on identifying designs within each polytope. In fact $I(p_0)$ is a sum of $\mu_S A^\top w_Sw_S^\top A/(w_S^\top p_0)$, continuous in $(p_0,\mu)$ even where an individual weight vanishes. Near an identifying design every $I(p_0)$ is uniformly positive definite. For each proper $Z$ the marginal covariances stay in a compact positive-definite set, and the continuity of $V$ is uniform on it. Taking the supremum over $p_0$ and its exact zero sets preserves continuity. At a nonidentifying design the objective diverges along identifying approximations. Use the same two local Gaussian parameters at a vertex as in the singular-limit argument. Writing $A b_{\mathrm{coord}}=b$, their squared Gaussian separation in the inverse covariance is $L^2 b_{\mathrm{coord}}^\top I(e_j)b_{\mathrm{coord}}\to0$. The two-point lower bound for the vertex Gaussian risk tends to $L|b_i|\log2/2$ for each $L$. Thus the extended objective is lower semicontinuous on the compact polytopes. Uniform singleton randomized response is identifying, so each of the two joint minima is finite and attained. At every identifying channel a vertex gives positive Gaussian risk by monotonicity, scaling and $V_1>0$, so the attained minima are positive.

Choose mechanisms and rules within $1/n$ of the two finite-sample infima, merge or reduce them as above, and pass to a convergent subsequence of weights along the liminf. For Subset Selection also take a fixed layer on a subsequence. The varying-design lower bound gives at least the appropriate minimum. Conversely, select an identifying minimizing staircase design for general LDP, or approximate the Subset Selection optimum by fixed rational regular designs using continuity. The upper bound for each fixed design gives the matching limsup. Multiplication by $1/\log2$ converts the values to Lean's bits. Positivity and convergence show that the risk ratio in the frozen statement converges to the ratio of the two minima.

### 3. Exact vertex comparisons

For a permutation-invariant staircase design the mechanism is a labeled mixture of uniform subset layers, including possibly the uninformative empty or full layer. Information adds linearly under labeled mixtures. At a vertex of the $k$-simplex the rare-coordinate information of the uniform size-$s$ layer is $\alpha_s I_{k-1}+\beta_s J_{k-1}$, where $J_d$ is all ones. As in the November 28 attempt, putting $c_s=1/[\binom{k}{s}+(E-1)\binom{k-1}{s-1}]$ yields
$$
\begin{aligned}
 \alpha_s&=c_s(E-1)^2\big[\binom{k-3}{s-1}+E^{-1}\binom{k-3}{s-2}\big],\\
 \beta_s&=c_s(E-1)^2\big[E^{-1}\binom{k-3}{s-1}+\binom{k-3}{s-2}\big].
\end{aligned}
$$
For the off-diagonal entries, sum over subsets separating the vertex symbol from both rare symbols, with denominator $E$ when the vertex belongs to the subset and denominator $1$ otherwise. For the diagonal, count subsets separating a single rare symbol and subtract the off-diagonal entry to obtain $\alpha_s$. Binomial coefficients outside the usual range are zero.

For nonvertices, use a bound on each rare marginal variance. In layer $s$, the probability of including symbol $i$ is $b_s+(a_s-b_s)p_i$, where $a_s$ is that inclusion probability under input $i$ and $b_s$ under any different input. For a labeled mixture with proportions $\lambda_s$, weight the inclusion indicator minus $b_s$ by $(a_s-b_s)/[b_s(1-b_s)]$ for the observed layer and divide by
$$
 \gamma=\sum_s\lambda_s\frac{(a_s-b_s)^2}{b_s(1-b_s)}.
$$
Use the sum and the indicator rule only over informative layers, taking the statistic to be zero on any uninformative layer. This is unbiased and has variance $1/\gamma$ when $p_i=0$. The efficient variance is no greater. Any unbiased statistic for $p_i$ has covariance with the tangent score equal to $e_i^\top A$, by differentiating its mean. Subtracting its linear projection onto the score leaves nonnegative residual variance and gives $\operatorname{Var}(U)\ge C_{ii}(p,Q)$. Consequently $V(C_Z)\le |Z|V_1/\sqrt\gamma$. At a vertex with information $I_0\succ0$, the covariance dominates $\lambda_{\max}(I_0)^{-1}I_{k-1}$, giving a lower bound $(k-1)V_1/\sqrt{\lambda_{\max}(I_0)}$.

For $k=3$, both informative layers have eigenvalue $(E-1)^2/E$ in the all-ones direction. The orthogonal-direction eigenvalues are $(E-1)^2/(E+2)$ for the singleton layer and $(E-1)^2/[E(2E+1)]$ for the pair layer. The singleton information thus dominates both layers and every symmetric mixture at every vertex. For singleton randomized response the nonvertex loss is at most $V_1\sqrt{E+1}/(E-1)$ using $a_1=E/(E+2)$, $b_1=1/(E+2)$. Its vertex lower bound is $2V_1\sqrt E/(E-1)$, which is strictly larger. Hence its overall constant equals its vertex value and is minimal among symmetric staircase channels. For each of the two layers every regular design on three symbols is uniform, by equal inclusion frequencies. This also identifies the mechanism attaining the restricted limit.

At $k=4,\ E=41/25$, take $\lambda_1=11/20$ and $\lambda_2=9/20$. The layer pairs $(a_s,b_s)$ are $(41/116,25/116)$ and $(41/66,91/198)$. Substitution gives
$$
 \gamma=\frac{132928}{1217125},\qquad
 \alpha=\frac{12784}{148625},\qquad
 \beta=\frac{9968}{148625}.
$$
A nonvertex has at most two rare coordinates. The eigenvalue lower bound is too weak for this comparison. A sharper bound follows by providing the other rare means to the statistician separately for each coordinate. Under an independent product prior on the rare means, once the other coordinates' true means are revealed, the Gaussian experiment for one coordinate has variance $1/(I_0)_{ii}$. Its sufficient statistic follows by taking the $i$-th coordinate of $I_0 X$ and subtracting the known cross terms. Each coordinate's actual Bayes risk is at least the corresponding scalar Bayes risk with that extra information. Taking products of finite priors approaching the scalar minimax values gives $V(I_0^{-1})\ge 3V_1/\sqrt{\alpha+\beta}$. Now
$$
 4(\alpha+\beta)=\frac{91008}{148625}<\frac{1196352}{1217125}=9\gamma.
$$
The vertex risk strictly exceeds the nonvertex upper bound for this mixture.

## Verification

For binary randomized response the tangent information at either endpoint is $(E-1)^2/E$. Claim 1 therefore recovers $V_1\sqrt E/(E-1)$ nats from the December 2 binary attempt. Direct rational summation over the subsets reproduced the vertex information of both three-letter layers and the four-letter mixture. The following standard-library Python code checks the four-letter fractions and the strict inequality. The site build, catalog check, and frozen-statement lock check passed. The earlier floating-point Gaussian comparisons remain numerical evidence. This attempt awaits Lean formalization and independent expert review.

```python
from fractions import Fraction as F
from math import comb

E = F(41, 25)
alpha = beta = gamma = F(0)
for size, weight in [(1, F(11, 20)), (2, F(9, 20))]:
    normalizer = comb(4, size) + (E - 1) * comb(3, size - 1)
    count_without = comb(1, size - 1)
    count_with = int(size == 2)
    factor = weight * (E - 1) ** 2 / normalizer
    alpha += factor * (count_without + count_with / E)
    beta += factor * (count_without / E + count_with)
    a = E * comb(3, size - 1) / normalizer
    b = (comb(3, size - 1) + (E - 1) * count_with) / normalizer
    gamma += weight * (a - b) ** 2 / (b * (1 - b))

assert (alpha, beta, gamma) == (
    F(12784, 148625), F(9968, 148625), F(132928, 1217125)
)
assert 4 * (alpha + beta) < 9 * gamma < 4 * (alpha + 3 * beta)
```

## Dead ends

The direct mixture comparison in the November 28 attempt still needs a global upper certificate for the three-dimensional Gaussian risk and a lower bound uniform over regular pair designs. A maximum over a finite parameter grid only gives a lower bound on the rule's worst-case risk. The marginal upper bound and the oracle lower bound exclude all nonvertex faces for the mixture, but the proposed strict gap against the pure layers remains unresolved. Also, averaging mechanism weights produces a channel with averaged Fisher information. That identity alone supplies no comparison of the nonlinear Gaussian minimax values of averaged and unaveraged mechanisms. The three-letter comparison leaves unrestricted three-letter optimality open.

## References

- [November 28 boundary local minimax attempt](2026-11-28-claude-opus-5-5-boundary-local-minimax.md), Claims 1–5 and 8–12. It proposes the Gaussian formula, sketches the lower bound, and supplies the numerical candidate and vertex information calculation.
- [December 2 binary attempt](2026-12-02-codex-open-quantum.md). It proves the binary boundary formula by thresholding and gives the scalar decision problem used here.
- P. Kairouz, S. Oh, and P. Viswanath, “Extremal Mechanisms for Local Differential Privacy,” *J. Mach. Learn. Res.*, 2016. The staircase representation supplies the mechanism reduction. [Paper](https://jmlr.org/papers/v17/15-135.html)
- F. Ouimet, “A Precise Local Limit Theorem for the Multinomial Distribution and Some Applications,” *J. Stat. Plan. Inference*, 2021, Lemma 3.1. The variation bound is used for bounded decisions after sample splitting. [Paper](https://arxiv.org/abs/2001.08512)
- A. Pastore and M. Gastpar, “Locally Differentially-Private Randomized Response for Discrete Distribution Learning,” *J. Mach. Learn. Res.*, 2021. It studies pointwise $f$-divergence asymptotics at fixed input laws. [Paper](https://jmlr.org/papers/v22/18-726.html)
- M. Ye and A. Barg, “Asymptotically Optimal Private Estimation Under Mean Square Loss,” *IEEE Trans. Inf. Theory*, 2018. Its sharp mechanism result uses squared loss. [Paper](https://arxiv.org/abs/1708.00059)
- J. Sima, C. Wu, O. Milenkovic, and W. Szpankowski, “Online Distribution Learning with Local Privacy Constraints,” *Proc. AISTATS*, 2024. Its cumulative online KL risk has sequential predictors and a class of distribution-valued functions. [Paper](https://proceedings.mlr.press/v238/sima24a.html)

Searches combining “local differential privacy” with “KL minimax risk near the simplex boundary” and “exact subset selection optimality” found these works but no uniform fixed-$k$ boundary achievability theorem or exact variational formula over the staircase polytope. The Gaussian formulation itself is credited to the earlier repository attempt. The new steps here are the uniform upper bound, the lower bound and interchange of the limit with optimization over all designs, and the exact comparisons in Claim 3.
