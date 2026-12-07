---
problem: ldp-minimax-kl-sharp
date: 2026-12-07
attempter: codex-scheduled
model: gpt-6.2
type: partial-result
status: unverified
---

## Summary

For every fixed alphabet, uniform singleton randomized response attains the exact leading minimax forward-KL risk whenever the privacy budget tends to infinity. If the expected number of false reports of a given absent letter stays bounded, the constant is a scalar Poisson decision value times the number of rare letters at a simplex vertex. If the expected number diverges, the scalar value is Gaussian. At fixed privacy, averaging a sharper vertex lower bound proves that the relative gap of singleton randomized response is at most order $e^{-2\varepsilon}$ as $\varepsilon$ grows, and confines every optimal staircase design to order $e^{-2\varepsilon}$ weight outside the singleton layer.

## Approach

I revisited the proposed four-letter fixed-privacy separation and checked the frozen predicate, which admits nonuniform regular designs within a layer. A coordinate oracle yields a comparison valid for all such designs. At fixed privacy it bounds each Gaussian coordinate risk by revealing the other rare coordinates. At varying privacy the comparison can be made before taking limits. Once the other rare masses are known, binary randomized response can simulate the private reports for the two unknown masses. An independent prior on the rare masses allows the scalar Bayes lower bounds to be added. Coordinatewise rules applied to singleton randomized response give the upper bounds.

## Claims

Use natural logarithms. Let $R_n(k,E)$ be the unrestricted minimax risk at $E=e^\varepsilon>1$, $R_n^{\rm SS}(k,E)$ the risk for the frozen Subset Selection family, and $R_n^{\rm RR}(k,E)$ the risk under uniform singleton randomized response. Write
$$
 \phi(h,v)=h\log(h/v)-h+v,\qquad h\ge0,\quad v>0,
$$
with $\phi(0,v)=v$. Let $V_{\rm P}(\lambda)$ and $V_{\rm G}$ be the scalar minimax risks for $h\ge0$ under this loss from ${\rm Pois}(\lambda+h)$ and $N(h,1)$, respectively. Put $H_{n,j}=\sqrt n(E_n-1)/\sqrt{E_n+j-2}$.

1. **[proved]** Fix $k\ge2$. If $n/E_n\to\lambda\in[0,\infty)$, then all three risks multiplied by $n$ converge to $(k-1)V_{\rm P}(\lambda)$. If $n/E_n\to\infty$, $E_n\to\infty$, then all three risks multiplied by $H_{n,2}$ converge to $(k-1)V_{\rm G}$. In particular $R_n^{\rm RR}/R_n\to1$ for every sequence $E_n\to\infty$, including oscillatory $n/E_n$.
2. **[proved]** (December 6 weak-privacy bounds, recalled for the comparison below.) For fixed $k\ge2,E>1$, put
   $$
   F_s=\frac{s(k-s)}{k+(E-1)s},\qquad
   A_*=\frac{(E-1)^2(1+1/E)}{k-1}\max_{1\le s<k}F_s.
   $$
   Let $C_*$, $C_{\rm SS}$, $C_{\rm RR}$ be the respective limits of $\sqrt n$ times the risks. Then
   $$
   \frac{(k-1)V_{\rm G}}{\sqrt{A_*}}
     \le C_*\le C_{\rm SS}\le C_{\rm RR}
     \le \frac{(k-1)V_{\rm G}\sqrt{E+k-2}}{E-1}.
   $$
   For $k\ge3$ and $E\ge 1+k(k-3)/2$, the ratio $C_{\rm RR}/C_*$ is at most
   $$
   \sqrt{1+\frac{k-2}{E(E+k-1)}}.
   $$
3. **[proved]** For $k\ge3$, write $E_0=(k-1)(k-2)/2$ and $\rho=(k-2)/(E(E+k-1))$. For $E>E_0$, put
   $$
   \eta=\frac{2(E-E_0)}{(k-1)(2E+k-2)}.
   $$
   Every staircase design attaining $C_*$ puts at most $\rho/((1+\rho)\eta)$ of its uniform-input output probability outside the singleton layer. If $\eta>\rho/(1+\rho)$, then every regular non-singleton Subset Selection design has strictly larger asymptotic risk than singleton randomized response. In particular this holds for all $E\ge E_0+2$. For $k\ge4$ this lowers the sufficient threshold $2k(k-1)$ from the December 6 analysis.

## Details

### 1. Binary simulation with the other rare masses revealed

For probability vectors $p,\widehat p$, $D(p\|\widehat p)=\sum_i\phi(p_i,\widehat p_i)$, since the linear terms cancel. All summands are nonnegative. For positive preliminary weights $v_i$, a scale $L>0$, $h_i=Lp_i$ and $s=\sum_i v_i/L$, normalization gives
$$
 L D\left(p\,\middle\|\,\frac{v}{\sum_i v_i}\right)
 =\sum_i\phi(h_i,v_i)+L(\log s+1-s)
 \le \sum_i\phi(h_i,v_i).
 \tag{1}
$$
The loss is convex in the report, so randomization in an estimator can be averaged out.

Use a product prior on $h_1,\ldots,h_{k-1}$ supported on $[0,T]^{k-1}$, choosing $p_i=h_i/L$ and $p_0=1-\sum_{i=1}^{k-1}p_i$. Here $L>(k-1)T$. Write $Q_j$ for the distribution of a private report at input $j$. To lower-bound the Bayes risk for coordinate $i$, reveal all $h_\ell$ for $\ell\notin\{0,i\}$. The two unknown inputs have known combined mass $t=1-\sum_{\ell\notin\{0,i\}}p_\ell$. Put $b_2=1/(E+1)$, $d_2=(E-1)/(E+1)$. The law of all $n$ reports can be simulated from $n$ independent bits of success probability $b_2+d_2p_i/t$. Independently for each bit, with probability $t$ apply a kernel that maps bit 0 to $(E Q_0-Q_i)/(E-1)$ and bit 1 to $(E Q_i-Q_0)/(E-1)$. Both distributions are nonnegative by privacy and have mass one. Under inputs 0 and $i$, binary randomized response followed by this kernel gives $Q_0$ and $Q_i$ respectively. With the remaining probability discard the bit and draw the report from the mixture of $Q_\ell$, $\ell\notin\{0,i\}$, with weights $p_\ell/(1-t)$. When $t=1$ this branch is absent. The simulation therefore gives exactly the original single-report law, and it acts independently across samples. The bit count is sufficient, since the bit sequence conditional on its count is uniform. The conditional prior of $h_i$ remains its original scalar prior.

For $h\in[0,T]$, clipping a positive report to $[\zeta,T]$ increases the loss by at most $\zeta$, for $0<\zeta<T$. The upper clip moves the report toward every parameter below $T$, and a lower clip from $v<\zeta$ adds at most $\zeta-v$. Clipped loss is bounded, so total variation comparisons give the same scalar Bayes lower bound in the limit after $\zeta\downarrow0$.

For the Poisson case take $L=n$. The bit count converges in total variation to ${\rm Pois}(\lambda+h_i)$, uniformly on the prior box. In fact its success probability $q$ is $O_T(1/n)$, the binomial-to-Poisson error is at most $2nq^2$, and $nq\to\lambda+h_i$ uniformly since $t=1-O_k(T/n)$. For the diverging-count case take $L=H_{n,2}$, set $\sigma_2=\sqrt{nb_2(1-b_2)}$, add independent uniform jitter on $(-1/2,1/2)$ to the count, subtract $nb_2$, and divide by $\sigma_2$. Its mean is $h_i/t$ and its variance tends to one uniformly on the box. Here $\sigma_2\to\infty$ and $H_{n,2}\to\infty$. The jittered binomial approximation gives convergence in total variation to $N(h_i,1)$, uniformly on the box. The jittered observation determines the count almost surely. For this approximation, if $nq,n(1-q)\to\infty$, Stirling's formula gives the binomial mass times its standard deviation converging uniformly to the normal density on each bounded standardized interval. The jittered density has the same uniform approximation there, and Chebyshev bounds the tails. This also works under the two uniform mean and variance limits just described.

Both scalar values are finite. The rule $v=\max(1,X)$ in the Gaussian experiment has bounded risk by the quadratic bound and the additive noise variance. In the Poisson experiment the rule $v=Y+1$ has risk at most $1+\lambda$ by the quadratic bound and $\mathbb E[1/(Y+1)]=(1-e^{-m})/m$ for $m=\lambda+h>0$. At $m=0$ its risk is one. The Gaussian value is positive by the equal-weight prior on 0 and 1 and the overlap of their observation densities.

For each scalar experiment its minimax value can be approximated from below by Bayes risks of finite priors. The compact-exhaustion arguments are in the December 2 and 3 attempts cited below. In the Gaussian case a bound on risk at zero makes the baseline observation-action laws tight, and lower semicontinuity with the Gaussian likelihood ratio passes the bound to a limit rule at each $h$. In the Poisson case a risk bound at $h=1$ forces the actions at each count into a compact subset of $(0,\infty)$, so a diagonal subsequence and Fatou suffice. On a compact parameter interval and with actions clipped, total variation continuity of the observation law and uniform continuity of the loss give equicontinuity of all risks. Finite meshes approximate their maximum risks, and finite-dimensional minimax on the closure of the convex set of risk vectors supplies finite priors. Removing the clip reduces any Bayes risk by at most $\zeta$. Thus one may choose a finite scalar prior arbitrarily close to the limiting scalar value, and use its independent product for the lower bound. Summing the $k-1$ conditional Bayes bounds proves the desired lower limits. The comparison holds uniformly over all channels, including sequences with increasing output cardinalities, since the bit experiment is independent of $Q$.

### 2. Achievability with a bounded number of false reports

Under $k$-ary randomized response, each letter's count $K_i$ in $m$ observations has binomial marginal with success probability $b+dp_i$, where $b=1/(E_n+k-1)$ and $d=(E_n-1)/(E_n+k-1)$. Reserve $\lfloor\tau n\rfloor$ observations for a pilot, with fixed $0<\tau<1$, and use the other $m$ observations for estimation. Write $h_i=mp_i$, $Z_i=(K_i-mb)/d$, and $\lambda'=(1-\tau)\lambda$. The $Z_i$ are unbiased for $h_i$. Use the pilot's unbiased affine estimate of $mp_i$ to select coordinates whose estimated scaled mass is at most $T$. On a selected coordinate apply a rule within $\zeta$ of $V_{\rm P}(\lambda')$ to the main count, clipping the action to $[\zeta,2T]$. On an unselected coordinate use $v_i=\max(1,Z_i)$. Normalize all weights as in (1). The counts need only have the asserted binomial marginals because (1) is additive.

For $h_i\le2T$, Poisson approximation on the main count is uniform, and the expected clipped loss of a selected coordinate is at most $V_{\rm P}(\lambda')+2\zeta+o_n(1)$. An unselected coordinate with $h=h_i\ge T/2$ has expected loss at most
$$
 \frac{1-p_i}{2}+o_{T\to\infty}(1)
 \tag{2}
$$
uniformly for all sufficiently large $n$. To see this, use $mb=O(1)$ and $1-d=kb$ to obtain $\operatorname{Var} Z_i=h(1-p_i)+O(1)$ and $\mathbb E(Z_i-h)^4=O((h+1)^2)$. The fourth moment follows by expanding the centered binomial sum and dividing by $d^4$. On $|Z_i-h|\le T^{-1/8}h$, the floor is inactive for large $T$, and Taylor expansion gives $\phi(h,Z_i)\le(1+O(T^{-1/8}))(Z_i-h)^2/(2h)$. Bernstein's inequality bounds the complementary probability by $2\exp(-c T^{-1/4}h)$. There $\phi(h,v)\le(h-v)^2/v$, and the floor only decreases the distance from $h$. Cauchy–Schwarz with the fourth moment makes the complementary contribution $o_{T\to\infty}(1)$, uniformly on $h\ge T/2$. For $h<T/2$ the rule's unconditional main-sample loss is $O(T+1)$ by the quadratic bound, the same variance estimate, and $|v_i-h|\le |Z_i-h|+1$.

A true mass $h_i<T/2$ is unselected with probability $O(e^{-cT})$, and $h_i>2T$ is selected with probability $O(e^{-ch_i})$. In the pilot count, the threshold is its background mean plus $\lfloor\tau n\rfloor d T/m$, while the expectation is that same background plus $\lfloor\tau n\rfloor d h_i/m$. The background is bounded and $\lfloor\tau n\rfloor d/m$ converges to $\tau/(1-\tau)>0$, giving both estimates by binomial Chernoff bounds. Independence from the main count gives negligible contribution from an unselected small mass via the preceding $O(T+1)$ bound. A selected large mass has loss at most $h_i\log(h_i/\zeta)+2T$, also negligible at fixed $\zeta$ as $T\to\infty$.

Let $S$ be the selected coordinates with $h_i\le2T$, in any pilot outcome. For $m>2kT$, $S$ has at most $k-1$ elements. For the valid unselected coordinates, the sum of the leading terms in (2) is at most the sum over all coordinates outside $S$. Adding the valid selected leading terms gives
$$
 |S|V_{\rm P}(\lambda') + \frac{k-|S|-1+\sum_{i\in S}p_i}{2}
 \le (k-1)V_{\rm P}(\lambda')+\frac{kT}{m}.
$$
Here $V_{\rm P}(\lambda')\ge1/2$. For that scalar bound, use $h=M+\sqrt M u$ on $[-B,B]$ and report $M+\sqrt M v$ after clipping to the same interval in $v$. The jittered and standardized count tends in total variation to $N(u,1)$ on this box, by the Poisson Stirling estimate, and the loss tends uniformly to $(u-v)^2/2$. The minimax squared risk in these Gaussian experiments tends to one as $B\to\infty$. This follows from diffuse centered Gaussian priors, truncated at $[-B,B]$, whose Bayes risk tends to one as their variance grows after $B\to\infty$. At fixed prior variance the truncation error is bounded by the integral of $2(u^2+B^2)$ over the removed tail. Also $V_{\rm P}(\lambda')\le V_{\rm P}(\lambda)$, since adding independent Poisson noise increases the background and a randomized report can be averaged. Taking the limits $n\to\infty$, $T\to\infty$, $\zeta\downarrow0$, then $\tau\downarrow0$, and accounting for $n/m$, proves the first upper limit. The earlier binary result identifies $V_{\rm P}(0)=1/2$ from the classical nonprivate binomial asymptotic.

### 3. Achievability with a diverging number of false reports

For the main count now use all $n$ observations, $\sigma=\sqrt{nb(1-b)}$, $\xi=1/\sigma$, and $H=nd/\sigma=H_{n,k}$. This argument applies whenever both $\sigma,H\to\infty$, including fixed positive privacy. Put $h_i=Hp_i$. After uniform jitter $U_i$ on $(-1/2,1/2)$, use $X_i=(K_i+U_i-nb)/\sigma$. Then $\mathbb E X_i=h_i$ and
$$
  \operatorname{Var} X_i=1+(1-2b)\xi h_i-h_i^2/n+\xi^2/12.
$$
Use a rule within $\zeta$ of $V_{\rm G}$, clipped to $[\zeta,2T]$, when $X_i\le T$, and use the identity $v_i=X_i$ otherwise. For $h_i\le2T$, the clipped branch contributes at most $V_{\rm G}+2\zeta+o_n(1)$ by uniform total variation approximation to $N(h_i,1)$. The main binomial expected success and failure counts diverge uniformly on this range, and the variance in the display tends uniformly to one. The identity branch contributes $O(T^{-1}+\xi)$ by $\phi(h_i,X_i)\le (h_i-X_i)^2/X_i$.

For $h=h_i>2T$, the variance is at most $C(1+\xi h)$, and the fourth central moment is at most $C(1+\xi h)^2$, from the centered binomial moment formula and $\xi\le1$. Bernstein's inequality gives $\Pr(X_i\le h/2)\le Ce^{-ch}$ for $h\ge1$, since a centered normalized increment is bounded by $\xi$, and $h^2/(1+\xi h)\ge h/2$. The bounded jitter can be absorbed into the constants. On $X_i\ge h/2$, the identity risk is at most $2\operatorname{Var}(X_i)/h=O(T^{-1}+\xi)$. On $T<X_i<h/2$ the fourth moment and this probability bound give a uniform $o_{T\to\infty}(1)$ by Cauchy–Schwarz. The clipped branch for $h>2T$ has loss at most $h\log(h/\zeta)+2T$ and probability at most $Ce^{-ch}$, so its contribution also vanishes uniformly. At most $k-1$ coordinates have $h_i\le2T$ once $H>2kT$. Formula (1) and averaging out the jitter therefore give $\limsup H_{n,k} R_n^{\rm RR}\le(k-1)V_{\rm G}$. When $E_n\to\infty$, $H_{n,k}/H_{n,2}\to1$, proving the Gaussian part of Claim 1. In the oscillatory case, every subsequence has a further subsequence along which $n/E_n$ converges in $[0,\infty]$. Both limiting constants are positive, yielding ratio convergence. This also recovers the fixed-$E$ randomized-response upper bound in Claim 2 from $H_{n,k}/\sqrt n=(E-1)/\sqrt{E+k-2}$.

### 4. The fixed-privacy Fisher bound and layer weights

Use the fixed-privacy minimax limit and compact staircase reduction of the December 2 scheduled attempt. Equations (3) and (4) restate the averaging argument in the December 6 weak-privacy analysis. A staircase channel has columns of probabilities of the form $Q(S\mid x)=\mu_S(1+(E-1)\mathbf1_{x\in S})$, with row sums one over the reports $S$ for each input $x$. The probability of layer $s$ under the uniform input is $w_s=\sum_{|S|=s}\mu_S[1+(E-1)s/k]$, and $\sum_s w_s=1$. At vertex $e_j$, use coordinates $p_i$ for $i\ne j$, with the anchor mass $p_j$ absorbing their changes. The diagonal entries $I_{ij}$ of the local Fisher matrix for these coordinates are
$$
 I_{ij}=\sum_{S: \mathbf1_{i\in S}\ne\mathbf1_{j\in S}}
           \frac{(E-1)^2\mu_S}{1+(E-1)\mathbf1_{j\in S}} .
$$
If the channel fails to identify the law, its fixed-channel limiting constant is infinite by the December 2 result. Otherwise take a finite product prior on the nonnegative local masses at each vertex. Revealing all but the $i$-th mass turns the Gaussian experiment for that coordinate into the scalar shift with variance $1/I_{ij}$. Indeed, in the Gaussian shift with precision matrix $I$, the $i$-th coordinate of $IX$ after subtracting the known means of the other coordinates has mean $I_{ij}h_i$ and variance $I_{ij}$, and the likelihood in $h_i$ depends only on that statistic. The Bayes lower bounds can be optimized separately for all coordinates by using different scalar priors in the product. By the homogeneity of $\phi$ the scalar minimax constant is $V_{\rm G}/\sqrt{I_{ij}}$. Maximizing the resulting lower bound over vertices, then averaging over vertices and applying Jensen's inequality to $u^{-1/2}$, gives
$$
 C(Q)\ \ge\ \frac{V_{\rm G}}{k}\sum_{j}\sum_{i\ne j} I_{ij}^{-1/2}
 \ \ge\ \frac{(k-1)V_{\rm G}}
 {\sqrt{\,\frac{1}{k(k-1)}\sum_j\sum_{i\ne j} I_{ij}\,}} .
 \tag{3}
$$
Each subset of size $s$ separates $s(k-s)$ ordered pairs with anchor inside the subset and $s(k-s)$ with anchor outside. Counting these terms gives the average information in the denominator of (3) as
$$
 \frac{(E-1)^2(1+1/E)}{k-1}\sum_s w_s F_s \ \le A_* .
 \tag{4}
$$
This proves the unrestricted fixed-privacy lower bound, since the staircase reduction minimizes $C(Q)$ over these designs.

For $s\ge2$, the numerator of $F_1-F_s$ after multiplying by $(k+E-1)(k+(E-1)s)$ is
$$
 (s-1)\,[k(s+1-k)+(E-1)s].
$$
It is nonnegative for $E\ge E_0$, since the necessary comparison $E-1\ge k(k-s-1)/s$ is strongest at $s=2$. Hence $A_*=(E-1)^2(1+1/E)/(E+k-1)$ there. The squared ratio of the upper bound to the lower bound in Claim 2 is then $1+\rho$.

For $E>E_0$, the strongest competing layer is size two. In fact, for $s>2$ the numerator of $F_2-F_s$ over the positive common denominator is $(s-2)[2(E-1)s-k(k-2-s)]$. The bracket is at least $k(k-2)(s-1)$ for $E\ge E_0$. The loss in (4) per unit weight outside layer one is thus at least $1-F_2/F_1=\eta$. Any minimizing staircase design must have $1-\eta\sum_{s\ne1}w_s\ge(1+\rho)^{-1}$ by (3) and the upper bound from Claim 2. A purely non-singleton layer instead has $\sum_{s\ne1}w_s=1$. Its lower bound strictly exceeds the randomized-response upper bound when $\eta>\rho/(1+\rho)$.

The latter inequality is equivalent to
$$
 2(E-E_0)(E+1)(E+k-2)>(k-2)(k-1)(2E+k-2).
$$
The left-to-right ratio in the original comparison $\eta/(\rho/(1+\rho))$ increases with $E$ on $(E_0,\infty)$ since $\eta$ increases and $\rho$ decreases. At $E=E_0+2$, subtract the right side in the display from the left using $(k-2)(k-1)=2(E-2)$. The difference is $(2k+8)E+8(k-2)>0$. This proves the advertised threshold. For a single layer in the frozen predicate, aggregation of duplicate subsets gives a staircase channel with weight one on that layer. Equal inclusion frequencies force every singleton design to be equivalent to uniform randomized response. The sharper threshold matters for $k\ge4$. The December 2 scheduled attempt already gives the restricted optimum for every $E>1$ at $k=3$.

## Verification

The exact-arithmetic replay below checks the report simulation for three four-input private channels, including a nonstaircase channel and a channel with repeated output laws. It also computes the directional information by direct subset summation and checks the layer formula and the fixed-privacy comparisons. All 10,621 assertions passed with Python 3. These finite checks exercise the identities in the proof. The limiting arguments are analytic.

```python
from fractions import Fraction as F
from itertools import combinations
from math import comb

checks = 0
E = F(3)
rr = [[F(3 if x == y else 1, 6) for y in range(4)] for x in range(4)]
circulant = [[F((3, 2, 1, 2)[(y - x) % 4], 8) for y in range(4)]
             for x in range(4)]
split = [[row[0] / 3, row[0] * 2 / 3, *row[1:]] for row in rr]
for Q in (rr, circulant, split):
    for j, row in enumerate(Q):
        for i, other in enumerate(Q):
            if i == j:
                continue
            kernel_zero = [(E * a - b) / (E - 1) for a, b in zip(row, other)]
            kernel_one = [(E * b - a) / (E - 1) for a, b in zip(row, other)]
            for kernel in (kernel_zero, kernel_one):
                assert min(kernel) >= 0 and sum(kernel) == 1
                checks += 1
            for p in ([F(1, 4)] * 4, [F(0), F(1, 7), F(2, 7), F(4, 7)],
                      [F(x == j) for x in range(4)]):
                t = p[j] + p[i]
                if t == 0:
                    continue
                q = (1 + (E - 1) * p[i] / t) / (E + 1)
                for y in range(len(row)):
                    simulated = t * ((1 - q) * kernel_zero[y] + q * kernel_one[y])
                    simulated += sum(p[x] * Q[x][y] for x in range(4)
                                     if x not in (i, j))
                    assert simulated == sum(p[x] * Q[x][y] for x in range(4))
                    checks += 1

for k in range(2, 9):
    for E in (F(11, 10), F(41, 25), F(k * k)):
        delta = E - 1
        scale = delta**2 * (1 + 1 / E) / (k - 1)
        layer_weights = [F(1, k + 1)] * (k + 1)
        mu = {
            frozenset(S): layer_weights[s] / (comb(k, s) * (1 + delta * s / k))
            for s in range(k + 1) for S in combinations(range(k), s)
        }
        if k >= 4:
            # Shift weight between two distinct pair matchings on four inputs.
            shift = mu[frozenset((0, 1))] / 2
            for pair, sign in (((0, 1), 1), ((2, 3), 1),
                               ((0, 2), -1), ((1, 3), -1)):
                mu[frozenset(pair)] += sign * shift
        for j in range(k):
            assert sum(w * (E if j in S else 1) for S, w in mu.items()) == 1
            checks += 1
        direct_sum = sum(
            delta**2 * w / (E if j in S else 1)
            for j in range(k) for i in range(k) if i != j
            for S, w in mu.items() if (i in S) != (j in S)
        )
        layer_sum = sum(layer_weights[s] * F(s * (k - s)) / (k + delta * s)
                        for s in range(k + 1))
        assert direct_sum / (k * (k - 1)) == scale * layer_sum
        checks += 1

for k in range(3, 41):
    threshold = 1 + F(k * (k - 3), 2)
    for E in (threshold, threshold + F(3, 7), threshold + 2, F(k**3 + 1)):
        delta = E - 1
        F1 = F(k - 1) / (k + delta)
        rho = F(k - 2) / (E * (E + k - 1))
        A1 = delta**2 * (1 + 1 / E) / (E + k - 1)
        if delta > 0:
            assert A1 * (E + k - 2) / delta**2 == 1 + rho
            checks += 1
        F2 = F(2 * (k - 2)) / (k + 2 * delta)
        eta = 2 * (E - threshold) / ((k - 1) * (2 * E + k - 2))
        assert 1 - F2 / F1 == eta
        checks += 1
        if E >= threshold + 2:
            assert eta > rho / (1 + rho)
            checks += 1
        F2 = F(2 * (k - 2)) / (k + 2 * delta)
        eta = 2 * (E - threshold) / ((k - 1) * (2 * E + k - 2))
        assert 1 - F2 / F1 == eta
        checks += 1
        if E >= threshold + 2:
            assert eta > rho / (1 + rho)
            checks += 1
        for s in range(2, k + 1):
            Fs = F(s * (k - s)) / (k + delta * s)
            difference = (s - 1) * (k * (s + 1 - k) + delta * s)
            assert (F1 - Fs) * (k + delta) * (k + delta * s) == difference
            assert (F1 >= Fs) and (F1 > Fs or (E == threshold and s == 2))
            checks += 2
            assert F2 >= Fs
            checks += 1
print(f"{checks} exact checks passed")
```

## Dead ends

At $k=4,E=41/25$, the two singleton and pair Fisher matrices cross in the vertex eigenbasis. For a mixture neither pure layer yields a positive-semidefinite comparison in both directions. The scalar oracle lower bound also leaves a gap. For example, for uniform singletons the ratio of the squared independent-coordinate upper bound to the squared oracle lower bound is $1+(k-2)/(E(E+k-1))$, which is about $1.263$ there. The reported four-letter improvement is below one percent. Averaging ordered pairs strengthens the universal lower bound but cannot certify such a gap. It leaves the fixed-$\varepsilon$ Lean proposition open.

## References and novelty check

- [November 28 boundary-local minimax attempt](2026-11-28-claude-opus-5-5-boundary-local-minimax.md) proposes the four-letter comparison and tests regular designs. [December 2 scheduled attempt](2026-12-02-codex-scheduled.md) proves the fixed-privacy Gaussian limit and uses a coordinate oracle for one four-letter vertex comparison. [December 2 binary attempt](2026-12-02-codex-open-quantum.md) proves the fixed-privacy binary coefficient.
- [December 3 varying-privacy attempt](2026-12-03-codex-wave-ldp.md) proves the binary Poisson and Gaussian limits and their compact approximations. [December 3 computability attempt](2026-12-03-codex-attack-ldp-kl.md) gives an effective approximation of the fixed-privacy Gaussian problem. [December 5 scheduled attempt](2026-12-05-codex-scheduled.md) treats the opposite limit of critical or vanishing signal. The [December 6 hypothesis analysis](../../hypotheses/ldp-two-component-subset-selection-optimality.md#weak-privacy-bounds-and-vertex-reduction-for-unrestricted-channels) proves the fixed-privacy bounds in Claim 2, localizes staircase designs and proves restricted singleton optimality for $E\ge2k(k-1)$. Claim 3 refines that cutoff via the exact loss per unit non-singleton weight.
- P. Kairouz, S. Oh, and P. Viswanath, “Extremal mechanisms for local differential privacy,” *J. Mach. Learn. Res.*, vol. 17, no. 17, pp. 1–51, 2016, §2 and Theorem 8. Its large-$\varepsilon$ KL comparison measures divergence between privatized output laws for binary testing. [Published paper](https://jmlr.org/papers/volume17/15-135/15-135.pdf)
- A. Pastore and M. Gastpar, “Locally differentially-private randomized response for discrete distribution learning,” *J. Mach. Learn. Res.*, vol. 22, no. 132, 2021, §§3 and 7. It optimizes leading pointwise $f$-divergence coefficients under square mechanisms. [Published paper](https://jmlr.org/papers/volume22/18-726/18-726.pdf)
- M. Ye and A. Barg, “Asymptotically optimal private estimation under mean square loss,” *Electron. J. Stat.*, vol. 13, no. 2, pp. 4102–4120, 2019. Its exact minimax mechanism concerns squared loss. [Author preprint](https://arxiv.org/abs/1708.00059)
- D. Braess and T. Sauer, “Bernstein polynomials and learning theory,” *J. Approx. Theory*, vol. 128, no. 2, pp. 187–206, 2004. The nonprivate binomial KL constant is $1/2$, also stated explicitly in §4 of [Kamath et al. (COLT 2015)](https://proceedings.mlr.press/v40/Kamath15.pdf). [Published record](https://www.sciencedirect.com/science/article/pii/S0021904504000723)

I searched for “multinomial minimax locally private KL Poisson false positives weak privacy,” “locally differentially private multinomial forward KL risk boundary minimax,” and “binary randomized response Blackwell weak privacy.” The sources above give the binary comparison, single-mechanism pointwise asymptotics, or exact mechanism results for other objectives. I found no extension of the exact varying-privacy forward-KL limit from binary to arbitrary fixed alphabets. The ordered-pair bound is prior repository work, and the new fixed-privacy comparison is the tighter exclusion of non-singleton layers. The fixed-privacy objective here takes the supremum over the full simplex before the sample-size limit. The two varying-privacy limits and the high-$E$ fixed-privacy bounds await independent review.
