---
problem: minimax-kl-large-alphabet
date: 2026-12-08
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The fixed-sample proportional minimax KL risk differs from its scalar
Poisson formula by at most order $\sqrt{\ln n/n}$, uniformly on compact
ranges of the alphabet-to-sample ratio. The excess above the formula is
at most order $n^{-1/2}$. The least favorable Poisson prior spends its
entire mean budget at every positive budget. Its intensity tail decays
at least as fast as $C\exp(-cL^{1/3})$ uniformly on compact budget ranges.

## Approach

I revisited the passage from the scalar Poisson problem to the unrestricted
fixed-size multinomial problem. For the converse, a prior built from
independent intensities is cut at the first overshoot of the available mass.
An information bound controls the effect of the cut location and the
count of a final symbol that absorbs the remaining mass. To apply this
argument uniformly, I used the binary Braess–Sauer risk bound to rule out
a flat part of the scalar minimax curve, then used a positive supporting
slope to control the least favorable prior's tail.

## Claims

Use natural logarithms. Write
$\ell(x,a)=x\ln(x/a)+a-x$ for the Poisson intensity loss, with
$\ell(0,a)=a$ and $\ell(x,0)=+\infty$ for $x>0$. Let $\rho_a(x)$ be its
expected loss for the rule $a=(a_j)_{j\ge0}$ based on a $\operatorname{Pois}(x)$
count. For an intensity prior $\pi$, write
$B(\pi)=\inf_a\int\rho_a\,d\pi$ and
$V(\mu)=\sup_{\pi:\int x\,d\pi\le\mu} B(\pi)$ as in
[the earlier scalar formula](2026-12-01-codex-poisson-minimax.md).

1. **[proved]** For each finite $\mu>0$, $V(\mu)<1/2$ and $V'(\mu)>0$.
   The unique least favorable prior $\pi_\mu$ has mean $\mu$.
   For $\mu$ in any compact subinterval of $(0,\infty)$, there are
   uniform $C,c>0$ such that
   $\int_{x\ge L}x\,d\pi_\mu(x)\le C e^{-c L^{1/3}}$ for $L\ge1$.
   In particular all finite moments are uniformly bounded.
   Both $V(\mu)$ and the limiting multinomial risk
   $c(\alpha)=\alpha V(1/\alpha)$ are strictly concave on
   $(0,\infty)$.
2. **[proved]** Let $R_k(t)$ denote minimax expected KL risk when the sample
   size is independent of the source with distribution $\operatorname{Pois}(t)$.
   Let $r_{k,n}$ denote the fixed-sample minimax risk. For any
   $0<d<D<\infty$ there is a finite constant $C=C(d,D)$ for which,
   for all sufficiently large $t,n$ at the indicated ratios,
   $$
   \begin{aligned}
   0 &\le \frac{k}{t}V(t/k)-R_k(t)
        \le C t^{-1/2}, &&d\le t/k\le D,\\
   -C\sqrt{\frac{\ln n}{n}}
       &\le r_{k,n}-\frac{k}{n}V(n/k)
        \le C n^{-1/2}, &&d\le n/k\le D.
   \end{aligned}
   $$
   In particular, for $k=\lfloor\alpha n\rfloor$ the fixed-sample
   bounds also hold with $c(\alpha)$ as the center, uniformly for
   $\alpha$ on compact positive intervals.

## Details

### 1. Scalar support lines and the tail of the prior

I use the scalar saddle point from Sections 1 and 4 of
[2026-12-01-codex-poisson-minimax.md](2026-12-01-codex-poisson-minimax.md)
and the differentiability and uniqueness from
[2026-12-02-codex-open-network.md](2026-12-02-codex-open-network.md).
The ingredients relevant here are as follows. The add-one rule has
$\rho_{+1}(x)\le1$ because $\ln u\le u-1$ and
$x\,\mathbb E_x[(Y+1)^{-1}]=1-e^{-x}$ at $x>0$. For every prior,
$B(\pi)$ is the infimum over positive rules with finitely many changes
to add-one, by optimizing successively over an initial segment of counts
and bounding the remaining integrated loss by the integrable add-one
tail. Each such rule has bounded continuous risk. Thus $B$ is weakly
upper semicontinuous, and the mean constraint gives a weakly compact set
of priors. The value $V$ is concave and nondecreasing by mixing priors.
It is positive for $\mu>0$, as a prior on two distinct positive
intensities has strictly positive posterior loss at count zero.

Sion's minimax theorem gives the scalar minimax equality for this convex
class of rules and compact set of priors. A minimizing sequence has a
positive coordinatewise subsequential limit $a$. To obtain the subsequence,
bound the loss at the feasible point mass at $\mu$ and use the strictly
positive probability of each count there. Fatou's lemma gives the saddle
inequality for $a$. This $a$ must be the posterior-mean rule for any
maximizer $\pi_\mu$. All its actions are positive and given by
$a_j=M_{j+1}/M_j$ where $M_j=\int e^{-x}x^j\,d\pi_\mu(x)$.
The ratios identify $\pi_\mu$: they identify all moments of
$e^{-x}d\pi_\mu/M_0$, a probability law with a moment-generating
function finite near zero. Untilt and normalize to recover the prior.
Moreover $a_j\ge a_0$ by log-convexity of the moments.

**Strict increase.** The binary rule of Braess and Sauer
([author's March 2004 manuscript](https://citeseerx.ist.psu.edu/document?doi=22af80a23b5fcd0f9ba7ca7a7a3bbe085052e4d7&repid=rep1&type=pdf),
Eq. (5.18), also Eq. (6.3) and Theorem 8) has asymptotic worst-case
risk at most $(1/2+o(1))/n$. For fixed $x$, apply their binary rule
at probability $x/n$. Conditional on a fixed count $j$ of that symbol,
its estimated probability $q_j$ satisfies $nq_j\to g_j$, where
$g_0=1/2$, $g_1=2$, and $g_j=j+3/4$ for $j\ge2$. The binary
KL loss multiplied by $n$ equals
$\ell(x,nq_j)+\ell(n-x,n(1-q_j))$.
Drop the second term and take the limit inferior by Fatou on the count
sum, since the binomial mass at each fixed count tends to its Poisson
mass. This gives $\rho_g(x)\le1/2$ for every $x\ge0$.

If $B(\pi)=1/2$ for a probability prior of finite mean, then $g$
would be its Bayes rule, since $\int\rho_g\,d\pi\le1/2$. Such a prior
has positive mass on positive intensities, and the conditional
Bayes action is unique at every count. Its moment ratios would
satisfy $M_{j+1}/M_j=j+3/4$ for $j\ge2$. Consequently the probability
law $x^2e^{-x}d\pi/M_2$ has the moments of a gamma law with shape
$11/4$ and rate one. Both laws have a moment-generating function
finite near zero, so they agree. Undoing the tilt on $(0,\infty)$
gives a strictly positive multiple of $x^{-1/4}dx$, which has
infinite mass. Thus $B(\pi)<1/2$ for every feasible prior and,
by attainment, $V(\mu)<1/2$ for finite $\mu$.

In the other direction take an exponential prior of mean $\mu$.
Its count $Y$ is geometric on $\{0,1,\ldots\}$ with mean $\mu$.
Given $Y=j$, the posterior is gamma with shape $m=j+1$ and
rate $b=1+1/\mu$. Its Bayes loss is
$m(H_m-\gamma-\ln m)/b$, where $H_m=\sum_{i=1}^m1/i$ and $\gamma$
is Euler's constant. This follows by differentiating the gamma moment
in its power at one and subtracting $(m/b)\ln(m/b)$.
The bounded sequence $m(H_m-\gamma-\ln m)$ tends to $1/2$:
write the difference in parentheses as
$\sum_{i=m}^{\infty}[\ln(1+1/i)-1/(i+1)]$
and expand the summand as $1/(2i^2)+O(i^{-3})$.
Since $Y\to\infty$ in probability as $\mu\to\infty$, the exponential
prior's Bayes risk tends to $1/2$. Hence $\sup_\mu V(\mu)=1/2$.
A nonpositive supporting slope at any finite positive $\mu$ would
contradict this supremum and the strict upper bound at that $\mu$.
All supporting slopes are therefore positive. In particular $V$
is strictly increasing, so a maximizing prior of budget $\mu$
must have mean $\mu$.

**Affine risk bound.** For a supporting slope $\eta$ of $V$ at $\mu$,
set $A=V(\mu)-\eta\mu$. The earlier support-line argument gives
$\rho_a(x)\le A+\eta x$ for all $x\ge0$, with equality $\pi_\mu$-almost
everywhere. For completeness, mix $\pi_\mu$ with mass $\varepsilon$ at
$x$ and denote its posterior rule by $a(\varepsilon)$. The change in
$B$ divided by $\varepsilon$ lies between
$\rho_{a(\varepsilon)}(x)-B(\pi_\mu)$ and $\rho_a(x)-B(\pi_\mu)$.
The former has limit inferior at least the latter by coordinatewise
convergence and Fatou. The supporting line of $V$ bounds the derivative
above by $\eta(x-\mu)$, proving the inequality. Integration forces
equality under $\pi_\mu$ and evaluation at zero gives $A\ge a_0>0$.

Fix a compact range $d\le\mu\le D$. The slopes satisfy
$\eta\ge V(D+1)-V(D)>0$ by concavity and
$\eta\le V(\mu)/\mu\le 1/(2d)$. Evaluating $\rho_a(1)$ at the
count-zero term shows $\ell(1,a_0)$ is uniformly bounded, so $a_0$
is bounded away from zero. At integer intensity $j\ge1$,
$\Pr_{\operatorname{Pois}(j)}(Y=j)\ge c j^{-1/2}$ by Stirling's
inequality, with $c>0$ absolute. The affine bound therefore gives
$\ell(j,a_j)\le C(1+j)^{3/2}$ uniformly on this compact budget
range. For $a_j\ge4j$ the loss is at least a fixed positive
multiple of $a_j$, because
$\ell(j,a_j)/a_j=1-(1+\ln(a_j/j))/(a_j/j)$.
Together these bounds give $c_0\le a_j\le C(1+j)^{3/2}$ for all
counts, with $c_0>0$ uniform on the compact range.

**Moments.** Define $a^{(L)}$ to equal $a$ on $j\le L/2$ and
$j+1$ on $j>L/2$. For $x\ge L$ the increase over add-one at counts
$j\le L/2$ is at most
$C(1+L)^{3/2}+x\ln((L+1)/\min(1,c_0))$ per count. The lower tail
$\Pr_x(Y\le L/2)\le\exp[-(1-\ln2)x/2]$ follows by applying
Markov to $2^{-Y}$. Thus $\rho_{a^{(L)}}(x)\le2$ for $x\ge L$
and all sufficiently large $L$, uniformly in $\mu$.
For $L/4\le x<L$, the increase over $\rho_a$ is at most the full
add-one risk, hence at most one. For $x<L/4$ the increase is
bounded by the add-one loss restricted to $Y>L/2$. There $Y+1>x$,
so that loss is at most $Y+1$. The bound
$$
\mathbb E_x[(Y+1)\mathbf 1_{\{Y>L/2\}}]
 \le (2x+1)\exp\big(x-(L/2)\ln2\big)
$$
follows by tilting with $2^Y$ and is exponentially small in $L$
up to a polynomial factor, uniformly in that range.

For the tail estimate use a switch closer to $L$, keeping $a_j$ for
$j\le L-h$ and using $j+1$ otherwise, where $h=L^{2/3}$. Put
$u=h/(4L)$. For $x\ge L$, applying Markov to $e^{-uY}$ gives
$$
\Pr_x(Y\le L-h)
 \le \exp\!\left[-\frac{7}{32}L^{1/3}-\frac u2(x-L)\right],
$$
using $e^{-u}\le1-u+u^2/2$ and $1-e^{-u}\ge u/2$.
Multiplying by the same bound for the action correction on
$j\le L-h$ still gives $o(1)$ uniformly for $x\ge L$, since
$\sup_{v\ge0}(L+v)e^{-uv/2}\le L+2/u$. The switched risk stays
at most two there for large $L$. For $x\le L-2h$, the possibility
of higher loss on the switched counts is bounded by
$$
\mathbb E_x[(Y+1)\mathbf 1_{\{Y>L-h\}}]
 \le (xe^u+1)\exp\!\left[x(e^u-1)-u(L-h)\right]
 \le C e^{-cL^{1/3}},
$$
where $e^u-1\le u+u^2$. The last bound absorbs a polynomial
factor into the exponential. On $L-2h<x<L$ the increase
is at most one by the add-one bound.

By Bayes optimality the integrated loss cannot fall under this rule
change. On $x\ge L$, the original risk equals $A+\eta x$ on the
support up to a null set, so its decrease is at least $\eta x/2$ for
all sufficiently large $L$. With $T_\mu(L)=\int_{x\ge L}x\,d\pi_\mu(x)$,
the preceding bounds and the uniform positive lower bound for $\eta$
give
$$
T_\mu(L)\le \frac{C}{L}T_\mu(L-2L^{2/3})+C e^{-cL^{1/3}},
\tag{1}
$$
where $L-2L^{2/3}\ge L/2$ for $L\ge64$. For $0<c'\le c$ one has
$e^{-c'(L-2L^{2/3})^{1/3}}\le e^{2c'}e^{-c'L^{1/3}}$ by factoring
the difference of cubes. Choose $L_0$ so the first coefficient in (1)
times $e^{2c'}$ is at most $1/2$ for $L\ge L_0$. Then
$B_0 e^{-c'L^{1/3}}$ bounds $T_\mu(L)$ by induction along the
decreasing arguments of (1), taking $B_0\ge2C$ large enough to
cover $L\le L_0$ using $T_\mu(L)\le D$. Since
$\pi_\mu([L,\infty))\le T_\mu(L)/L$, the probability tail yields all
the claimed moments.

Finally, $B$ is strictly concave between any two distinct priors
with positive Bayes risk. Equality in concavity would make a posterior
rule for the mixture Bayes for both priors, and the tilted moment argument
would identify them. Different mean budgets have different optimizers
by budget saturation, so mixing proves strict concavity of $V$.
The perspective $c(\alpha)=\alpha V(1/\alpha)$ is strictly concave
because for two distinct ratios the mixed argument $1/\alpha$ is a
strict convex combination of the two reciprocal ratios, with weights
proportional to their contributions to the mixed ratio.

### 2. Quantitative transfer to multinomial estimation

**A bounded prior at small cost.** For a least favorable $\pi_\mu$,
write $\pi_\mu^{(L)}$ for the prior obtained by moving all mass on
$(L,\infty)$ to zero. For $L\ge4$, take its posterior means clipped
below at $L^{-2}$ up to count $L/2$ and use add-one at larger counts.
The means before clipping lie in $[0,L]$. Increasing an action by
at most $L^{-2}$ can raise the loss by at most $L^{-2}$.
The replacement by add-one adds at most
$\mathbf 1_{\{x\ge L/4\}}+Ce^{-cL}$ to the risk on $[0,L]$, using
the same upper-tail bound as above. On $x>L$ the patched risk is
at most two for all sufficiently large $L$ by the same lower-tail
bound, now with $L$ in place of the polynomial action bound and
$L^{-2}$ as the smallest action. Thus evaluating this rule under
$\pi_\mu$, dropping the nonnegative contribution at the mass
moved to zero under $\pi_\mu^{(L)}$, gives
$$
B(\pi_\mu^{(L)})\ge V(\mu)-L^{-2}-3\pi_\mu([L/4,\infty))-Ce^{-cL}
             \ge V(\mu)-C_{d,D}L^{-2}.
\tag{2}
$$
The last step uses the uniformly bounded second moment. The truncated
prior retains that moment bound and has mean at most $\mu$.

**Lower bound with Poisson sample size.** More generally, let $\pi$
be any prior on $[0,L]$ of mean $m\le t/k$ and variance $\sigma^2$.
Set $M=k-1$. Draw independent $\Lambda_i\sim\pi$ for $1\le i\le M$
and let $S_i$ be their partial sums, with $S_0=0$. Let $J$ be the
first index $i\le M$ with $S_i>t$, and $M+1$ if there is no such
index. Form a legal probability vector from the intensities
$\Lambda_i$ for $i<J$, zeros for $J\le i\le M$, and
$t-S_{J-1}$ at the final symbol, dividing by $t$.
In a larger observation experiment draw $Y_i\mid\Lambda_i$ independently
from $\operatorname{Pois}(\Lambda_i)$ for all $M$ indices, and draw
$H\mid(\Lambda_i)_i$ independently of these counts from
$\operatorname{Pois}(t-S_{J-1})$. The actual source counts are given
by $Y_i$ for $i<J$, zero for $J\le i\le M$, and $H$.
In the larger experiment let $C=(J,H)$ be the extra observation.

Conditional on $Y=(Y_i)_i$, the base posterior of the $\Lambda_i$
is a product of their individual posteriors given $Y_i$. Write
$m_i^0=\mathbb E[\Lambda_i\mid Y]$ and
$m_i^1=\mathbb E[\Lambda_i\mid Y,C]$. For the loss $\ell$ the
decrease in Bayes risk on seeing $C$ is
$\mathbb E\ell(m_i^1,m_i^0)$, by the posterior-mean loss identity.
A randomized map of an intensity $x\in[0,L]$ to a
$\operatorname{Bern}(x/L)$ observation, followed by data processing,
gives
$$
\mathbb E\ell(m_i^1,m_i^0)\le L I(\Lambda_i;C\mid Y).
$$
Indeed the divergence between the two resulting Bernoulli laws
is at least $\ell(m_i^1,m_i^0)/L$, since it is the sum of that term
and its nonnegative complement. This also holds at the boundaries
with the usual zero-mass conventions. The KL divergence of the
posterior given $(Y,C)$ from the product posterior given $Y$
dominates the sum of its marginal divergences. Consequently the
total improvement is at most
$$
L I((\Lambda_i)_i;C\mid Y)
 \le L\big(\ln k+1+\ln(t+1)\big).
\tag{3}
$$
Here $J$ has at most $k$ values and $H$ has mean at most $t$.
The entropy bound for $H$ follows by comparing to a geometric law
of mean $t$.

For any estimator in the actual experiment, use its scaled intensity
estimates on $i<J$ in the larger experiment, and use $Y_i+1$ on
$i\ge J$. The expected total loss on the discarded coordinates is
at most the expected number discarded, denoted $E_{\rm disc}$.
This uses conditional independence of $Y_i$ from the cut given
the intensities and the bound of one for the add-one loss.
On the retained coordinates the loss is at most $t$ times the
actual KL loss, since the latter multiplied by $t$ is exactly the
sum of all nonnegative scalar losses at the normalized intensities
and actions. Therefore (3) proves
$$
R_k(t)\ge
 \frac{M B(\pi) - L(\ln k+1+\ln(t+1)) - E_{\rm disc}}{t}.
\tag{4}
$$

On $J\le M$, $S_M-t\ge S_M-S_J$, and the draws past $J$
are independent of the event that the cut occurred at $J$.
It follows that $m\,\mathbb E[(M-J)_+]\le\mathbb E[(S_M-t)_+]$,
and $E_{\rm disc}\le1+\sigma\sqrt M/m$ when $m>0$, using
$\mathbb E S_M\le t$ and Cauchy–Schwarz.
For $m\ge t/(2k)$ this bounds $E_{\rm disc}$ by
$1+2k\sigma\sqrt M/t$. For $m<t/(2k)$, including $m=0$,
use $E_{\rm disc}\le M\Pr(S_M>t)\le 4M^2\sigma^2/t^2$ by Chebyshev.
These estimates cover both cases without a lower bound on the mean
of the truncated prior.

In (4) use $\pi=\pi^{(L)}_{t/k}$ and $L=t^{1/4}$.
By (2) the scalar loss from truncation is $O_{d,D}(t^{-1/2})$.
The information term after division by $t$ is
$O_{d,D}(t^{-3/4}\ln t)$, and the discarded-coordinate term is
$O_{d,D}(t^{-1/2})$ after division by $t$ by the second-moment
bound. This proves the Poisson-sample lower bound. For the
upper bound use the scalar saddle-point actions at $\mu=t/k$ on
the independent Poisson counts and normalize. Pointwise the KL loss
is at most $t^{-1}$ times the sum of the scalar losses, using
$\ln z\le z-1$ on the ratio of the sum of the raw actions to $t$.
The empirical law of the true intensities has mean $t/k$,
and the scalar saddle bound gives $R_k(t)\le(k/t)V(t/k)$.

**Fixed-sample lower bound.** Take
$t=n+4\sqrt{n\ln n}$. Given a Poisson sample of exposure $t$, use
the fixed-$n$ estimator on the first $n$ draws if available and
the uniform distribution otherwise. The event of insufficient
draws costs at most $\ln k$ times its probability, at most $n^{-4}$
for sufficiently large $n$ by the Poisson lower-tail bound
$\exp[-(t-n)^2/(2t)]$. The random ordering of counts, if needed,
can be averaged out by convexity of KL in the estimate. This gives
$r_{k,n}\ge R_k(t)-n^{-4}\ln k$. The function $V$ is
locally Lipschitz by concavity, uniformly on a compact range
enlarged to contain both $n/k$ and $t/k$. Thus the center changes
by at most $O_{d,D}(\sqrt{\ln n/n})$ between the two exposures.

**Fixed-sample upper bound.** Let $a$ be the Poisson saddle rule at
$\mu=n/k$ and take $L=\sqrt n$. Use actions $b_j$ obtained by
clipping $a_j$ to $[L^{-2},L]$ for $j\le L/2$ and using $j+1$
for other counts. The argument for (2) proves
$$
\rho_b(x)\le \rho_a(x)+L^{-2}
            +\mathbf 1_{\{x\ge L/4\}}+Ce^{-cL}\qquad (0\le x\le L).
\tag{5}
$$
The upper clip cannot increase the loss for $x\le L$ because
the loss is nondecreasing in the action above $x$. For $L<x\le n$,
the binomial scalar risk of $b$ is at most two for all sufficiently
large $n$. In fact the add-one binomial risk is at most one by
$x\mathbb E[(Y+1)^{-1}]\le1$ for
$Y\sim\operatorname{Bin}(n,x/n)$, using
$x\mathbb E[(Y+1)^{-1}]=\frac n{n+1}[1-(1-x/n)^{n+1}]$
when $x>0$. The lower-tail bound used above holds also for this
binomial, as $\mathbb E[2^{-Y}]=(1-x/(2n))^n\le e^{-x/2}$.
It controls the cost of the modified actions on $j\le L/2$.

For $0<x\le L<n$, the maximal binomial-to-Poisson mass ratio
is bounded by $(1-x/n)^{-1}$ by Dümbgen, Samworth, and Wellner,
Theorem 3. At $x=0$ the laws agree. By nonnegativity of the loss,
the binomial scalar risk on this range is therefore bounded by
$(1+O(L/n))\rho_b(x)$ uniformly.

For true intensities $x_i=nP_i$, at most $4n/L$ of them can exceed
or equal $L/4$. Replacing all $x_i>L$ by zero in their empirical
law preserves the mean upper bound $\mu$. Hence
$\sum_{i:x_i\le L}\rho_a(x_i)\le k V(\mu)$, since the omitted
risks at the replacement zero values are nonnegative. Combining
this fact with (5) and the large-$x$ binomial bound, then normalizing
the actions, yields
$$
r_{k,n}\le \frac{k}{n}V(n/k)
    +O_{d,D}(L/n+L^{-1}+L^{-2}).
$$
The bounds prove Claim 2 with the proposed $L$. Changing the center
for $k=\lfloor\alpha n\rfloor$ costs only $O_{d,D}(1/n)$ by local
Lipschitz continuity.

## Verification

The arguments establish an analytic rate and prior moment bounds. The
frozen Lean statement instead compares a particular smoothing family
to unrestricted minimax risk. Its existing disproof covers that
comparison. The rate and the prior moment bounds are outside its scope
and have no Lean formalization in this attempt.

I checked the Bayes-risk subtraction in (3), the case of a cut at the
first intensity in (4), the zero-mean and small-mean cases, and the
normalization in both observation models. The following supplementary
checks use exact rational arithmetic. They test the stopping identity and the density-ratio comparison on finite
inputs. The run passed 26,896 mass comparisons and 60 stopping
checks. The asymptotic rates follow from the proof above.

```python
from fractions import Fraction as F
from itertools import accumulate, product
from math import comb, factorial


def exp_upper(x):
    partial_sum = sum(x**j / factorial(j) for j in range(41))
    first_omitted = x**41 / factorial(41)
    return partial_sum + first_omitted / (1 - x / 42)


ratio_checks = 0
for n in range(2, 41):
    for quarter in range(1, min(32, 4 * (n - 1)) + 1):
        x = F(quarter, 4)
        p = x / n
        exponential = exp_upper(x)
        for j in range(n + 1):
            binomial_mass = comb(n, j) * p**j * (1 - p)**(n - j)
            poisson_lower = x**j / factorial(j) / exponential
            assert binomial_mass * (1 - p) <= poisson_lower
            ratio_checks += 1

stop_checks = 0
for support in [(0,), (0, 1), (0, 1, 5), (0, 3, 10)]:
    mean = F(sum(support), len(support))
    for M in range(1, 6):
        total = F(M + 1) * mean
        for exposure in (total, total + F(1, 2), 2 * total + 1):
            overshoot = after_stop = after_stop_count = 0
            for draws in product(support, repeat=M):
                cut = next((i for i, x in enumerate(accumulate(draws), 1)
                            if x > exposure), M + 1)
                after_stop += sum(draws[cut:])
                after_stop_count += max(M - cut, 0)
                overshoot += max(sum(draws) - exposure, 0)
            assert mean * after_stop_count == after_stop <= overshoot
            stop_checks += 1
print(f"{ratio_checks} mass comparisons and {stop_checks} stopping checks")
```

## Dead ends

An independent product prior with a mean buffer can be restricted to
legal draws, but using only its mean to control truncation and using
a modulus of continuity after Pinsker gives a slower rate. The truncated
prefix pays for discarded coordinates at the add-one risk of at most
one per coordinate, while the Bernoulli comparison bounds the
information penalty directly in the intensity loss. The transfer for
the fixed-sample lower bound still uses an exposure buffer of order
$\sqrt{n\ln n}$. This does not establish the optimal remainder or its
sign in the fixed-sample experiment.

## References

- Prior attempts read. [Poisson formula](2026-12-01-codex-poisson-minimax.md),
  [optimizer structure](2026-12-02-codex-open-network.md),
  [two-offset comparison](2026-12-02-codex-solve-wave4.md),
  [Lean disproof](2026-12-02-codex-solve-wave6.md),
  [sparse prior asymptotics](2026-12-03-codex-wave-minimax-kl.md),
  [exponential sparse gap](2026-12-03-codex-attack-minimax-kl.md),
  [scope audit](2026-12-03-codex-publication-r2-a-audit.md), and
  [literature audit](2026-12-05-sol-lit-audit.md).
- D. Braess and T. Sauer, “Bernstein polynomials and learning theory,”
  J. Approx. Theory 128(2), 187–206, 2004. I read the March 9,
  2004 author manuscript, Sections 5–6, and cross-checked the binary
  actions against the published COLT discussion. [Journal record](https://doi.org/10.1016/j.jat.2004.04.010) ·
  [Author manuscript](https://citeseerx.ist.psu.edu/document?doi=22af80a23b5fcd0f9ba7ca7a7a3bbe085052e4d7&repid=rep1&type=pdf) ·
  [Kamath et al., Section 4](https://proceedings.mlr.press/v40/Kamath15.pdf#page=10).
- L. Paninski, “Variational minimax estimation of discrete distributions
  under KL loss,” NeurIPS 2004, Sections 2–4. The variational bound
  supplies the normalized count-rule approach. Its Dirichlet lower
  bounds leave a gap at fixed proportional ratios. [Proceedings paper](https://proceedings.neurips.cc/paper_files/paper/2004/file/c57168a952f5d46724cf35dfc3d48a7f-Paper.pdf).
- J. Mourtada, “Estimation of discrete distributions in relative entropy,
  and the deviations of the missing mass,” Math. Stat. Learn. 9(1/2),
  69–144, 2026, and D. van der Hoeven, J. Olkhovskaya, and T. van Erven,
  “Nearly minimax discrete distribution estimation in Kullback–Leibler
  divergence with high probability,” ALT 2026. These give
  high-probability guarantees and discuss in-expectation risk bounds.
  [Mourtada, published full text](https://content.ems.press/assets/public/full-texts/serials/msl/9/1/14299557/online/10.4171-msl-55.pdf) ·
  [ALT proceedings](https://proceedings.mlr.press/v313/hoeven26a.html).
- L. Dümbgen, R. J. Samworth, and J. A. Wellner, “Bounding
  distributional errors via density ratios,” Bernoulli 27(2), 818–852,
  2021, Theorem 3. [Author manuscript](https://api.repository.cam.ac.uk/server/api/core/bitstreams/52b6cc41-d031-4894-81fa-230e1b1ffe68/content).
- Novelty check. I searched for exact proportional-alphabet expected KL
  risk, rates of convergence to the Poisson Bayes value, and least
  favorable Poisson priors under a mean constraint. The prior
  in-repository proof establishes the limit without a rate, and its
  structural follow-up proves discreteness and differentiability without
  general tail moment bounds or strict increase. The primary sources
  above give fixed-alphabet asymptotics, fixed-ratio upper and lower
  bounds, or high-probability rates. I found neither the quantitative
  transfer to the same variational center nor the claimed moment
  control in those sources.
