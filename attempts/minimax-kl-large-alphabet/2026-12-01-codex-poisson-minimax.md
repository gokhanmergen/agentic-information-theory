---
problem: minimax-kl-large-alphabet
date: 2026-12-01
attempter: codex
model: gpt-6
type: full-solution-claim
status: unverified
---

## Summary

The proportional-alphabet minimax KL risk has an exact scalar variational
formula. It is a Poisson Bayes risk maximized over laws with a first
moment constraint. The formula also gives a strictly positive asymptotic
gap for the catalog's two-parameter count-smoothing family, for every
fixed positive alphabet-to-sample ratio.

## Approach

For the upper bound, normalize the actions of a scalar Poisson decision
rule. For the lower bound, use independent bounded Poisson intensities
on all but one symbol and put the remaining mass on that symbol.
The remaining symbol's count carries only logarithmically many nats
about the independent intensities, so it changes the average scalar
Bayes risk by a vanishing amount. A least favorable scalar prior and
its posterior means then test which count-smoothing families can
attain the minimax limit.

## Claims

Use natural logarithms. For an intensity $\lambda\ge0$ and action
$a\ge0$, define
$$
\ell(\lambda,a)=\lambda\ln(\lambda/a)+a-\lambda .
$$
The conventions are $\ell(0,a)=a$ and $\ell(\lambda,0)=+\infty$ for
$\lambda>0$. Let $Y\mid\Lambda\sim\operatorname{Pois}(\Lambda)$, and
define
$$
B(\pi)=\inf_{a}\mathbb E_\pi \ell(\Lambda,a(Y)),\qquad
V(\mu)=\sup_{\pi:\,\mathbb E_\pi\Lambda\le\mu} B(\pi)
\quad(\mu>0).
$$

1. **[proved]** Along every sequence $k/n\to\alpha\in(0,\infty)$,
   the unrestricted minimax expected KL risk converges to
   $$
   \lim_{n\to\infty}r_{k,n}=\alpha V(1/\alpha).
   \tag{1}
   $$
   The supremum over priors is attained. For $\alpha$ positive
   rational, finite scalar calculations give convergent upper
   and lower bounds to arbitrary accuracy.

2. **[proved]** Write $r^{\mathrm{BS}}_{k,n}$ for the minimax risk
   restricted to weights $\beta_0>0$ at count zero and $j+\beta_1$
   at count $j\ge1$, with $\beta_1>0$ and normalization across
   the alphabet. For every $k/n\to\alpha\in(0,\infty)$,
   $$
   \liminf_{n\to\infty}\big(r^{\mathrm{BS}}_{k,n}-r_{k,n}\big)>0.
   \tag{2}
   $$
   This gives an analytical disproof of the catalog's
   asymptotic-optimality proposition. The same strict-gap result
   holds for any fixed cutoff $J\ge1$ with independent positive
   offsets at counts below $J$ and one common positive offset
   at all counts $j\ge J$.

## Details

### 1. Scalar decision problem

Let $p_j(\lambda)=e^{-\lambda}\lambda^j/j!$ and
$r_a(\lambda)=\sum_{j\ge0}p_j(\lambda)\ell(\lambda,a(j))$.
Conditional on $Y=j$, the posterior mean of $\Lambda$ minimizes
expected loss, uniquely whenever it is positive. This follows by
differentiating in $a$, or by subtracting the loss at the posterior
mean and observing that the excess is $\ell(\mathbb E[\Lambda\mid
Y=j],a)$. All conditional moments appearing in this computation
are finite, by the exponential factor in $p_j$. An action zero at
posterior mean zero may be approximated by positive actions.

Call a rule a finite modification of add-one if every action is
positive and $a(j)=j+1$ for all sufficiently large $j$. The unmodified
rule has $r_{+1}(\lambda)\le1$ for all $\lambda$. For $\lambda>0$,
use $\ln u\le u-1$ and
$\mathbb E_\lambda[1/(Y+1)]=(1-e^{-\lambda})/\lambda$ to obtain
$r_{+1}(\lambda)\le1-\lambda e^{-\lambda}$. At zero its risk is 1.
A finite modification changes the risk by a finite sum of terms
$$
p_j(\lambda)\big[a(j)-(j+1)-\lambda\ln(a(j)/(j+1))\big].
\tag{3}
$$
These terms are bounded and continuous on $[0,\infty)$. So is
$r_{+1}$, by locally uniform convergence of the Poisson sum, including
at zero by continuity of $\lambda\ln\lambda$.

For each prior, $B$ is the infimum over these finite modifications.
Indeed, make the first finitely many actions arbitrarily close to
the conditional Bayes actions and leave the tail at add-one.
The integrated add-one loss on the remaining count tail tends to
zero by its finite total expectation. Thus $B$ is upper
semicontinuous in the weak topology on laws. The set of laws with
mean at most $\mu$ is weakly compact by tightness and lower
semicontinuity of the mean. This proves existence of a maximizer
$\pi_\mu$ and finiteness $0<V(\mu)\le1$. Positivity follows from a
two-point prior with distinct positive intensities and mean at most
$\mu$, since their count laws overlap and their Bayes actions differ
from the unknown intensity with positive probability. As a supremum
of a concave functional $B$ over a linear moment constraint,
$V$ is concave in $\mu$ by mixing feasible priors. It is nondecreasing
and continuous on $(0,\infty)$.

A bounded-support prior with mean strictly below $\mu$ can approximate
the optimal Bayes value arbitrarily well. Move the mass of $\pi_\mu$
above a growing cutoff to zero and then mix in a vanishing amount
of additional mass at zero. These priors converge weakly to $\pi_\mu$
and have mean strictly below $\mu$. For each fixed $j$, the Bayes
contribution to $B$ is
$$
\int p_j(\lambda)\lambda\ln\lambda\,d\pi
  -z_j\ln(z_j/b_j),\qquad
b_j=\int p_j\,d\pi,\quad z_j=\int\lambda p_j(\lambda)\,d\pi .
\tag{4}
$$
It is nonnegative by the loss representation. Each integral
has a bounded continuous integrand, and $b_j,z_j>0$ at $\pi_\mu$
because $\pi_\mu$ puts positive mass on positive intensities.
Thus each contribution converges, and Fatou's lemma for the sum
gives a limit inferior at least $B(\pi_\mu)$.

There is also the scalar minimax identity
$$
V(\mu)=\inf_{a\ \mathrm{finite\ modification}}\
          \sup_{\pi:\,\mathbb E\Lambda\le\mu}
                  \int r_a(\lambda)\,d\pi(\lambda).
\tag{5}
$$
For Sion's theorem [1], the prior space is compact convex in
the weak topology and the rules form a convex subset of the
product of real coordinate spaces. For a fixed rule the
payoff is continuous and affine in the prior by boundedness
and continuity of $r_a$. For a fixed prior it is convex and
lower semicontinuous in the actions by Fatou's lemma for the
nonnegative loss. The inner infimum over rules gives $B$,
which proves (5).

A sequence of rules with maximal risk tending to $V(\mu)$
has a coordinatewise subsequential limit $a^\star$. For each
fixed $j$, evaluation at the feasible prior $\delta_\mu$ bounds
$p_j(\mu)\ell(\mu,a(j))$, hence puts the coordinate $a(j)$ in
a compact subset of $(0,\infty)$. A diagonal subsequence and
Fatou's lemma show that $\int r_{a^\star}\,d\pi\le V(\mu)$ for
every feasible prior. Equality holds at $\pi_\mu$, so
$a^\star(j)$ is the posterior mean under $\pi_\mu$ for every $j$.
Each count occurs with positive probability under this prior.

### 2. From scalar to multinomial risk

First consider Poisson sampling with exposure $t>0$. The counts
are independent with means $\lambda_i=tP_i$, hence $\sum_i\lambda_i=t$.
Use a scalar rule $a$ at moment budget $t/k$. Estimate the probabilities
by normalizing $a(Y_i)$ across the $k$ symbols. Using $\ln z\le z-1$
on the ratio $\sum_i a(Y_i)/t$ gives the pointwise bound
$$
D(P\|\widehat P)\le \frac1t\sum_{i=1}^k\ell(\lambda_i,a(Y_i)).
\tag{6}
$$
The empirical law of the $\lambda_i$ has mean $t/k$. Taking expectations
and applying (5) proves that Poisson-sampling minimax risk is at most
$(k/t)V(t/k)$.

For a matching lower bound let $k/t\to\alpha$, put $\mu=1/\alpha$,
and fix a prior $\pi$ supported on $[0,L]$ with mean strictly
less than $\mu$. Draw $k-1$ independent intensities $\Lambda_i$ from
$\pi$, giving independent individual counts $Y_i$ conditional on these
intensities. In an auxiliary experiment observe also
$$
H\mid(\Lambda_1,\ldots,\Lambda_{k-1})
   \sim\operatorname{Pois}\!\left((t-\textstyle\sum_i\Lambda_i)_+\right)
$$
independently of the $Y_i$ conditional on the intensities. On
$G=\{\sum_i\Lambda_i\le t\}$ this is the actual Poisson experiment
for a normalized law, with the final symbol absorbing the remainder.
The event $G^c$ has exponentially small probability in $k$ by the
bounded-support concentration bound, since the mean has fixed slack.

The count $H$ can only improve the average scalar Bayes risk by $o(1)$.
To show this, condition on the vector $Y$ of all $k-1$ individual
counts. Its posterior for the intensities is a product, so the
divergence of the posterior given $(Y,H)$ from that product is at
least the sum of its marginal divergences. Averaging gives
$$
\sum_{i=1}^{k-1} I(\Lambda_i;H\mid Y)
 \le I((\Lambda_i)_i;H\mid Y)\le {\cal H}(H)\le 1+\ln(t+1).
\tag{7}
$$
The last bound follows by comparing the count law by relative entropy
to a geometric distribution of mean $t$, since $\mathbb E H\le t$.
Let $m_i$ denote the posterior mean given $(Y,H)$ and $m_i^0$
the posterior mean given $Y_i$ alone. The latter is also the
posterior mean given $Y$. By conditional Pinsker and Cauchy–Schwarz,
$$
\frac1{k-1}\sum_i\mathbb E|m_i-m_i^0|
 \le L \sqrt{\frac{1+\ln(t+1)}{2(k-1)}}=o(1).
\tag{8}
$$
For means supported in $[0,L]$ the Bayes risk with a given observation
is $\mathbb E[\Lambda\ln\Lambda]-\mathbb E[m\ln m]$. Uniform continuity
of $x\ln x$ on $[0,L]$ and (8) show that the average Bayes risk with
$(Y,H)$ is at least $B(\pi)-o(1)$. Explicitly, split the average
expectation of the differences of $x\ln x$ into posterior mean
differences below a fixed tolerance and the rest, using (8) and
Markov on the latter before taking the tolerance to zero.

For any probability estimate in the actual Poisson experiment,
put $A_i=t\widehat P_i$. On $G$, the KL loss equals
$t^{-1}\sum_i\ell(\Lambda_i,A_i)$ with the final intensity and
action included. Drop that nonnegative term. For the remaining
actions, clamp each $A_i$ to $[\delta,L+\delta]$ for fixed
$\delta>0$. This increases the loss by at most $\delta$ per
coordinate, since decreasing actions above $L$ improves loss and
increasing an action below $\delta$ raises only its linear term.
The clamped loss is bounded by a constant depending on $L,\delta$,
so removing the indicator of $G$ from its expectation costs
$o(1)$ per coordinate. The experiment and estimates are now
evaluated under the auxiliary unconditioned prior. Equation (8)
and the Bayes risk comparison apply to every estimator there.
It follows that the worst-case expected KL loss is at least
$((k-1)/t)(B(\pi)-\delta-o(1))$. Letting $\delta\downarrow0$
and then approximating $V(\mu)$ by bounded priors of strict mean
slack proves the Poisson lower bound.

To transfer to exactly $n$ samples, compare with exposures
$t_-=n-n^{2/3}$ and $t_+=n+n^{2/3}$. For the upper bound, draw a
Poisson number of samples of mean $t_-$ and take that many of the
$n$ observations when available. For the lower bound, from a
Poisson sample of mean $t_+$ take the first $n$ observations when
available. If only counts are observed, use a random order of
the multiset. The insufficient-sample event in either comparison
contributes at most its probability times $\ln k$, by using the
uniform estimate. The event probabilities decay exponentially
in a positive power of $n$ by a Poisson tail bound. Randomization
of the estimator can be averaged out using convexity of forward KL
in its second argument. Both exposures have the same limiting
ratio and $V$ is continuous. This proves (1).

### 3. Finite scalar bounds on the constant

For a rational budget $\mu>0$, enumerate rational finitely
supported priors with mean strictly below $\mu$ and finite initial
sums in (4). These give convergent lower bounds. Indeed, the
bounded-prior approximation above can be followed by finite
rational approximation with mean slack, and every fixed initial
sum converges whenever the limiting prior gives positive mass
to positive intensities. The summands are nonnegative.

For upper bounds, enumerate rational finite modifications of
add-one. For each such rule $a$, its maximal integrated risk in
(5) is computable. To see this, a uniform bound $C_a$ follows from
(3), $p_j\le1$ and $\lambda p_j=(j+1)p_{j+1}\le j+1$.
Moving mass above $\lambda=L$ to zero loses at most $C_a\mu/L$
in integrated risk and preserves feasibility. On $[0,L]$,
approximate $r_a$ uniformly using its Poisson series with an
explicit factorial tail bound. For the add-one portion, the
individual loss is bounded on this interval by a fixed multiple
of $1+j$. The only logarithmic term at $\lambda=0$ in
$r_a(\lambda)$ is $\lambda\ln\lambda$, with its continuous
extension and an effective modulus there. Rounding intensities
down to a fine rational grid preserves the mean bound and
changes risk by at most the modulus of continuity on a grid
interval. Maximization on the grid is a finite linear program
with a single moment constraint. Rational approximation of the
finitely many changed actions in any rule gives uniform risk
approximation on $[0,\infty)$ by (3). Thus (5) ensures the
enumerated upper bounds approach $V(\mu)$. Combining the two
enumerations yields an arbitrary-accuracy procedure for (1).

### 4. Why two-parameter count smoothing has a strict gap

**Structure of the scalar optimum.** Let $a^\star$ and $\pi_\mu$
be the scalar saddle point above. Its risk has an affine
majorant that is exact $\pi_\mu$-almost everywhere. In fact
$$
S(b)=\sup_{\pi:\,\mathbb E\Lambda\le b}\int r_{a^\star}\,d\pi
$$
is nondecreasing and concave, with $S(\mu)=V(\mu)$.
It is finite also for $b>\mu$, since mixing a prior of budget $b$
with mass at zero in ratio $\mu/b$ gives a feasible prior at
$\mu$ and $r_{a^\star}$ is nonnegative. A supporting line to
$S$ at $\mu$ therefore gives, by testing point masses,
$$
r_{a^\star}(\lambda)\le V(\mu)+\eta(\lambda-\mu)
\quad(\lambda\ge0),\qquad \eta\ge0 .
\tag{9}
$$
At zero the bound follows by taking budgets tending to zero.
Integrating (9) at $\pi_\mu$ shows equality almost everywhere,
since $\int r_{a^\star}\,d\pi_\mu=V(\mu)$ and its mean is
at most $\mu$.

The posterior means of $\pi_\mu$ cannot be affine in the count
on any tail of counts with nonnegative slope and intercept.
If the action is constant and positive on that tail, its risk
grows as $\lambda\ln\lambda+
O(\lambda)$ at infinity, violating (9). For a positive slope,
write $a^\star(j)=c(j+b)$ for $j\ge J$, with $J\ge1$, $c>0$ and
$b\ge0$. For $M_j=\int e^{-\lambda}\lambda^j\,d\pi_\mu$ the
posterior-mean identity gives $M_{j+1}/M_j=c(j+b)$ for $j\ge J$.
Consequently the probability law
$\lambda^J e^{-\lambda}\pi_\mu(d\lambda)/M_J$ has the moments of
a gamma law of shape $b+J$ and scale $c$. Its moment generating
function is finite in a neighborhood of zero, and the same
holds for the gamma law, so these moments determine the law.
It follows that the positive part of $\pi_\mu$ has density
proportional to
$$
\lambda^{b-1}\exp\bigl((1-1/c)\lambda\bigr),\qquad \lambda>0 .
$$
For this to be integrable requires $b>0$ and $c<1$. In that case
$\pi_\mu$ has positive density throughout $(0,\infty)$.
The risk of the affine rule is continuous there, so (9) must
be an equality everywhere on $(0,\infty)$. But as
$\lambda\downarrow0$ its risk obeys
$$
r_{a^\star}(\lambda)=a^\star(0)+\lambda\ln\lambda+O(\lambda).
$$
Indeed the expectation of the action differs from $a^\star(0)$ by
$O(\lambda)$, and the expectation of its logarithm stays bounded,
using the linear action on positive counts and $\mathbb E Y=\lambda$.
This expansion contradicts affinity. This rules out all such
scalar posterior means.

**Passage from the normalized two-parameter rules.** Suppose
the gap in (2) has limit inferior zero. Along a subsequence there
are two-parameter estimates with worst-case risks tending to
$\alpha V(\mu)$, by (1) and the definition of the restricted infimum.
The coefficients can depend on $n$. Divide all unnormalized
weights by $1+\beta_0+\beta_1$, and denote the scaled slope,
zero-count weight, and positive-count intercept by $d_n,u_n,v_n$.
They are positive and sum to one. Pass to a subsequence on which
they converge to $(d,u,v)$ in the closed simplex.

Fix any bounded-support law $\pi\ne\delta_0$ with mean
strictly below $\mu$. Choose deterministic scaled probabilities
$\lambda_i=nP_i$, $i<k$, bounded with empirical law tending to
$\pi$, and allocate the remaining intensity to symbol $k$.
Such arrays exist by bounded approximation to $\pi$ and the
strict mean slack. Write $K_0$ for the number of zero counts.
Then $K_0/k\to b_0(\pi)=\int e^{-\lambda}\,d\pi$ in probability.
The mean converges by the binomial-to-Poisson limit uniformly
for bounded intensities, and distinct zero-count events have
nonpositive covariance because $(1-P_i-P_j)^n\le
(1-P_i)^n(1-P_j)^n$. The last symbol has weight at most $1/k$
in the calculation.

Since the counts sum to $n$, the sum of the scaled weights
divided by $n$ converges in probability to
$$
Z(\pi)=d+\alpha\big[u\,b_0(\pi)+v(1-b_0(\pi))\big]>0.
$$
For an index chosen uniformly among symbols $i<k$, the pair
$(\lambda_i,N_i)$ converges in distribution to the scalar
Poisson experiment under $\pi$, again by the bounded-intensity
binomial limit. Jointly with the converging normalization,
the action $n\widehat P_i$ converges to
$$
A_\pi(j)=
 \begin{cases}
 u/Z(\pi),&j=0,\\
 (d j+v)/Z(\pi),&j\ge1.
 \end{cases}
$$
The lower semicontinuity and nonnegativity of $\ell$ give a
limit inferior of at least $\alpha\mathbb E_\pi
\ell(\Lambda,A_\pi(Y))$ for the KL risk, after dropping the
last symbol's nonnegative scalar loss. This applies even if
a limiting weight is zero. Therefore the integrated scalar
loss of $A_\pi$ is at most $V(\mu)$ for each such $\pi$.

Take the bounded strict-budget approximations to $\pi_\mu$ from
Part 1. The zero frequency $b_0(\pi)$ and thus $Z(\pi)$ converge,
with $Z(\pi_\mu)>0$. The joint scalar Poisson laws also converge
weakly, since the count kernel is weakly continuous in its
intensity. Lower semicontinuity gives
$\mathbb E_{\pi_\mu}\ell(\Lambda,A_{\pi_\mu}(Y))\le V(\mu)$.
Thus $A_{\pi_\mu}$ equals the unique posterior mean at each
count, with positive actions at all counts. Its positive-count
actions have nonnegative slope and intercept. This contradicts
the scalar structure result and proves (2) even for coefficients
that change arbitrarily with sample size.

For the fixed-cutoff extension, divide the weights by one plus
the sum of the $J+1$ offsets. Replace $u_n$ by the $J$ scaled
offsets $u_{n,j}$ below the cutoff. The normalization divided by
$n$ then converges to
$d+\alpha[\sum_{j<J}u_j b_j(\pi)+v\Pr_\pi(Y\ge J)]$,
which is positive because every count has positive probability
under each test law. For each fixed $j<J$ the empirical proportion
of symbols with count $j$ concentrates around its mean. Changing
one observation changes the number of such symbols by at most two,
so its variance is at most $2n$ by the Efron–Stein inequality.
Its mean converges by the same bounded-intensity Poisson limit.
The subsequential argument thus again produces a posterior mean
affine for $j\ge J$, which was ruled out above.

## Verification

I checked the catalog definition and its certificate. There were no
previous attempts on this entry. The probability estimates in the
upper bound have full support, as required by the frozen minimax
definition. Natural-log risk converts to the frozen bit convention
by a factor $1/\ln 2$, which preserves the strict gap. The results
are analytical and await independent review and Lean formalization.
In particular (1) gives a computable variational value, and this
attempt does not report a numerical evaluation of that value.

I checked Paninski's variational bounds [2], the discussion of
count smoothing in Kamath et al. [3], the distinction between
expected and high-probability KL risk in Mourtada [4], and scalar
Poisson empirical Bayes minimax results under squared loss [5].
Searches included “proportional regime KL distribution estimation
exact limiting risk,” “Poisson prior mean constraint KL Paninski,”
and “Braess–Sauer proportional asymptotically minimax.” I did not find
(1) or the strict gap (2) in those sources. Kamath et al. describe a published
Braess–Sauer estimator with separate offsets at counts zero and one.
The catalog names the smaller two-parameter family. The fixed-cutoff
argument covers both offset patterns.

## Dead ends

A direct independent-Poisson prior on every intensity does not give
a probability vector of known total mass. Normalizing those draws
before observing counts would change their statistical dependence.
The auxiliary experiment handles this by putting the remaining mass
on one symbol and bounding the information in that symbol's count
before restricting to legal normalized draws.

## References

- [1] M. Sion, “On general minimax theorems,” *Pacific J. Math.*, vol. 8, pp. 171–176, 1958. [Publisher PDF](https://msp.org/pjm/1958/8-1/pjm-v8-n1-p14-p.pdf).
- [2] L. Paninski, “Variational minimax estimation of discrete distributions under KL loss,” NeurIPS 17, 2004. [Proceedings PDF](https://proceedings.neurips.cc/paper_files/paper/2004/file/c57168a952f5d46724cf35dfc3d48a7f-Paper.pdf).
- [3] S. Kamath, A. Orlitsky, D. Pichapati, and A. T. Suresh, “On learning distributions from their samples,” COLT, 2015. [Proceedings](https://proceedings.mlr.press/v40/Kamath15.html).
- [4] J. Mourtada, “Estimation of discrete distributions in relative entropy, and the deviations of the missing mass,” *Math. Stat. Learn.*, vol. 9, pp. 69–144, 2026. [Publisher](https://doi.org/10.4171/msl/55).
- [5] S. Jana, Y. Polyanskiy, A. Teh, and Y. Wu, “Optimal empirical Bayes estimation for the Poisson model via minimum-distance methods,” *Inf. Inference*, vol. 14, no. 4, 2025. [Publisher](https://doi.org/10.1093/imaiai/iaaf027).
