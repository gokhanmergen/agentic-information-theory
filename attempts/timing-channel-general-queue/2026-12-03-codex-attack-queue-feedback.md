---
problem: timing-channel-general-queue
date: 2026-12-03
attempter: codex-attack-queue-feedback
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

For continuous service densities, full feedback strictly increases
FIFO timing capacity at every admissible rate for all gamma service
laws other than the exponential case. This work proves the
shape-above-one case, including every Erlang law of shape at least two,
and covers finite sums of gamma variables, numerous phase-type laws,
and all nonexponential Weibull laws. Finite hyperexponential laws
also give strict gain at every admissible rate by a two-departure bound,
as do lognormal and finite-mean Lomax service. Explicit discrete and
continuous counterexamples refute the equality of the entropy
suprema asserted in Theorem 3 of Sahasranand–Tchamkerten's arXiv v2.

## Approach

For a nonatomic service law with a positive density, the weak-feedback
idle distribution has an atom at zero and also charges every subinterval
of some interval immediately to the right of zero whenever it conveys
positive information. Optimality for full feedback would force an
affine cross-entropy function there. Differentiating the integral
or inverting completed gamma convolutions then forces the optimal
output log density to stay bounded at zero, in conflict with the
vanishing service density.

The frozen Lean statement is already disproved by shifted exponential
service. Here the densities are continuous on $(0,\infty)$ and the
comparison uses the operational expected-last-departure constraint.
The general continuous-density conjecture remains open.

## Claims

1. **[proved]** Let $S$ be a finite sum of independent gamma variables
   with arbitrary positive rates and shapes whose sum exceeds one.
   Then $C(S,\lambda)<C_{\rm fb}(S,\lambda)$ for every
   $0<\lambda<1/\mathbb E S$. The same strict bound holds against each
   finite-$\tau$ entropy supremum in Sahasranand–Tchamkerten's
   generalized-feedback comparison. Together with
   [2026-12-02-codex-open-entropy.md](2026-12-02-codex-open-entropy.md),
   this settles strict gain for every nonexponential gamma law.
2. **[proved]** The same conclusion holds if $S$ has a bounded, strictly
   positive density on $(0,\infty)$ such that, for an integer $k\ge2$,
   $f\in C^k([0,\infty))$, $f^{(j)}(0)=0$ for $j<k-1$, and
   $f^{(k-1)}(0)>0$. Assume that for $y\ge1$, $-\ln f(y)$ is
   bounded above by a polynomial in $y$ and all derivatives
   $f^{(j)}$ for $0\leq j\leq k$ are bounded in absolute value by
   $C(1+y)^A e^{-c y^\rho}$ for some $C,c,\rho>0$ and $A\ge0$.
   This includes Weibull service of integer shape at least two and
   phase-type service with zero density at zero and no atom at zero.
3. **[proved]** Theorem 3 of Sahasranand–Tchamkerten,
   arXiv:2309.14145v2, is false in both its continuous and discrete
   settings. At $\tau=0$, $S\sim\mathrm{Gamma}(1/2,1)$ and
   $\lambda=1$, the full-feedback entropy supremum exceeds the
   proposed equal supremum by at least $2/864^4$ nats per packet.
   For the discrete law specified below at $\lambda=1/2$, the
   gap is at least $2(5/738)^2$ nats per packet.

4. **[proved]** Weibull service of any nonunit shape has strict
   feedback gain throughout the admissible rate range. The result
   for noninteger shapes above one follows from a fractional
   completion of the finite-order condition.
5. **[proved]** Every nontrivial finite hyperexponential law has
   strict feedback gain at sufficiently low rates. For
   $0<\lambda<\min_i\alpha_i$, Section 6 gives an exact
   condition for the weak marginal entropy bound itself to be
   strictly below full feedback. For the equal mixture of
   service rates one and two, it is strict at $\lambda=1/4$.

6. **[proved]** Every nontrivial finite hyperexponential law has
   strict operational feedback gain at every admissible rate.
   A general sufficient condition from the new two-departure
   bound is compact support of the full-feedback optimal wait
   when the service has essential infimum zero and unbounded
   support.
7. **[proved]** Every bounded continuous positive service density
   with finite mean and finite entropy and
   $\limsup_{y\to\infty}[-\ln f(y)]/y=0$ has strict operational
   feedback gain at every admissible rate. This includes
   lognormal and finite-mean Lomax service.

## Details

### 1. Fixed-rate converse and attainment

Let $b=\mathbb E S$, $m=1/\lambda-b>0$. Write
\[
\Phi(m)=\sup_{W\ge0:\,{\mathbb E W}\le m}I(W;W+S),\qquad
\Psi_\tau(m)=\sup_{X\ge0:\,{\mathbb E (X-T)_+}\le m}
            I((X-T)_+;(X-T)_++S_2),
\quad T=(S_1-\tau)_+,
\]
with the input independent of the service copies and the service
copies independent. For the laws in this note the entropy difference
$h(W+S)-h(S)$ equals the mutual information. To see finiteness,
compare output laws with a positive exponential reference. The
conditional translated service laws have reference divergence finite
and affine in the shift, so the averaged divergence is finite when
the shift has finite mean. The chain rule for relative entropy then
gives the identity and finite output entropy.

Anantharam–Verdú's fixed-rate formula is
$C_{\rm fb}(S,\lambda)=\lambda\Phi(m)$. It can be attained from
additive waiting-time codes, submitting packet $i$ only after its
predecessor departs plus the chosen nonnegative wait. The elapsed
time is the sum of service and idle times. If waits are restricted
to densities, as in the frozen feedback optimization, the same
supremum results. At a budget $m'<m$, add an independent uniform
wait on $[0,\delta]$ with $\delta/2\le m-m'$. Its output entropy
cannot decrease by concavity under translation, and its wait
has bounded density and finite mean, hence finite differential
entropy. Concavity and finiteness of $\Phi$ give continuity for
$m>0$ and allow $m'\uparrow m$.

Here is the no-feedback bound directly from finite codes. Define
$B_i=\max(A_i,D_{i-1})$ as the service start and
$W_i=(A_i-D_{i-1})_+$. For $i\ge2$,
$X_i=(A_i-B_{i-1})_+$ depends only on the message and
$S_1,\ldots,S_{i-2}$, independently of $S_{i-1},S_i$, and
$W_i=(X_i-S_{i-1})_+$. The delay budget implies
\[
\sum_{i=1}^n\mathbb E W_i=\mathbb E D_n-nb\le nm.
\]
Given the message, each interdeparture gap is a translate of
$S_i$ conditional on previous outputs. Iterating the conditional
density gives $h(D^n\mid J)=nh(S)$. The transform between departures
and interdeparture gaps is triangular of determinant one, so
subadditivity bounds
\[
I(J;D^n)\le\sum_{i=1}^n[h(W_i+S_i)-h(S)].
\]
The first term costs at most $1+\ln(b+nm)-h(S)$, by maximum
entropy at its mean. Mix uniformly among indices $2,\ldots,n$.
The corresponding mixture of the $X_i$ is an input to the
$\tau=0$ optimization, independent of a fresh common pair of
service copies, and has induced idle mean at most $nm/(n-1)$.
Entropy concavity gives
\[
I(J;D^n)\le O(\ln n)+(n-1)\Psi_0(nm/(n-1)).
\]
We verify below that $\Psi_0$ is upper semicontinuous in positive
budgets. Fano therefore gives $C(S,\lambda)\le\lambda\Psi_0(m)$
for arbitrary no-feedback encoders. This argument starts with an
empty server and uses the expected final departure. It assumes
neither renewal inputs nor a stationary queue. The first packet
has been accounted for at its actual finite-code expected cost.
For a finite-$\tau$ generalized-feedback code, the corresponding
operational upper bound by $\lambda\Psi_\tau$ also follows from
the generalized-feedback converse in the cited source. Our
strict comparison below is between its entropy upper bound and
full feedback.

To prove attainment and upper semicontinuity of $\Psi_\tau$,
take any sequence of feasible inputs with budgets bounded above.
The inequality $X\le (X-T)_++T$ bounds their first moments
uniformly, giving tightness. Under weak convergence along a
subsequence, the product with the independent $T$ and then
the continuous positive-part map converge weakly, as do the
outputs after adding independent $S_2$. The idle mean constraint
is preserved by lower semicontinuity, so the limit is feasible
at the limiting budget. Output entropy is upper semicontinuous
under this first-moment bound. Indeed use the reference density
$r(y)=(1+y)^{-2}$ for $y>0$. The identity is
\[
h(Y)=2\mathbb E\ln(1+Y)-D(P_Y\|r).
\]
The first term is continuous under weak convergence with bounded
first moments, since $\ln(1+y)/y\to0$ and the truncated logarithm
is bounded continuous. The divergence is lower semicontinuous.
All output entropies in the applications are finite by the
translated-service argument above. These facts prove the
assertions by applying them to a maximizing sequence even when
the budgets vary. The discrete case of this argument uses the
normalized reference proportional to $(1+j)^{-2}$.

### 2. A necessary local optimality condition

Fix finite $\tau$. In both Claims 1 and 2, $f$ is bounded,
continuous, strictly positive on $(0,\infty)$, and vanishes
at the origin. Suppose $\Psi_\tau(m)=\Phi(m)$ and take an
attaining $X$. Put $W=(X-T)_+$ and let $q$ be the density
of $W+S_2$. Since
\[
\Pr(W=0)\ge\tfrac12\Pr[T\ge 2(m+\mathbb E T)]=:\eta>0,
\]
$q\ge\eta f$. The probability inequality uses independence and
Markov's inequality with $\mathbb E X\le m+\mathbb E T$.
Also $q(y)\le\sup_{0<s\le y}f(s)$, so $q(y)\to0$ as
$y\downarrow0$. The extension of $f$ by zero at nonpositive
arguments is bounded continuous, so $q$ is continuous and positive
on $(0,\infty)$. Set $L(y)=-\ln q(y)$.

One has $\Phi(m)>0$, by using two distinct fixed shifts with
positive probabilities and mean at most $m$. A nonzero shift
changes the output law since $f>0$ throughout $(0,\infty)$.
Thus $X$ has positive probability in $(d,\infty)$ for some
$d>0$. On $(0,d)$ the idle distribution dominates the
absolutely continuous measure with density
\[
w\longmapsto \int_{x>w} f(x-w+\tau)\,dP_X(x)>0.
\]
Indeed this density is the contribution from $T>0$. Hence any
continuous function equal to a specified value $P_W$-almost
surely has that equality throughout $(0,d)$.

For completeness, consider the full-feedback functional. Its
finite, nondecreasing, concave function $\Phi$ admits a
nonnegative supergradient $\nu$ at $m>0$. Since $W$ attains
$\Phi(m)$ with $\mathbb E W\le m$, the supporting inequality
applied at $\mathbb E W$ gives $\nu(\mathbb E W-m)=0$.
Thus the law of $W$ maximizes $I(W;W+S)-\nu\mathbb EW$ over
all finite-mean waits. Perturb its law by mass $t$ at a single
shift $w\ge0$. With $K_w$ the density of $w+S$ and
$q_t=(1-t)q+tK_w$, the relative entropy identity gives
\[
I_t=(1-t)\Phi(m)+tD(K_w\|q)-D(q_t\|q).
\]
Here $D(K_w\|q)<\infty$ since $q\ge\eta f$, the service density
has at most logarithmic negative log growth near zero and
polynomial growth at infinity, and it has the corresponding
tail moments. These conditions follow from either Claim 1 or
Claim 2. To justify the derivative, let $u=K_w/q$ and
$\varphi(v)=v\ln v-v+1$. Then
$\varphi(1+t(u-1))/t\to0$ and lies between $0$ and
$\varphi(u)$ by convexity, whose integral against $q$ is
finite. Hence $D(q_t\|q)=o(t)$.

Taking derivatives in the supporting inequality gives, for
all $w\ge0$,
\[
D(K_w\|q)-\nu w\le\Phi(m)-\nu\mathbb E W.
\]
Averaging over $W$ gives equality, because
$\mathbb E_W D(K_W\|q)=\Phi(m)$. Thus
\[
F(w):=\int_0^\infty f(s)L(w+s)\,ds
\]
is affine $P_W$-almost surely. The lower bound $\eta f$ and the
upper bound $\|f\|_\infty$ give polynomial growth of $|L|$ at
infinity, and $L$ is continuous on $(0,\infty)$. Dominated
convergence using the service tail shows that $F$ is continuous
for positive $w$. The positive density from the weak input
therefore forces $F$ to be affine everywhere on $(0,d)$.

### 3. Inverting the cross entropy near the origin

**Gamma sums (Claim 1).** For the individual shapes $a_j>0$
and rates $\beta_j>0$, put $a=\sum_j a_j>1$.
With $\beta_-=\min_j\beta_j$ and $\beta_+=\max_j\beta_j$,
the convolution density lies between constant multiples of
$y^{a-1}e^{-\beta_+y}$ and $y^{a-1}e^{-\beta_-y}$,
respectively. This follows by bounding the exponential factors
on the convolution simplex and using the beta integrals for
the product of powers. These bounds verify the origin and
tail hypotheses used above, and imply $|L(y)|=O(1+y)$ as
$y\to\infty$.

For $c>0$, denote by $K_{\beta,c}$ the operator
$K_{\beta,c}u(w)=\mathbb E u(w+G)$ for
$G\sim\mathrm{Gamma}(c,\beta)$ and use the identity for $c=0$.
Operators commute by independent addition, and their shapes
add at a common rate. Let $n_j=\lceil a_j\rceil$. Then
\[
F=\prod_j K_{\beta_j,a_j} L,\qquad
\Big(\prod_j K_{\beta_j,n_j-a_j}\Big)F
     = \prod_j K_{\beta_j,1}^{\,n_j} L .
\]
Every nonzero complementary-shape operator on the left preserves
smooth extendibility through zero for a function that is smooth
on a neighborhood of zero and of at most polynomial growth at
infinity. To verify this, extend the local smooth function
across zero and multiply by a smooth compactly supported cutoff
equal to one near zero. Its convolution is smooth by
differentiating the function under the integral. The remaining
function on $(0,\infty)$ is zero near zero. Write its convolution
as an integral in the argument of that function, so all gamma
kernel arguments stay bounded away from zero for $w$ near zero.
Gamma kernel derivatives on that range decay exponentially
times powers, justifying all derivatives on a neighborhood of
zero. Both convolved terms retain at most polynomial growth at
infinity, so the argument iterates. It applies to $F$ since $F$
is locally affine.

For a continuous $u$ on $(0,\infty)$ with polynomial growth at
infinity, differentiation of the exponential tail integral gives
$(1-\beta^{-1}\partial_w)K_{\beta,1}u=u$ on that interval.
Apply these differential factors successively to the completed
convolution on the right. Its smoothness through zero gives
a finite limit for $L(w)$ as $w\downarrow0$. This contradicts
$q(w)\to0$. Therefore $\Psi_\tau(m)<\Phi(m)$ for every finite
$\tau$ and $m>0$.

**Smooth finite-order case (Claim 2).** Write
$F(w)=\int_w^\infty f(y-w)L(y)\,dy$. Differentiating $k$
times for positive $w$ yields
\[
F^{(k)}(w)=(-1)^k\left[f^{(k-1)}(0)L(w)
                  +\int_w^\infty f^{(k)}(y-w)L(y)\,dy\right].
\]
At each earlier step the boundary term vanishes by the specified
zeros of the derivatives of $f$. Differentiation under the
integral on a compact subinterval of $(0,\infty)$ is valid by
continuity and the tail bounds. Near zero,
$f(y)\sim f^{(k-1)}(0)y^{k-1}/(k-1)!$, so
$|L(y)|=O(1+|\ln y|)$ there. The integral in the formula is
uniformly bounded as $w\downarrow0$. On a bounded interval use
bounded $f^{(k)}$ and integrability of $|\ln y|$. In the tail
use the stretched exponential derivative bound and polynomial
bound on $|L(y)|$. Since $F$ is affine near zero and $k\ge2$,
$F^{(k)}=0$ there, forcing $L$ bounded near zero and again giving
a contradiction.

For the Weibull example, $f(y)$ is a positive constant times
$y^{k-1} e^{-c y^k}$ for integer shape $k\ge2$, which directly
gives all these properties. For a phase-type law, use a finite
transient generator $Q$ with spectral abscissa strictly negative,
initial transient distribution $\alpha$, and exit vector
$v=-Q\mathbf 1$. The density is $\alpha e^{Qy}v$. It is
analytic and its derivatives decay exponentially times powers.
If $f(0)=0$, its first nonzero Taylor coefficient is positive
since $f(y)>0$ for $y>0$. For strict positivity and the tail
lower bound, take a particular finite positive-probability
path from the initial distribution to absorption. Given this
path the holding times are independent exponentials, so the
sum-of-gammas lower bound above, multiplied by the path
probability, applies everywhere. This also bounds $-\ln f$
at infinity. The hypotheses of the smooth case follow.

The shape-below-one result for gamma service already follows
from the small-delay argument of
[2026-12-02-codex-open-entropy.md](2026-12-02-codex-open-entropy.md).
The exponential case has equality by Anantharam–Verdú. The
prior all-Erlang result in the
[heavy-traffic attempt](2026-12-01-gemini-4-neon-heavy-traffic-duality.md)
uses renewal inputs and heavy traffic; the argument here applies
to arbitrary operational no-feedback codes at fixed positive
idle budget.

### 4. Explicit counterexamples to the unbounded-support equality

**Continuous.** Take $S\sim\mathrm{Gamma}(1/2,1)$, $\lambda=1$,
so $b=m=1/2$. An independent wait of the same law gives a
rate-one exponential output. This is the maximum-entropy
positive law of mean at most one. Every weak-feedback feasible
wait has atom at zero at least
$\eta=\frac12\Pr(S\ge2)>1/216$, since
\[
\Pr(S\ge2)\ge\int_2^3 \frac{e^{-s}}{\sqrt{\pi s}}\,ds
                   \ge \frac{e^{-3}}{\sqrt{3\pi}}>1/108.
\]
Use $e<3$ and $\pi<4$. For $t=864^{-2}$,
$F_S(t)\ge 2e^{-t}\sqrt{t}/\sqrt{\pi}>\sqrt{t}/2$.
Consequently the weak output has probability exceeding
$\eta F_S(t)>2t$ on $(0,t)$, whereas the rate-one exponential
has probability less than $t$ there. Total variation is
at least $t$. For an output of mean at most one the entropy
shortfall from one nat is at least its divergence to that
exponential law, hence at least $2t^2$ by Pinsker. This both
gives the stated numerical-free bound and disproves equality
of the suprema without an attainment argument.

**Discrete.** Let the target $Y$ be geometric on
$\{1,2,\ldots\}$ with mass $2^{-j}$ at $j$. Give $W$ mass
$9/10$ at zero and $1/10$ at two. Define the service
probability generating function by
\[
G_S(z)=\frac{z/2}{(1-z/2)(9/10+z^2/10)} .
\]
For $k\ge0$ its coefficient at $1+k$ is
$\frac59 2^{-k}\sum_{\ell=0}^{\lfloor k/2\rfloor}(-4/9)^\ell$.
Each partial sum lies in $[5/9,1]$, so all coefficients are
positive, sum to one by evaluation at $z=1$, and satisfy
$p_{j+1}/p_j\ge c=5/18$ for $j\ge1$. By construction the
independent sum $S+W$ has the target geometric law and mean
two. Thus $\mathbb E S=9/5$, the wait budget is $1/5$ at
$\lambda=1/2$, and the full entropy supremum is $2\ln2$ by
maximum entropy on the positive integers.

Every weak input has $w_1\ge cw_2$, where $w_i=\Pr(W=i)$ for
$W=(X-S_1)_+$. This follows term by term from
$\sum_x \Pr(X=x)p_{x-1}\ge c\sum_x\Pr(X=x)p_{x-2}$,
using the terms $x\ge3$ on the right. Let $q_j$ denote its
output probabilities. Convolution gives
$q_2-\tfrac12 q_1=p_1w_1$ and
$q_3-\tfrac12 q_2+\tfrac19 q_1=p_1w_2$. The functional
\[
q_2-\tfrac12 q_1-c(q_3-\tfrac12q_2+\tfrac19q_1)
\]
is nonnegative on every weak output but equals $-5/324$ on
the geometric target. Its coefficient maximum in absolute
value is $41/36$, so the weak output is at total variation
distance at least $5/738$ from the target. The geometric
reference divergence is a lower bound on the entropy shortfall
since the weak output also has mean at most two. Pinsker gives
the claimed gap.

### 5. Fractional origin orders and Weibull service

The smooth boundary argument also applies to noninteger orders as
follows. Let $a>1$ be noninteger, $k=\lceil a\rceil$, and suppose
$f(y)=y^{a-1}(c_0+r(y))$ near zero with $c_0>0$ and
$r^{(j)}(y)=O(y^{u-j})$ for $0\leq j\leq k$ and some $u>1$.
Assume $f>0$ and $f\in C^k((0,\infty))$, with the same tail
hypotheses on $f$ and its derivatives as in Claim 2. This density
is bounded and tends to zero at zero, and all arguments leading to
the affine $F$ continue to hold.

Set $G\sim\mathrm{Gamma}(k-a,1)$ independent. The completed
cross entropy $K_{1,k-a}F$ extends smoothly through zero by the
cutoff argument in Section 3. It has the integral representation
with $f$ replaced by $\widehat f=f*f_G$ and the same $L$.
Making the change of variables $s=vy$ in the convolution gives
\[
\widehat f(y)=\frac{y^{k-1}}{\Gamma(k-a)}
 \int_0^1 v^{a-1}(1-v)^{k-a-1}
       (c_0+r(vy))e^{-(1-v)y}\,dv
\]
for small $y>0$. The $c_0$ term is $y^{k-1}$ times a smooth
function with positive constant coefficient. Derivatives of the
remainder of orders $j\leq k$ are $O(y^{k-1+u-j})$ by the bounds
on $r^{(j)}$ and the integrable beta weights. In particular the
completed density belongs to $C^k([0,\infty))$ near zero and
its first nonzero derivative at zero has order $k-1$.

The derivatives of $\widehat f$ decay at least as fast as a
polynomial times some stretched exponential for large $y$.
For detail, split each convolution factor by a smooth cutoff into
a compactly supported part near zero and a part vanishing near
zero and smooth on the whole real line after extension by zero.
The convolution of the two compact parts vanishes for large $y$.
For each remaining term take all derivatives on a smooth factor.
Both the differentiated factor and the other factor have a finite
exponential moment of some order $0<\rho'\le\min(\rho,1)$.
Moreover the differentiated factor is bounded pointwise by a
stretched exponential of order $\rho'$ with a sufficiently small
rate. Since $(s+t)^{\rho'}\le s^{\rho'}+t^{\rho'}$, the convolution
inherits a pointwise tail bound with that order and rate.

Apply the $k$th-derivative boundary formula of Section 3 with
$\widehat f$. Its left side stays bounded at zero by smooth
extendibility. Its integral term is bounded for the same reason
as in Section 3, using the bounds on $L$ from $f$ itself.
The boundary term forces $L$ bounded, which is impossible.
For Weibull of any real shape $a>1$, $r(y)$ is a constant
multiple of $e^{-c y^a}-1$, whose derivatives have the required
bounds with $u=a$. Integer shapes were covered in Claim 2.
For a Weibull shape below one, $F_S(t)/t\to\infty$ so the prior
singular-origin criterion applies at all admissible rates.
Shape one is exponential.

### 6. Positive density at zero and hyperexponential service

Let $S$ be a nontrivial finite mixture of exponentials with
positive probabilities $p_i$ and distinct increasing rates
$\alpha_i$. Its Laplace transform is
$\ell(s)=\sum_i p_i\alpha_i/(s+\alpha_i)$.
Between neighboring negative poles the function is strictly
decreasing and has opposite infinite limits at the two ends.
Thus the zeros of its numerator are simple and are precisely
$-\gamma_j$ with $\alpha_j<\gamma_j<\alpha_{j+1}$.
Write $r=f(0)=\sum_i p_i\alpha_i$.

For $0<\lambda<\alpha_1$, the exponential output of rate
$\lambda$ is achievable at the full-feedback entropy optimum.
Indeed the candidate wait transform
$\lambda/[(s+\lambda)\ell(s)]$ has constant polynomial part
$\lambda/r$ and positive residues
\[
A_0=\lambda/\ell(-\lambda)\quad\text{at }-\lambda,\qquad
A_j=\frac{\lambda}{(\lambda-\gamma_j)\ell'(-\gamma_j)}
       \quad\text{at }-\gamma_j .
\]
Both factors in each denominator for $A_j$ are negative.
Thus the wait has an atom $\lambda/r$ at zero and exponential
components of weights $d_0=A_0/\lambda$ and $d_j=A_j/\gamma_j$.
These sum with the atom to one by evaluating the transform
at zero. Its mean is the allowed $1/\lambda-b$. The
maximum-entropy bound with an exponential reference is attained,
so any optimizing output must be that same exponential. Its
wait law is unique by division of Laplace transforms for
positive real arguments.

If a weak input $X$ induces this wait, the survival function of
$W=(X-S_1)_+$ satisfies
\[
\Pr(W>w)=\int_0^\infty f(s)\Pr(X>w+s)\,ds,\qquad w\ge0.
\]
Among bounded right-continuous functions, the only function
in place of the survival of $X$ giving the required output is
\[
g(w)=\frac{d_0}{\ell(\lambda)} e^{-\lambda w}
       +\sum_j\frac{d_j}{\ell(\gamma_j)}e^{-\gamma_j w}.
\]
Substitution verifies the formula. To show uniqueness, let
$H$ be a bounded right-continuous difference satisfying
$\sum_i p_i K_{\alpha_i,1}H=0$. Each $U_i=K_{\alpha_i,1}H$
is locally absolutely continuous with
$U_i'=\alpha_i U_i-\alpha_i H$ almost everywhere.
Differentiating the zero weighted sum expresses $H$ almost
everywhere as $\sum_i p_i\alpha_i U_i/r$, a continuous
function. Right continuity gives equality everywhere for
positive arguments. The differential system now makes all
these functions smooth there. Applying
$\prod_i(1-\alpha_i^{-1}\partial_w)$ yields
\[
\left(\sum_i p_i\prod_{k\ne i}(1-\alpha_k^{-1}\partial_w)\right)H=0 .
\]
The roots of the polynomial in this equation are the distinct
positive $\gamma_j$, by the identity with the numerator of
$\ell(-z)$. Its solutions are linear combinations of the
$e^{\gamma_j w}$, so boundedness implies $H=0$. Right
continuity also fixes the value at zero.

It follows that a weak input exists exactly when $g(0)\le1$.
If the condition holds, $g$ is the survival of an exponential
mixture with the displayed weights and an atom at zero for the
remaining mass. It has finite mean and realizes the required
idle law. If the condition fails, there is no weak input
achieving the full-feedback exponential output. Attainment
from Section 1 then makes the gap strict. The exact condition
for strictness can be written
\[
\frac1{\ell(-\lambda)\ell(\lambda)}
 +\sum_j\frac{\lambda}
   {\gamma_j(\lambda-\gamma_j)\ell'(-\gamma_j)\ell(\gamma_j)}
 >1 .
\]
As $\lambda\downarrow0$, the first term is $1+O(\lambda^2)$
by analyticity and $\ell(0)=1$. The sum has a strictly
positive term of order $\lambda$ for every zero. This proves
strict gain for every such service law at sufficiently small
positive output rates, even with arbitrary no-feedback codes.

For the explicit equal mixture of rate-one and rate-two
exponentials, $\gamma_1=4/3$. At $\lambda=1/4$ the candidate
survival at zero is $2065/2052>1$, proving strictness at that
rate. At $\lambda=1/3$ the same calculation gives
$161/162<1$, so the weak entropy bound matches full feedback
in this case. The marginal-entropy argument alone provides no
operational equality at that rate.

### 7. Two-departure bound and all-rate hyperexponential gain

For a non-feedback code, two successive departure gaps have the
form
\[
(Y_1,Y_2)=(U+S,(X-S)_++S')
\]
where $(U,X)$ is independent of the two fresh independent
services $(S,S')$. Indeed, take $U=W_i$ and
$X=(A_{i+1}-B_i)_+$, where $B_i$ is the start time of the
first service in that pair. Both depend only on the message
and services before $i$. Let $\Xi(m)$ be the supremum of
$h(Y_1,Y_2)$ over these relaxed laws with
$U,X\ge0$ and $\mathbb E[U+(X-S)_+]\le2m$.
The non-feedback bound is
\[
C(S,\lambda)\le\frac{\lambda}{2}[\Xi(m)-2h(S)].
\]
To derive it, group consecutive departures into disjoint pairs
and apply entropy subadditivity to those pairs. Mix the
corresponding $(U,X)$ laws over a uniformly random pair.
For $n$ packets the mixed pair's budget is at most
$nm/\lfloor n/2\rfloor$. Entropy concavity bounds the sum of
pair entropies by $\lfloor n/2\rfloor
\Xi(nm/(2\lfloor n/2\rfloor))$. An omitted last packet costs
$O(\ln n)$ as in Section 1. Subtract the conditional entropy
$nh(S)$ and apply Fano.

The pair supremum is attained and upper semicontinuous in
positive budgets by the same argument as in Section 1.
Uniform bounds on the separate means of $U$ and $X$ follow
from the cost and $X\le(X-S)_++S$. The output map is continuous
and total output mean is bounded. Use the product of two
$(1+y)^{-2}$ reference densities to get entropy upper
semicontinuity, since both logarithmic moment terms are
continuous under this first-moment bound. Conditional on
$(U,X)$ the output is a triangular translation of two
service copies, so the previous finite entropy argument
applies with a product exponential reference.

The map $\Phi$ is strictly increasing and strictly concave on
positive budgets. It is concave and unbounded, as witnessed by
uniform waits on $[0,2m]$, since $h(W+S)\ge h(W)=\ln(2m)$
for this wait. The entropy inequality follows from concavity
over translates of the uniform density. Every supergradient
at a positive budget must therefore be positive. Full-feedback
optima exist by the one-dimensional compactness argument
from Section 1, with the mean bound directly on $W$. Every
optimal wait spends its full budget by positivity of the
supergradient. Distinct budgets thus give distinct optimal
output means. Strict entropy concavity when mixing these
output laws proves strict concavity of $\Phi$ on positive
budgets, and also across zero by using the sole feasible wait
at zero. At one budget the output law is unique by strict
entropy concavity, and the wait law is unique by division of
Laplace transforms.

Put $V=(X-S)_+$. By subadditivity and concavity,
\[
\Xi(m)\le 2 h(S)+2\Phi(m).
\]
Equality for an attaining pair requires independent output
gaps, each having the full-feedback optimal output law at
budget $m$. In fact each marginal entropy is at most
$h(S)+\Phi$ at its own idle mean, strict concavity requires
both idle means to be $m$, and all marginal and subadditivity
inequalities must be equalities. In that case $U$ and $V$ each
have the same optimal wait law. Independence of $Y_1$ and
$Y_2=V+S'$ implies independence of $Y_1$ and $V$: for any
event determined by $Y_1$, the corresponding finite measure
on $Y_2$ is the convolution of its finite measure on $V$ with
the independent service law. Divide the positive Laplace
transform of $S'$ and use uniqueness.

**Compact optimal waits.** Suppose the optimal wait is
supported in $[0,d]$. If the service has essential infimum
zero, $V=(X-S)_+\le d$ forces $X\le d$ almost surely by
independence. If it also has unbounded support, the event
$Y_1>2d$ has positive probability and implies $S>d\ge X$,
hence $V=0$. This contradicts independence and
$\Pr(V>0)>0$, since the optimal wait at $m>0$ spends its
budget. Therefore a compact full-feedback optimal wait
suffices for strict operational gain on such service laws.

For a finite nontrivial hyperexponential, put
$m_c=1/\alpha_1-b>0$ for its smallest rate $\alpha_1$.
On $m\ge m_c$ the entropy optimum is the exponential
branch in Section 6, including the boundary
$\lambda=\alpha_1$ where the first residue is zero by cancellation.
Thus the right derivative of $\Phi$ at $m_c$ is $\alpha_1$.
At any $m<m_c$ strict concavity makes every supergradient
$\nu>\alpha_1$. The KKT equality in Section 2 then forces the
optimal wait to be compactly supported. Here is the
justification even if that wait has no atom at zero.
Its essential infimum must be zero, since subtracting a
positive essential infimum would preserve mutual information
and strictly decrease the optimal budget. Thus its output
density $q$ is strictly positive on $(0,\infty)$ and is
bounded away from zero on compact subintervals there: use
positive mass below the subinterval and the positive smallest
exponential component. For every positive shift the finite
divergence and perturbation argument of Section 2 now apply,
and at shift zero they apply if the optimal wait has an atom
there. Averaging gives KKT equality on its support up to a
set of wait probability zero. Moreover, for $y>w_0$, any
fixed positive wait mass on $[0,w_0]$ gives the tail bound
$q(y)\ge c e^{-\alpha_1y}$ for a constant $c>0$.
It follows that $D(K_w\|q)\le\alpha_1 w+O(1)$ for $w>w_0$,
whereas KKT equality on optimal waits has slope $\nu>\alpha_1$.
The optimal support is bounded, giving the strict result for
$\lambda>\alpha_1$.

**Exponential optimal outputs.** For a nontrivial finite
hyperexponential and $0<\lambda\le\alpha_1$, use the wait law
from Section 6. Include the boundary by omitting its zero
weight at rate $\lambda$. Write $r_0=\lambda$,
$r_j=\gamma_j$ for $j\ge1$, and retain the positive weights
$d_j$ at rates $r_j$. Suppose the desired independent pair
existed. Then $Y_1$ has density $\lambda e^{-\lambda y}$ and
$V$ is independent of $Y_1$ with survival
$\sum_j d_j e^{-r_j v}$ at $v\ge0$. For $z>0$ let
$G_z(du)=\Pr(U\in du,X+U>z)$. On a set of $y$ with $0<y<z$,
the measure of $(Y_1\in dy,Y_1+V>z)$ has density
$(f*G_z)(y)$. Indeed $Y_1+V=U+\max(S,X)$, so $Y_1<z$
makes the event equivalent to $U+X>z$. Independence gives
the other expression
\[
(f*G_z)(y)=\lambda \sum_j d_j e^{-r_jz} e^{(r_j-\lambda)y}.
\]

Causal convolution with $f$ is injective on locally finite
measures restricted to $[0,z)$, given this output for
$0<y<z$. To check it, for a signed difference measure with
cumulative mass $M(y)$, the convolution is
$f(0)M(y)+\int_0^y f'(y-u)M(u)\,du$. It is right-continuous,
so zero almost everywhere implies zero throughout $[0,z)$.
Bound $f'$ on finite intervals and apply Gronwall's inequality
to get $M=0$. For each $j$, the locally finite inverse measure
$I_j$ whose convolution equals $e^{(r_j-\lambda)y}$ has
Laplace transform
\[
\frac1{(s+\lambda-r_j)\ell(s)}.
\]
Its polynomial part is the positive atom $1/f(0)$. Its
residue at $s=r_j-\lambda\ge0$ is
$1/\ell(r_j-\lambda)>0$ and those at $s=-\gamma_\ell$ are
$[(\lambda-r_j-\gamma_\ell)\ell'(-\gamma_\ell)]^{-1}>0$.
Partial fractions thus give a positive measure with density
at least $e^{(r_j-\lambda)u}/\ell(r_j-\lambda)$ for $u>0$.
All the transforms of these locally finite measures agree
for sufficiently large positive arguments, which is sufficient
for uniqueness after an exponential tilt.

The density of $G_z$ on $(0,z)$ consequently dominates
$\lambda\sum_j d_j e^{-r_jz}e^{(r_j-\lambda)u}/
\ell(r_j-\lambda)$. Also $G_z\le P_U$, whose density on
positive arguments is $\sum_j r_j d_j e^{-r_j u}$. These
explicit densities are continuous, so their inequality holds
pointwise for $0<u<z$. Let $z\downarrow u$ and divide by
$e^{-\lambda u}$. Then let $u\to\infty$. The right side tends
to $\lambda d_0$, with $d_0=0$ at the boundary, whereas the
left is at least $\lambda d_0+
\lambda\sum_{j\ge1}d_j/\ell(\gamma_j-\lambda)$, strictly
larger. This rules out the independent pair and proves strict
operational gain also for $0<\lambda\le\alpha_1$.

### 8. Service tails with zero exponential decay rate

The compact-wait argument of Section 7 uses only an eventual
lower bound $f(y)\ge c e^{-a y}$ for some $a$ strictly less than
the positive supergradient $\nu$ at the specified idle budget.
Indeed the existence and strict budget monotonicity of $\Phi$
give zero essential infimum of the optimal wait. Its output
density is bounded below on compact subsets of $(0,\infty)$
because $f$ is positive continuous and the wait has positive
probability arbitrarily close to zero. For an eventual lower
bound on $f$, use any fixed interval carrying positive wait mass
to get $q(y)\ge c' e^{-a y}$ for all sufficiently large $y$.
This ensures $D(K_w\|q)<\infty$ for every $w>0$ and the bound
$D(K_w\|q)\le a w+O(1)$ for large $w$. At zero we need the
divergence bound only if the wait has an atom there, in which
case $q\ge \Pr(W=0)f$ suffices. Apply the KKT inequality and
equality from Section 2 to conclude that all optimal waits
are bounded. The pair converse is then strict.

The tail assumption in Claim 7 supplies the lower bound for
any $a>0$, so one can choose $a<\nu$ at every fixed positive
budget. The lognormal density has $-\ln f(y)=O(1+(\ln y)^2)$
at infinity. For a Lomax density of shape $\kappa>1$ and
scale $b_0>0$, $f(y)=(\kappa/b_0)(1+y/b_0)^{-\kappa-1}$,
the negative log density is $O(1+\ln y)$. Both examples are
bounded, positive and continuous on $(0,\infty)$ and have
finite absolute entropy and finite mean. The argument does
not require any nonzero Taylor coefficient at the origin.

## Verification

The entropy comparison is strict at the level of the optima,
rather than only for each feasible weak input, by compactness
and upper semicontinuity in Claims 1 and 2 and the explicit
uniform bounds in Claim 3. The proofs use the exact
expected-last-departure rate convention and no stationary
approximation. The extant Lean disproof of the frozen statement
uses a shifted exponential, which is distinct from these
continuous service families. There is no Lean formalization
of the new results.

I compared the counterexamples directly with equation (7) of
the arXiv v2 primary text. Its discrete proof sets stationarity
equalities without first establishing positive optimizing input
mass at each coordinate. It also identifies the least singular
value of a lower triangular Toeplitz matrix with its diagonal.
Already for the two-by-two matrix with diagonal $q_0>0$ and
subdiagonal $q_1>0$, the vector $(q_0,-q_1)$ gives norm ratio
$q_0^2/\sqrt{q_0^2+q_1^2}<q_0$. In the continuous proof the
quantization formula omits the $\ln\Delta$ correction to
discrete entropy. Weak convergence alone does not yield the
displayed entropy inequalities for changing optimized laws.
The counterexamples concern Theorem 3, and do not use a
failure of the bounded-support theorem. I verified the official
journal record, but its full text was inaccessible through the
publisher and the author links I found. The audited theorem and
equation numbers refer to arXiv v2.

## Dead ends

The frozen statement's discontinuous shifted exponential cannot
answer the original continuous-density question. A direct atom
comparison fails for densities positive at the origin, where
an optimal full-feedback wait can itself have an atom, as it
does for exponential service. The origin contradiction above
requires a vanishing density and either an invertible gamma
kernel or finite-order differentiability and the displayed tail
bounds. It does not cover arbitrary smooth densities flat at zero
or positive at zero. Sections 6–8 address several such classes
using a different bound on pairs of departures. I did not bound
the first variation uniformly
over all nonexponential service laws.

## References

- V. Anantharam and S. Verdú, *Bits Through Queues*, IEEE Trans.
  Inf. Theory, vol. 42, no. 1, pp. 4–18, 1996.
  [Author copy](https://people.eecs.berkeley.edu/~ananth/1996-1998/Sergio/BTQ96.pdf).
- L. Aptel and A. Tchamkerten, *Bits Through Queues With Feedback*,
  IEEE Trans. Inf. Theory, vol. 66, no. 6, pp. 3317–3326, 2020.
  [Author preprint](https://arxiv.org/abs/1710.06190).
- K. R. Sahasranand and A. Tchamkerten, *Feedback Increases the
  Capacity of Queues With Bounded Service Times*, IEEE Trans. Inf.
  Theory, vol. 70, no. 10, pp. 6823–6833, 2024.
  [Journal record](https://ieeexplore.ieee.org/document/10584505).
  [Author preprint v2, Theorem 3 and Sections IV-F–G](https://arxiv.org/html/2309.14145v2).
- Earlier attempts consulted include
  [heavy-traffic duality](2026-12-01-gemini-4-neon-heavy-traffic-duality.md),
  [singular-origin sufficiency](2026-12-02-codex-open-entropy.md),
  [deterministic service shifts](2026-12-02-codex-cat-sync.md),
  [local exponential bound](2026-12-02-codex-solve-wave6.md),
  and the [verified frozen disproof](2026-12-02-codex-wave7-fifo.md).
- Novelty search, 2026-12-03. I looked for an erratum for
  arXiv:2309.14145 and searched “Anantharam Verdú feedback queue
  unbounded service gamma,” “Erlang phase-type FIFO timing
  feedback capacity,” and “counterexample weak feedback entropy
  supremum unbounded queues.” I found neither an earlier
  disproof of equation (7) nor an all-rate gain theorem covering
  these shape-above-one service laws. The original and follow-up
  papers supply the additive optimization and weak-feedback
  converse, whereas the strict evaluation and counterexamples
  above are derived here.
