---
problem: undetected-error-exponent-dmc
date: 2026-12-04
attempter: codex-scheduled
model: gpt-6
type: new-bound
status: unverified
---

## Summary

For every strictly positive binary-input output-symmetric channel, the full
conditional-list converse of Moeini, Dalai, and Guillén i Fàbregas is a
computable finite-dimensional optimization. Its capacity-endpoint slope is
given by a single joint-law optimization and is strictly greater than one.
A packing argument for weighted binary vectors gives a strictly better
operational converse than that fully optimized bound at every interior rate.

## Approach

The operational exponent in the frozen statement uses maximal errors and
codes at all sufficiently large lengths. Rational enumeration at each
length leaves the all-length cutoff undetermined. I instead optimize the
converse of [1, Eq. (12) and Cor. 1] over its full auxiliary class. A
posterior representation gives linear mixture constraints. The conditional
distribution at a fixed auxiliary output supplies a weighted binary
distance, so the packing argument in
[2026-12-03-codex-attack-undetected-error.md](2026-12-03-codex-attack-undetected-error.md)
extends beyond the binary symmetric auxiliary family.

## Claims

Use natural logarithms and rates in nats. The frozen rate and exponent in
bits are multiplied by $\ln 2$ to use these formulas. Let $W$ be strictly
positive with binary input, $q$ output symbols and an output involution
$\sigma$ with $W_1(y)=W_0(\sigma y)$. Let $C>0$ be its capacity, $0<R<C$,
and $B_W(R)$ the right-hand side of [1, Cor. 1]. Use $P(x,y)=W_x(y)/2$,
$H_*=H_P(X\mid Y)=\ln 2-C$, and $d=C-R$. For a joint law $A$ on the same
alphabets, put
$$
\begin{split}
r_A&=A_X(1),\
F(A)&=r_A(1-r_A)\big[D(A_{Y\mid 0}\|A_{Y\mid 1})+
                         D(A_{Y\mid 1}\|A_{Y\mid 0})\big],\\
g(A)&=h(r_A)+\sum_{x,y} A(x,y)\ln P(x\mid y),
\end{split}
$$
where $h$ is the binary entropy in nats. Define $F_0=F(P)$.

1. **[proved]** The full bound $B_W(R)$ is the infimum of
   $F-G+d$ over finite ensembles of strictly positive joint laws $A$
   with mean $P$ and $G>d$, where $F$ and $G$ are the ensemble means of
   $F(A)$ and $g(A)$. It suffices to use at most $2(q+1)$ auxiliary
   symbols. For rational $W,R$ in the bit convention, the value of this
   converse is uniformly computable.
2. **[proved]** With $s_* = h^{-1}(-\ln \max_{x,y} P(x\mid y))$ on the
   lower inverse branch and
   $\kappa_W=\inf_{A>0:\,g(A)>0}F(A)/g(A)$, one has
   $$
   1+2s_*(1-s_*)\le \kappa_W\le F_0/C,qquad
   B_W(R)\ge \kappa_W(C-R),\qquad
   \lim_{R\uparrow C}\frac{B_W(R)}{C-R}=\kappa_W.
   $$
3. **[proved]** For $0<\gamma<1$ set $t=\sqrt{1-\gamma^2}$,
   $b=(1-t)/(2t)$, and $K(\gamma)=(1+b)\ln(1+b)-b\ln b$.
   For any strictly positive, symmetric auxiliary ensemble in Claim 1
   with $\ell=G-d>K(\gamma)$,
   $$
   E_u(W,R)\le (1-\gamma)F-\ell+K(\gamma).
   $$
   In particular, if $0<e<1$ and $K(\gamma)<eR$, then
   $$
   E_u(W,R)\le B_W(R)-\gamma(C-R)+eF_0+K(\gamma).
   $$
   There are $e,\gamma$ giving a strict improvement for every $0<R<C$.
   For $W=\operatorname{BSC}(1/10)$ and rate $1/4$ bit per use, the
   improvement over $B_W(R)$ exceeds $10^{-4}$ nats per use.

## Details

### 1. Optimizing the full auxiliary converse

Under uniform input, each positive auxiliary $P_{YZ\mid X}$ in [1]
is equivalent to the posterior ensemble $A_z=P_{XY\mid Z=z}$ with
weights $P_Z(z)$. Conversely, an ensemble with mean $P$ specifies the
auxiliary by $P_{YZ\mid X}(y,z\mid x)=2P_Z(z)A_z(x,y)$. Then
$G=H(X\mid Z)-H_*$ and $I(X;Z)-R=d-G$. The binary-input divergence
function in [1] is a nonnegative constant times $r(1-r)$, so it
equals its upper concave envelope. Consequently the fixed-prior
objective is $F-G+d$ at uniform input.

For any fixed auxiliary, $I_Q(X;Z)$ is concave in the input
law $Q$. So is $F_Q=\sum_z Q_Z(z)F(Q_{XY\mid Z=z})$, by the
perspective of the quadratic $r(1-r)$ for each fixed pair of
conditional output rows. Symmetrize an auxiliary by adjoining an
independent fair flag and using either the original channel or its
image under $(x,y)\mapsto(1-x,\sigma y)$. This preserves the
uniform-input objective and feasibility. For the flagged auxiliary,
both concave functions are invariant under the input flip.
Thus each is maximized at uniform input. The flagged auxiliary
is feasible for every $Q$ when it is feasible at uniform input,
and its objective at every $Q$ is at most the uniform evaluation.
Taking the infimum of these symmetric constructions proves the upper
bound on the supremum in [1, Cor. 1]. The opposite inequality uses
the uniform input as one candidate, since symmetry and concavity of
$I_Q(X;Y)$ give $I_P(X;Y)=C$.

To bound cardinality, group the flagged laws into pairs of
mirror images. Write $\overline A=(A+A^{\mathrm{flip}})/2$ and let
$\lambda$ be the total weight of a pair. Within each pair, $F$ and
$h(r_A)$ are invariant under the flip. The vector of masses of
$\overline A$ on the $q$ two-element orbits of $(x,y)\mapsto(1-x,\sigma y)$
has sum one and determines $\overline A$. Preserve the ensemble mean
of those $q$ coordinates and $h(r_A)$ while minimizing $F$ over the
weights of the existing pairs. This is a finite linear program with
$q+1$ equality rows, including normalization through their sum on
the orbit coordinates. A minimum has at most $q+1$ nonzero weights.
Indeed, among more columns there is a linear dependence, and one
can move along one of its two directions without increasing $F$
until some weight becomes zero. The resulting objective does not
increase and the strict entropy constraint is preserved.

Here is a two-sided approximation argument for rational instances.
Fix a rational $0<\tau<1$ and let $w=\min_{x,y}W_x(y)$. Impose a floor
$\tau w$ on both conditional output rows of every joint law. Allow
$r_A=0,1$, representing the unused row as a probability vector and
putting $F(A)=0$ there. Permit zero weights and relax the strict
constraint to $G\ge d$. With at most $q+1$ pairs this gives a nonempty
compact optimization with continuous objective and value $B_\tau$.
Every originally feasible ensemble, after reduction to $q+1$ pairs,
can replace each row by its mixture with $W_x$ of weight $\tau$.
The mean stays $P$ because the input marginal of the ensemble is uniform.
All pair entropy terms are unchanged. Joint convexity of relative entropy
gives $F_{\rm new}\le (1-\tau)F+\tau F_0$, since $r_A(1-r_A)\le1/4$.
Thus $B_\tau\le B_W(R)+\tau F_0$.

Conversely, in a relaxed ensemble mix in an arbitrarily small
weight of the single joint law $P$. This preserves the mean and
makes $G>d$ since $g(P)=C>d$. For strictly positive atoms, approximate
each law by $(1-\eta)A+\eta P$ as $\eta\downarrow0$. This keeps the
mean, row floors and, for sufficiently small $\eta$, strict
feasibility. The cost converges to the starting cost. At a boundary
input marginal, this follows from the bounded conditional row
divergences and the factor $r_A(1-r_A)$. Zero-weight atoms can be
removed. Hence $B_W(R)\le B_\tau$.

For each $\tau$ compute lower approximations to $B_\tau$ by subdividing
the parameter cube of weights, input marginals, and conditional output
rows. On each box use outward intervals for the row-floor, simplex,
mean and entropy constraints and the objective. Discard a box only on a
certified constraint violation. The arithmetic has a computable modulus
on the box after clamping log arguments in the row divergences below by
$\tau w$. For the entropy use the continuous extension of $u\ln u$.
Lower endpoints of the surviving boxes converge to $B_\tau$: any
sequence of boxes surviving unbounded refinement has limit points, and
each such point satisfies all closed constraints. Subtract a certified
upper bound on $\tau F_0$ to get valid lower endpoints for $B_W(R)$.
Dovetail this procedure over $\tau=2^{-j}$. Independently enumerate
positive rational channels $P_{Z\mid XY}$, certify $G>d$, and use
upper endpoints of their uniform objectives. Such rational conditional
channels are dense among the feasible positive ones, and each
strict inequality is certified eventually. These endpoints converge
from above, and the lower endpoints approach the same value by
$B_W(R)\le B_\tau\le B_W(R)+\tau F_0$. A prescribed precision is
therefore reached after finitely many steps.

### 2. The capacity endpoint

For a positive atom $A$ with $r=r_A$, let $s_y=A(1\mid y)$.
Two entropy identities give
$$
\begin{split}
g(A)&=I_A(X;Y)-\sum_y A_Y(y)D(A_{X\mid y}\|P_{X\mid y}),\\
F(A)&=I_A(X;Y)+\sum_y A_Y(y)D(\operatorname{Bern}(r)\|
                                      \operatorname{Bern}(s_y)).
\end{split}
$$
For the second identity, expand the mean of the two row divergences
using $A_Y$ as the intermediate law. The forward mean is mutual
information, and the reverse mean is
$D(A_X A_Y\|A)=\sum_y A_Y(y)D(A_X\|A_{X\mid y})$.
For Bernoulli distributions,
$D(r\|s)\ge 2(s-r)^2$ follows from the second derivative of
$-h$, which is at least four, and
$D(s\|r)\le (s-r)^2/[r(1-r)]$ follows from $\ln u\le u-1$.
Together these imply
$F(A)\ge [1+2r(1-r)]I_A(X;Y)$.
If $g(A)>0$, its definition requires $h(r)>-\ln \max_{x,y}P(x\mid y)$.
The posterior maximum lies strictly between $1/2$ and one because
$C>0$ and $W$ is strictly positive. Thus $r(1-r)\ge s_*(1-s_*)>0$.
This proves the lower bound on $\kappa_W$. The candidate $A=P$,
with $g(P)=C$, proves the upper bound.
For every atom, $F(A)\ge\kappa_W g(A)$, including the case
$g(A)\le0$ by nonnegativity. Consequently for $G>d$,
$F-G+d\ge (\kappa_W-1)G+d\ge \kappa_W d$.

For the matching limiting inequality, fix a positive law $A$ with
$g(A)>0$. Put weight $u$ on it and split the positive residual
$P-uA$ into separate atoms with fixed $Y=y$, using their residual
masses as weights. These atoms have $F=0$ because their conditional
output rows coincide. Their $g$ values are
$-D((P-uA)_{X\mid y}\|P_{X\mid y})$, each of order $u^2$ as
$u\downarrow0$ by Taylor's theorem and positivity of $P_{X\mid y}$.
The ensemble has mean $P$, cost $u F(A)$, and mean gain
$G(u)=u g(A)+O(u^2)$. The function is smooth near zero with
positive derivative. For all sufficiently small $d>0$, choose
$u=d/g(A)+O(d^2)$ with $G(u)=d+d^2$. Making the conditional
output rows strictly positive by mixing with $W_x$ at weight $d^2$
keeps the input marginal of every atom and the ensemble mean.
It therefore preserves $G(u)$ and increases cost by at most
$d^2 F_0$. Claim 1 now gives
$\limsup_{R\uparrow C} B_W(R)/d\le F(A)/g(A)$.
Infimizing over $A$ proves the exact limit.

For the BSC, Eq. (18) of [1], attributed to Telatar, gives an
achievable bound with slope one at capacity. Claim 2 shows a
strict slope gap between that achievable bound and the entire
converse of [1, Cor. 1], even when its auxiliary alphabet is
unrestricted. This comparison leaves the actual slope of $E_u$ open.

### 3. Spherical packing with arbitrary conditional weights

A code sequence for any achievable exponent has vanishing maximal
total error, by diagonalizing the fixed tolerances in the frozen
definition. Keep a largest constant-composition subcode, with rate
loss $O(\ln n/n)$, and pass to a subsequence with limiting input
law $Q$. For a fixed positive symmetric auxiliary, reveal the
auxiliary output vector $z^n$ and its joint type with the transmitted
word. By the conditional-type count in [1, Lem. 1], with probability
$1-o(1)$ the joint type tends to its expected limit and the
posterior is uniform on a list of size at least
$\exp(n[\ell_Q-o(1)])$, where $\ell_Q=R-I_Q(X;Z)\ge \ell$.
For the varying subcode types, the empirical joint distribution
concentrates about the current type times the auxiliary channel.
Counting typical auxiliary words and their polynomially many joint
types gives the stated list bound by continuity at $Q$.
Conditional average total error has
unconditional mean tending to zero. Except on a set of genie
states of probability $o(1)$, at least half the list has
conditional correct-decision probability at least $1/2$.

Given a state, write $n_z$ for its counts of $z$ and $\widehat r_z$
for the fraction of ones in those coordinates, common to all
list members. Let $J_z$ be the sum of the two directed divergences
between the two conditional rows at $z$. Embed a binary word
$x^n$ in $\mathbb R^n$ via the coordinates
$\sqrt{J_{z_i}/2}(x_i-\widehat r_{z_i})$. Every vector has squared
norm $\sum_z n_z J_z\widehat r_z(1-\widehat r_z)/2=n\widehat F/2$,
where $\widehat F$ tends to $F_Q$ on the typical states.
The squared distance between vectors is the mean of the two directed
divergences between their conditional output product distributions.

Join two good list members by an edge when the squared distance
is at most $n(1-\gamma)\widehat F$. Any independent set normalizes
to a spherical code of inner products below $\gamma$ if
$\widehat F>0$. If $\widehat F=0$, the graph is complete.
Thus its independence number $a_n$ is at most
$\exp(n[K(\gamma)+o(1)])$ by [2, Thm. 4] in the form [3, Eq. (2.6)].
For a graph on $L'$ good vertices, a random ordering that selects
vertices earlier than all their neighbors gives
$|\mathcal E|\ge (L'/2)(L'/a_n-1)$ by Jensen's inequality.
For each edge take the direction whose divergence is at most the
threshold. Under the target word, the likelihood ratio logarithm
has variance $O(n)$ because all rows are fixed and positive.
Chebyshev and change of measure give mass under the source word
at least
$\exp(-n(1-\gamma)\widehat F-O(\sqrt n))/4$ to the target region,
whose conditional success was at least $1/2$. Distinct decision
regions are disjoint. Summing over the edges, dividing by the
full list size, and integrating over good states lower bounds the
unconditional average undetected error. The maximal error is at
least this average. The strict inequality $\ell_Q>K(\gamma)$
allows the edge count to contribute exponent $\ell_Q-K(\gamma)$,
giving $E_u\le (1-\gamma)F_Q-\ell_Q+K(\gamma)$.
The two concavity comparisons from Claim 1 give the uniform
bound in Claim 3.

Now take any feasible symmetric ensemble for $B_W(R)$ and adjoin,
with independent flagged probability $e$, an auxiliary which
reveals nothing. This gives $F'=(1-e)F+e F_0$ and
$\ell'=(1-e)\ell+eR\ge eR$. For $K(\gamma)<eR$,
$$
(1-\gamma)F'-\ell'+K(\gamma)
\le F-\ell-\gamma F+eF_0+K(\gamma).
$$
Here $\ell\le R$. Also $F\ge F-\ell\ge B_W(R)\ge C-R$.
Taking the infimum proves the additive improvement formula.
Take $\gamma=e^{2/3}$ and send $e\downarrow0$ to find strict
improvement, since $K(\gamma)=O(\gamma^2\ln(1/\gamma))=o(e)$
and $e=o(\gamma)$. This uniform improvement applies even if
the infimum in Claim 1 requires an auxiliary with zero transition
probabilities in its limit.

## Verification

I checked the inequality directions for the compact relaxation,
the boundary treatment of zero-prior atoms, and the edge count
and change-of-measure direction against the earlier packing proof.
The argument uses natural logarithms throughout. The numerical
example in Claim 3 is certified by exact rational intervals below.
The logarithm intervals use the odd-power expansion in $(x-1)/(x+1)$,
with its remainder bounded by a geometric tail.
The inequalities come from the analytic argument, with the example
checking only the stated parameters. No Lean resolution is claimed.

~~~python
from fractions import Fraction as Q


def unit_log(x, terms=24):
    assert 1 <= x <= 2
    ratio = (x - 1) / (x + 1)
    lower = 2 * sum(ratio**j / j for j in range(1, 2 * terms, 2))
    j = 2 * terms + 1
    upper = lower + 2 * ratio**j / (j * (1 - ratio**2))
    return lower, upper


def logarithm(x):
    assert x > 0
    if x < 1:
        lower, upper = logarithm(1 / x)
        return -upper, -lower
    exponent = 0
    while x > 2:
        x /= 2
        exponent += 1
    lower, upper = unit_log(x)
    two_lower, two_upper = unit_log(Q(2))
    return lower + exponent * two_lower, upper + exponent * two_upper


p, gamma, e = Q(1, 10), Q(1, 1000), Q(1, 20000)
ln2_lower, ln2_upper = logarithm(Q(2))
entropy_upper = -p * logarithm(p)[0] - (1 - p) * logarithm(1 - p)[0]
gap_lower = 3 * ln2_lower / 4 - entropy_upper
f_upper = (1 - 2 * p) * logarithm((1 - p) / p)[1] / 2

t_lower = Q(999999499, 10**9)
assert t_lower**2 < 1 - gamma**2
b_upper = (1 - t_lower) / (2 * t_lower)
# The function used for K is increasing in b.
k_upper = ((1 + b_upper) * logarithm(1 + b_upper)[1]
           - b_upper * logarithm(b_upper)[0])
assert k_upper < e * ln2_lower / 4
assert gamma * gap_lower - e * f_upper - k_upper > Q(1, 10000)
print("Three exact comparisons passed")
~~~

## Dead ends

Enumerating finite rational codes computes each block's error
tradeoff, but it supplies no stopping rule for the all-length
quantifier. Puncturing controls the rate perturbation, as in
[2026-12-02-codex-open-entropy.md](2026-12-02-codex-open-entropy.md),
and leaves the cutoff open. The finite optimization above computes a
converse, so it does not give a threshold machine for $E_u$ itself.

I also tried to reduce the full BSC converse to a single pair of
mirrored posteriors. The input-flip argument only imposes symmetry
within each pair. It leaves the lower envelope across pairs at fixed
mean and entropy, so it does not establish optimality of the
binary auxiliary used in [1, Sec. II-A].

## References

- Prior attempts consulted.
  [2026-12-02-codex-cat-finite.md](2026-12-02-codex-cat-finite.md),
  [2026-12-02-codex-open-entropy.md](2026-12-02-codex-open-entropy.md),
  [2026-12-02-codex-scheduled.md](2026-12-02-codex-scheduled.md),
  [2026-12-03-codex-attack-undetected-error.md](2026-12-03-codex-attack-undetected-error.md),
  and [2026-12-03-codex-wave-undetected.md](2026-12-03-codex-wave-undetected.md).
- [1] S. A. Moeini, M. Dalai, and A. Guillén i Fàbregas, “An Upper Bound
  to the Undetected Error Exponent with Erasure Decoding at Positive
  Rates,” 2026. I read arXiv v1, in particular Eq. (12), Cor. 1,
  Sec. II-A and Lemmas 1–2. [Author version](https://arxiv.org/html/2610.15420v1)
- [2] G. A. Kabatiansky and V. I. Levenshtein, “Bounds for Packings on a
  Sphere and in Space,” *Probl. Inf. Transm.*, vol. 14, no. 1, 1978.
  [Original paper](https://www.mathnet.ru/eng/ppi1518)
- [3] H. Cohn and Y. Zhao, “Sphere Packing Bounds via Spherical Codes,”
  *Duke Math. J.*, vol. 163, no. 10, 2014, Eq. (2.6).
  [Author version](https://arxiv.org/html/1212.5966)
- A. Barg, “Improved Error Bounds for the Erasure/List Scheme: The Binary
  and Spherical Cases,” *IEEE Trans. Inf. Theory*, vol. 50, no. 10, 2004,
  Secs. 2–3. [Author version](https://arxiv.org/html/cs/0407010)

I searched for “undetected error exponent auxiliary cardinality erasure
decoding,” “undetected error exponent near capacity Telatar slope,” and
a journal version of [1]. The accessible version of [1] takes an infimum
over all finite auxiliaries and evaluates a binary family for its BSC
example. The 2026-12-02 finite-channel attempt treats that family's boundary
slope. The 2026-12-03 packing attempt treats that family and a
reveal-or-erase auxiliary. I found no cardinality bound, endpoint formula,
or strict packing improvement for the full converse on positive
binary-input output-symmetric channels in the sources checked.
