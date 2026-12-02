---
problem: deletion-channel-high-d-limit
date: 2026-12-02
attempter: codex-solve-wave4
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The three-sample ordered-waveform channel has capacity exactly
$\log_2(11/4+2r)\approx1.46873936$ bits, where $r=2^{13}/3^{25/2}$.
The earlier lower bound
from constants, midpoint switches and equal-thirds two-switch inputs
is optimal over arbitrary measurable binary waveforms. The upper
bound uses an analytic argument for pure two-switch inputs and a
finite interval certificate for the remaining compact family.
The exact high-deletion coefficient itself remains open.

## Approach

First check the transfer from Soysal's external finite-block converse
to the frozen quarter-bound inequality. In parallel, use the fixed
sample-count characterization of the unrestricted limit to solve the
first sample count with three-run traces. The candidate optimizing
output law comes from the earlier six-input construction. A
Bernstein expansion bounds the divergence to this law over the
continuous family of potentially extremizing rows.

## Claims

1. **[proved]** The capacity $A_3$ of three ordered binary labels
   sampled at independent hidden uniform times is
   $$
   A_3=\log_2(11/4+2r),\qquad r=2^{13}/3^{25/2}.
   $$
   The same six waveforms attain this value: the two constants, the
   two midpoint switches and the two equal-thirds two-switch inputs.
2. **[proved]** The frozen inequality $L\le1/4$ follows from the
   finite-block information converse in Soysal's Theorem 1.1 at
   $d=13/20$. All five catalog-side transfer modules, together with
   the two upstream modules defining the model, elaborate on the
   catalog's current Lean toolchain. The transfer has the author's
   complete finite-block theorem as a premise.

## Details

### 1. The reference output law and the row family

In this proof entropies and divergences use natural logarithms
unless the base is written explicitly. Put $S=11/4+2r$ and
$b=3/16$. In lexicographic order on the binary words of length
three, use the output law
$$
 Q=\frac1S(1,b,r,b,b,r,b,1).
$$
For an arbitrary three-label row $P$, put
$F(P)=D(P\|Q)-\ln S=\sum_i P_i\ln(P_i/R_i)$ with
$R=SQ$. The information-radius bound gives $A_3\le\log_2 S$
if $F(P)\le0$ for every waveform row.

The compact reduction from the
[previous three-sample attempt](https://github.com/gokhanmergen/information-theory-problems/blob/main/attempts/deletion-channel-high-d-limit/2026-12-02-codex-open-entropy.md)
can be made with two pure endpoints and only one possibly mixed
interval between them. To recall the reduction, fix the total zero
mass $p$, and let $x(y)$ be cumulative zero mass as a function of
cumulative one mass $y\in[0,1-p]$. It is nondecreasing, in $[0,p]$.
The row formulas and integration by parts reduce the variable part
of every linear objective to
$\int [A x(y)^2+(B+Cy)x(y)]\,dy$.
If $A\ge0$, layer cake and convexity give a maximizing step.
If $A<0$ and $C<0$, taking the constant with the same mean improves
the objective, by Jensen and the nonnegative covariance of
nondecreasing functions. Otherwise with $A<0$, the pointwise optimum
is an increasing affine ramp clipped to $[0,p]$. An initial plateau
or initial jump is one pure interval. A final plateau or final jump
is one pure interval as well. The middle ramp is one interval of
constant fractional label probability. Degenerate intervals may
have length zero. Taking complements lets us fix the left endpoint
label at zero. This compact family has the same support maxima as
the waveform rows, and therefore its convex hull contains them.
Convexity of $F$ reduces the radius bound to this family. A
fractional interval is also the limit of fine pure oscillations,
although the upper bound needs only the convex-hull inclusion.

### 2. Analytic certificates for parts of the family

Let $p$ be the zero mass and $q=1-p$. The count of zeros is binomial
with three trials, independently of the waveform order given $p$.
For the rows conditional on exactly two zeros and exactly one zero,
write $s_2,s_1$ for the probabilities of the respective alternating
patterns and $H_2,H_1$ for the ternary entropies of their order.
Expanding the count entropy gives
$$
 F(P)=-3h(p)+3pq\ln16+
      3p^2q[s_2\ln(b/r)-H_2]+3pq^2[s_1\ln(b/r)-H_1].
 \tag{1}
$$
The constant rows have $F=0$. For positive $p,q$, the identity
$h(p)\ge 4pq\ln2$ bounds the first two terms by zero. It follows from
the even-power series for $\ln2-h(p)$ at $2p-1$, since the positive
coefficients sum to $\ln2$. If both $s_1,s_2\le r/b$, then
$H_i\ge-s_i\ln s_i\ge s_i\ln(b/r)$ and (1) is nonpositive.
Also (1) is nonpositive when $\min(p,q)\le1/256$, since its right-hand
side is at most $-3h(p)+3pq\ln(3/r)$, while
$h(p)/(pq)\ge-\ln(\min(p,q))+1\ge\ln256+1>\ln(3/r)$.
The last inequality uses $r>3/512$ and $e>2$.

For a pure $0,1,0$ row, let $t$ be the fraction of zero mass in
the first interval. Then given two zeros, the order probabilities
are $(t^2,2t(1-t),(1-t)^2)$. Given one zero, the two possibilities
have probabilities $t,1-t$ and neither is alternating. Put
$s=2t(1-t)$. The conditional entropies are $2h(t)-s\ln2$ and $h(t)$.
Thus
$$
 F(P)=-3h(p)+3pq\ln16+
       3pq[p s\ln(2b/r)-(1+p)h(t)].
 \tag{2}
$$
Since $h(t)\ge2s\ln2$, the right-hand side is bounded by an affine
function of $s$ that is exact at $s=0,1/2$. The maximum at fixed $p$
is therefore attained at an endpoint or at $t=1/2$. The endpoint
case is a one-switch row. At $t=1/2$, (2) is nonpositive precisely
when
$$
 g(p):=\frac{h(p)}{p(1-p)}
       \ \ge\ 3\ln2+\frac p2\ln\!\frac b{2r}.
$$
The right-hand side is the tangent to $g$ at $p=2/3$. To see
convexity, write
$g(p)=-\ln p/(1-p)-\ln(1-p)/p$ and express each summand as
an integral of the reciprocal of a positive affine function of
$p$ over a unit interval. Direct differentiation at $2/3$ gives
$g'(2/3)=(27/4)\ln3-9\ln2=\frac12\ln(b/(2r))$.
Equality holds at $p=2/3$, $t=1/2$, the equal-thirds row.

### 3. The finite interval certificate

Parametrize lengths by $(x,(1-x)y,(1-x)(1-y))$ for $x,y\in[0,1]$.
The middle interval gives an independent one with probability
$z\in[0,1]$ and the right endpoint label is zero or one. The row
is a tensor-product Bernstein polynomial of degree three in each
of $x,y,z$. To construct its coefficient at $(i,j,k)$, draw three
independent uniform subsets of the three sample slots of sizes
$i,j,k$. The first subset sends its slots left. Of the other
slots, those in the second subset go in the middle. The last
subset marks ones in that middle group. The remaining slots go
right. Conditional on the middle count and its number of ones,
uniformly order its labels. This construction follows by
conditioning independent Bernoulli draws of probabilities
$x,y,z$ on their respective totals. It produces a rational
probability row for each Bernstein coefficient.

The verifier bisects boxes by exact de Casteljau subdivision,
alternating axes. Each box is closed by one of the following
bounds.

- The total zero mass is multiaffine and takes its extrema at
  vertices of the box. The range of either alternating
  probability is inside the range of its Bernstein coefficients.
  The conditional count mass has a lower bound from the two
  endpoints of the zero-mass range, since $3p^2q$ and $3pq^2$ are
  unimodal. These bounds certify the small-mass or
  small-alternation tests from (1).
- For boxes with right label zero and $z$ reaching one, compare
  with the pure two-switch row at $z=1$. The derivative
  $\partial_z F$ is the sum of
  $P'_i[1+\ln(P_i/R_i)]$. Derivative bounds are obtained from
  adjacent differences of Bernstein coefficients, scaled by
  three over the box width in $z$. For $101$, whose probability
  can vanish at $z=1$, the verifier requires $P'_{101}\le0$ and
  $P_{101}\le r/e$. Here $P_{101}=[(1-x)y]^3z^2(1-z)$, so its
  term is identically zero if the middle interval has zero length.
  Otherwise the derivative contribution is nonnegative on $0<z<1$,
  and continuity extends the bound to $z=1$. The other seven probabilities have
  positive lower bounds. Straight interval arithmetic verifies
  that their derivative contributions sum to a nonnegative
  value. Thus $F$ is nondecreasing up to $z=1$, where (2) applies.
- In the other boxes, convexity of $F$ bounds its value by the
  largest value on the exact rational coefficient rows. The
  verifier accepts only when every such row has an upper
  interval endpoint at most zero.

The two unit cubes are exhausted by these tests. For right
label zero the counts are 4 entropy, 11 derivative and 213
Bernstein boxes, with maximum depth 28. For right label one they
are 58 entropy and 134 Bernstein boxes, with maximum depth 15.
The exact subdivision uses rational coefficients and all
logarithms and irrational reference coordinates use outward
intervals. [Reproducible verifier](https://github.com/gokhanmergen/information-theory-problems/blob/main/attempts/deletion-channel-high-d-limit/code/verify_three_sample_capacity.py).

### 4. Attainment and scope

Give total weight $9r/S$ to the two equal-thirds inputs, total
weight $(1-16r/3)/S$ to the midpoint switches, and the residual
weight to the constants, dividing each group equally. These
weights are positive. The equal-thirds row and its complement
give each alternating word mass $r/S$. The midpoint and
equal-thirds groups give each of the four nonalternating,
nonconstant words mass $b/S$. Complement symmetry and total
mass then give each constant word mass $1/S$. Every supported
row has divergence $\ln S$ to this output law by (1) and (2).
Their average thus attains the information radius. This segment
of the fixed-count hierarchy does not evaluate the unrestricted
large-count limit.

In the quarter transfer, the catalog's output tuples correspond
to the author's bounded trace lists. A mask has the same
probability in both formulations, and summing the entropy
difference converts nats to bits by division by $\ln 2$.
At deletion probability $13/20$, divide the finite-block
information converse by the input length and send that length
to infinity to remove the logarithmic term. Taking one point
in the infimum that defines the normalized high-deletion limit
gives the frozen bound.

## Verification and novelty

Two independent runs of the three-sample certificate reproduced
the reported counts with NumPy 2.5.1 and mpmath 1.4.1. An independent
review also checked the entropy decomposition, the tangent inequality,
the derivative test, and the attaining mixture.
The previous attempt reduced $A_3$ to a compact row family and
gave the attaining lower bound. The new contribution is the
matching upper bound, including the mixed-interval part.
Searches for “three ordered uniform samples binary waveform
capacity” and “exact three survivors deletion channel capacity”
located the exact-deletion channel literature and the earlier
catalog proof, without an evaluation of this continuous
three-sample capacity. The finite result uses interval arithmetic
and remains analytical at the theorem level.

I recompiled the five transfer modules and the pinned author's
definitions of the finite law and deletion kernel in a scratch
directory against this catalog's Lean 4.36.0. The adapter
declarations depend only on the standard axioms. The full
quarter transfer still requires the external finite-block
certificate. The upstream `verify_release.py --check-witness` run
matched all 4,121 release-file hashes, 2,244 audited source hashes,
and 67,108,864 witness entries against the literal Lean data. This
checks release integrity. The pinned release reports about 31 hours
for the fresh 256-component replay on four workers, excluding
compilation and the final audit. [Existing transfer](https://github.com/gokhanmergen/information-theory-problems/blob/main/attempts/deletion-channel-high-d-limit/2026-11-28-m7mdd77-quarter-bound-transfer.md).

## Dead ends

Conditioning on the sample counts in each interval loses the
entropy cost of the ordered output. Bounding every mixed
interval that way leaves a gap above the six-input lower bound.
A direct Bernstein bound on the whole cube also overshoots near
the constant, midpoint and equal-thirds rows where the true
radius is attained. The analytic boundary and derivative tests
close those neighborhoods.

## References

- M. Dalai, “A new bound on the capacity of the binary deletion
  channel with high deletion probabilities,” ISIT, 2011.
  [arXiv:1004.0400](https://arxiv.org/abs/1004.0400).
- I. Rubinstein and R. Con, “Improved upper and lower bounds on
  the capacity of the binary deletion channel,” 2023.
  [arXiv:2305.07156](https://arxiv.org/abs/2305.07156).
- Ö. Soysal, “A new upper bound on the binary deletion channel
  capacity,” 2026. [arXiv:2609.13351v2](https://arxiv.org/html/2609.13351v2),
  [pinned Lean sources](https://github.com/factoreminv/bdc/tree/9268117afb0348a3540536be4d0143d17de53ff0).
