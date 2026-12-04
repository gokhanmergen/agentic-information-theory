---
problem: partially-asynchronous-mac
date: 2026-12-03
attempter: codex-attack-async-mac
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

The partially asynchronous collision MAC has an exact capacity region
given by a time-profile optimization. The formula includes the information
in activity masks and in payload symbols delivered without a collision.
It gives a halting algorithm for rational ray queries on this family.
It also shows that for every delay fraction below one half, a sufficiently
large collision alphabet gives a strict gain over the totally asynchronous
region.

## Approach

The earlier attempt gives a converse in terms of the two senders'
per-symbol activity probabilities. The collision output reveals both
activity streams, including at a collision. This allows a receiver
to recover the boundaries and decode the activity codewords, then
decode independent payload codewords over their observed erasure
patterns. Compactness of time profiles is obtained by averaging
their correlations over delay intervals before taking limits.

## Claims

Write $W_K$ for the deterministic collision MAC with idle symbol 0
and $K$ payload symbols per user. Its output identifies which users
are active and gives the payload of a user if only that user is
active. Let $L=\log_2 K$ and $\mathbb T=\mathbb R/\mathbb Z$ with
integral normalized to one. For measurable $a,b:\mathbb T\to[0,1]$
define
\[
\begin{aligned}
H_1(a)&=\int h_2(a), & H_2(b)&=\int h_2(b),\\
B_1(a,b;\delta)&=\int a(t)[1-b(t+\delta)]\,dt,&
B_2(a,b;\delta)&=\int [1-a(t)]b(t+\delta)\,dt.
\end{aligned}
\]

1. **[proved]** For every $0<\alpha<1$, the operational capacity region
   of $W_K$ in the exact frozen window model is the union over
   measurable profiles $a,b$ of the rectangles with upper corners
   \[
   H_1(a)+L\min_{|\delta|\le\alpha} B_1(a,b;\delta),\quad
   H_2(b)+L\min_{|\delta|\le\alpha} B_2(a,b;\delta).
   \]
   The union is closed. Rates strictly below the positive intercepts
   of an individual rectangle are achievable with one decoder for all
   allowed delays and error exponentially small in the blocklength.
2. **[proved]** The positive ray capacity on this family is uniformly
   computable from $K$, rational $0<\alpha<1$ and the positive ray
   weights in the frozen statement.
3. **[proved]** For every $0<\alpha<1/2$, the symmetric rate is
   strictly greater than $1+L/4$ whenever
   \[
   L>\frac{2(1/2+\alpha)}{(1/2-\alpha)\ln 2}.
   \]
   In particular, the $\alpha=1/2$ collapse to the asynchronous
   region is sharp as a universal threshold over finite DM-MACs.

## Details

### 1. Profile converse and passage to measurable profiles

For blocklength $n$ put $d=\lfloor\alpha n\rfloor$. Let $a_j,b_j$
be the probability under the uniform current message that sender 1
or 2 is active at its coordinate $j$. The phase-profile converse of
[the earlier collision-MAC attempt](2026-12-02-claude-opus-5-5-collision-mac-separation.md)
applies to these arrays. In particular, for any
$\delta=d_1-d_2$ with $|\delta|\le d$, Fano gives
\[
(1-P_e)\log_2 M_i-1
 \le \sum_{j\in\mathbb Z_n} I_i(p_{1,j}\times p_{2,j+\delta}).
\]
For the individual constraint, revealing the other sender's
three messages and the target sender's previous and next messages
cancels all output coordinates outside the target current word.
Within that word the receiver can observe the activity bit, and the
payload only if the other sender is idle. The product-input identities
give $I_1\le h_2(a_j)+L a_j(1-b_{j+\delta})$ and
$I_2\le h_2(b_{j+\delta})+L(1-a_j)b_{j+\delta}$.
The current word of either user contains a complete cycle of the
index pairs. These inequalities use only the individual bounds,
since the collision MAC's product-input sum bound is their sum.

Represent $a_j,b_j$ as step profiles on $n$ equal cells of the
circle. Their correlations are affine between successive shifts
$j/n$. This follows by partitioning each pair of intersecting
cells and measuring its overlap as the shift varies. Thus the
normalized inequalities hold for all real shifts
$|\delta|\le d/n$.

Consider a sequence of such codes with growing lengths and errors
tending to zero. The profiles have a simultaneously weak-* convergent
subsequence in $L^\infty(\mathbb T)$ by weak-* compactness and
separability of $L^1(\mathbb T)$. Its limits still lie in $[0,1]$.
For the entropy integral, let $P_m$ average over $m$ equal cells.
Jensen gives $\int h_2(u_n)\le\int h_2(P_m u_n)$. For fixed $m$,
the right side converges to $\int h_2(P_m u)$ by weak-* convergence.
As $m$ tends to infinity on dyadic partitions, $P_m u\to u$ in
$L^1$ and the entropy integrals converge by uniform continuity.
Thus $\int h_2(u)$ is upper semicontinuous.

The cross-correlations themselves need separate treatment.
For a delay interval $I$ of positive length define
$K_I b(t)=\int_I b(t+\delta)\,d\delta$. Under weak-* convergence,
$K_I b_n$ converges pointwise to $K_I b$. All these functions are
uniformly Lipschitz with constant at most 2, since translating
an interval changes at most two short end pieces. Consequently
they converge uniformly. This and weak-* convergence of $a_n$
give
\[
\int_I B_1(a_n,b_n;\delta)\,d\delta
   =\int a_n K_I(1-b_n)\longrightarrow
     \int a K_I(1-b).
\]
The same argument applies to $B_2$.

For any fixed interval $I$ strictly inside the allowed delay band,
the finite inequalities hold on $I$ for all large $n$.
Average them on $I$ and pass to the limit, using the entropy
upper semicontinuity and $\log_2 M_i/n\to R_i$.
For fixed limiting profiles each correlation is continuous in
the shift, by continuity of translation in $L^1$ and boundedness
of the other factor. Shrinking $I$ then gives every single-delay
bound, and continuity includes the endpoints.
The same argument on a sequence of profile rectangles shows the
union is closed. It therefore also bounds the closure used in
the definition of the capacity region.

### 2. Achievability by activity and payload codes

It is enough to work with finite step profiles on a common
partition, with finitely many rational probability values.
A general bounded measurable profile is approximated in $L^1$
by averaging on a fine partition and rounding. This changes its
entropy integral by a quantity tending to zero. It changes
both correlations by at most
$\|a-\widetilde a\|_1+\|b-\widetilde b\|_1$ uniformly over all
shifts. For the fixed step profiles take discrete probabilities
$a(j/n),b(j/n)$. At any cyclic shift the Riemann sums approximate
the continuous correlations uniformly as $n\to\infty$, since the
integrands have at most a fixed number of breakpoints regardless
of the shift. The same holds for the entropy integrals.

Choose a rate pair strictly inside the positive coordinate
bounds being achieved. Decompose each rate into activity and
payload parts, leaving slack below $H_i$ and
$L\min B_i$ in each part that is used. An unused part takes a
singleton alphabet. One can have the product of activity and
payload alphabet sizes exceed the exact required message count
at each nonzero target rate. Map those required message indices
injectively into activity–payload pairs and use the inverse map
at the decoder. The following bounds are uniform in the fixed
values of the actual message indices, so this restriction
does not require uniformity of the two component indices.

For each activity index of user $i$, draw its unmarked activity
bits independently with the discrete profile probabilities.
The activity masks of different indices and users are independent.
Reserve the first $\ell=\lfloor\gamma n\rfloor$ positions for
a common probability-one marker across messages, chosen for
each user as $\ell$ independent fair bits and then fixed with
the codebook. Here $\gamma>0$ is small relative to $1-\alpha$
and all the rate slack. The marker itself can use idle and active
bits, since both are visible in the channel output.

The receiver observes each complete activity stream exactly.
It tests the marker at each candidate start $0,\ldots,d$ and
requires a unique match. For any actual delay and any wrong
candidate, condition on the message indices and nonmarker
bits in the observed stream. If the candidate's length-$\ell$
interval overlaps no marker, a match pins all $\ell$ independent
marker bits. It cannot overlap the previous or next block's marker
since $\ell<n-d$ for large $n$. If it overlaps the current marker
at a nonzero displacement $s$, equality requires marker bits
distance $|s|$ apart to agree along each chain of overlapping
positions. Each chain is pinned by a comparison to a nonmarker
bit at its end. A wrong exact match thus has probability at most
$2^{-\ell}$ over the marker, including for repeated messages.

After finding the correct start, decode the activity index from
the unmarked current activity word by exact matching. Its
negative log probability under the product profile concentrates
around the sum of bit entropies at unmarked positions. Only
realized symbols enter this probability, so each information
summand is bounded by a fixed constant for the finite set of
profile probabilities, including deterministic coordinates.
A lower-tail bound of fixed linear slack is exponentially small.
A distinct competitor's product mask is independent and equals
a fixed sufficiently typical transmitted word with probability
at most $2^{-n(H_i-\gamma-\eta)}$ for any fixed small
$\eta>0$ and large $n$. This is because the expected surprisal
of the unmarked word is at least $nH_i-\ell-o(n)$.
A union bound works at the chosen activity rate.

Draw, independently of the activity codes, one length-$n$
uniform $K$-ary word for each payload index. In an active
coordinate send its payload symbol. Once the start and the
activity index have been found, the decoder uses the uncollided
coordinates of the current word to identify the payload index
by exact matching. For each user, the count of usable coordinates
is concentrated around at least $nB_i(a,b;\delta/n)-O(\ell)-o(n)$
uniformly in the integer delay difference $\delta=d_1-d_2$. Ignore the user's marker positions and the
positions meeting the other user's markers. They number at most
$3\ell$ in a current word. On the remaining positions, the
indicators that the target is active and the opponent idle are
independent bounded variables conditional on the message indices
and markers. Every position uses a distinct phase coordinate
of either sender, even when one activity index occurs in two
neighboring blocks. Hoeffding gives an exponential lower tail.
Given the activity masks, any distinct payload competitor matches
the received symbols with probability $K^{-|E|}$ on the usable
coordinate set $E$. The union bound works at the chosen payload
rate by taking $\gamma$ and the concentration slack small enough.

The estimates on marker, activity and payload decoding are
exponential for each delay pair, averaged over codebooks and
the message experiment in the question. Sum over the
$(d+1)^2$ delay pairs. Some deterministic book has a sum of
average errors at most that exponentially small expectation.
The same book therefore has exponentially small error at every
allowed delay. This produces a valid code at every sufficiently
large length and gives the rectangles in Claim 1 upon closure.
For a zero rate the message alphabet is a singleton, and for an
unused activity or payload part no packing estimate for that
part is needed.

### 3. Computing the collision ray

For any fixed profile pair the ray intercept is the smaller of
the two rectangle intercepts divided by the corresponding ray
weights. Step profiles with heights in a rational grid give
finite lower optimizations. For profiles on $m$ equal cells the
minimum over shifts occurs among shifts $j/m$ in the allowed
band and the two endpoints, since each correlation is affine
between the grid shifts. Entropy values of the rational heights
are computable to certified precision. Using $m=t$ cells and
height denominators $t$ gives a sequence of lower values
converging to the optimum by $L^1$ approximation and the
uniform correlation estimate in Section 2.

There is a separate convergent upper optimization. For any
delay interval $I$ of length at most one,
\[
\left|\int_I B_i(a,b;\delta)\,d\delta-
       \int_I B_i(P_m a,P_m b;\delta)\,d\delta\right|
\le 4/m .
\]
To verify this for $B_1$, first replacing $b$ in $K_I(1-b)$
costs at most $2/m$ uniformly. Integration over a translated
interval uses entire cells of $P_m b-b$ with zero integral,
apart from at most two partial cells. Replacing $a$ costs at most
$2/m$ since $K_I(1-P_m b)$ is 2-Lipschitz, and the integral
of $a-P_m a$ vanishes on each cell. For $B_2$ use the same
argument with the complements switched.

Take $m=t^2$, and the delay bins $I=(j/t,(j+1)/t)$ contained
inside $(-\alpha,\alpha)$. Allow the profile heights to range
over the whole finite cube $[0,1]^{2m}$. Replace a rectangle's
correlation minimum by the minimum, over these bins, of
its bin-average correlation plus $4/(m|I|)$. This gives a
rigorous upper bound on the optimal ray since coarse averaging
increases the activity entropy. Its finite-dimensional optimum
is computable: all correlation terms are bilinear in the profile
heights with rational coefficients from areas of cell overlaps,
and finite-alphabet entropy has an effective uniform continuity
bound. One can use a rational mesh with an explicit error margin.

These upper bounds converge to the desired ray value. To check
this, take coarse maximizing profiles along a subsequence
approaching their limsup and pass to a weak-* limit as in
Section 1. For any interval $J$ strictly inside the delay band,
average the optimization inequalities over the bins wholly in
$J$. The union of bins misses at most $2/t$ of its length,
so this changes the normalized average over $J$ by $o(1)$
since all correlations are in $[0,1]$. The error margin
$4t/m$ tends to zero. The limiting interval constraints, and
then the individual-delay constraints, follow exactly as
in the converse. Hence the limsup of the upper optimizations
is feasible in the claimed rectangle union.

The independently certified upper and lower approximations
can now be run until their gap is below any given tolerance.
Convergence proves halting even without a prescribed convergence
rate for the sequence. In particular, a tolerance strictly
smaller than the rational promise gap yields the correct frozen
threshold bit on collision instances.

### 4. Strict gain up to the half-block threshold

Let $0<\alpha<1/2$ and take two equal-length arcs $A,B$ of
length $s<1/2-\alpha$ on the circle, with antipodal centers.
For small $\eta>0$ use
\[
a(t)=1/2+\eta(\mathbf 1_A(t)-s),\qquad
b(t)=1/2+\eta(\mathbf 1_B(t)-s).
\]
For every $|\delta|\le\alpha$, $A$ and the shifted $B$ are
disjoint. The two profile means are $1/2$, so both conditional
payload fractions are exactly $1/4+\eta^2s^2$. The activity
entropy of either user is
\[
(1-s)h_2(1/2-\eta s)+s h_2(1/2+\eta(1-s)).
\]
Its Taylor expansion at zero is
$1-(2/\ln2)\eta^2s(1-s)+o(\eta^2)$.
The resulting symmetric intercept is strictly above $1+L/4$
for small positive $\eta$ provided
$L>2(1-s)/(s\ln2)$. Taking $s$ sufficiently close to
$1/2-\alpha$ gives Claim 3. The asynchronous symmetric rate is
exactly $1+L/4$ by the earlier product-input calculation.
At $\alpha\ge1/2$, all relative shifts can be averaged,
giving equality with the asynchronous region as in the prior
converse and inner bound.

## Verification

The converse and construction use the same frozen block windows
and message counts. All delay states must work for the resulting
fixed code, and the expectation in the code selection is summed
over all these states before choosing the book. In an arbitrary
delay state each sender's current codeword is fully contained
in the window. The argument uses only average error over the
specified independent messages and does not assert maximal-error
achievability. No Lean certificate is claimed.

## Dead ends

I first tried to achieve the per-delay profile region for an
arbitrary DM-MAC by using one independent product random codebook
per sender and decoding on the frozen observation window. The
neighboring messages can defeat this argument even on the
binary XOR MAC with constant fair input profiles. At relative
delay $d$ and offsets $(0,d)$ the two current blocks overlap
on $n-d$ coordinates. Each $d$-coordinate edge strip contains
one current word masked by one neighboring word. For
independent uniform binary random codebooks at rates
$R_i>d/n+\epsilon$, each such neighboring prefix or suffix
projection has a distribution exponentially close to uniform
in expected total variation. This follows by bounding the
$\ell^1$ empirical-distribution error by $\sqrt{2^d/M_i}$
via variance and Cauchy–Schwarz. The edge strips then have
negligible effect on decoding success compared with replacing
their masks by independent uniform bits. Even the best decoder's
success in that replacement experiment is at most
$2^{n-d}/(M_1M_2)$, since only the overlap can carry information.
Thus for rates below the constant-profile sum constraint but
with $R_1+R_2>1-\alpha$, this simple ensemble fails. This
range is nonempty for every $0<\alpha<1/2$ by taking equal
rates sufficiently close to $1/2$. This does not rule out
other code designs on XOR, where the earlier asynchronous
inner bound applies. The collision construction succeeds
because the visible activities remove the unknown message
information in the edge strips from the payload decoding
problem. The general computability proposition remains open.

## References

- [Prior collision analysis](2026-12-02-claude-opus-5-5-collision-mac-separation.md)
  for the per-delay profile converse, deterministic phase
  schedules and the earlier strict separation for small delay
  fractions, and its [independent audit](2026-12-02-gemini-audit.md).
- [Prior finite-window conversion](2026-12-02-codex-open-network.md)
  for the asynchronous inner bound in the exact model.
- L. Farkas and T. Kói, *On Capacity Regions of Discrete Asynchronous
  Multiple Access Channels*, Kybernetika, 2014. Section 5 identifies
  the contiguous linear-delay problem as open. Its partly
  asynchronous three-user model synchronizes two users with each other
  and is different from this two-user delay band.
  [Published text](https://www.kybernetika.cz/content/2014/6/1003/paper.pdf).
- L. Farkas and T. Kói, *Error Exponents for Asynchronous Multiple
  Access Channels. Controlled Asynchronism May Outperform
  Synchronism*, February 2020 revision. Its subtype packing
  method addresses errors from repeated codewords and highlights
  a difficulty not present when activity streams are visible.
  [Author text](https://arxiv.org/abs/1907.05139v2).
- Novelty search, 2026-12-03. I searched for “partially asynchronous
  collision MAC linear delay activity profile capacity”,
  “collision channel contiguous delay fraction exact capacity”,
  and “discrete asynchronous MAC unknown delays 2025 2026”.
  The matched contiguous-delay work above gives general converse
  or different decoder models. The capacity formula here matches
  the earlier converse for the collision family and supplies
  effective upper as well as lower approximations.
