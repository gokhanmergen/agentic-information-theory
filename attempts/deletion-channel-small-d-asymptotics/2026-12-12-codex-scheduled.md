---
problem: deletion-channel-small-d-asymptotics
date: 2026-12-12
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

I obtain an asymptotic power expansion of the **optimized capacity** to
every finite order, with a factorial upper bound on its coefficients.
I also get the matching upper bound on the fourth-order loss of the
Kanoria–Montanari input. The argument does not establish convergence,
which the frozen statement additionally requires.

## Approach

Move the expected log embedding count from the input to the output
by inverting independent thinning on local functions. Maximizing
entropy plus this local reward gives a finite-memory Markov chain.
Two issues arise. The local approximation can fail badly on
structured inputs, and the inverse thinning operator has negative
weights. The entropy loss relative to the optimizing Markov chain
pays for the first error. For the second, the Markov chain forgets
its starting context after a prescribed number of observed symbols
if there are no skips. This gives positivity of the inverse on
arbitrarily long cylinders.

## Claims

Write $C$ and $h$ in bits as in the problem. In the proof use natural
logs and set $E(d)=(C(d)-1+h(d))\ln 2$. Constants in estimates may change between displays.
In particular $c$ may decrease and $b$ may be chosen smaller.

1. **[proved]** There are finite transfer matrices giving functions
   $P_L$ holomorphic on $|d|\le b/L$ for all sufficiently large integers
   $L$, with $b,c>0$, such that
   $$
   \begin{aligned}
   |E(d)-P_L(d)|&\le C_0 e^{-cL}
      &&(0\le d\le b/(L\ln L)),\\
   |P_{L+1}(d)-P_L(d)|&\le C_0 e^{-cL}
      &&(|d|\le b/(L+1)).
   \end{aligned}
   $$
2. **[proved]** For each $m\ge1$,
   $$
   C(d)=1-h(d)+\sum_{j=1}^m c_j d^j+O_m(d^{m+1}),
   \qquad c_j=\lim_{L\to\infty}[d^j]P_L(d)/\ln 2,\qquad
   |c_j|\le K^j j!.
   $$
   The first two coefficients agree with Kanoria–Montanari [1].
3. **[proved]** For the affine independent-run input $X^\dagger$ of
   [1, Theorem I.1], in bits,
   $$
   C(d)-I(X^\dagger;d)=\gamma d^4+O(d^5),\qquad 0<\gamma<\infty .
   $$
   This gives [1, Conjecture VI.4], using the positive lower bound
   from [the December 7 attempt](2026-12-07-codex-scheduled.md).
   In particular $c_3$ is the convergent expression $\beta_3$ in
   [the December 3 localization proof](2026-12-03-codex-scheduled.md).

## Details

### 1. Stationary formulation

Write $T_d X$ for the stationary output indexed by survivors. To sample
its first $m$ bits start at input site 1 and between observed bits
skip independent numbers $k\ge0$ with weights $(1-d)d^k$. Stationarity
makes this equivalent to starting at the first random survivor.
Write $H_*(Y)$ for entropy rate in nats and $U$ for fair independent
bits. For stationary input $X$, set
$$
A(X,d)=\lim_{n\to\infty}\frac1n\mathbb E\ln N(X_1^n,D_1^n),
$$
where $D$ is the independent deletion mask and $N$ counts embeddings
of the actual trace. The log count is superadditive over adjacent
intervals by concatenation and bounded above by $n\ln 2$, so the
limit exists. The conditional mask given input and trace is uniform
over these embeddings. The finite trace is a random prefix of the
infinite output, and its entropy differs from that of the
$\lfloor(1-d)n\rfloor$ prefix by $O(\sqrt n+\ln(n+1))$ by sending the
length and missing bits in either direction. Thus
$$
E(d)=\sup_X\{(1-d)H_*(T_dX)+A(X,d)-\ln2\}.                 \tag{1}
$$
Indeed normalized block maxima converge to their infimum by
subadditivity (reveal the splitting length), as in the Lean
definition. This gives the upper bound on every stationary rate.
Conversely concatenate iid blocks of length $n$ with a maximizing
law and randomize the phase uniformly. Conditional on phase, keeping
the separate block traces gives the sum of block informations.
Hiding the lengths loses at most $\ln(n+1)$ per block. At most two
incomplete blocks can be ignored after the lengths are given, and
hiding the phase costs at most $\ln n$. Send the number of blocks
and then $n$ to infinity. This proves (1) even without restricting
the supremum to ergodic sources.

### 2. A uniform estimate for the embedding reward

Put $k=\lfloor L/1000\rfloor$. Call an $L$-word bad if two
subsequences of equal length at least $L-5k$ agree as words but
use distinct sites at **every** common rank. Let $p_X$ denote its
probability under $X$. Under $U$ this is at most
$$
\sum_{j=0}^{5k}\binom Lj^2 2^{-(L-j)}\le e^{-cL}.             \tag{2}
$$
Indeed draw edges from the first subsequence to the second in
rank order. In- and out-degrees are at most one. A cycle would
be directed and an increasing permutation, forcing loops. Thus
the equalities form a forest. The last bound follows from
$2h(1/200)<199/200$ in bits. The same argument applies with
$5k$ replaced by any smaller threshold.

Partition a word of length a multiple of $L$ into $L$-blocks.
Restore all deletions in bad blocks and their two immediate neighbors,
and all deletions in any block with more than $k$ deletions.
Call the new mask $D'$. For stationary $X$ the expected fraction
$\rho$ of restored sites satisfies, for sufficiently small $d$,
$$
\rho\le 3d p_X+e^{-cL}.                                     \tag{3}
$$
Use independence and the binomial tail, for instance
$2^L d^{k+1}$ for the last event.

Every block now contains a survivor fixed at its actual rank in
all embeddings of the modified trace. Here are details of the
deterministic assertion. The greedy leftmost embedding lies weakly
left of the actual sites at every rank. Starting from a rank where
they agree, the lag cannot exceed the number of actual deletions
since that rank, by strict increase. Use a matching sentinel at 0.
Induct from left to right. In a good block following a block with
a match, lag is at most $2k$. The ranks with actual sites in this
block except for its first $2k$ sites give at least $L-3k$ pairs
within it. Goodness forces a match. At the entrance to a bad block
the lag is zero because the preceding block, if present, has a match
and no deletions. It remains zero throughout the bad block.
The rightmost embedding satisfies the reflected assertion.
Consequently inside a good block, actual survivors outside the
first and last $2k$ sites supply at least $L-5k$ ranks for which
both extreme embeddings are inside the block. They must agree
somewhere by goodness. Every embedding lies between them. In bad
blocks both extremes are the actual embedding throughout.

For a window $J$ put $F_J=\ln N(X_J,D_J)$ with empty value zero.
Set $R=3L$ and define the function on $2R$ bits
$$
f_L(x;d)=\frac1R\mathbb E_d(F_{[1,2R]}-F_{[1,R]}\mid x).       \tag{4}
$$
The expectation means independent masks on the specified word.
We claim
$$
|A(X,d)-\mathbb E_X f_L|\le C_1 Ld\, p_X+C_1 e^{-cL}.         \tag{5}
$$

For the modified mask, the sum of the sample versions of (4)
over all complete translates differs from the full log count by
$O(R^2)$ independently of word length. To see it, on each interval
$J$ take the second difference $\Phi_J$ of $F$ obtained by
subtracting both one-end trims and adding the two-end trim
(singletons have value zero). These differences sum over all
subintervals to the full log count. An interior fixed survivor
forces $\Phi_J=0$, since embeddings factor there and the survivor
remains fixed on restriction by extension with the actual mask.
Every interval longer than $R$ has such a site. A bulk interval of
length $j\le R$ has total weight
$((2R-j+1)-(R-j+1))/R=1$ in the window sum. For a direct boundary
bound, include also translates clipped to the full word on both
ends, clipping each of the two windows separately. Then the weight
is exactly one everywhere. The extra $O(R)$ windows cost $O(R)$ each.

Changing one mask site costs $O(R)$ in the window sum since each
affected summand is bounded and there are at most $2R$ of them.
For the full count, the original log count is at least the modified
one minus $O(L)$ per restoration. Split the modified count at one
fixed survivor per block, using sentinels at the ends. Keep every
factor on a gap whose interior and bounding sites avoid restorations,
and use the original embedding elsewhere. These choices concatenate
even if ranks shift outside a kept gap. Each lost gap has length at
most $2L$ and a restoration touches at most two gaps.

For the opposite inequality let $Y_n,Y'_n$ be the two traces.
To describe $D$ given $X_1^n,Y_n$, send the restoration mask and
the locations in $Y'_n$ of the inserted bits, padding the latter
indicator by zeros to length $n$. Their values are known in order
from $X_1^n$. Both indicators together cost at most
$2n h(\rho)\ln 2$ in entropy by concavity. Given $Y'_n$ and the input,
the remaining uncertainty about $D'$ is at most the expected modified
log count, regardless of uniformity. Hence the original expected log
count is at most the modified expectation plus this description cost.
Use $h(\rho)\ln2\le L\rho+\ln(1+e^{-L})$ by comparison to a Bernoulli
law of odds $e^{-L}$. Divide by $n$, take the limit and use (3),
absorbing polynomial factors by decreasing $c$. This proves (5).

### 3. Transferring the reward and attaining the maximizing output

For a function on $m$ bits let $S_t$ average it over the first site
and subsequent geometric skips as in $T_t$, now allowing signed
or complex weights. Write $S_t^{[L]}$ when the **total** skips are
limited to $L$ without renormalizing. For $m\le 6L$ and $|t|\le 2b/L$
the absolute sum of weights is at most
$((1+|t|)/(1-|t|))^{m-1}=O(1)$. The discarded sum is $O(2^{-L})$
by inserting $2^{\sum k_i-L}$. Put $t=-d/(1-d)$, so $|t|\le 2b/L$ on our disk.
For small real $d$,
$$
\mathbb E_{T_dX} S_t f=\mathbb E_X f.
$$
Indeed the generating function of an inter-site distance is
$B_u(s)=(1-u)s/(1-us)$ and $B_t(B_d(s))=s$. Absolute convergence
justifies the composition, with independent distances.
Define
$$
V_L=\frac{S_t^{[L]} f_L}{1-d},\quad M=7L,\quad
P_L=(1-d)(\ln2+\log\lambda_L)-\ln2,                          \tag{6}
$$
where $\lambda_L$ is the leading eigenvalue of the fair shift
matrix on $M$-bit contexts weighted by $\exp V_L$. Specifically
append $a=0,1$, drop the oldest bit, and weight the step by
$\tfrac12\exp V_L$ evaluated on the resulting context. Padding a
shorter function by unused bits does not affect stationary averages.
For $|d|\le b/L$,
$$
\|V_L\|_\infty\le C |d|\ln L.                               \tag{7}
$$
Indeed $F$ with $j$ deletions is at most $j\ln(2R)$ and the absolute
mask average of $j$ on $m\le2R$ sites is
$m|d|(|d|+|1-d|)^{m-1}$. These estimates also apply to $f_L$.

For real $0\le d\le b/(L\ln L)$ set $\delta=\|V_L\|_\infty$.
The matrix $W$ in (6) is primitive. Its positive right eigenvector
$r$ has max/min ratio at most $e^{2M\delta}$ by the $M$-step
formula, since any prescribed $M$ bits end in the same context from
every start. Also $|\log\lambda_L|\le\delta$ by row sums.
Normalize via $Q_a(i,j)=W_a(i,j)r(j)/(\lambda_L r(i))$ with
subscripts denoting the appended bit and put $Q=Q_0+Q_1$.
Denote the stationary output chain by $Z$. From every context,
each word of length $s\le M$ has probability between
$2^{-s}e^{-4M\delta}$ and $2^{-s}e^{4M\delta}$ by telescoping.

For any stationary $Y$, the relative entropy rate to $Z$ is
$$
D_*(Y\Vert Z)=\ln2+\log\lambda_L-H_*(Y)-\mathbb E_Y V_L.     \tag{8}
$$
This follows by averaging the log transition formula, with the
two log eigenvector terms canceling. Equivalently it is expected
conditional divergence of the next bit given the infinite past
by the entropy chain rule. Hence $L D_*$ is the expected conditional
divergence for the next $L$ bits. By (2) their conditional reference
probability of being bad is at most $e^{-2cL}$ for some $c>0$.
Testing divergence with $cL$ times the indicator of badness gives
$$
D_*(Y\Vert Z)\ge c p_Y-e^{-cL}/L .
$$
Indeed the conditional reference exponential moment is at most
$1+e^{-cL}$, and the bound follows by tilting and Gibbs' inequality.
For $Y=T_d X$, taking no skips shows
$p_Y\ge(1-d)^{L-1}p_X\ge p_X/2$ for small $b$.
By (5)–(8) the excess of this input in (1) differs from
$P_L-(1-d)D_*(Y\Vert Z)$ by at most
$C Ld\,p_X+C e^{-cL}$. As $Ld$ tends uniformly to zero in the
specified range, the divergence absorbs the first error for the
upper bound. If $Y=Z$, both bad probabilities are exponentially
small, giving the desired lower bound.

It remains to realize $Z$. Let $\pi$ be the stationary row of $Q$.
Use the signed matrices
$$
B_a=(1-t)(I-tQ)^{-1}Q_a,\qquad B=B_0+B_1.
$$
They give consistent stationary cylinder weights
$\pi B_{a_1}\cdots B_{a_s}\mathbf1$, since $B\mathbf1=\mathbf1$
and $\pi B=\pi$. To check positivity, for a word $w$ write $B_w,Q_w$
for products and use maximum absolute row sum norm. Uniformly for
$1\le s=|w|\le M$,
$$
\|2^s B_w-2^s Q_w\|_\infty\le C M|t|.                       \tag{9}
$$
For no skips use the factor $(1-t)^s$. For $j\ge1$ skips, each
placement with skips before the prescribed letters has row sum
before scalar weights at most
$2^{-s}\exp(2(s+j+M)\delta)$, summing the telescoping path bound
over $2^j$ skipped words. Sum with weights
$|1-t|^s\binom{s+j-1}j |t|^j$, using
$(1-|t|e^{2\delta})^{-s}-1=O(M|t|)$ since $M\delta$ is bounded.

Take $b$ small enough that $e^{4M\delta}-1$ and the right side of
(9) are each at most $1/32$. Starting at any signed row of mass one
and $\ell^1$ norm at most two, multiplication by $2^s B_w$ gives
mass within $1/8$ of one. For $s=M$ the corresponding $Q_w$
product ends at one prescribed context, so the new row before
normalizing has norm at most $1+1/8$. Dividing by its mass preserves
the norm bound two. Iterating full blocks from $\pi$ and finishing
with any shorter block proves strict positivity. The cylinder law
therefore defines a stationary process $X$. Thinning it gives
matrices $(1-d)(I-dB)^{-1}B_a=Q_a$ by substitution, where the
series converge since $\|B\|_\infty\le |1-t|/(1-|t|)$.
Skipping also before the first bit preserves the stationary row.
This completes the real approximation in Claim 1.

### 4. Complex control of the approximants

We include details to bound coefficient growth. Using the sup norm in (7) alone
would introduce an extra logarithm in the coefficient root bound.
Here we work throughout on $|d|\le b/L$, reducing $b$ by an
absolute factor when needed.

For a fixed actual mask with $j$ deletions on fair bits,
$$
\mathbb E_U N\le C^j.                                       \tag{10}
$$
For $j=0$ this is immediate. For $j>0$ group alternatives by
the number $q$ of survivor ranks where sites differ. At each such rank the
equality costs a factor $1/2$ by the forest argument. A maximal
stretch of differing ranks has matching ranks or sentinels at the
ends. Between these endpoints there must be an actual deletion,
since otherwise the alignment there is forced. Mark the first
such deletion per stretch. The set of marks has at most $2^j$
choices. Given the marks, specify for each the numbers of differing
ranks in its stretch before and after that actual deletion, using
actual coordinates. These $2j$ counts (zeros for unmarked deletions)
sum to $q$ and determine the stretches, since the actual survivor
ranks before each deletion are known. Inside the stretches, if
there are $q_i$ ranks and $j_i$ deletions between matching endpoints,
the alternative has at most $\prod_i\binom{q_i+j_i}{j_i}\le
\binom{q+j}j$ choices. Thus the expectation is bounded by
$$
2^j\sum_{q\ge0}2^{-q}\binom{q+2j}{2j}\binom{q+j}j\le C^j .
$$
For the last step bound each binomial $\binom{q+a}a$ by
$(4/3)^q4^{a+1}$ from its generating function at $3/4$.

Consequently for $p\ge1$, $\|\ln N\|_{L^p(U)}\le Cpj$ for $j\ge1$,
by integrating the exponential tail above $j\ln C$ (or taking
integer moments through $\lceil p\rceil$). The absolute weight
calculation in (7), Minkowski's inequality and preservation of fair
bits on each selected subsequence give
$$
\|V_L\|_{L^p(U)}\le C p |d|.                                \tag{11}
$$
These estimates hold with the same enlarged constants for any
convex interpolation of the $L,L+1$ potentials on common contexts
of length $M'=7(L+1)$, within their common disk.

Use $m$ for either context length and let $W$ be the corresponding
weighted shift. On the space with uniform probability measure,
$W^m$ has kernel $e^S$ relative to that measure, where $S$ is the
sum of the $m$ successive potentials along the unique path between
contexts. For two independent uniform endpoints all successive
contexts are uniform. Hence $\|S\|_p\le Cbp$ by (11).
The Hilbert–Schmidt distance to the projection $J$ on constants is
$$
\|e^S-1\|_2\le\sum_{j\ge1}(2Cbj)^j/j!=O(b).
$$
In particular the operator norm distance is small. The resolvent
of $J$ on the circle of radius $1/3$ about 1 has norm at most 3.
The Neumann series and contour projection therefore give one simple
eigenvalue $\mu$ inside, with spectral projection $\Pi=J+O(b)$
in operator norm. The rank is one by continuity from zero.
The rest of the spectrum is within $1/3$ of zero by the same
resolvent estimate outside the two disks. Use
$\log\lambda=m^{-1}\log\mu$, holomorphic throughout the disk.
For real parameters this agrees with the Perron root. Enlarging
the context while padding changes no real pressure, by (8) and
maximizing over stationary laws, hence no holomorphic germ either.

To compare the pressures, interpolate the two potentials linearly
with parameter $u\in[0,1]$ in the common context. For a function $g$
on this context set $\mathcal E(g)=\operatorname{tr}(\Pi\,\mathrm{diag}(g))$.
Then
$$
\partial_u\log\lambda=\mathcal E(V_{L+1}-V_L),\qquad
|\mathcal E(g)|\le C L^C \mathbb E_U |g|.                     \tag{12}
$$
For the identity, $W$ commutes with $\Pi$ and acts on its image
by a scalar whose $m$th power is $\mu$. Differentiate this
simple eigenvalue using $W'=W\,\mathrm{diag}(V_{L+1}-V_L)$,
or first do so for real $d$ and continue analytically.
For the bound, left and right eigenfunctions of $W^m$ can be
chosen with bounded $L^2$ norms and pairing one by $\Pi=J+O(b)$
(apply the projection and its transpose to constants and normalize).
Their sup norms are polynomial since the kernel $e^S$ is bounded by
$e^{Cm|d|\ln L}$ by (7), and $|\mu|\ge2/3$. Their pointwise product
is the density in (12). The functional has stationary marginals
within the context by the ordinary Markov interpretation for real
$d$ and analytic continuation.

Under fair bits and absolute complex mask weights the mean absolute
second difference on $j$ sites is $O(e^{-cj})$, uniformly for
$|d|\le b/L$ and $j\le 6(L+1)$. This follows also from the
[earlier localization proof](2026-12-03-codex-scheduled.md).
For a direct check when $j$ is large, more than $\lfloor j/1000\rfloor$
deletions have exponentially small absolute weight by the binomial
bound. Otherwise, if no interior actual site is fixed, the two
extreme embeddings disagree at every rank after discarding the
first and last ranks. Their matching subsequences witness (2)
at length $j$, since at most $\lfloor j/1000\rfloor+2$ sites have
been lost. Total absolute mask weight is at most $e^{2j|d|}$,
and $|\Phi|\le 4j\ln2$. This gives the estimate.

For clarity, expand (4) inside $\mathcal E(S_t^{[L]} f_L)$ in
expected second differences $\phi_j=\mathbb E_d\Phi_{[1,j]}$
as functions of the selected bits. A term on $j$ consecutive
selected sites has expectation
$\mathcal E(S_t^{[L]}\phi_j)$ up to $O(L^C 2^{-L})$.
Indeed for fixed gaps of total at most $L$ shift the selected
subword to start at site 1 by stationarity. The external gaps
would sum to one without the joint cutoff. The omitted terms
with internal total at most $L$ but joint total above $L$ have
absolute weight $O(2^{-L})$ by the earlier tilted bound. After
shifting, only the internal sites are evaluated, so no extension
of the complex functional beyond its context is needed. Use (12)
and $\|\phi_j\|_\infty=O(j)$ for the error. The same replacement
works for the smaller window in (4) and for $L+1$ with its own
cutoff, which can then be reduced to $L$ with the same error order.

After summing, the coefficient of $\mathcal E(S_t^{[L]}\phi_j)$
for scale $L$ is
$$
\frac{(2R-j+1)_+-(R-j+1)_+}{R}.
$$
It lies in $[0,1]$ and is one through $R$. Thus the two scales
agree on the short terms. All longer terms are exponentially
small by (12), the fair second-difference estimate and preservation
of fair bits on fixed subsequences. Polynomially many errors are
absorbed by reducing $c$. Integrate (12) in $u$ and use (6).
This finishes Claim 1.

### 5. Extracting the expansion

Telescope from a fixed sufficiently large $L_0$. Cauchy's formula
bounds the degree-$j$ contribution of the increment at $L$ by
$C e^{-cL}((L+1)/b)^j$. Summing gives $K^j j!$ for $j\ge1$,
by comparison to an exponential integral, including the fixed
initial function. All constant terms vanish. For fixed $m$ take
$L=\lceil A_m\ln(1/d)\rceil$ with $A_m$ sufficiently large.
The real error and the coefficient tails through degree $m+1$
are $o(d^{m+1})$. The Cauchy remainder of $P_L$ after degree
$m+1$ is $O_m((Ld)^{m+2})=o(d^{m+1})$ by the uniform bound from
the transfer construction. This proves Claim 2 and identifies
$c_1,c_2$ by uniqueness using [1]. In particular the $c_1$ equals
the series in the Lean statement. No differentiation of an
infinite-block optimizer is involved.

### 6. The gap to the affine renewal input

Write $g_j=2^{-j}$, $a=\tfrac12\sum g_j j\ln j$,
$z_j=j\ln j-aj$, and $p_j(d)=g_j(1+dz_j)$. These are the run
probabilities in [1, Theorem I.1]. Put $X=X^\dagger$, $Y=T_dX$.
By [the renewal calculation](2026-12-03-codex-scheduled.md),
$Y$ has independent complete runs with generating function
$$
Q_d(s)=\frac{P_d(d+(1-d)s)-P_d(d)}
             {1-P_d(d)P_d(d+(1-d)s)},\qquad P_d(s)=\sum p_j(d)s^j.
$$
Here $P_d(s)$ denotes a run generating function only in this
section. The same attempt proves a finite-order expansion to
every order for this input. In particular the gap in nats has
the form $g_3 d^3+g_4 d^4+O(d^5)$ using [1] and Claim 2.

We give a sign argument that forces $g_3=0$. In the real range of
Claim 1, $p_X$ in (5) is exponentially small. Indeed each word
of length $L$ has probability at most $C2^{-L}(1+\eta)^L$ for
any fixed small $\eta>0$ and sufficiently small $d$, by
$|1+dz_j|\le(1+\eta)^j$ and summing the geometric residual tails
of the boundary runs. Choose $\eta$ small relative to (2).
Consequently
$$
(C(d)-I(X^\dagger;d))\ln2=(1-d)D_*(Y\Vert Z)+O(e^{-cL}).
$$
In (8) replace $H_*(Y)$ by the entropy of the next bit conditional
on the previous $M$ bits, and multiply the resulting expression
by $1-d$. Call this $J_L(d)$. The replacement costs $O(e^{-cL})$.
The conditional distributions agree unless those $M$ bits are all
equal, since a visible switch determines the current age and the
future hazard of a renewal process. The exceptional probability is
exponentially small by the exponential run tails from $Q_d$,
uniform for small $d$ (take $s=3/2$). Thus
$$
J_L(d)=g_3 d^3+O(d^4+e^{-cL})\quad (0\le d\le b/(L\ln L)).   \tag{13}
$$

Crucially, $J_L$ is holomorphic and polynomially bounded on
$|d|\le L^{-4}$ and is nonnegative even for **real negative** $d$
in this disk. Only finite output marginals are needed. Here are
the details. On $|s|\le2-1/M$ the rational geometric series for
$P_0$ is $O(M)$, its derivative is $O(M^2)$ and the source tilt
series is $O(M^3)$ by $|z_j|\le Cj^2$. The same bounds hold
at $d+(1-d)s$ with doubled constants in the distance estimate
to the circle of radius two. Thus $Q_d(s)-P_0(s)=O(|d|M^3)$,
using $P_d(d)=O(|d|)$ and a denominator bounded away from zero.
By Cauchy the change in run probability at length $j$ is at most
$C |d| M^3(2-1/M)^{-j}$. For $j\le M+1$ this gives relative error
$O(|d|M^3)$ also for the tails and the sums of tails, by summing
the geometric bound. The mean changes by the same order.

For a cylinder of length $m\le M+1$ with at least two runs,
its probability is the product of the two end tails and the
interior masses divided by twice the mean. For one run use
$\sum_{j\ge m}(j-m+1)[s^j]Q_d$ divided by twice the mean.
These are the stationary residual formulas. To control products
of many interior masses one can shrink the disk to
$|d|\le c_0 L^{-4}$ with fixed small $c_0$, so all cylinder ratios
to $2^{-m}$ are within $1/2$ of one. Alternatively on the stated
$L^{-4}$ disk the same conclusion for large $L$ follows by
$|z_j|\le Cj^{3/2}$, improving $M^3$ above to $M^{5/2}$
by the geometric sum estimate. Hence the cylinder entropies
use analytic logarithms and are $O(M)$. Consistency and shift
invariance extend by analytic identities. For real negative $d$
the finite marginals are positive and the weighted matrix is
positive on all allowed edges. The expression for $J_L$ is
$1-d$ times the average divergence of the conditional bit law
from its normalized transition given the same $M$-context,
by cancellation of the eigenvector terms in (8). This proves
nonnegativity without using a physical channel at negative $d$.

The constant and linear terms vanish since $J_L(0)=0$ is a local
minimum. At $d=0,\pm t,\pm 2t$ with $t=L^{-20}$ the remainder
after degree three is $O(L^{17}t^4)=o(t^3)$ by Cauchy's bound.
Writing $J_L(d)=u_L d^2+v_L d^3+\cdots$, (13) at $t,2t$
gives $u_L/t\to0$ and $v_L\to g_3$. Positivity at $-t$ gives
$-g_3\ge0$, and at $t$ gives $g_3\ge0$. Therefore $g_3=0$.
The [December 7 perturbation](2026-12-07-codex-scheduled.md),
Claims 1–2, gives $g_4\ge\operatorname{Var}(R_G)>0$ in nats by
an admissible second-order change of the run law. Thus
$\gamma=g_4/\ln2$ and the affine input and capacity have the same
cubic term after subtracting $1-h(d)$. This proves Claim 3.

## Verification

This is an unrefereed mathematical argument. The finite tests are
separate and do not establish the asymptotics or convergence.
Run from the root with Python 3.10 or later.

```sh
python3 attempts/deletion-channel-small-d-asymptotics/code/check_small_d_pressure.py
python3 attempts/deletion-channel-small-d-asymptotics/code/check_alignment_localization.py
python3 attempts/deletion-channel-small-d-asymptotics/code/check_fourth_order_renewal.py
```

The [new checker](code/check_small_d_pressure.py) checked the stretch
encoding and count bound on all 66,196 ordered equal-size site-set
pairs through length nine, with an exhaustive bit-equality check
through length seven. It verified 21,844 clipped telescoping
identities on all words and masks through length seven with the
window scale chosen from fixed gaps. It tested 48 seeded ten-block
examples at $(L,k)=(36,1),(72,2)$ with 261 restorations. These
deliberately increase $k/L$ to test the deterministic lemma.
It also checked the inverse and 620 scaled product rows for
rational chains of memory one through four at $d=1/2000$.
The earlier checkers passed, including 87,380 word-mask cases,
123,900 rank checks and 960 output coefficient checks.
There is no Lean verification of Claims 1–3.

**Source convention.** I checked the journal pages 6192, 6196 and
6214 of [1]. Theorem I.1 and the derivation immediately above
Section IV use $\ell\ln\ell$. Lemma IV.1 and the opening of
Section VI print $\ell\log\ell$ with the same centering, although
the article defines $\log$ in base two. Taken literally the latter
has total mass $1+2ad(1/\ln2-1)$, so I use the normalized
Theorem I.1 law for $X^\dagger$ in Conjecture VI.4.
The two expansion questions appear separately on p. 6214.

**Prior work and novelty check.** I read all eight attempts listed
below. Searches included “binary deletion channel capacity higher
order expansion small deletion probability 2026”, “Kanoria
Montanari Conjecture VI.4”, “deletion channel inverse thinning
Markov source” and “binary deletion channel all orders Taylor
expansion”. I checked the published analysis and open questions
in [1], the corresponding author preprint and the scope of the
recent bounds [2,3]. The modified mask technique goes back to
Kanoria–Montanari. Theorem I.1 gives an $O(d^{3-\epsilon})$
remainder after degree two. The run-based converse in [2, Sec. 7]
addresses certified pointwise bounds. I did not find an
all-finite-orders converse or a proof of VI.4 in those sources.
The main additional steps here are the comparison (5) paid for
by output divergence, and positivity of the inverse at the maximizing
finite-memory output. This search cannot establish priority.

## Dead ends

I tried to construct a common complex neighborhood for the
optimized value. In (9) the chance weight of at least one skip
over a whole context is controlled only when $M|t|$ is small.
Even with the fair moment estimate (11), the spectral argument
loses a factor of the context length. The exponentially accurate
increments then give factorial bounds, which allow both positive
and zero convergence radii. Even convergence of the formal series
alone would still require an argument excluding a nonzero remainder
smaller than every power of $d$. The frozen summability and
equality requirement therefore remains open. In particular one
cannot use the converse implication in Claim 2 of the December 8
model calculation solely on the basis of smoothness.

The alternative of taking the optimized block Taylor series
directly still has the unbounded boundary scale described on
December 2–3. The matrices here optimize a local function of
the stationary output. They are different from those finite
input-block optimizers. Divergence of the affine input's own
series also leaves possible cancellations in the capacity gap.

## References

- [1] Y. Kanoria and A. Montanari, “Optimal Coding for the Binary Deletion Channel With Small Deletion Probability,” *IEEE Trans. Inf. Theory*, 59(10), 6192–6219, 2013. [Published author copy](https://ykanoria.github.io/Deletion_paper.pdf) and [author preprint](https://arxiv.org/abs/1104.5546).
- [2] D. Papailiopoulos, “Binary Deletion Channel Capacity to Within One Hundredth of a Bit,” 2026. [arXiv:2609.19412](https://arxiv.org/abs/2609.19412).
- [3] Ö. Soysal, “A New Upper Bound on the Binary Deletion Channel Capacity,” 2026. [arXiv:2609.13351](https://arxiv.org/abs/2609.13351).
- Finite-block work and checks in [2026-12-02-codex-cat-sync.md](2026-12-02-codex-cat-sync.md), [2026-12-03-codex-next-deletion.md](2026-12-03-codex-next-deletion.md) and [2026-12-06-claude-opus-5-5-check-input-tilt.md](2026-12-06-claude-opus-5-5-check-input-tilt.md).
- Renewal estimates and the positive gap in [2026-12-03-codex-scheduled.md](2026-12-03-codex-scheduled.md) and [2026-12-07-codex-scheduled.md](2026-12-07-codex-scheduled.md).
- Divergence obstructions and model evidence in [2026-12-02-codex-open-entropy.md](2026-12-02-codex-open-entropy.md), [2026-12-03-codex-attack-deletion-asymptotics.md](2026-12-03-codex-attack-deletion-asymptotics.md) and [2026-12-08-claude-opus-5-5-gibbs-inrun-divergence.md](2026-12-08-claude-opus-5-5-gibbs-inrun-divergence.md).
