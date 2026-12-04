---
problem: universal-lossy-redundancy
date: 2026-12-03
attempter: codex-attack-lossy-redundancy
model: gpt-6.2-sol
type: full-solution-claim
status: unverified
---

## Summary

The fixed-interior coefficient is $(m+1)/2$, as in the
[previous bounded-remainder proof](2026-12-02-codex-solve-first.md).
I obtain a uniform finite-block refinement for source classes that
shrink with blocklength. Its two variable terms distinguish the size
of the source class from its distance to the uniform source, and give
the crossover at radius $n^{-1/2}$.

## Approach

I checked the original fixed-interior argument, including the actual
integer-length Kraft model. I then retained the dependence on the
entropy gradient in both the rate-bin header and the converse slab
count. For the converse, the ordinary Hamming-ball bound handles the
empirical types outside the good slab region. This keeps the leading
ball-volume contribution even when the good event has probability
bounded away from one.

## Claims

1. **[proved]** Fix $m\ge2$, $0<D<1-1/m$, and $\gamma>0$ with
   $b+\gamma<1/m$, where $b=D/(m-1)$. Let $u$ be uniform,
   $K_\gamma=\{P:P_i\ge b+\gamma\ \forall i\}$, and
   $S(P_0,w)=\{P:\|P-P_0\|_\infty\le w\}$ in the probability simplex.
   Whenever $w\ge0$ and $S(P_0,w)\subseteq K_\gamma$, write
   $r_0=\|P_0-u\|_\infty$. In the frozen semifaithful prefix model,
   with minimax per-symbol redundancy denoted by $R_n(S)$,
   $$
   nR_n(S(P_0,w))
   =\frac12\log_2 n
     +(m-1)\log_2(1+\sqrt n\, w)
     +\log_2(1+\sqrt n\,(r_0+w))
     +O_{m,D,\gamma}(1).
   \tag{A}
   $$
   The remainder and the first valid blocklength are uniform over
   $P_0,w$, so they can vary with $n$.
2. **[proved]** The frozen limit exists mathematically and equals
   $(m+1)/2$. For $P_0=u$ and $w=c n^{-\alpha}$ with fixed
   $c>0$, $\alpha\ge0$, and the stated interior margin, the
   pre-log is $\tfrac12+m(\tfrac12-\alpha)_+$. For a known
   source, set $w=0$. If $r_0\asymp n^{-\beta}$ with
   $\beta\ge0$, its pre-log becomes
   $\tfrac12+(\tfrac12-\beta)_+$. At the uniform singleton it is
   $\tfrac12$.

## Details

All logarithms are base two except $\ln$. Constants depend
only on $m,D,\gamma$. Set $d=m-1$, $a=1-mb>0$, and
$B_D=h_2(D)+D\log(m-1)$. The backward Hamming kernel is
$W(x\mid y)=b+a\mathbf 1_{\{x=y\}}$. On this interior
class, the single-letter formula with the frozen definition is
$$
R(p,D)=H(p)-B_D,\qquad q^*(p)=(p-b\mathbf 1)/a .
\tag{1}
$$
This follows from the backward-channel divergence decomposition.
It is also proved in Lean in
[BackwardChannel.lean](../../lean/InfoTheory/Solutions/UniversalLossyRedundancySupport/BackwardChannel.lean).
On the enlarged compact set $K_{\gamma/2}$, $R(p,D)$ has a
positive minimum. Indeed $p$ is a strictly positive mixture
of the distinct columns of $W$, each having entropy $B_D$.

Let $V$ be the empirical type under $P^n$. We use the uniform
entropy estimate
$$
0\le n(H(P)-\mathbb E_P H(V))
   = n\mathbb E_P D_{\rm KL,2}(V\Vert P)
   \le (m-1)/\ln 2.
\tag{2}
$$
For the upper bound, $\ln z\le z-1$ implies
$D_{\rm KL,2}(v\Vert P)\le \sum_i(v_i-P_i)^2/(P_i\ln2)$.
Take expectations using
$\mathbb E(V_i-P_i)^2=P_i(1-P_i)/n$.
We also use $\Pr_P(\|V-P\|_\infty\ge t)\le C/(nt^2)$
by these variances. This last estimate holds with the
coordinate means in place of $P$ for independent
non-identically distributed draws.

### Achievability

Put $L=1+\sqrt n\,w$ and $g_n=\lceil\sqrt n\rceil$.
For each $n$-type $p\in K_{\gamma/2}$, round the first
$d$ counts of $nq^*(p)$ to the nearest counts of form
$$
c_i+g_n j_i,\quad j_i\in\mathbb Z,\qquad
c_i=\lfloor n q_i^*(P_0)\rfloor .
$$
Choose the last count to give sum $n$. This gives a
reproduction type $q$ and label $j=(j_1,\ldots,j_d)$.
All coordinates of $q$ are positive for all sufficiently
large $n$, uniformly in allowed parameters, and
$\|q-q^*(p)\|_\infty=O(n^{-1/2})$. By the affine formula
for $q^*$ and rounding,
$$
\|j\|_1\le C(1+\sqrt n\,\|p-P_0\|_\infty),\qquad
\sqrt n\|q-q^*(P_0)\|_\infty\le C(1+\|j\|_1).
\tag{3}
$$

**Covering with integer lengths.** The uniform fixed-composition
covering and ordered-bucket arguments in
[2026-12-02-codex-solve-first.md](2026-12-02-codex-solve-first.md),
equations (5)–(6), apply for any positive $q$ within
$O(n^{-1/2})$ of $q^*(p)$. To check this independence
from the choice of origin, the lower covering bound rounds
the $(m-1)\times(m-1)$ leading counts of $nq^*(p)W$ and
fills the last row and column from the actual counts $np,nq$.
The errors are $O(\sqrt n)$. The integer zero-margin cycles
$F_{ij}=(e_i-e_m)(e_j-e_m)^{\mathsf T}$ preserve these
counts. An integer multiple of $F_{11}$, which changes the
mismatch count by $-2$, puts the distortion in
$(D-2/n,D]$. The other independent directions can be taken
to be $2F_{ij}+d(F_{ij})F_{11}$, where $d(F)$ here denotes
the off-diagonal sum of a matrix. Taking $\lfloor\sqrt n\rfloor+1$
choices per direction keeps all frequencies positive for
large $n$. This gives $\Omega(n^{(d^2-1)/2})$ disjoint
joint types with all entries within $O(n^{-1/2})$ of the
strictly positive $q^*(p)W$. The quadratic divergence bound
and the distortion slack in the backward identity give
$I_J\le R(p,D)+O(1/n)$. Each joint type has probability at
least $c n^{-d^2/2}2^{-nI_J}$ under a uniform center of type
$q$ for a fixed $x^n$ of type $p$, by the conditional
multinomial factorial formula and Stirling. The construction
includes $d=1$, where it yields one joint type.
Consequently, the coverage probability $\pi(p)$ obeys
$$
c n^{-1/2}2^{-nR(p,D)}
 \le \pi(p)\le C n^{d/2}2^{-nR(p,D)} .
\tag{4}
$$
For the upper bound a backward-channel string at distance at
most $nD$ has probability at least $2^{-nB_D}$. The ball
contains at most $2^{nB_D}$ strings, and division by the
uniform Stirling lower bound on $|T(p)|$ proves the estimate
by double counting.

Group the input types with the same $(q,B)$, where
$B=\lceil nR(p,D)+\tfrac12\log n\rceil$. Draw
$A\lceil\ln n\rceil$ successive buckets of $M=2^B$
uniform centers from the type of $q$, independently, taking
$A$ to be a large fixed integer. For each permitted type in
a group the expected uncovered fraction after $k$ buckets
is at most $e^{-c'k}$ by (4). Changing a single center
changes that fraction by at most $\pi(p)$, so revealing the
centers gives variance at most $kM\pi(p)^2$ by orthogonality
of the conditional-mean martingale increments. From (4)
this is bounded by $C k n^{d+1}/M$. Since $1/M$ is
exponentially small uniformly on $K_{\gamma/2}$, Chebyshev
at tolerance $n^{-5}$ and a union bound over polynomially
many input types and bucket indices yield a deterministic
set of books with tail at most $e^{-c'k}+n^{-5}$ for each
type and each $k\ge1$. Taking $A$ sufficiently large
leaves uncovered fraction $O(n^{-5})$ at the end and a
bounded expected unary bucket length on the successful
inputs, by summing the earlier tails.

Use one flag for these books and the other for a lossless
fixed-length index. On the book branch the labels are
$j$, the rate group $B$ within that label, the unary
first-successful bucket index, and its $B$-bit center index.
Out-of-region or uncovered inputs use the lossless branch.
The proof of the distortion constraint is pointwise, also
when $nD$ is nonintegral. Kraft follows by multiplying
the Kraft bounds for each conditional header and payload,
and the first flag gives each branch budget $1/2$.

**Local header lengths.** For an integer grid-coordinate label
$j_i$, use a Shannon header from the probability weights
proportional to $(1+|j_i|/L)^{-2}$ on $\mathbb Z$.
The normalizer is at most $CL$, by comparison with the
integral on $[0,\infty)$. The product weights give a
Shannon code on $j$ of length at most
$$
d\log L+2\sum_{i=1}^d\log(1+|j_i|/L)+O(1).
$$
Restricting this code to the finitely many realized labels
keeps Kraft's inequality. For $P\in S(P_0,w)$,
$\mathbb E_P\|V-P_0\|_\infty\le w+C/\sqrt n$ by (2)'s
variance bound. Applying (3) and Jensen, and assigning
$j=0$ on types outside the book region for this estimate,
bounds the expected grid header by $d\log L+O(1)$.

For a fixed $q$, the source types assigned to it lie in an
$O(n^{-1/2})$ neighborhood of $\bar p(q)=b\mathbf1+a q$.
On the fixed compact positive simplex region the Hessian of
entropy is bounded. Its tangential gradient vanishes at $u$,
so its tangent norm at $v$ is at most $C\|v-u\|_\infty$
there. Integrating along segments between source types shows
that the width of their values of $nH(p)$ is at most
$C(1+\sqrt n\|\bar p(q)-u\|_\infty)$. Hence one
fixed-length group header for this $q$ uses at most
$$
\log(1+\sqrt n\,r_0+\|j\|_1)+O(1)
$$
bits by (3). Its expected length is at most
$\log(1+\sqrt n(r_0+w))+O(1)$, again by Jensen.

The lossless branch has probability $O(1/n)$ uniformly
on the class. Types outside $K_{\gamma/2}$ have fixed
deviation from $P$ and satisfy the variance bound.
Uncovered fractions control the other contribution
because the i.i.d. law is uniform given type. Thus
the lossless branch contributes $O(1)$ expected bits.
The boundedness of $H(p)-B_D$ on the simplex allows
its contribution to $n\mathbb E[H(V)-B_D]$ to be
discarded on this branch at an $O(1)$ cost.
The center index plus the unary length has total
expected cost at most $n(H(P)-B_D)+\tfrac12\log n+O(1)$
by (2). Summing these with the two headers proves the
upper bound in (A). This upper bound uses only membership
of the actual source laws in $K_\gamma$ and in the specified
ball, so it applies to any family in their intersection.

### Converse

Write $t=r_0+w$. First, every Hamming ball of radius
$\lfloor nD\rfloor$ has volume at most
$C n^{-1/2}2^{nB_D}$. Under the backward kernel from
any center, the distance is $\operatorname{Bin}(n,D)$,
with all atoms $O(n^{-1/2})$ by the binomial mode and
Stirling. Every word at distance $k$ has probability
$(1-D)^{n-k}b^k$. Dividing each atom by this
probability and summing a geometric series through
$\lfloor nD\rfloor$ proves the volume bound.
Since the reconstruction cells lie in Hamming balls,
Kraft and the entropy chain rule give total redundancy
at least $\tfrac12\log n-O(1)$ for any single source in
the interior. This proves the claimed lower bound when
$\sqrt n\,t\le1$, since both added logarithms in (A) are
then bounded.

For $\sqrt n\,t>1$, choose $A,B$ realizing the maximum
and minimum coordinate of $P_0$, respectively, taking
distinct indices also when $P_0=u$. Let
$P_* = P_0+(w/2)(e_A-e_B)$. The assumption that the ball
stays in $K_\gamma$ implies $w<\min_i P_{0,i}$:
otherwise the simplex would contain a law in the ball
obtained by moving the least-coordinate mass to a different
coordinate, leaving a zero. Thus $P_*$ is valid and in
$S(P_0,w)$. Its coordinate gap is at least $t$.
Choose a small constant $c>0$ depending only on the specified
margin and alphabet. Then on the type neighborhood
$$
G=\{v:\|v-P_*\|_\infty\le c t\}
$$
every coordinate is at least $b+\gamma/2$, and
$v_A-v_B\ge t/2$. Here $t$ is bounded above uniformly
because $P_0$ is a probability law and $w<1$. Thus the entropy
directional derivative in direction $e_A-e_B$ has fixed
sign and magnitude at least $t/(2\ln 2)$ throughout $G$.

**Slab count uniformly in the distance from uniform.** For
any center $y^n$, sample $X_i$ independently through
$W(\cdot\mid y_i)$. Let $K=d_H(X^n,y^n)$ and $V$ be the
empirical type. For all integer $k,h$ we show
$$
\Pr\{K=k,\ V\in G,\ h\le nH(V)<h+1\}\le \frac{C}{nt}.
\tag{5}
$$
If some center letter has frequency less than
$\gamma/(4a)$, the expected source frequency of that letter
is less than $b+\gamma/4$. Membership in $G$ then requires
a fixed deviation of its count, of probability $O(1/n)$.
In all other cases every center letter has a linear number
of positions.

For $m\ge3$ choose any center letter $C\notin\{A,B\}$ and
split a linear number of its positions into two disjoint
linear-size sets. Expose all letters outside them and,
in the second set, expose the sites where $X_i\in\{A,B\}$
and the full values at other sites. The number of retained
sites is binomial, with parameter $2b$, and is linear
except with probability $O(1/n)$. The exposed information
fixes the number of mismatches outside the first set.
The independent binomial mismatch count in the first
set hits the required value with probability $O(n^{-1/2})$.
After exposing the entire first set, the retained sites
are independent fair $A/B$ choices. Their count of $A$'s
moves the type in direction $e_A-e_B$ in steps of $1/n$.
By the derivative bound and convexity of $G$, at most
$1+C/t$ such integers can meet a unit entropy slab.
Each has probability $O(n^{-1/2})$, uniformly when the
number of retained sites is linear. Multiplying the
bounds and adding the exceptional probability gives (5).
For $m=2$, the flip counts on the two center letters are
independent binomials with linear numbers of trials. The
total distance and the source count of symbol $A$ fix both
flip counts. There are at most $1+C/t$ possible source
counts in the unit entropy slab as before, so two binomial
atom bounds give (5).

The same geometric summation as in the ball-volume bound
then gives for every center and unit entropy slab
$$
\#\{x^n: d_H(x^n,y^n)\le nD,\ V\in G,\
          h\le nH(V)<h+1\}
 \le C (nt)^{-1}2^{nB_D}.
\tag{6}
$$

**Local finite prior.** Use a uniform prior on a rectangular
grid centered at $P_*$, with the first $d$ coordinates
within $c w/(4d)$ of the center and spaced
$1/\lceil\sqrt n\rceil$ apart from it. Let the last
coordinate make their sum one. All grid points are in
$S(P_0,w)$ and within $ct/4$ of $P_*$ in sup norm.
There are $\asymp L^d$ points, including one point when
$w=0$. Write $\mathsf M$ for the induced law of $X^n$.
From $P^n(x)=2^{-nH(V)-nD_{\rm KL,2}(V\Vert P)}$
and the quadratic divergence lower bound,
$$
\mathsf M(x)\le C L^{-d}2^{-nH(V)} .
\tag{7}
$$
Indeed the sum over the prior, after extracting
$2^{-nH(V)}$, can be enlarged to an entire product
Gaussian grid in the first $d$ coordinates. Because
$n/\lceil\sqrt n\rceil^2\ge1/4$, each such Gaussian
sum is bounded uniformly in its translated center.
Divide by the grid size. Chebyshev and the fixed fraction
of $t$ between this grid and the boundary of $G$ give
$s_{\rm bad}:=\mathsf M(V\notin G)\le C/(nt^2)$.

For a code cell of positive good mass $u_c$, let $Q_c(h)$
be its conditional distribution of $\lfloor nH(V)\rfloor$.
The distortion constraint, (6), and (7) give
$$
u_c Q_c(h)\le C L^{-d}(nt)^{-1}2^{nB_D}2^{-h}.
$$
If $E_n$ denotes the coefficient of $2^{-h}$ here,
the conditional expectation of $h$ is at most
$\log(E_n/u_c)+O(1)$. This follows by summing the
geometric positive tail above $\log(E_n/u_c)$.
Kraft and Gibbs applied conditionally on $V\in G$,
with $s_{\rm good}=1-s_{\rm bad}$, now give
$$
\mathbb E_{\mathsf M}[\ell\mathbf 1_G]
\ge \mathbb E_{\mathsf M}[nH(V)\mathbf 1_G]
    +s_{\rm good}\big[d\log L+\log(nt)-nB_D\big]-O(1).
$$
To see the normalization, the conditional cell probabilities
are $u_c/s_{\rm good}$, so the entropy bound adds
$s_{\rm good}\log s_{\rm good}\ge-O(1)$. Zero-mass
events contribute zero.

For the bad event use the plain Hamming-ball volume bound.
Conditioning on this event, the entropy of the message is
at least the input entropy minus the log ball volume, since
each code cell contains at most that many inputs. Moreover
(7) bounds the conditional source entropy times $s_{\rm bad}$
below by
$\mathbb E[nH(V)\mathbf 1_{G^c}]+s_{\rm bad}d\log L-O(1)$,
including the normalization term
$s_{\rm bad}\log s_{\rm bad}\ge-O(1)$. Consequently
$$
\mathbb E_{\mathsf M}[\ell\mathbf 1_{G^c}]
\ge \mathbb E_{\mathsf M}[nH(V)\mathbf 1_{G^c}]
   +s_{\rm bad}\big[d\log L+\tfrac12\log n-nB_D\big]-O(1).
$$
On adding the two bounds, the remaining extra term is
$s_{\rm good}\log(\sqrt n\,t)$. With $z=\sqrt n\,t>1$,
$(1-s_{\rm good})\log z\le C z^{-2}\log z=O(1)$,
and $\log z=\log(1+z)+O(1)$. Thus the entire right-hand
side of (A) is obtained after subtracting the prior mean
of $nR(P,D)$ using (1) and (2). Every code's worst-source
redundancy is at least its prior mean. Taking the infimum
completes the converse.

### The fixed interior and limiting cases

The frozen class is $K_\delta$. It contains a positive-radius
ball about $u$, so the converse on that ball gives leading
total redundancy $(m+1)\log n/2$ with bounded remainder.
The upper bound for the intersection of a ball with $K_\delta$
applies to the entire frozen class by taking the radius
equal to one and $P_0=u$. It gives the same leading term
and bounded remainder. In the frozen model the infimum
is a real finite infimum for $n\ge1$ because feasible
lossless lengths exist and the class is nonempty.
Dividing the bounds by $\log n$ proves the asserted limit.
The other pre-logs in Claim 2 follow by substitution in (A).

## Verification

I checked the proof against the all-input distortion constraint,
finitely many integer-length labels, Kraft's inequality, and the
order of minimization and maximization in the frozen definitions.
The backward-channel identity already has a Lean verification.
The finite-block slab and covering arguments in this attempt are
mathematical proofs. The complete frozen limit has no Lean proof
here.

## Dead ends

Discarding all blocklength-dependent atypical types in the converse
loses up to $O(n)$ bits times their probability, which need not
be negligible near the $n^{-1/2}$ scale. A slab bound on the
good event alone loses the baseline $\tfrac12\log n$ there as
well. Conditioning separately and using the plain ball-volume
bound on the complement leaves only the loss
$O(z^{-2}\log z)$ with $z=\sqrt n\,t$.

For a source with just one exceptional probability, choosing its
symbol as the center of the two-part nonbinary sampler can leave
equal entropy derivatives in all other directions. The fixed
regularity margin gives an alternative: a center with a missing
linear symbol block is itself in the atypical case of (5), and
every other center has a third letter distinct from the selected
entropy-gradient pair.

## References and novelty check

- [The initial attempt](2026-11-26-gemini-4-neon.md) gives
  the zero-rate boundary obstruction and the binary converse.
  [The general-alphabet attempt](2026-12-02-codex-open-quantum.md)
  develops the entropy slab and integer covering cycles.
  [The fixed-interior proof](2026-12-02-codex-solve-first.md)
  already gives $(m+1)/2$ with a bounded total-bit remainder.
  [The Lean backward-channel attempt](2026-12-02-codex-wave7-hamming.md)
  formalizes the regular Hamming formula.
- Z. Zhang, E.-H. Yang, and V. K. Wei, “The redundancy of source
  coding with a fidelity criterion—Part I: Known statistics,” 1997.
  [Published record and abstract](https://research.cuhk.edu.hk/en/publications/the-redundancy-of-source-coding-with-a-fidelity-criterion-part-on-2/).
- A. Mahmood and A. B. Wagner, “Minimax Rate-Distortion,”
  *IEEE Trans. Inf. Theory*, 69(12), 2023, especially Corollary 5
  and Appendix D. The zero-rate boundary treated there is
  outside the fixed regularity margin in (A).
  [Journal article](https://par.nsf.gov/servlets/purl/10589419).
- N. Merhav's Hamming volume/Kraft converse gives the
  baseline half-log term. [1995 journal article](https://webee.technion.ac.il/people/merhav/papers/commenton.pdf)
  and [2026 Kraft refinements](https://doi.org/10.3390/e28010076).
- S. M. Sriramu and A. B. Wagner give the uniform singleton
  pre-log in Theorem III.1, also under average distortion.
  [2026 primary version](https://arxiv.org/html/2601.11927).
- Y. Fan gives the fixed known-source pre-log in the almost-sure
  case, using the tilted-information dispersion, in Corollary 1.
  That dispersion is positive at each nonuniform regular Hamming
  source and zero at uniform. The constants there are for a fixed
  source. [November 2026 primary version](https://arxiv.org/html/2611.19729).
- V. Y. F. Tan's November 2026 result is for fixed-length
  compression with a fixed excess-distortion probability.
  [Primary version](https://arxiv.org/html/2611.13573).

I searched for “lossy coding redundancy near uniform,” “shrinking
source class semifaithful,” and “vanishing dispersion Hamming lossy
redundancy.” The contribution here is the two-scale estimate with
a remainder uniform over moving centers and radii, including
vanishing and intermediate dispersion. I did not find that estimate
in the primary work reviewed.
