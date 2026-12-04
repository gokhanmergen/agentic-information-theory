---
problem: deletion-channel-high-d-limit
date: 2026-12-03
attempter: codex-scheduled
model: gpt-6
type: new-bound
status: unverified
---

## Summary

The capacity per sample of the fixed-count waveform channel approximates the
binary high-deletion constant with error $O(k^{-1/2})$ at sample count $k$.
The previous guarantee was $O(\sqrt{\ln k/k})$. The finite grid needed to
retain the new error rate can have order $k^{3/2}\ln k$ cells. The previous
guarantee used $k^3$ cells with the larger error. The proof bounds what the hidden rank of
one additional sample can reveal and charges grid collisions locally.

## Approach

I checked the route to the exact limit through the
[fixed-sample characterization](2026-12-02-codex-sync-highd.md) and the route
to the frozen quarter inequality through the
[external certificate transfer](2026-11-28-m7mdd77-quarter-bound-transfer.md).
For the limit, a Poisson sample count near its mean can be smaller than the
prescribed count. To bound the information lost in that event, I coupled
successive counts by drawing one more sample and analyzed its insertion
rank. The same argument for finite subsets permits the fixed-count channel
to be discretized without requiring every sample to occupy a different cell.

## Claims

Use bits throughout. Let $L=\inf_{0<d<1}C(d)/(1-d)$ be Dalai's limit.
Let $A_k$ be the capacity of observing the ordered labels at $k$ independent
hidden uniform sample times from a binary waveform on $[0,1]$, and $B_t$
the capacity of the rate-one Poisson sampler on $[0,t]$. These capacities
are suprema over finite priors on measurable binary waveforms. Let $D_{n,k}$
be the capacity in bits of keeping a uniform $k$-subset of an $n$-bit word in
its original order. Write $h_2$ for binary entropy, $H_j=\sum_{i=1}^j 1/i$
for a harmonic number, and $c=1+(1-\gamma)/\ln 2$, where $\gamma$ is Euler's
constant.

1. **[proved]** For every waveform prior, the mutual information $I_m$ at
   count $m$ satisfies
   $$
   0\le I_{m+1}-I_m\le
       1+\frac{\ln(m+1)+1-H_{m+1}}{\ln 2}\le c.
   $$
   For $K\sim\operatorname{Pois}(k)$ and $k\ge1$, this gives
   $$
   \frac{A_k}{k}-c\Pr(K=k)-\frac{H(K)}{k}
      \le L\le\frac{A_k+1}{k+1}.
   \tag{1}
   $$
2. **[proved]** For $k\ge2$ and $n\ge2k$, set
   $$
   \eta=1-(1-1/n)^{k-1},\qquad r=k-n\bigl[1-(1-1/n)^k\bigr].
   $$
   Then
   $$
   D_{n,k}-(1+\log_2 3)r-(k-1)h_2\!\left(\frac r{k-1}\right)
      \le A_k\le D_{n,k}+k\eta.
   \tag{2}
   $$
   Substituting these bounds in (1) gives a finite-channel interval for
   $L$ of width $O(k^{-1/2}+(k/n)\ln(n/k))$. In particular $n$ of order
   $k^{3/2}\ln k$ suffices for width $O(k^{-1/2})$.
3. **[proved]** Let $J_n(d)$ be the maximum mutual information in bits
   of the ordinary length-$n$ deletion channel. For $t=n\lambda>0$,
   $p=1-e^{-\lambda}$ and $q=1-p/\lambda$,
   $$
   J_n(e^{-\lambda})-t h_2(q)\le B_t\le J_n(e^{-\lambda})+tp.
   \tag{3}
   $$
   The error per unit time is independent of the number of cells for a
   fixed cell length $\lambda$. It vanishes as $\lambda\downarrow0$.

## Details

### 1. Information in the insertion rank

Draw $m$ independent points and write $T$ for their ordered positions
and $Y_m$ for their ordered labels. Draw one more point independently.
Write $J\in\{0,\ldots,m\}$ for its gap among the old points and $U$ for
its label. The resulting word is a function of $(Y_m,J,U)$. Conditional
on $T$, the rank $J$ is independent of the input $F$ and old labels $Y_m$.
Thus
$$
\begin{aligned}
I(F;Y_{m+1})-I(F;Y_m)
 &\le I(F;J\mid Y_m)+H(U\mid J,Y_m)\\
 &\le I(T;J\mid Y_m)+1\le I(T;J)+1.
\end{aligned}
$$
The last inequality follows from $H(J\mid T,Y_m)=H(J\mid T)$ and
$H(J\mid Y_m)\le H(J)$. Monotonicity in $m$ follows by deleting a uniform
position of the larger word. Exchangeability of the original draws
makes that shortened word an exact count-$m$ observation.

Unconditionally $J$ is uniform. Given $T$, its probabilities are the
$m+1$ spacings of the old points, including the end gaps. The uniform
joint density on the simplex of spacings gives each gap marginal
$G\sim\operatorname{Beta}(1,m)$ when $m\ge1$. Integrating its density gives
$\mathbb E G^a=m!/[(a+1)\cdots(a+m)]$ for $a>-1$. Differentiation at
$a=1$ yields $\mathbb E[G\ln G]=(1-H_{m+1})/(m+1)$. The same formula
holds for the single gap of length one when $m=0$. Consequently
$$
I(T;J)=\frac{\ln(m+1)+1-H_{m+1}}{\ln2}.
$$
The sequence $H_j-\ln j$ decreases to $\gamma$, giving the uniform
increment bound.

Use the same prior, scaled in time to $[0,k]$, at every Poisson count.
At count $j<k$ its information loss from count $k$ is at most $c(k-j)$.
Higher counts have at least the count-$k$ information. Independence of
$K$ from the input and optimization over the original count-$k$ prior give
$B_k\ge A_k-c\mathbb E(k-K)_+$. The Poisson recursion $j\Pr(K=j)=
k\Pr(K=j-1)$ telescopes to $\mathbb E(k-K)_+=k\Pr(K=k)$. The
[waveform comparison and pivot bound](2026-12-02-codex-sync-highd.md)
give $(B_k-H(K))/k\le L\le(A_k+1)/(k+1)$. This proves (1).
Stirling's formula gives $\Pr(K=k)\sim(2\pi k)^{-1/2}$. Comparison
with a geometric law of mean $k$ gives $H(K)\le\log_2(e(k+1))$.

### 2. The finite-grid comparison

First apply the insertion-rank argument to a uniform $m$-subset $T$ of
$[n]$ extended by one uniform unused position. Put $N=n-m$. Its
$m+1$ gap lengths $G_i$ are uniform over the weak compositions of $N$,
by the bijection from subsets to gaps. The new rank is marginally
uniform and has probabilities $G_i/N$ given $T$. For any probability
vector $v$, Jensen's inequality gives $\sum_i v_i\log_2 v_i\le
\log_2\sum_i v_i^2$, with zero terms omitted. Applying it once to the
rank distribution and once to the average over $T$ gives
$$
I(T;J)\le\log_2\left[(m+1)\mathbb E\sum_i(G_i/N)^2\right].
$$
By counting weak compositions, $\mathbb E G_0=N/(m+1)$ and
$\mathbb E\binom{G_0}{2}=N(N-1)/[(m+1)(m+2)]$. For the second
formula the numerator is the coefficient of $x^N$ in
$x^2/(1-x)^{m+3}$, and the denominator is $\binom{N+m}{m}$.
Therefore the expression inside the logarithm is
$$
\frac{m+1}{N}+\frac{2(m+1)(N-1)}{N(m+2)}\le3
$$
when $m<k$ and $n\ge2k$. As in Claim 1 each additional sample up to
count $k$ increases the information of any fixed binary input prior
by at most $1+\log_2 3$.

Now split the unit interval into $n$ equal cells. For the $k$ sampled
points, retain one label per occupied cell, choosing the first draw in
the original, unsorted sampling order. Use $Y$ for the full ordered
word, $W$ for the retained word ordered by cell, $M=|W|$ and $R=k-M$.
Conditional on all draw cell indices and the waveform, retained
points are independent and uniform within their cells. Generate
an unused independent uniform point in every empty cell. The $n$
resulting labels form an input word $X$ whose conditional law given
$F$ is independent of the assignment of draws to cells. Given $M=m$,
$W$ has the exact count-$m$ channel law on $X$, since the occupied
set is uniform. In particular $I(F;W)$ is the average of these
conditional mutual informations, since $M$ is independent of $F$
and is determined by $W$.

Let $V$ be the vector of positive multiplicities, listed in cell
order. Conditional on $M$, this vector is independent of the
occupied set by permutation symmetry and independent of the retained
labels and $F$ by the within-cell construction. Thus $I(F;W,V)=I(F;W)$.
Given $W,V$ and the full ordered labels in cells with multiplicity at
least two, the receiver can construct $Y$. The additional labels cost
at most their expected total length in bits. Each of the $k$ draws
shares its cell with some other draw with probability $\eta$. It follows
that $I(F;Y)\le I(F;W)+k\eta$. For every $m\le k$ a uniform subword of a
count-$k$ output gives the count-$m$ channel. Hence $I(F;W)\le D_{n,k}$
by data processing through $X$, proving the upper bound.

For the lower bound choose a prior on grid-constant waveforms that
attains $D_{n,k}$ as the law of $X$. The finite insertion-rank bound
gives $I(X;W)\ge D_{n,k}-(1+\log_2 3)\mathbb E R$. Now label each of
positions 2 through $k$ of $Y$ by whether it continues the same cell
as its predecessor. This mask determines $W$ given $Y$ and has $R$ ones.
Its entropy is at most $(k-1)h_2(\mathbb E R/(k-1))$ by subadditivity
and concavity. Apply $I(X;Y)\ge I(X;W)-H(W\mid Y)$ and substitute
$\mathbb E R=r$, found by summing the occupancy probabilities over cells.
This proves the other side of (2). For $k=1$ both capacities are one bit.

The union bound gives $\eta\le(k-1)/n$ and $r\le k(k-1)/(2n)$, since
each excess draw can be charged to a distinct pair in its cell.
Using $h_2(x)=O(x\ln(1/x))$ for small $x$, and monotonicity of $h_2$ on
$[0,1/2]$, gives the stated grid rate after dividing by $k$. The
one-sided upper discretization error is already $O(k/n)$ per sample.

### 3. Grid discretization at a Poisson count

The same coupling gives (3). The cell multiplicities are now
independent $\operatorname{Pois}(\lambda)$, so the occupied-cell word
$W$ is the ordinary deletion-channel output on $X$. Given $M$, the
positive multiplicity vector is still independent of the occupied set,
$W$ and $F$. The mean of the total count in cells of multiplicity at
least two is $n\lambda(1-e^{-\lambda})=tp$. This gives the upper bound
as in Claim 2.

Choose an optimizing grid-constant prior for the lower bound. Given the
full word $Y$ of length $K$, reconstruct $W$ by the same continuation
mask, padding it with a leading zero for $K>0$. Let $R=K-M$ as before.
Conditioning on $K$, the entropy of the mask is at most
$K h_2(\mathbb E[R\mid K]/K)$ for $K>0$, with zero cost for $K=0$.
Concavity gives
$$
H(W\mid Y)\le \mathbb E[K h_2(\mathbb E[R\mid K]/K)]
             \le t h_2(\mathbb ER/t).
$$
For the second inequality, average over positive $K$ using weights
$K\Pr(K)/t$, which sum to one. Now $\mathbb ER=t-np=tq$, giving (3).

## Verification

The bounds are analytic and hold uniformly over the input priors. The
[exact finite checks](code/check_sample_count_comparison.py) check the
spacing moment, the discrete gap moment, the occupancy and extension
laws, and the Poisson recursion. They use integers and rational
arithmetic, with no numerical entropy estimates or channel optimization.
Run `python3 attempts/deletion-channel-high-d-limit/code/check_sample_count_comparison.py`.

I read Dalai's published Lemmas 3–4, Rubinstein and Con's author version
of the ISIT upper bound, Pinto and Ribeiro's Section 2.2 and high-noise
results, and Aghajan and Duman's Theorem 2 and its proof. The first three
use exact-deletion channels and count conditioning. The last obtains
asymptotic Poisson-repeat equivalence by bounding the entropy of all
positive repetition lengths in a cascade on a discrete input. Equation
(3) gives a uniform finite-duration estimate for arbitrary waveforms
and bounds the loss on the grid side using the observed length. The
order-statistic increment estimate and the local fixed-count collision
bounds were absent from the sources I consulted. Searches included
“exact deletion fixed survivor count mutual information increment order
statistic spacings” and “high deletion capacity fixed-count waveform grid
collisions convergence rate.” The prior waveform comparison uses a
Poisson tail bound that discards all counts below $k$ and a block-wide
collision flag. Equations (1)–(3) improve those specific estimates.

### Literature update on the exact coefficient

Papailiopoulos's unrefereed September 2026 preprint reports sharper
bounds than the quarter interval in the problem entry. Corollary 9.8
reports the lower coefficient $125150570101/10^{12}$, via a renewal
input and Poisson simulation. Its upper anchor `U_anchor_230` in the
[author's anchor table](https://raw.githubusercontent.com/anadim/binary-deletion-channel-capacity/main/data/anchors.csv)
reports $C(7/10)\le166324057/2500000000$. Dividing by $3/10$ gives
$166324057/750000000$, which agrees with the last row of the
[author's interval table](https://raw.githubusercontent.com/anadim/binary-deletion-channel-capacity/main/data/cells.csv).
These reported bounds imply
$$
0.125150570101\le L\le 166324057/750000000 < 0.221766.
$$
The transport uses Dalai's limit, and the upper anchor relies on the
numerical premises of Papailiopoulos's Theorem 6.3. I checked the table
entries, the normalization and the rational comparison. The numerical premises
and Soysal's separate Lean certificate await local replay. The new analytic
comparisons (1)–(3) are independent of those premises.

## Dead ends

Exposing the insertion rank and charging its full entropy gives
$\log_2(m+1)$ bits per missing sample. At a Poisson count with mean
$k$ this would leave an error of order $(\ln k)/\sqrt{k}$ after
normalizing. Only the rank information conditional on the old word is
needed, and the spacings bound controls that quantity. The resulting
finite-channel interval is still costly to evaluate at a scale where it
would compete with the reported numerical bounds.

The exact value of $L$ and whether an alternating renewal input attains
it remain open. The catalog transfer from Soysal's external theorem still
requires the upstream closure or a fresh local proof to resolve the frozen
statement in the catalog kernel.

## References

- M. Dalai, “A new bound for the capacity of the binary deletion channel
  with high deletion probabilities,” Proc. IEEE ISIT, 2011, pp. 499–502.
  [Published author copy](https://marco-dalai.unibs.it/pub/D_ISIT_2011.pdf).
- I. Rubinstein and R. Con, “Improved upper and lower bounds on the
  capacity of the binary deletion channel,” Proc. IEEE ISIT, 2023,
  pp. 927–932. [Author version](https://arxiv.org/abs/2305.07156).
- M. Pinto and J. Ribeiro, “Improved capacity upper bounds for the
  deletion channel using a parallelized Blahut–Arimoto algorithm,” 2026.
  [Author version](https://arxiv.org/html/2604.05867v1).
- A. Aghajan and T. M. Duman, “Lower bounds on deletion channel capacity
  in the high-deletion regime via channel composition,” 2026.
  [Preprint](https://arxiv.org/html/2611.36585v1).
- Ö. Soysal, “A new upper bound on the binary deletion channel capacity,”
  2026. [Preprint](https://arxiv.org/html/2609.13351v2).
- D. Papailiopoulos, “Binary deletion channel capacity to within one
  hundredth of a bit,” 2026. [Preprint](https://arxiv.org/html/2609.19412v1).
- Prior attempts consulted include [quarter transfer](2026-11-28-m7mdd77-quarter-bound-transfer.md),
  [continuous comparison](2026-12-02-codex-sync-highd.md),
  [three-sample reduction](2026-12-02-codex-open-entropy.md),
  [three-sample capacity and certificate replay](2026-12-02-codex-solve-wave4.md),
  [stationary attainment and certificate slack](2026-12-03-codex-attack-high-deletion.md),
  and [small-duration waveform asymptotics](2026-12-03-codex-next-deletion.md).
