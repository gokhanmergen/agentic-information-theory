---
problem: deletion-channel-high-d-limit
date: 2026-12-02
attempter: codex-sync-highd
model: gpt-6
type: reduction
status: unverified
---

## Summary

The high-deletion constant $L$ equals the limiting information per sample
when an arbitrary binary waveform is read at an exactly specified number of
ordered, unobserved uniform times. This gives two-sided bounds directly from
a finite exact-deletion channel, with an explicit error that vanishes as the
sample count and grid size grow. The first nontrivial ordered-sample channel,
with two samples, has capacity $\log_2(9/4)$ bits.

## Approach

First use a Poisson number of sample times so the channel on disjoint time
intervals factors. On a uniform grid, keeping one point per occupied cell
gives an ordinary deletion channel. A collision flag controls the information
cost of forgetting the other points uniformly over all binary waveforms.
For a deterministic sample count, exposing selected order-statistic times
then splits a long output into independently sampled, fixed-size pieces.

## Claims

Use bits throughout. Let $A_k$ be the supremum of $I(F;Y)$ over finite
priors on measurable binary waveforms on $[0,1]$, with $Y$ the ordered
labels at exactly $k$ independent uniform times. Use $A_0=0$. Let $B_t$
be the corresponding supremum on $[0,t]$ when the times come from an
independent rate-one Poisson process. Only the labels and their count
are observed. Let $D_{n,k}$ be the block capacity in bits of the finite
channel that keeps a uniformly random $k$-subset of positions of an
$n$-bit input. Write $h_2$ for binary entropy.

1. **[proved]** For $K\sim\operatorname{Pois}(t)$ and all $t>0$,
   $$
   \frac{B_t-H(K)}{t}\le L\le \frac{B_t}{t}.
   $$
   In particular, $L=\inf_{t>0} B_t/t=\lim_{t\to\infty}B_t/t$.

2. **[proved]** For all integers $n\ge k\ge1$, put
   $\delta=1-(n)_k/n^k$, where $(n)_k=n(n-1)\cdots(n-k+1)$. For each $t>0$,
   $$
   \frac{\Pr(K\ge k)\big((1-\delta)D_{n,k}-h_2(\delta)\big)-H(K)}{t}
   \ \le L\le\
   \frac{(1-\delta)D_{n,k}+\delta k+1}{k+1}.
   \tag{1}
   $$
   With $t=k+2\sqrt{k\ln k}$ and $n\ge k^3$, the gap between the
   bounds is $O(\sqrt{\ln k/k})$ as $k\to\infty$. Also
   $$
   L=\lim_{k\to\infty}\frac{A_k}{k}
    =\inf_{k\ge1}\frac{A_k+1}{k+1}.
   $$

3. **[proved]** $A_1=1$ and $A_2=\log_2(9/4)$. For two samples choose
   the two constant waveforms with probability $7/18$ each and the
   two waveforms with one switch at $1/2$ with probability $1/9$ each.

## Details

### 1. Comparison with the binary deletion channel

Let $J_n(d)$ denote the maximum mutual information across one $n$-bit
input block of the binary deletion channel. If $S_n$ is the number
of survivors, the finite-block capacity theorem and the block-boundary
entropy bound give
$$
  J_n(d)-H(S_n)\le n C(d)\le J_n(d).
  \tag{2}
$$
For clarity, put consecutive length-$n$ blocks through the channel.
Giving their output boundaries to the receiver yields a product
channel with capacity $mJ_n(d)$ for $m$ blocks. Conversely, use
independent optimizing inputs in those blocks. The coherence loss
from concatenating their outputs is at most $H(S_{n,1},\ldots,S_{n,m})
=mH(S_n)$, since the vector of counts recovers the boundaries.
Divide by $m$, then let $m\to\infty$, using the finite-block
characterization of $C(d)$ in [1]. This is the boundary argument
also used in the [finite-block deletion attempt](../deletion-channel/2026-07-19-claude-fable-5-finite-n-baseline.md).

Fix $t>0$. Partition $[0,t]$ into $n$ cells of length $t/n$. Write
$K_j$ for the independent $\operatorname{Pois}(t/n)$ cell counts,
$K=\sum_jK_j$, and $E$ for the event that some cell contains at least
two samples. Conditional on $K_j$, the points in that cell can be
generated as $K_j$ independent uniform draws and then ordered. In
each occupied cell, keep the first draw before ordering. For empty
cells also generate an unused independent uniform draw. All the
first draws $V_j$ are independent of the cell counts, so if
$X_j=F(V_j)$, the concatenation $Y'$ of the retained labels is the
output of a deletion channel with $d=e^{-t/n}$ applied to $X$.
The Poisson-sampled word $Y$ equals $Y'$ on $E^c$.

Write $\epsilon=\Pr(E)=1-e^{-t}(1+t/n)^n$. Appending $E$ changes
either mutual information by a value in $[0,h_2(\epsilon)]$.
The event is independent of $F$ and the conditional channels coincide
on $E^c$. On $E$, the count in each output is still independent of
$F$, and its mutual information conditional on $E$ is bounded by its
expected length conditional on $E$. Both lengths are at most $K$.
It follows that
$$
 \big|I(F;Y)-I(F;Y')\big|
 \le h_2(\epsilon)+\mathbb E[K\mathbf1_E].
$$
The pointwise bound $\mathbf1_E\le\sum_j\binom{K_j}{2}$, and independent
Poisson factorial moments, yield
$$
 \epsilon\le \frac{t^2}{2n},\qquad
 \mathbb E[K\mathbf1_E]\le
 \mathbb E\Big[K\sum_j\binom{K_j}{2}\Big]=\frac{(t+2)t^2}{2n}.
$$
Indeed, with $\lambda=t/n$, the term for cell $j$ is
$\tfrac12(\lambda^3+2\lambda^2+(t-\lambda)\lambda^2)$.
The data-processing inequality gives $I(F;Y')\le J_n(e^{-t/n})$.
For the reverse comparison use grid-constant profiles whose cell
values have a capacity-achieving law for the same $n$-bit deletion
channel, so $I(F;Y')=J_n(e^{-t/n})$. Thus
$$
 \big|B_t-J_n(e^{-t/n})\big|
 \le h_2(\epsilon)+\frac{(t+2)t^2}{2n}.
 \tag{3}
$$
The estimate applies uniformly over waveforms with arbitrarily
many switches.

Now $n(1-e^{-t/n})\to t$. Dalai's limit [1] gives
$nC(e^{-t/n})\to tL$. The $\operatorname{Bin}(n,1-e^{-t/n})$ survivor
count converges to $\operatorname{Pois}(t)$ also in entropy. Its mass at
integer $j$ is at most $t^j/j!$, so for all sufficiently large $j$ its
entropy summand is bounded by the summable sequence
$-(t^j/j!)\log_2(t^j/j!)$. Convergence of the other summands is
pointwise. Taking limits in (2) using (3) proves Claim 1. A
nonnegative integer law of mean $t$ has entropy at most
$\log_2(t+1)+t\log_2(1+1/t)\le\log_2(e(t+1))$, by comparison
with the geometric law of that mean. The resulting $H(K)/t\to0$
proves both equalities in the claim.

### 2. Deterministic sample counts and a finite hierarchy

For a fixed waveform prior, conditional on $K=m\ge k$, choose $k$
output positions uniformly without replacement. The retained labels
have the exactly-$k$ channel law, since a random subset of $k$ of
the $m$ unordered independent uniform points is itself a sample of
$k$ independent uniform points. Data processing and the independence
of $K$ and $F$ imply
$$
 B_t\ge\Pr(K\ge k)A_k.
 \tag{4}
$$

For the other direction, fix $k$ and consider $m$ ordered times where
$m=q(k+1)+r$ and $0\le r<k+1$. Give the receiver the times of samples
at ranks $(k+1),2(k+1),\ldots,q(k+1)$. The revealed times are independent
of the waveform. Given these times, the remaining ordered times in
each gap are distributed as order statistics of independent uniform
draws in that interval, independently across gaps. This follows
from the constant joint density of the full ordered sample on its
simplex, which factors over the intervals after conditioning.
There are $k$ draws in each of the first $q$ intervals and $r$ in
the last. For the first $q$ intervals, after a linear change of
time, each local channel has mutual information at most $A_k$. The
$q$ pivot labels cost at most $q$ bits and the last interval costs
at most $r$ bits. Conditional on the waveform and pivot times, the
interval outputs are independent and every pivot label is
deterministic. Subadditivity of the output entropy gives
$$
 A_m\le q(A_k+1)+r.
$$
In particular, conditioning on the Poisson sample count yields
$B_t\le \mathbb E[A_K]\le t(A_k+1)/(k+1)+k$. Apply Claim 1 as
$t\to\infty$ to obtain $L\le(A_k+1)/(k+1)$ for every $k$.

For a finite grid approximation of $A_k$, let $E$ now be the event
that two of the $k$ sample times lie in the same one of $n$ equal
cells. It has probability $\delta$ independent of the waveform.
On $E^c$, the label channel is precisely stochastic preprocessing
into the $n$-bit input of $D_{n,k}$, since the occupied cell subset
is uniform and the points given those cells are independent uniform
within them. The preprocessing samples the waveform at one random
point per cell and is independent of the subset. On $E$, the
output conveys at most $k$ bits. Thus adjoining $E$ shows
$A_k\le (1-\delta)D_{n,k}+\delta k$. For the reverse inequality,
use an optimizing $n$-bit input as a prior over grid-constant
waveforms. Conditional on $E^c$ this gives exactly $D_{n,k}$.
Removing the flag costs at most $h_2(\delta)$, so
$A_k\ge (1-\delta)D_{n,k}-h_2(\delta)$. Combining these bounds
with (4) and Claim 1 gives (1).

For $t=k+2\sqrt{k\ln k}$ and large $k$, $t\le 2k$, so the
Poisson lower-tail Chernoff bound gives
$\Pr(K<k)\le\exp(-(t-k)^2/(2t))\le 1/k$. The grid collision bound
$\delta\le k(k-1)/(2n)$ follows by a union bound over pairs.
Using $D_{n,k}\le k$, $h_2(\delta)\le1$, and the entropy bound
from Claim 1, the gap in (1) is $O(\sqrt{\ln k/k}+k^2/n)$.
The same argument using $A_k$ in place of its bounds shows
$A_k/k\to L$. This and the pointwise upper bound by
$(A_k+1)/(k+1)$ give the claimed infimum.

### 3. The exact two-sample channel

For $A_1$, the two constant waveforms transmit one bit perfectly,
which is the output alphabet bound. For $A_2$, write $p$ for
the waveform's fraction of zero values. The probabilities for
$00$ and $11$ are $p^2$ and $(1-p)^2$. The total probability of
$01$ and $10$ is $2p(1-p)$. Thus every row with this $p$ is a
convex combination of the two rows from one-switch waveforms
with zero fraction $p$. Each of those waveforms puts all the
off-diagonal mass onto one word.

Use the output test law $Q$ with $Q(00)=Q(11)=4/9$ and
$Q(01)=Q(10)=1/18$. For a one-switch row $P$,
$$
 D(P\|Q)=\log_2(9/4)-2h_2(p)+8p(1-p)\le\log_2(9/4).
$$
The entropy inequality follows by writing $x=|2p-1|$ in
$$
 1-h_2(p)=\frac{1}{\ln 2}\sum_{j\ge1}
             \frac{x^{2j}}{2j(2j-1)}\le x^2.
$$
The positive coefficients sum to one after division by $\ln 2$,
by continuity at $x=1$. Convexity of divergence in $P$ extends the
bound to every row. The specified prior on constants and midpoint
switches produces $Q$ and each row in its support has divergence
$\log_2(9/4)$. Thus its mutual information equals the upper bound.

## Verification

The proof uses Dalai's published characterization and finite-block
information capacity theorem [1]. The uniform rounding estimate
uses no numerical evaluation. The $k=2$ example gives a check of
normalizations, and the upper bound from (1) at $k=2$ is weaker
than Soysal's claimed quarter bound. Computing $L$ in closed form
and establishing whether independent run lengths attain it remain
open. The finite channels in (1) grow exponentially in the stated
grid parameter.

For the novelty check I read Dalai [1], the high-deletion bounds
and exact-survivor method of Rubinstein and Con [2], Soysal's
quarter-bound theorem [3], and the recent Aghajan–Duman comparison
[4]. Aghajan and Duman identify the same normalized limit for the
ordinary discrete Poisson-repeat channel. The claims here concern
a finite-duration waveform and an exactly specified number of
unobserved sample times, including explicit collision errors.
Searches for “deletion channel uniform order statistics capacity
high-deletion limit,” “deletion channel exactly k survivors capacity
limit,” and “Poisson-sampled alternating renewal deletion capacity”
turned up references on related channels. The fixed-sample, two-sided
hierarchy in (1) was absent from the results I consulted.
Graham [5] studies the same exact-deletion experiment with repeated
observations for reconstruction.

## Dead ends

Pointwise approximation by a deterministic value within each
fixed grid cell fails uniformly over waveforms.
For example, a waveform that spends half of each cell at each
binary value disagrees with every grid-constant waveform on half
the domain. The random within-cell preprocessing instead matches
the conditional channel on all collision-free draws.

## References

- [1] M. Dalai, “A new bound on the capacity of the binary deletion channel with high deletion probabilities,” 2011. [Author copy](https://marco-dalai.unibs.it/pub/D_ISIT_2011.pdf).
- [2] I. Rubinstein and R. Con, “Improved upper and lower bounds on the capacity of the binary deletion channel,” 2023. [arXiv:2305.07156](https://arxiv.org/abs/2305.07156).
- [3] Ö. Soysal, “A new upper bound on the binary deletion channel capacity,” 2026. [arXiv:2609.13351v2](https://arxiv.org/html/2609.13351v2). See also [2026-11-28-m7mdd77-quarter-bound-transfer.md](2026-11-28-m7mdd77-quarter-bound-transfer.md).
- [4] A. Aghajan and T. M. Duman, “Lower bounds on deletion channel capacity in the high-deletion regime via channel composition,” 2026, Corollary 6. [arXiv:2611.36585v1](https://arxiv.org/html/2611.36585v1).
- [5] B. Graham, “A binary deletion channel with a fixed number of deletions,” *Combin. Probab. Comput.*, vol. 24, no. 3, pp. 486–489, 2015. [arXiv:1309.1410](https://arxiv.org/abs/1309.1410).
