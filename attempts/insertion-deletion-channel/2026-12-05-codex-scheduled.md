---
problem: insertion-deletion-channel
date: 2026-12-05
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The capacity loss of Gallager's channel near the noiseless vertex is
$(p_d+p_i)\log_2(1/(p_d+p_i))+O(p_d+p_i)$, uniformly in the relative
frequencies of deletions and replacements. An input-independent recursive
partition gives the converse for arbitrary input laws. The same estimates
prove the conjectured Jensen inequality on an explicit part of every chord
from the noiseless vertex to a nearby noisy channel.

## Approach

I revisited the direct convexity argument by routing each position to an
endpoint channel. The interleaving information still obstructs this
comparison, as documented in
[the earlier scheduled attempt](2026-12-03-codex-scheduled.md).
Near the noiseless vertex, I instead conditioned on a random partition of the
input into blocks containing at most one edit. Each edit location is uniform
in its block. The expected logarithmic loss in the size of an edit's block
is bounded even when two or more edits occur in the original block.

## Claims

All entropies and logarithms use base two unless indicated. Write
$a=p_d+p_i$, $C=C_{\mathrm{IDS}}(p_d,p_i)$, and $H_3=H(p_d,1-a,p_i)$.

1. **[proved]** For $a>0$ and every power of two $n$ with $(1-a)^n\ge 1/2$,
   $$
   C \le 1-a\left[\log_2(2n/3)-
          \sum_{j=0}^{\log_2 n-1}\left(1-(1-a)^{n/2^j-1}\right)\right].
   $$
   An i.i.d. fair input achieves at least $1-H_3-a+a(1-a)/2$. In
   particular, for $0<a\le 1/2$,
   $$
   a\left[\log_2(1/a)-3-\log_2(3/2)\right]
   \le 1-C
   \le a\left[\log_2(1/a)+\tfrac74+\log_2(\mathrm e)\right].
   $$
   Thus the leading capacity loss holds uniformly, with an $O(a)$ error.

2. **[proved]** For $0<p_d+p_i\le 1/2$ and $0<\lambda\le 1/128$,
   $$
   C_{\mathrm{IDS}}(\lambda p_d,\lambda p_i)
   < (1-\lambda) + \lambda C_{\mathrm{IDS}}(p_d,p_i).
   $$
   This is a restriction of the catalog's joint Jensen inequality to
   chords with one endpoint at the noiseless vertex.

## Details

### A single edit at a hidden location

Consider a block of $m\ge1$ input bits with law $P$. The edit is of a fixed
type, deletion or replacement, and its location $J$ is uniform
and independent of the input $X$. A replacement emits two independent fair
bits. Let $M(x,y)$ be the number of edit locations compatible with output
$y$ on input $x$. Given $X=x,Y=y$, the posterior on $J$ is
uniform over the $M(x,y)$ locations. Each compatible location has the same
likelihood, equal to $1$ for a deletion or $1/4$ for a replacement.

Let $Q$ be the joint law of $(X,J,Y)$ when $X$ is uniform and let $P^*$ be
the joint law using input law $P$. Fix the actual location $j$ and a
different candidate $k$. Under $Q$, the probability of compatibility with
$k$ is $2^{-|j-k|}$ for either edit type. For deletion, the input
bits between $j$ and $k$, inclusive, must agree. For replacement and
$j<k$, the output of the actual edit must agree with the unshifted input
in positions $j$ through $k-1$. If $k=j+1$, one fair replacement bit
must match. If $k\ge j+2$, both fair bits must match and there are
$k-j-2$ consecutive equalities between adjacent input bits. Their
joint probability is $2^{-(k-j)}$. Reversing the input and output
strings gives the calculation for $k<j$. Including the true location
gives $\mathbb E_Q M\le 1+2\sum_{r\ge1}2^{-r}=3$.

Write $D=m-H_P(X)$. Then $D_2(P^*\Vert Q)=D$ by the relative
entropy chain rule. Nonnegativity of the relative entropy from $P^*$
to the probability law with density $M/\mathbb E_Q M$ relative to $Q$
gives
$$
 H_P(J\mid X,Y)=\mathbb E_{P^*}\log_2 M
 \le D+\log_2 3.
$$
Also $H(Y\mid X)=\log_2 m+H(Y\mid X,J)-H(J\mid X,Y)$.
For deletion $H(Y)\le m-1$ and $H(Y\mid X,J)=0$. For replacement
$H(Y)\le m+1$ and $H(Y\mid X,J)=2$. Both cases give
$$
 I_P(X;Y)\le m-\log_2(2m/3)+D.
$$

### Claim 1. Converse for mixed edits

In the full channel on $n=2^b$ inputs, start from the entire interval.
Split any interval with at least two edits into equal halves and continue
recursively. Call the resulting intervals with no further split leaves.
Give the receiver the partition, the edit type (or absence of an edit)
in each leaf, and the list of leaf output strings. The partition and
types are functions of the edit pattern and are independent of the
input. Given the partition and types, the leaf channels form a product
of clean channels and single-edit channels as above. In fact, the leaf
counts already certify every split decision. Thus the edit pattern is
uniform over the Cartesian product of the single-edit location sets
compatible with the revealed partition and types. Replacement bits
remain independently fair. Concatenating the leaf outputs recovers the
usual output.

For any input law on $X^n$, put $D_n=n-H(X^n)$ and
$D_B=|B|-H(X_B)$ for each leaf $B$. Conditional on the revealed
partition and types, the input law is the original one. Conditional
independence of leaf outputs given the inputs, and subadditivity of
their output entropies, bound the mutual information by the sum of the
leaf mutual informations. A clean leaf contributes $|B|-D_B$, and an
edited one contributes at most $|B|-\log_2(2|B|/3)+D_B$. For every
partition, $\sum_B D_B\le D_n$ by subadditivity of input entropy.

The event of no edits has probability $P_0=(1-a)^n$ and yields exactly
$n-D_n$ in the genie bound. On its complement, all entropy-deficit
terms in that bound sum to at most $D_n$. After averaging, the net
coefficient on $D_n$ is at most $1-2P_0\le0$. This step allows an
arbitrary input law. It follows that
$$
 I(X^n;Y)\le n-\mathbb E\sum_{B\text{ edited}}\log_2(2|B|/3).
$$

Condition on an edit at a given position. Its leaf has depth $T$,
so its length is $n2^{-T}$. For $0\le j<b$, the event $T>j$ occurs
exactly when the position's depth-$j$ dyadic interval contains another
edit. The other $n/2^j-1$ positions independently have edit probability
$a$. Hence
$$
 \mathbb E[T\mid\text{edit at the position}]
 =\sum_{j=0}^{b-1}\bigl[1-(1-a)^{n/2^j-1}\bigr]
 \le 2na .
$$
Each edited leaf contains one edit. Summing over positions and using the
block capacity divided by $n$ as an upper bound on $C$ proves the
finite-$n$ inequality. For $0<a\le 1/2$, take the largest power of two
at most $1/(2a)$. Then $P_0\ge1-na\ge1/2$, $\log_2 n\ge\log_2(1/a)-2$,
and $2na\le1$. This gives the stated lower bound on the capacity loss.

### Claim 1. Fair-input lower bound

Let $E^N$ be the per-position edit pattern on an even-length fair i.i.d.
input block, and $S=|Y|$. Conditional on each edit pattern, the output
is uniform over the words of its length. Consequently
$H(Y)=H(S)+N(1+p_i-p_d)$. The output is determined by $X^N,E^N$ and
the fair pairs. Conversely, $X^N,E^N,Y$ determine all the generated
pairs by parsing $Y$. The entropy identity is
$$
 I(X^N;Y)=N(1-H_3-a)+H(S)+H(E^N\mid X^N,Y).
$$
For a lower bound on the last entropy, additionally condition on the
separate outputs of consecutive two-input blocks and the multiset of
edit types in each block. The pairs of inputs and their edit random
variables are independent across blocks, so the conditional entropy
adds over the blocks. Given exactly one edit in a two-input block,
the preceding single-edit calculation shows an expected posterior
entropy of $1/2$ bit for either type. There are two compatible
locations with probability $1/2$, and one otherwise. The chance
of exactly one edit in a given block is $2a(1-a)$. All other
conditional entropies are nonnegative. We obtain
$H(E^N\mid X^N,Y)\ge Na(1-a)/2$. Passing along even blocklengths in the
capacity limit proves the lower bound. Since
$H_3=h_2(a)+a h_2(p_i/a)$ and
$-(1-a)\log_2(1-a)\le a\log_2(\mathrm e)$, the stated upper bound on
$1-C$ follows for $a\le1/2$.

### Claim 2. Chords from the noiseless vertex

Write $L(p_d,p_i)=1-C_{\mathrm{IDS}}(p_d,p_i)$.
Applying Claim 1 at total edit probabilities $a$ and $\lambda a$ gives
$$
 L(\lambda p_d,\lambda p_i)-\lambda L(p_d,p_i)\ge
 \lambda a\bigl[\log_2(1/\lambda)-19/4-\log_2(3\mathrm e/2)\bigr]>0
$$
for $\lambda\le 1/128$. The last sign follows from
$\mathrm e<3$ and $(9/2)^4<2^9$, so that $19/4+\log_2(3\mathrm e/2)<7$.

## Verification

The likelihoods used above are the three branches of the frozen
`idsProb` definition, and its capacity takes the infimum of exactly the
block mutual informations used in the converse. The analytical
proof has not been formalized in Lean. The
[exact enumeration](code/check_low_edit_partition.py) verifies the
single-edit compatibility probabilities through blocklength eight, the
fiber structure of the dyadic partition for all ternary masks through
blocklength eight, and the expected-depth identity for three exact
edit mixtures. The checks use integer counts and rational probabilities.

I read the five earlier attempts in this directory, the published
Kanoria–Montanari deletion paper, the author version of Tegin–Duman,
and the primary sources on fragmentation and finite-length bounds
listed below. I searched for “Gallager simultaneous insertion deletion
small probabilities capacity asymptotic,” “capacity small insertion and
deletion probabilities Gallager expansion,” and “synchronization channel
capacity low noise adaptive genie partition exactly one edit.” The
deletion and replacement axes have stronger asymptotic expansions in
Kanoria–Montanari and Tegin–Duman, respectively. The fragmentation and
finite-length sources use revealed output splits and edit layers.
I did not find the adaptive converse or the uniform two-parameter
low-edit estimate in these sources. The contribution is the converse
when both error types occur within the same stream, with constants
independent of their ratio.

## Dead Ends

The endpoint routing comparison leaves the output interleaving
unresolved. At the noiseless vertex, revealing a count on a fixed
partition and discarding blocks with two or more edits also loses too
much. At block size of order $1/a$ a positive fraction of edits
share a block, so this discards a positive fraction of the leading
$a\log_2(1/a)$ penalty. Shortening the blocks by a logarithmic factor
would reduce that loss at the cost of an $a\log_2\log_2(1/a)$ term.
The recursive partition avoids that cost. Its finite overhead remains
of order $a$, so this argument leaves the coefficient of the linear
term and the general Jensen inequality open.

## References

- [Y. Kanoria and A. Montanari, “Optimal Coding for the Binary Deletion Channel With Small Deletion Probability,” IEEE Trans. Inf. Theory, 2013, published version](https://ykanoria.github.io/Deletion_paper.pdf).
- [B. Tegin and T. M. Duman, “Capacity Approximations for Insertion Channels With Small Insertion Probabilities,” IEEE Trans. Inf. Theory, 2026, Theorem 13 of author version v4](https://arxiv.org/html/2411.14771v4).
- [M. Rahmati and T. M. Duman, “Bounds on the Capacity of Random Insertion and Deletion-Additive Noise Channels,” IEEE Trans. Inf. Theory, 2013, §V of author version](https://yoksis.bilkent.edu.tr/pdf/files/10.1109-TIT.2013.2262019.pdf).
- [M. Rahmati and T. M. Duman, “Upper Bounds on the Capacity of Deletion Channels Using Channel Fragmentation,” IEEE Trans. Inf. Theory, 2015, §III, published version](https://yoksis.bilkent.edu.tr/pdf/files/8339.pdf).
- [R. Morozov and T. M. Duman, “Simple Finite-Length Achievability and Converse Bounds for Deletion and Insertion Channels,” §§IV-E and VI-D of author version v4](https://arxiv.org/html/2504.20961v4).
- Earlier work in this directory. [Provenance](2026-11-28-claude-opus-5-5-provenance-survey.md), [Poisson limit](2026-12-02-codex-open-entropy.md), [uniform high-noise order](2026-12-02-codex-sync.md), [high-replacement converse](2026-12-03-codex-attack-ids.md), and [high-replacement coefficient and interleaving obstruction](2026-12-03-codex-scheduled.md).
