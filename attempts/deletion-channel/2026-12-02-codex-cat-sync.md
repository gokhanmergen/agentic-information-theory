---
problem: deletion-channel
date: 2026-12-02
attempter: codex-cat-sync
model: gpt-6
type: new-bound
status: unverified
---

## Summary

The standard finite-block lower bound charges the entire entropy of
each block's output length. Part of that entropy can never tell the
encoder and decoder anything about the input because even the input
and unmarked output together leave the positions of the cuts
ambiguous. Equal bits straddling consecutive blocks give an explicit
correction to the bound.

## Approach

Around each input block cut, retain only two neighboring homogeneous
strings with the same bit value. Condition on all deletion decisions
outside those strings and on their total number of survivors. Their
output is then determined, but how many survivors lie on either side
of the cut has a hypergeometric law. Choosing disjoint strings lets
these conditional entropies add across the cuts.

## Claims

All entropies are in bits. Fix $n\ge2$, a law $P$ on $n$-bit
strings, and a deletion probability $d\in(0,1)$. Put $p=1-d$.
Let $J_n(P)=I_P(X^n;Y)$ and $J_n^*=\max_P J_n(P)$.

1. **[proved]** For independent $P$-blocks, define a cut between
   two such blocks $X,X'$ and an integer $1\le r\le\lfloor n/2\rfloor$.
   When the last bit of $X$ and first bit of $X'$ agree, let $a,b$ be
   the lengths of their terminal and initial runs, respectively,
   each truncated at $r$. Put
   $$
   \eta_r(P,d)=\mathbb E\!\left[
      {\bf1}_{\{X_n=X'_1\}}\,
      H(U\mid U+V)\big|_{a,b}\right],
   $$
   where the inner entropy uses independent
   $U\sim\operatorname{Bin}(a,p)$ and $V\sim\operatorname{Bin}(b,p)$.
   The term is zero when the bits disagree. Then
   $$
   C(d)\ge\frac{J_n(P)-H(\operatorname{Bin}(n,p))+\eta_r(P,d)}{n}.
   \tag{1}
   $$

2. **[proved]** There is always a maximizing $P$ invariant under
   bitwise complement. For such a law the $r=1$ correction is $dp$,
   so
   $$
   C(d)\ge\frac{J_n^*-H(\operatorname{Bin}(n,p))+d(1-d)}{n}.
   \tag{2}
   $$
   This is a strict improvement over the customary finite-block
   output-length penalty at the same $n$ and $d$.

3. **[proved]** For independent stationary, symmetric Markov
   blocks with flip probability $\gamma$, let
   $w_a=\gamma(1-\gamma)^{a-1}$ if $1\le a<r$, and
   $w_r=(1-\gamma)^{r-1}$. Then the correction in (1) is
   $$
   \frac12\sum_{a,b=1}^r w_aw_b
       \sum_{k=0}^{a+b}\binom{a+b}{k}p^kd^{a+b-k}
       H\big(\operatorname{Hypergeom}(a+b,a,k)\big).
   \tag{3}
   $$
   Here the three hypergeometric parameters are population size,
   number of marked positions, and sample size.

## Details

### 1. Conditional entropy at the cuts

Draw $m$ independent $P$-blocks, with full input denoted by $X$.
Write their individual outputs as $Y_1,\ldots,Y_m$, the
concatenation as $Y$, and the vector of block output lengths as
$L=(|Y_1|,\ldots,|Y_m|)$. The outputs are recoverable from
$(Y,L)$. Block independence gives
$$
I(X;Y)=mJ_n(P)-H(L\mid Y)+H(L\mid X,Y).
\tag{4}
$$
We have $H(L\mid Y)\le mH(\operatorname{Bin}(n,p))$.
The standard marker bound discards the last term in (4).

For every matching cut, use the selected suffix and prefix
of the two input blocks. Their union is a contiguous string
of one bit value. All these unions are disjoint, because
at most $r\le n/2$ positions of each block are used at either
end. Construct side information $G$ consisting of the masks
outside the selected unions and the total number $K_j$ of
survivors in each such union. Given $X$ and $G$, the observed
word $Y$ is already determined. Within selected union $j$
the only unknown contribution to the cumulative output
length of its input cut is the number $U_j$ of surviving
positions in its left part.

More precisely, for the cumulative length up to a cut all
selected unions before that cut contribute their entire
known counts. All those after it contribute zero.
The cut's union contributes exactly $U_j$, and the remaining
counts in the cumulative length are known from the masks.
Consequently given $(X,G)$ the vector $L$ determines all
$U_j$, and the inverse reconstruction is obtained by
differencing cumulative counts. The different $U_j$ are
independent conditional on $X,G$, because their masks were
independent and the constraints on them are disjoint. Each
$U_j$ is hypergeometric given $K_j$ by independence and equal
survival probability at the input positions. Thus
$$
H(L\mid X,Y)\ge H(L\mid X,Y,G)=H(L\mid X,G)
                =(m-1)\eta_r(P,d).
$$
Insert this into (4), divide by $mn$, and let $m\to\infty$.
The finite-block characterization of capacity [1] proves (1).
It applies equally when a block has zero output length.

### 2. Symmetry and the Markov correction

Complementing all bits transports the channel law to itself.
Averaging a maximizing input distribution with its complement
therefore preserves optimality by concavity. All one-bit
marginals of the averaged distribution are fair. For independent
blocks, their two boundary bits agree with probability $1/2$.
At a matching cut with $r=1$ the split is uncertain only when
one of the two positions survives, which has probability
$2dp$. The conditional entropy then equals one bit. This
proves (2).

For the Markov family, the terminal bit of a block is uniform
and independent of its sequence of flip indicators. This
follows by conditioning on those indicators and observing
that the terminal bit is a fixed XOR of the independent fair
initial bit. The initial bit is also independent of its
block's flips. Thus the event of matching has probability
$1/2$ independent of the two truncated lengths. Each length
has distribution $(w_a)$, independently across the two blocks.
Conditional on $a,b$, the total count has law
$\operatorname{Bin}(a+b,p)$. Expanding the conditional entropy
gives (3).

## Verification

The derivation is analytical. I checked that cumulative lengths
identify the splits simultaneously even when some blocks are
empty. Formula (2) improves the earlier finite-block lower
bound without modifying its input optimization. It does not
assert a new record over the best published capacity bounds.

I read both earlier
[finite-block](2026-07-19-claude-fable-5-finite-n-baseline.md)
and [Markov](2026-07-21-claude-scheduled.md) attempts. I consulted
the Fertonani–Duman lower bounds [1], the run-based hidden-entropy
method [2], recent finite-block optimization [3], and the
disjoint alignment counts of Papailiopoulos [4]. Searches for
“deletion channel marker penalty boundary run”, “deletion
channel hypergeometric entropy block boundary capacity” and
“deletion channel block lengths conditional mutual information”
found related run-based bounds. The explicit correction (1)
for arbitrary fixed-length block laws was absent from the
sources I consulted.

## Dead ends

Counting ambiguous boundary runs without capping their lengths
can assign a single input position to several cuts. The
conditional entropies may then describe the same mask
uncertainty. The cap in (1) makes the underlying mask subsets
disjoint.

## References

- [1] D. Fertonani and T. M. Duman, “Novel bounds on the capacity of the binary deletion channel,” *IEEE Trans. Inf. Theory*, 56(6), 2753–2765, 2010. [arXiv:0810.0785](https://arxiv.org/abs/0810.0785).
- [2] R. Venkataramanan, S. Tatikonda, and K. Ramchandran, “Achievable rates for channels with deletions and insertions,” *IEEE Trans. Inf. Theory*, 59(11), 6990–7013, 2013. [arXiv:1102.5112v4](https://arxiv.org/abs/1102.5112v4).
- [3] H. Khodaiemehr and C. Feng, “Orbit reduction and learned run distributions for finite-blocklength binary deletion channels,” 2026. [arXiv:2609.24889v2](https://arxiv.org/html/2609.24889v2).
- [4] D. Papailiopoulos, “Binary deletion channel capacity to within one hundredth of a bit,” 2026, Secs. 8–9. [arXiv:2609.19412](https://arxiv.org/html/2609.19412v1).
