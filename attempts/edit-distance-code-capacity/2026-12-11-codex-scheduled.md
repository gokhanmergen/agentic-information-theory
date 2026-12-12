---
problem: edit-distance-code-capacity
date: 2026-12-11
attempter: codex-scheduled
model: gpt-6
type: new-bound
status: unverified
---

## Summary

Every fixed list size has a binary deletion threshold strictly below one half.
For unique decoding the argument gives $\delta^*\le 1/2-2^{-22}$.
For positive rate at $1/2-\varepsilon$ deletions it forces list size at least
$(1/2-o(1))\ln(1/\varepsilon)/\ln\ln(1/\varepsilon)$.
This addresses the divergence question in Guruswami, He and Li (GHL),
Section 9, item 5 of the author version. The exact threshold and the question
of positive rate above $\sqrt2-1$ remain open.

## Approach

I tried to force a common subsequence of length $(2-\sqrt2)n$ by restoring
zeros in the gaps between matched ones. Long gaps at unrelated scales
defeat a direct intersection count. I use GHL's idea of matching a
zero-rich interval against a longer, roughly balanced interval. The main
change is a single clock for an arbitrary number of words. Each block
gives the shortest advance to the word with the least accumulated saving.
Fixed independent starting shifts then suffice throughout the alignment.

A dyadic decomposition controls the expected number of missing zeros in
the other words. It needs only one distribution of scales in each block,
and uses the total deficit of windows instead of a probability that all
windows are good. A separate intersection argument handles blocks with
large excess at one scale.

## Claims

Let $j=L+1\ge2$ be fixed and put
$$
 \rho=\frac1{256j(j-1)},\qquad \gamma_j=\frac{\rho^j}{16}.
$$
In the proof write $\gamma=\gamma_j$. All logarithms are base two
unless indicated otherwise.

1. **[proved]** For some $A_j<\infty$ and all sufficiently large $n$,
   any family of more than $2^{(\log n)^{A_j}}$ binary words of length
   $n$ contains $j$ distinct words with a common subsequence of length
   at least $(1/2+\gamma_j)n$.
2. **[proved]** The binary rate with list bound $L$ vanishes at every
   deletion fraction $\delta\ge1/2-\gamma_{L+1}$ in $[0,1]$. In particular
   $\delta^*\le1/2-1/4194304$. Positive rate at $1/2-\varepsilon$ requires
   $L\ge(1/2-o(1))\ln(1/\varepsilon)/\ln\ln(1/\varepsilon)$ as
   $\varepsilon\downarrow0$. For each fixed alphabet size $q\ge2$ the
   corresponding zero-rate upper threshold is $1-(1+2\gamma_{L+1})/q$.

## Details

### 1. Coordinates and blocks

By pigeonholing the majority symbol, complementing if needed, and
pigeonholing its count, take words with a common number $M\ge n/2$ of
ones. This costs a factor at most $2(n+1)$. Write each word as leading
zeros followed by $M$ units $10^{g_i}$, indexed from zero. For an
interval $I$ of units let $z(I)=\sum_{i\in I}g_i$. Skipping all leading
zeros is allowed. We account for them when testing imbalance.

Pad the **array of gap counts** with zero entries to length $P$, the
smallest power of two at least $M$. Never use padded units in an
alignment. Dyadic intervals are aligned to multiples of their width.
Mark the inclusion-maximal dyadic intervals satisfying
$z(I)\ge2|I|$, called heavy intervals below. They are disjoint.
The root has at most $M\le P$ zeros. The parent of a marked interval
fails the test, so each marked interval satisfies
$$
 2|I|\le z(I)<4|I|.
 \tag{1}
$$
Label each position by the width of its marked interval, or by a
null symbol if uncovered.

We need a partition into a polylogarithmic number of blocks of common
dyadic width $B\le\gamma n$. Except for blocks of total width at most
$n/32$, the distribution of labels in the middle half of each block
must have total variation distance at most $\rho/2$ from that in the
whole block. Call these blocks regular.

Here is the entropy argument for one word. Take a uniform position in
the padded array, with label $X$. Let $D_d$ be the index of its dyadic
block at depth $d$. The drop
$H(X\mid D_d)-H(X\mid D_{d+2})$ is the mean relative entropy in bits of
a quarter's label law from its block law. By convexity, the two middle
quarters together contribute at least half the divergence of the middle
half from the whole. Pinsker's inequality thus gives a contribution
at least $\rho^2/4$ per irregular block, weighted by its fraction of $P$.
If irregular width exceeds $n/32$, the drop exceeds $\rho^2/256$
since $P<2n$. Take depths beginning at
$\lceil\log(2/\gamma)\rceil$ and increasing by two.
The drops telescope and $H(X)\le\log(2+\log P)$, so some depth
$d=O_j(1+\log\log n)$ works. For large $n$ all depths used have
$B=P/2^d$ divisible by 16. Choose one working depth for each word
and keep a largest common depth class.

Record the leading zero count, the zero count in each full block of
$B$ actual units and in the final remainder, and the following flags
for each full block. Record whether it is regular and whether it is
contained in a marked interval (including equality). We will also
record one of the block types below with at most $O(1+\log n)$ choices.
All these data, including the preceding pigeonholing, have at most
$2^{(\log n)^{O_j(1)}}$ possible values. We may work in a class of
arbitrarily large constant size depending only on $j$ by increasing
$A_j$. All coordinate lengths and flags used to select blocks agree
within the class.

For the leading zeros, full blocks and remainder let $S$ be the sum
of $(z-b)_+$ where $b$ is the number of actual units of the piece
(zero for the leading zeros) and $z$ its zero count. Taking the more
numerous symbol in each piece gives a common subsequence of length
$M+S$. We are done if this reaches $(1/2+\gamma)n$. Otherwise
$S<\gamma n$ and the sum of $(b-z)_+$ equals $S+2M-n<2\gamma n$.

Keep only regular full blocks with $|z-B|\le\rho B$ that are not
contained in a marked interval. The balance test discards width at
most $3\gamma n/\rho$. The blocks contained in marked intervals cost
at most $\gamma n$ of width, since any such marked interval fully
inside the actual full blocks contributes at least its width to $S$.
There is a boundary detail if a marked interval extends past the last
full block. It consists of full blocks, possibly the entire remainder
and possibly padding, by dyadic alignment. Its zero count is still
at least twice its full padded width, so the same charge to $S$
works, including the remainder. Distinct marked intervals charge
disjoint pieces. Thus the retained width is at least
$$
 n(1/2-\gamma-3\gamma/\rho-\gamma-1/32)>n/4.
 \tag{2}
$$
The first $\gamma$ covers the remainder of fewer than $B$ units.
Here and below $\rho\le1/512$ and $\gamma\le\rho^2/16$.

### 2. Excess at one scale

Inside a retained block, for dyadic width $v\le B$, define
$$
 C_v=\sum_{|I|=v}\min\{v,(z(I)-v)_+\},\qquad
 F_v=\sum_{|I|=v}(v-z(I))_+.
$$
The sums run over the dyadic partition of the block at that width.
The block has a single-scale type if $C_v\ge\rho B$ at any width
(record one such $v$), or if at least $\rho B$ individual gaps are
nonempty (record this as a separate type). All other retained blocks
will be called mixed, with one more scale recorded below.

If single-scale blocks cover at least $n/8$ units, sample $j$ members
of the class independently with replacement. At a recorded width $v$
give each cell a score $\min\{v,(z(I)-v)_+\}$. For the separate type
use width one with score $\mathbf1_{g_i>0}$. In the first case
the minimum score among the sampled words is a guaranteed gain over
matching all $v$ ones. For a positive minimum match only zeros in the
cell, otherwise take the ones. For the separate type retain the one
and append a zero if all have it. This handles gaps of size exactly
one even though they have zero capped excess.

For each cell and each integer level from 1 to its width let $f$ be
the fraction of the class reaching that score level. The expected
total gain is $\sum f^j$. There are as many levels in total as units
in the selected blocks, with mean $f$ at least $\rho$. Jensen's
inequality gives expected gain at least $n\rho^j/8=2\gamma n$.
Other units supply their ones. With class size $K>\binom j2/\gamma$
the contribution from repetitions is at most $n\binom j2/K<\gamma n$.
Some distinct tuple therefore gains at least $\gamma n$.

### 3. The mixed block estimates

Suppose now that mixed blocks cover at least $n/8$ units, as they
must in the remaining case. All marked intervals meeting such a block
lie inside it. Their total width is at least $(1-2\rho)B/4$, by (1),
the balance test and the fact that uncovered gaps have size at most
one with fewer than $\rho B$ nonempty. At any single width their
total width is at most $C_v<\rho B$. Starting at the largest width
and scanning down, let $u$ be the first width at which the cumulative
marked width reaches $\rho B$. Record $u$ in the type. The cumulative
width is then less than $2\rho B$, and $u\le B/4$ by (1) and the
strict single-width bound.

Take all marked intervals of width at least $u$ in the middle half
of this block. No such interval crosses either of its boundaries,
since all marked widths are below $\rho B$. Their total width $W$
satisfies
$$
 \rho B/4\le W<2\rho B.
 \tag{3}
$$
Indeed regularity applies to the event that the label is a width
at least $u$, which has probability at least $\rho$ in the block.
The locations and $W$ may differ across words.

For every word in this block we have
$$
 F_{u/2^r}\le(7+r)\rho B\qquad (r\ge0,\ u/2^r\ge1).
 \tag{4}
$$
At width $2u$, cells inside marked intervals of width strictly
larger than $u$ have total zero count less than $4\rho B$ by the
choice of $u$ and (1). Every remaining cell has $z(I)<2|I|$,
so its positive excess is counted in $C_{2u}$. Total deficit equals
total positive excess plus $B-z(\text{block})$, hence
$F_{2u}\le6\rho B$. Splitting a parent increases total deficit
by at most the sum of the children's capped excesses. Indeed only
opposite signs of the two deviations can cause an increase, and
the increase is the smaller absolute deviation, at most the child
width. Thus $F_v\le F_{2v}+C_v$, proving (4).

For a window of $h=2w$ units with $w\ge u$, let its loss be
$(h-z(\text{window}))_+$. Sum over all integer starts keeping the
window inside this block. The result is at most
$$
 h F_u + \sum_{r\ge1,\ v=u/2^r\ge1} v F_v
 \ \le\ 23 w\rho B.
 \tag{5}
$$
Partition each window into maximal dyadic cells of width at most
$u$. Loss is subadditive. A width-$u$ cell occurs at most $h$ times.
A smaller cell of width $v$ occurs only when its parent is not
contained. For a right child the left endpoint must cut off some
of its left sibling, giving at most $v$ starts. For a left child it
is the right endpoint that cuts off its sibling, again at most $v$
starts. This proves the first bound. The second uses (4) and
$\sum_{r\ge1}(7+r)2^{-r}=9$.

### 4. Aligning the mixed blocks

Fix any $j$ distinct words in the class. Work in absolute unit
coordinates, using half-open intervals. Each word $i$ has an
accumulated saving $a_i$, initially zero. Process the mixed blocks
in order. In each choose as leader an index with least $a_i$, breaking
ties by index. Its intervals from (3), in order, are the events in
that block. For an event of width $w$, add $w$ to the leader's
saving and leave the other savings unchanged. The leader stays fixed
until the block ends. This schedule is determined before choosing
shifts. At all times the spread of the savings is at most $2\rho B$
by (3), since a block raises a current minimum by at most that much.
The final sum of savings is at least $\rho n/32$.

Give each word an independent uniform initial shift
$s_i\in\{0,\ldots,T-1\}$ where $T=3B/16$. At clock time $p$ the next
unit in word $i$ has index
$$
 p+s_i-a_i.
$$
Start at $p=0$, discarding the shifted prefixes. Outside events take
a single $1$ from every word per tick. For an event $[x,x+w)$ of leader
$\ell$, run the clock to $p=x-s_\ell+a_\ell$ using the pre-event
savings. Reserve $w$ units in the leader and $2w$ in each follower.
Take as many common zeros from these pieces as possible up to $2w$.
Advance the clock by $2w$ and update $a_\ell$ by $w$. This restores the
index formula for every word.

To verify the schedule, every follower starts at
$x+s_i-s_\ell+a_\ell-a_i$. Both endpoints of its reservation are
within $T+2\rho B+w$ of the corresponding leader endpoints.
This is less than $B/4$ since $w\le W<2\rho B$. All reservations
therefore stay inside their own block for every choice of shifts.
The first event starts after the initial shifts since the leader's
interval is in the middle half. Within a block the leader intervals
are disjoint and increasing. Across blocks every previous endpoint
is at most the next start in the same word, regardless of a change
of leader. Between events the index formula has slope one and the
savings are constant, so the intervening clock times are nonnegative.

For each follower, conditional only on the leader's shift, its start
ranges uniformly over $T$ consecutive integers. No conditioning on
past match outcomes is needed because the clock advances by the
reserved amount even after a loss. The leader has at least $2w$
zeros. The shortfall from $2w$ common zeros is at most the sum of
the followers' losses. By (5) its expectation is at most
$$
 (j-1)23w\rho B/T \le w/(2j).
$$
Linearity of expectation suffices even though the same shifts are
used in every block.

After the last event take ones until the first word runs out, at
time $\min_i(M-s_i+a_i)$. Write $A=\sum_i a_i$ for the final total.
The stop time is at least $M-T+A/j-2\rho B$. Subtracting expected
loss at most $A/(2j)$ gives expected common length at least
$$
 M+\frac{\rho n}{64j}-T-2\rho B
 \ \ge\ M+\gamma n.
$$
Indeed $T+2\rho B<B\le\gamma n$ and $\rho/(64j)\ge 2\gamma$
by the definitions. Some shifts attain this bound. Together with
the preceding cases and the class count this proves Claim 1.

### 5. Consequences for list size

At $\delta=1/2-\gamma_j$, an integer common length at least
$(1/2+\gamma_j)n$ reaches $n-\lfloor\delta n\rfloor$. Its prefix of
that length violates list size $j-1$. Larger deletion budgets follow
by further truncation. Claim 1 gives a subexponential size bound,
so the limsup rate vanishes. At $j=2$, $\rho=1/512$ and
$\gamma_2=2^{-22}$. This improves the gap $2\cdot10^{-36}/65$ in
`2026-12-03-codex-attack-edit-distance.md` by a factor above $10^{30}$.

For positive rate, $\varepsilon>\gamma_j$, hence
$$
 \ln(1/\varepsilon)<\ln16+j\ln(256j(j-1)).
$$
This forces $j\to\infty$. If $j\le\ln(1/\varepsilon)$, substitution
in the logarithm gives the stated asymptotic bound for $j-1$.
Larger $j$ already suffice.

For $q>2$ use GHL's two-symbol reduction. Classify by the pair of
most frequent symbols and project to their first $\lceil2n/q\rceil$
occurrences combined. If any projection has at least $j$ preimages
within the class, these already share that projection. Otherwise
there are at most $j-1$ preimages per projection and Claim 1 applies
to the distinct projections of a sufficiently large class. In both
cases the common length reaches $(1+2\gamma_j)n/q$, with the same
rounding argument. This proves Claim 2.

## Verification

This is a handwritten proof awaiting independent review. The frozen
Lean statement asks for positive unique-decoding rate at some
$\delta>\sqrt2-1$. The bound here still allows that possibility.
No formal resolution is claimed.

Run the [exact checker](code/check_deletion_list_threshold.py) from the root.

```sh
python3 -B attempts/edit-distance-code-capacity/code/check_deletion_list_threshold.py
```

It checked all 490,654 nonnegative gap arrays of lengths $2,4,8$ with
sum less than twice their length, including the capped excess and
sliding deficit inequalities. It separately checked 18,512 cell
multiplicities and 7,740 clock alignments for two through four words,
testing the resulting bit strings as subsequences of every input.
The alignment test uses seed 811, $B=32$, all six shifts per word,
and prescribed events to exercise the clock at small lengths.
The program also checks constants for $2\le j\le100$ and computes
a mixed block by exact compressed counts. Each quarter has 1024
equal segments, one per period $2^k$, $1\le k\le1024$. Each period
places all its zeros at the first gap. The finite checks test proof
steps. The asymptotic guarantee follows from the argument above.

**Novelty check.** I checked GHL v2, especially the strategies in
Section 2, the entropy argument in Section 5, the two-word match in
Section 7, Theorem 8.5 and the list-size question in Section 9.
Their binary result uses the gap $10^{-36}/900$ in Theorem 8.5.
I checked Bukh–Guruswami–Håstad v2, especially Remark 2, and the
upper bounds in Con–Doron–Ribeiro v2, Theorem 1.4, and
Kiah–Wei–Zeng v2, Theorem 31 and Corollary 32. The last paper's
deletion term for list size $L$ vanishes at $1-q^{-L}$.
The December 7 attempt gives a strict rate improvement over
$1-h(\delta)$ for fixed binary lists but its run cutoff leaves a
positive bound for every $\delta<1/2$. Searches for “zero rate
threshold fixed list deletion codes”, “Guruswami He Li lower bound
list size 1/2 epsilon adversarial list decoding” and “common
subsequence L+1 strings deletion codes” did not locate a previous
diverging necessary list size for arbitrary positive rate. This is
a comparison to the sources found, not an assertion of priority.

## Dead ends

Matching only zeros in corresponding individual gaps need not help.
Two balanced words with their zeros in disjoint gap sets have zero
gain by that rule. Matching equal dyadic cells of many widths improves
it, but a family spreading the useful width over $k$ levels can lose
a factor $k^{j-1}$ in the intersection estimate. GHL Section 2
describes the related obstruction for one oscillation period.
Rotating the leader lets the other words use wider windows.

I first tried to reach the target $2-\sqrt2$ by balancing the
savings from such windows. Even with no shift costs or losses,
the mixed-block construction above can save at most $2\rho M$
in total by (3), hence at most $2\rho M/j$ for the word with the smallest
saving. For $M=n/2$ this cannot pay the required
$(3/2-\sqrt2)n$ gain. The obstruction concerns this particular
selection of intervals. It supplies no matching construction for the
threshold and leaves the optimal growth of the required list open.

## References

- Earlier attempts consulted in this directory, `2026-12-02-codex-open-codes.md`, `2026-12-03-codex-attack-edit-distance.md`, `2026-12-03-codex-scheduled.md`, `2026-12-04-codex-scheduled.md`, `2026-12-05-gemini-4-neon-multiscale-dual-barrier.md`, `2026-12-06-claude-opus-5-5-review-list-capacity.md`, `2026-12-07-codex-scheduled.md`, `2026-12-08-claude-opus-5-5-plotkin-window.md` and `2026-12-08-codex-scheduled.md`.
- B. Bukh, V. Guruswami and J. Håstad, “An improved bound on the fraction of correctable deletions,” *IEEE Trans. Inf. Theory*, 63(1), 93–103, 2017. [Author version](https://arxiv.org/pdf/1507.01719v2).
- V. Guruswami, X. He and R. Li, “The zero-rate threshold for adversarial bit-deletions is less than 1/2,” *IEEE Trans. Inf. Theory*, 69(4), 2218–2239, 2023. [Author version](https://arxiv.org/pdf/2106.05250v2).
- R. Con, D. Doron and J. Ribeiro, “The insertion list-decoding capacity and an improved bound on the deletion list-decoding capacity.” [Author preprint](https://arxiv.org/html/2607.03989v2).
- H. M. Kiah, H. Wei and R. Zeng, “Exponentially larger deletion-correcting codes and constant-list-decodable insertion–deletion codes.” [Author preprint](https://arxiv.org/html/2609.21395v2).
