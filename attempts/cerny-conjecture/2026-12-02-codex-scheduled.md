---
problem: cerny-conjecture
date: 2026-12-02
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For the classical Černý automaton, I give a closed formula for the shortest word reaching each rank from the full state set. An interval minimization also gives the exact shortest word reducing any specified subset to any feasible cardinality, in a larger family with any number of single-state merge letters of a common step. For each proper divisor $g$ of $n$, a primitive circular binary example attains Rystsov's threshold $(n-g)^2/g+g-1$.

## Approach

The frozen Lean statement asks for a full reset of an arbitrary synchronizing transition system. I first tried to amortize compression over an entire reset, following the obstruction in `2026-12-02-codex-cat-finite.md`. A rotating coordinate system gives a useful exact accounting when letters move individual trajectories in a common direction. Several groups can advance using the same rotation letters. The obstruction to extending that accounting to general transition systems is described below.

## Claims

1. **[proved]** Work on $\mathbb Z/n\mathbb Z$, with $n\ge2$, rotation $a(x)=x+1$, and letters $b_p$ for a nonempty set $P$ of positions. Each $b_p$ sends $p$ to $p+d$ for a fixed $1\le d<n$, and fixes other states. Set $g=\gcd(n,d)$ and $m=n/g$. In each $+d$ orbit meeting a nonempty initial subset $S$, partition the occupied states into nonempty consecutive cyclic blocks by cutting at one or more gaps. For a block with first state $u$ and last state $u+Dd$, $0\le D<m$, set $T_0=0$ and
   $$
   T_{h+1}=\min\{t\ge T_h: u+hd+t\pmod n\in P\}\qquad(0\le h<D).
   $$
   The shortest length to image cardinality $r$ is the minimum of $\sum_i D_i+\max_i T_{D_i}$ over all such partitions with $r$ blocks. It is finite exactly for $c\le r\le |S|$, where $c$ is the number of occupied orbits. The formula yields a polynomial-time algorithm with a word witness.
2. **[proved]** For $C_n$, take $d=1$, $P=\{n-1\}$, and $S=\mathbb Z/n\mathbb Z$. For $1\le r<n$, put $k=n-r$, $q=\lceil k/r\rceil$, and $t=rq-k$. The exact shortest length to rank $r$ is
   $$
   L_{n,r}=k+(n-1)(q-1)+(r-t-1)(q+1).
   $$
   At rank $n$ the length is zero. At rank one it is the classical $(n-1)^2$.
3. **[proved]** In Claim 1, with $S=\mathbb Z/n\mathbb Z$ and $|P|=1$, the minimum rank is $g$, and its exact threshold is $n-1+(m-2)(n-d)$. Over all allowed $d,P$ with this value of $g$, the largest minimum-rank threshold is $(n-g)^2/g+g-1$. A binary automaton attains it with $d=g$ and $|P|=1$. This automaton is circular, strongly connected, and has period one.

## Details

### 1. Exact length of a prescribed compression

After $R$ rotations, write a trajectory's state as its relative state plus $R$, modulo $n$. The relative state changes only at an effective merge letter, when it advances by $d$. Fix an orbit of $+d$ and lift it to $\mathbb Z$, with $j$ representing $x+jd$ for some orbit representative $x$. A merge letter advances by one in a single congruence class modulo $m$, or leaves the whole orbit fixed. In particular, this lift is weakly increasing in $j$. The word induces a weakly increasing map $F$ with $F(j)\ge j$ and $F(j+m)=F(j)+m$.

Extend the cyclic list of occupied residues periodically to all integer lifts. Along this list, $F$ increases by a total of $m$ per period. Choose the cut just after a strict increase so that equal-lift runs are read intact. The runs give precisely the cyclic blocks of states with the same final relative state. To see this, two equal residues with different lifts must differ by $m$. In a single period starting after a strict increase, the range on the occupied states is strictly less than $m$, since at least one positive increment lies across the cut. Relative images from distinct orbits stay in disjoint orbits, and adding the final rotation count preserves their distinctness. Thus a word giving $r$ images has exactly $r$ blocks altogether.

If a block spans $D$ steps between its first and last states, its first trajectory must advance at least $D$ times, since the lift of the last trajectory cannot decrease. Each of the first $D$ advances on that trajectory must occur at a rotation count satisfying the displayed congruence for the corresponding $h$. Induction shows its actual rotation count at each advance is at least $T_{h+1}$. The representative trajectories of distinct blocks can never coincide at the same time, as their final states differ. A merge letter advances at most one of those representatives, so the word needs at least $\sum_i D_i$ merge letters and at least $\max_i T_{D_i}$ rotations.

For the reverse inequality, give each block its own list of $D_i$ merge moves at rotation counts $T_1,\ldots,T_{D_i}$. At a scheduled time $t=T_{h+1}$, the move uses $b_p$ with $p=u+hd+t\bmod n$. Sweep through the union of the schedules in increasing rotation count, respecting each block's internal order at ties. The consecutive arcs from the first to the last state of distinct blocks are disjoint in the relative coordinates. At each move, only the trajectory growing from the first state can advance. A trajectory initially at the next point joins it when reached, and all other trajectories wait. This gives exactly one image per block, with the claimed number of letters. A cut can be chosen in every occupied orbit, and each extra cut increases the block count by one, proving the feasibility range. Each letter also lowers cardinality by at most one, so shortest length to at most $r$ agrees with shortest length to exactly $r$ for $r\le |S|$.

For a polynomial algorithm, precompute the $O(n^2)$ possible block spans $D$ and terminal counts $T_D$. An optimum has $\max_i T_{D_i}$ equal to one of these counts or zero. For each candidate bound $T$, try each opening gap in each occupied orbit. In the resulting linear list, a directed edge from index $i$ to $j>i$ uses the block from occupied state $i$ through state $j-1$. Keep edges with $T_D\le T$, with weight $D$. The least weight for each block count is the shortest path of that many edges in this acyclic graph, computed by advancing one edge at a time in a table indexed by endpoint and count. Minimize over the opening gaps, then combine the orbit tables by minimizing the sum of their costs at each total block count. Minimize the resulting cost plus $T$ over candidate bounds. Storing the minimizing cuts gives the schedule above. This takes at most $O(n^6)$ arithmetic operations, with all rotation counts at most $(n-1)^2$.

### 2. Full-state rank profile for the classical series

Since every state is occupied, a block of span $D$ contains $D+1$ states. The sum of spans is always $k$. A block of positive span with first state $u\in\{0,\ldots,n-1\}$ finishes after $(n-1)D-u$ rotations. The first advance waits $n-1-u$ rotations, and each subsequent advance waits $n-1$. Singleton blocks take zero.

The maximum span is at least $q$, and if it exceeds $q$ then the rotation cost is at least $(n-1)q$. With maximum span $q$ the rotation cost is at most that value. It is therefore sufficient to minimize over spans at most $q$. Their total deficit from $q$ is $t$, so at least $r-t$ blocks have span $q$. In the usual numerical order their starts are at least $q+1$ apart. The last start is at most $n-1$, so the first start of a span-$q$ block is at most $n-1-(r-t-1)(q+1)$. This yields the claimed lower bound on the maximum rotation cost.

For equality, arrange exactly $r-t$ adjacent blocks of size $q+1$ ending with a block starting at $n-1$ and wrapping around. Fill the remaining arc with $t$ blocks of size $q$. The smallest start of a large block is $n-1-(r-t-1)(q+1)$. All shorter blocks cost at most $(n-1)(q-1)$, so this partition attains the lower bound. For $q=1$ it recovers $3k-2$, the early-rank result of `2026-12-02-codex-open-entropy.md`, and it determines the remaining ranks as well.

### 3. Exact minimum rank for a single merge letter

With one block per orbit and all states occupied, each span is $m-1$. For the single position $p$, the first advance waits $(p-u)\bmod n$, and the next $m-2$ advances each wait $n-d$ rotations. The first-state choice is free in each orbit. The smallest opening wait in an orbit is the unique residue in $\{0,\ldots,g-1\}$ congruent to $p-u$ modulo $g$. Their maximum is $g-1$. The $g(m-1)$ merge moves and the $(m-2)(n-d)+g-1$ rotations give the stated exact threshold.

Every additional merge letter can only shorten the minimum-rank word, and $d\ge g$. Thus $d=g$ with a single merge position attains the largest value in this family, which simplifies to $g(m-1)^2+g-1$. The cyclic permutation gives strong connectivity, and any fixed point of the merge letter contributes a loop. Kari, Ryzhikov, and Varonka [5, Cor. 1] give the circular binary lower-bound example $(n-g)^2/g$ with period $g$; this construction gives a value larger by $g-1$ in the class of circular binary automata without a period restriction. Rystsov [6, Eq. (38)] already attained the larger value for a ternary automaton with two permutation letters acting on a product of cycles. The equality here realizes that threshold with one permutation letter and gives the exact minimum-rank length for every step $d$.

## Verification

Run the integer-only checker from the repository root. [Verification script](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/cerny-conjecture/code/verify_rank_profile.py).

```sh
python3 attempts/cerny-conjecture/code/verify_rank_profile.py
```

It compares 413,396 exact subset-rank distances against breadth-first search for all 1,263 automata of the given form with $2\le n\le7$, including unreachable ranks. It applies the constructed words in all 401,984 feasible cases. The singleton-position cases also check Claim 3's closed form. Separately it checks the full-state formula in 135 rank cases for the classical series with $2\le n\le16$. The arguments above prove the formulas for all sizes. The checks are finite and the attempt has not undergone independent review or Lean formalization.

I checked the original Černý examples [1], Eppstein's interval-automaton algorithm for rank-one synchronization of a specified subset [2, Thm. 1], Dubuc's general bound for circular synchronizing automata [3], and the minimum-rank constructions and bounds of Kari, Ryzhikov, and Varonka [5, Secs. 3.2 and 4.2] and Rystsov [6, Thm. 4.11 and Eq. (38)]. I searched for “Černý automaton shortest words of given rank,” “rank compression exact length Černý series,” and “Černý type automata rank conjecture cyclic simple idempotent,” including Rystsov's preprint [6]. The rank literature supplies general upper bounds and extremal families. I found no exact all-ranks formula for $C_n$ or this shared-rotation interval minimization in the sources checked. No claim of a new record among arbitrary circular automata is made.

## Dead ends

I tried to make the same amortization work with arbitrary letters. Even preserving cyclic order permits multiple effective advances in a single letter, so the disjoint-block letter count fails. For example, on four cyclically ordered states the letter sending $0$ to $1$ and $2$ to $3$ while fixing $1,3$ merges two separate blocks in one step. Its lift is increasing in the weak sense, but it cannot be charged once per block in a lower bound. For general letters even the block contiguity can fail. The argument leaves the unrestricted quadratic bound open, consistently with the general upper bounds and open status in [4, 7].

## References

- [1] J. Černý, “Poznámka k homogénnym experimentom s konečnými automatmi,” *Mat.-Fyz. Časopis* 14(3), 208–216, 1964. [Journal scan](https://dml.cz/handle/10338.dmlcz/126647).
- [2] D. Eppstein, “Reset sequences for monotonic automata,” *SIAM J. Comput.* 19(3), 500–510, 1990. [Author copy](https://ics.uci.edu/~eppstein/pubs/Epp-SJC-90.pdf).
- [3] L. Dubuc, “Sur les automates circulaires et la conjecture de Černý,” *RAIRO Inform. Théor. Appl.* 32(1–3), 21–34, 1998. [Journal copy](https://www.numdam.org/article/ITA_1998__32_1-3_21_0.pdf).
- [4] M. Szykuła, “Synchronizing automata: Open problems,” *AFL*, 2026, Secs. 2.4–2.5. [Proceedings](https://arxiv.org/abs/2608.24245).
- [5] J. Kari, A. Ryzhikov, and A. Varonka, “Words of minimum rank in deterministic finite automata,” *DLT*, LNCS 11647, 74–87, 2019. [Institutional reprint](https://www.utupub.fi/items/7e1eedaa-43cd-4b3f-8780-56edb84fbdb0), [DOI](https://doi.org/10.1007/978-3-030-24886-4_5).
- [6] I. Rystsov, “Černý type automata and rank conjecture,” 2025 preprint. [arXiv:2501.19166](https://arxiv.org/abs/2501.19166).
- [7] M. V. Volkov, “List of results on the Černý conjecture and reset thresholds for synchronizing automata,” version 4. [arXiv:2508.15655v4](https://arxiv.org/abs/2508.15655v4).
- Prior attempts: [exact one-step compression profile](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/cerny-conjecture/2026-12-02-codex-cat-finite.md) and [subset reset formula and earliest ranks](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/cerny-conjecture/2026-12-02-codex-open-entropy.md).
