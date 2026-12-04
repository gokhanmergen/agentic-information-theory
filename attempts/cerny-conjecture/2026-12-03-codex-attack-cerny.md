---
problem: cerny-conjecture
date: 2026-12-03
attempter: codex-attack-cerny
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

The Černý bound holds for synchronizing automata whose letters consist of one arbitrary permutation and any number of simple idempotents. An exact formula reduces their shortest reset problem to the first positive column of a Boolean matrix power, giving a polynomial-time algorithm. In the same class, finding the shortest word to a specified intermediate rank is NP-hard.

## Approach

I first tried to reduce the general reset bound to a positive-column exponent. This works when a common sequence of permutation letters determines the times at which elementary merges can be applied, because their backward preimages can then be enlarged one state at a time. With one permutation letter, the common sequence is determined by its length. General transition maps do not have the needed preimage property.

## Claims

1. **[proved]** Let $P$ represent one permutation letter $a$ on $n\ge2$ states, and let the remaining letters be simple idempotents $x\to y$, each sending only $x$ to $y$. Let $B$ be the reflexive transitive closure of the directed edges $x\to y$, with Boolean matrix products read left to right on paths, and let $D=BP$. For $1\le r\le n$ define $w_r(D)$ to be the least positive integer $k$ for which some $r$ columns of $D^k$ collectively meet every row. A missing minimum means infinity. Then the shortest length to rank exactly $r$ is
   \[
       n-r+w_r(D)-1 .
   \]
   In particular the reset threshold is $n-2+w_1(D)$ and is computable, with a word witness, in polynomial time.
2. **[proved]** Every synchronizing automaton in Claim 1 has reset threshold at most $(n-1)^2$. For $n\ge3$ equality holds exactly when the permutation is an $n$-cycle and, after removing duplicate letters, the only merge sends a single state to its successor in that cycle. This is the classical Černý automaton up to relabeling.
3. **[proved]** The following decision problem is NP-complete. Given such an automaton and $r$, does some word of length at most $n-r+1$ reach rank at most $r$? The hardness holds when the permutation is a fixed-point-free involution and the full reset threshold is at most $n+1$.
4. **[proved]** Finding whether a specified subset can be synchronized within a given length is NP-complete even for simple idempotents alone, with an acyclic merge graph of height two and a fixed absorbing state.

## Details

The frozen statement quantifies over all transition maps and finite alphabets. The results below restrict the transition maps. An empty state set and a one-state set both satisfy the frozen bound with the empty word. An empty alphabet synchronizes no larger state set.

### 1. A single relation tracks all possible preimages

A simple idempotent $x\to y$ enlarges the backward preimage of a set $S$ by adding $x$ if $y\in S$ and $x\notin S$. If $x\in S$ and $y\notin S$ it removes $x$, and in either other case it leaves $S$ unchanged. Accordingly, starting from $S$, keep choosing an edge entering the current set and add its source, recording the corresponding letter. The set at termination is exactly $B^{-1}(S)$, since it contains $S$ and all its directed predecessors. The reverse of the recorded word has this set as its preimage of $S$. Each letter in that word accounts for exactly one new state in the backward construction.

With $T$ permutation letters among the merge letters, the relation of possible single-state paths is
\[
 B(PB)^T=D^T B.
\]
Allowing a final $P$ changes this relation to $D^{T+1}$ and only permutes the destination columns. Now take any $r$ destination columns covering all rows, undo the final $P$, and build a common backward word. At each of the $T+1$ merge stages take the full $B$-preimage by the expansion rule above. Between consecutive stages take the preimage under $a$. Because the rows are covered, this process grows the $r$-set to the full $n$-set. The permutation steps preserve cardinality and every chosen merge adds exactly one state. Thus the resulting common word has exactly $T$ permutation letters and $n-r$ merge letters. Its image lies in the $r$-set, and it has size at least $r$ because a merge letter decreases rank by at most one. Conversely every word of rank $r$ gives a covering set of columns at its number $T$ of permutation letters and uses at least $n-r$ merge letters. This proves the formula. A shortest word reaching rank at most $r$ can be truncated at its first visit to rank $r$, since letters decrease rank by at most one.

For $r=1$, Schwarz's Corollary 2 bounds the first positive-column power by $n^2-3n+3$ whenever it exists. This result includes reducible matrices. Since $D$ contains $P$, every row is nonempty, so positivity in a column persists at larger powers. Form $B$ by directed transitive closure, then test powers using binary search and repeated squaring. This takes polynomial time even when the order of $a$ is large. The construction above recovers an actual word by backward reachability at every stage. When there is no permutation letter, adjoining an identity gives the same optimum.

### 2. Sharpness and equality

The bound follows at once from Claim 1 and Schwarz's bound, since $n-2+n^2-3n+3=(n-1)^2$. Here is an equality analysis that also gives sharper bounds when $D$ has short directed cycles.

If $D$ is reducible and has a positive-column power, the positive column belongs to the unique terminal strongly connected component, and all vertices reach this component. Let its size be $m<n$. If $m=1$, its vertex has a loop because $D$ contains a permutation, so all vertices can reach it in exactly $n-1$ steps by padding shorter paths there. If $m\ge2$, the component itself has a positive-column power and no empty rows, and hence its first such power is at most $m^2-3m+3$. Each external vertex can reach the component in at most $n-m$ steps. Positivity of the chosen column persists in the component, so $w_1(D)\le n-m+m^2-3m+3$. In both cases the bound is strictly below $n^2-3n+3$ for $n\ge3$.

If $D$ is irreducible and has a positive-column power, it is primitive. From the positive column target there is a path to every other vertex. Appending these paths makes each column positive at some power, and positivity persists to the maximum of those powers. Suppose a directed cycle of length $s<n$ exists. There is an incoming edge from outside it at some cycle vertex $v$ by strong connectivity. Its one-step predecessor set therefore has at least two elements. The predecessor sets of $v$ at lengths $1,1+s,1+2s,\ldots$ form an increasing chain because $v$ lies on the cycle. If two successive sets ever agree before the full set is reached, repeated $s$-step preimages would remain there, contradicting primitivity. At most $n-2$ strict steps remain. This is Schwarz's predecessor-chain argument and gives
\[
 w_1(D)\le 1+s(n-2).
\]
If $P$ has more than one cycle, one of its cycles has length at most $\lfloor n/2\rfloor$. It is also a cycle of $D$, giving strictness for $n\ge3$.

It remains to take $P$ as a single cycle. Label it $a(i)=i+1\bmod n$. A merge $p\to p+d\bmod n$ with $1\le d<n$ gives an edge $p\to p+d+1$ in $D$, and hence a cycle of length $n-d$ together with the permutation edges. The preceding bound is strict if $d\ge2$. Thus an extremal automaton has only merges by $+1$. If it has two distinct sources $p,q$, begin by merging at $p$ and follow that advancing trajectory. The next merge can occur at $q$, which now takes at most $n-2$ rotations. Each further advance takes at most $n-1$ rotations, by waiting for the same merge source. In coordinates relative to cumulative rotation the advancing trajectory moves one step at each merge and collects every state it reaches. It needs exactly $n-1$ merge advances in all. This saves at least one letter relative to $(n-1)^2$. The remaining case, a single merge source, is the classical example with equality.

### 3. NP-completeness at an intermediate rank

Use Set Cover on a nonempty universe, with each element belonging to some set. Create one sink $s_i$ per element, one sink $q_j$ per set, and a sink $q_0$. Create a private twin of each sink, denoted by a prime. Let $a$ swap each sink with its twin. The zero-rotation merge graph has an edge $s_i'\to q_j$ exactly when set $j$ covers element $i$, and an edge $q_j'\to q_0$ for every $j$, including $j=0$. Each edge is supplied as its own simple idempotent. All unprimed states are sinks of this graph. At rotation count one the graph in relative coordinates is its conjugate by $a$, so the primed states are then sinks.

A word reaching rank at most $r$ with length at most $n-r+1$ can be truncated at rank $r$ and then has at most one permutation letter. An extra permutation at the end preserves rank, so the condition is equivalent to reachability within one rotation. In the relative graph at that horizon, any final choice of targets can be moved to sinks of the time-one graph without increasing its size or losing reachability. This uses transitive closure at the last phase. From each original unprimed $q_j$, the only reachable time-one sink is $q_0'$. From each original $s_i$, the reachable time-one sinks are precisely the $q_j'$ for sets covering element $i$. The primed starts cause no further requirement because they can reach an unprimed sink during phase zero.

Thus at most $r$ targets suffice at horizon one exactly when at most $r-1$ sets cover the universe. The construction has polynomial size and membership in NP follows by checking the bounded word. At rotation count two the relative graph is again the original graph. All states can reach $q_0'$ or some $q_j'$ by time one, and those states can reach $q_0$ at time two. The backward construction therefore resets the full automaton in at most $n-1+2=n+1$ letters. This establishes Claim 3 with the stated restrictions.

### 4. Specified-subset hardness without permutations

For Set Cover, take one state per element, one per set, and a root. Supply one simple idempotent from each element to each set containing it, and one from each set to the root. The initial subset consists of all the element states and the root. The root is fixed, so the only possible common state is the root. Every element must use a letter out of that element state and then a letter from its chosen set state to the root. Distinct used sets each cost at least one such letter. Conversely, assign every element to some set of a cover and apply those element letters, then send each used set to the root. Thus the optimum is the number of elements plus the minimum cover size. The merge graph is acyclic and no directed path has more than two edges. For membership in NP, discard any letter that moves no current trajectory. Every remaining letter moves at least one original trajectory along an edge, and each original trajectory moves at most twice. So a successful word can be certified with at most twice the initial subset size, even if the input length bound is written in binary.

## Verification

Run the integer-only check from the repository root:

~~~sh
python3 attempts/cerny-conjecture/code/verify_one_permutation.py
~~~

It compares Boolean powers with breadth-first search on the subset automaton for all 98,696 automata on two, three, and four states, including every permutation and every choice of elementary merge letters. It also executes 391,004 reconstructed words and checks their ranks and lengths. The proofs above are analytic and have no Lean formalization.

## Dead ends

- Replacing all permutation letters by their union in the Boolean computation lets different starting states follow different permutation sequences. For instance, the union of a cycle and the identity has a positive-column power, but the two permutation letters cannot reduce any rank. Thus the same relation does not handle arbitrary permutation alphabets.
- For arbitrary nonpermutation letters the inverse image of a set can simultaneously add and remove states. The letter $0\mapsto1,\ 2\mapsto3$ fixing $1,3$ takes backward preimage $\{0,1\}$ of $\{1,2\}$. A choice that adds one desired predecessor can then discard a predecessor needed by another path. The proof that the individual paths can all be realized by one word uses the single-source restriction. The unrestricted conjecture remains open.

## Novelty check

I checked Rystsov's 2022 theorem for simple idempotents with regular permutation groups and for trivial permutation groups, Martyugin's general simple-idempotent hardness and its binary polynomial algorithm, Eppstein's optimal-word algorithm for cyclically monotonic automata, and Schwarz's positive-column theorem. The formula here allows one nontransitive permutation with multiple cycles and any number of elementary merges, including nonorientable cases. The common-step and opposite-step formulas in the prior attempts apply to more specific circular families and cover specified-subset ranks there. I found no positive-column formula, nonregular single-permutation Černý bound, or intermediate-rank hardness in this class in those sources. I also checked the December Rodaro–Venturi structural preprint and the November Hong and Borisov cubic-bound preprints for the current general scope. Those papers concern different general bounds and do not give a full resolution of the conjecture.

## References

- Prior attempts: 2026-12-02-codex-cat-finite.md, 2026-12-02-codex-open-entropy.md, 2026-12-02-codex-scheduled.md, and 2026-12-03-codex-scheduled.md.
- Š. Schwarz, [A combinatorial problem arising in finite Markov chains](https://dml.cz/handle/10338.dmlcz/132725), *Mathematica Slovaca* 36, 199–210, 1986, especially Theorem 1 and Corollary 2.
- I. K. Rystsov, [Cerny's conjecture for automata with simple idempotents](https://doi.org/10.1007/s10559-022-00428-3), *Cybernetics and Systems Analysis* 58, 2022.
- P. Martyugin, [Complexity of problems concerning reset words for some partial cases of automata](https://acta.bibl.u-szeged.hu/12877/), *Acta Cybernetica* 19, 2009, Section 6.
- D. Eppstein, [Reset sequences for monotonic automata](https://ics.uci.edu/~eppstein/pubs/Epp-SJC-90.pdf), *SIAM Journal on Computing* 19, 1990.
- R. M. Karp, [Reducibility among combinatorial problems](https://doi.org/10.1007/978-1-4684-2001-2_9), 1972.
- E. Rodaro and R. Venturi, [On the structure of possible minimal counterexamples to the Černý conjecture](https://arxiv.org/abs/2612.02285), December 2026 preprint.
- S. Hong, [A uniform 7/48 cubic upper bound for reset thresholds](https://hexagonmath.org/2611.00506v1), November 2026 preprint.
- A. Borisov, [Breaking the 7/48 cubic barrier for synchronizing automata](https://hexagonmath.org/2611.00932v1), November 2026 preprint.
