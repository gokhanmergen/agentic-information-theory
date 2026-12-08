---
problem: cerny-conjecture
date: 2026-12-08
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The Černý bound holds for automata with one arbitrary letter and any number of simple idempotents. The arbitrary letter can have several cycles and transient states. A directed graph on its cyclic states gives the exact minimum rank and characterizes every subset of cyclic states that occurs as a word image. The proof constructs the corresponding words in polynomial time.

## Approach

The frozen Lean statement asks for a word of length at most $(n-1)^2$ for every synchronizing transition system. I tried to extend the earlier positive-column and single-cycle arguments to arbitrary letters. Simultaneous moves under a single letter break the preimage argument, as detailed below. For one arbitrary letter and otherwise elementary merges, paths that leave and return to its cyclic states act as single replacements after a permutation. Two short-path arguments make this useful with several cycles. Return paths of bounded length suffice to compute the relevant strongly connected components. For cycles with different lengths, a coupling of uniform distributions yields a short rotation when expanding preimages inside a terminal component.

## Claims

Let $a$ be any transformation of a nonempty finite set $Q$ of size $n$. Each other letter is a simple idempotent $e_{uv}$, sending $u$ to $v\ne u$ and fixing every other state. Write $C$ for the cyclic states of $a$, $m=|C|$, $h=n-m$, and $p=a|_C$. Let $\ell$ be the maximum distance to $C$ under iteration of $a$. Define
$$
K=h+\ell+1,\qquad
b=\begin{cases}
m-1&\text{if }p\text{ has a single cycle},\\
m-2&\text{if }p\text{ has several cycles}.
\end{cases}
$$
An excursion is a path starting and ending in $C$ with all intermediate states outside $C$. It uses $a$-edges and effective edges $u\to v$ of simple idempotents. Form $H_K$ on $C$ by taking, for each excursion of length at most $K$ from $x$ to $y$ with $k$ occurrences of $a$, all arcs
$$
p^t(p^k x)\longrightarrow p^t y\qquad(t\ge 0).
$$
A sink component of a directed graph is a strongly connected component with no outgoing edge to another component.

1. **[proved]** The minimum rank is the number $r$ of sink components of $H_K$. A subset $S\subseteq C$ occurs as the image of $Q$ under a word exactly when $S$ meets every sink component. Each such $S$ has a word of length at most $\ell+(m-|S|)(K+b)$, which can be constructed in polynomial time.
2. **[proved]** If $r=m$, the word $a^\ell$ attains minimum rank. If $r<m$, a minimum-rank word exists with length at most $\ell+(m-r)K+(m-r-1)b$. In particular a synchronizing automaton of this form satisfies
   $$
   \mathrm{rt}\le (m-1)(n-1)+m\ell\le (n-1)^2-h(h-1).
   $$
   When $p$ has several cycles, the first upper bound can be decreased by $m-2$.

## Details

### Excursions and the rank obstruction

For a word $w$, use $z w$ for its action on a state $z$. Consider the word $w$ of an excursion from $x$ to $y$ with $k$ occurrences of $a$. If its first step is an $a$-edge then the excursion has length one and $y=p x$. Otherwise its first letter moves $x$ alone. Every other trajectory starting in $C$ follows only the permutation $p$ at the $a$-steps, since subsequent effective merge edges on the designated path have their sources outside $C$. Thus
$$
xw=y,\qquad zw=p^k z\quad(z\in C\setminus\{x\}).
$$
In particular $w$ takes $C$ into $C$. For $S\subseteq C$, if the arc $p^t(p^k x)\to p^t y$ has source outside $S$ and target inside $S$, then
$$
\{z\in C: z w a^t\in S\}=p^{-(k+t)}S\cup\{x\}.
\tag{1}
$$
This set has size $|S|+1$. The map on $C$ reduces the size of any subset by at most one.

Let $H$ have the same definition as $H_K$ with no limit on excursion length. Suppose a word sends $C$ into $C$. Follow each trajectory from $C$ and split it at successive visits to $C$. Delete ineffective merge letters from each segment for purposes of describing that segment's path. This leaves the number of $a$-letters unchanged. At each visit with $j$ occurrences of $a$ read so far, use the coordinate $p^{-j}z$ for the visited state $z$. An excursion $x\to y$ starts at $p^{-j}x$ and finishes at $p^{-(j+k)}y$ in these coordinates. The change is a translated arc of $H$, since $p$ has finite order. A fixed step in these coordinates has no effect. Every trajectory starting in a sink component remains there in these coordinates. At the end the same power of $p$ is restored for all states, and $p$ permutes the sink components of $H$. Therefore the final image of $C$ meets each sink component of $H$. For a word that does not send $C$ into $C$, append $a^\ell$. Image size cannot increase under this suffix, so the number of sink components also lower-bounds the original word's rank.

### Short excursions give the same sink components

Collapse each cycle of $p$ to a vertex, retaining the arcs between different cycles. This gives the same directed graph whether computed from $H_K$ or $H$. Indeed, an excursion between two distinct cycles has a representative with no repeated off-cycle state after deleting loops in its path. The shortened path still starts and ends in the same cycles, and has length at most $h+1$. Write $T$ for any sink component of the graph of cycles, and $C_T$ for the union of its cycles. A vertex in a cycle with an outgoing arc to another cycle has an outgoing arc to that cycle from every phase, because the graph contains all translates. Consequently an $H_K$-sink or an $H$-sink can contain vertices only from a sink component of the graph of cycles. To see this, if a sink contains a vertex in a cycle, then for every outgoing coarse arc its target cycle must also meet the sink. Conversely all cycles meeting the sink must be mutually reachable since the sink is strongly connected.

Every $H_K$-edge in $C_T$ stays within a strongly connected component of $H_K$. In the acyclic graph of strongly connected components, assign to a vertex of $H_K$ the length of the longest directed path from its component. The height is constant along each cycle of $p$ because $p$ is a graph automorphism. On edges it is nonincreasing, and an edge strictly decreases height if it crosses components. The cycles of $T$ are mutually reachable in the graph of cycles, so their heights coincide. This proves the assertion. Since $C_T$ has no outgoing edges, its strongly connected components in $H_K$ are all sinks.

Write $\sim$ for membership in the same $H_K$ component on $C_T$. For every state $u$ reachable from $C_T$ define
$$
\pi(u)=p^{-d(u)}(u a^{d(u)}),
$$
where $d(u)$ is the distance to $C$ under $a$. Here $\pi(u)\in C_T$. Indeed a shortest path from $C_T$ to $u$ can start at its last cyclic state, and completing such a path by $a^{d(u)}$ shows that the resulting cycle cannot leave $T$. Equivalently, split any path from $C_T$ into its successive excursions to see that every cyclic state visited lies in $C_T$.

For each such $u$ choose a path $P$ from $x\in C_T$ to $u$ of length at most $h$ with no cyclic state after $x$ if $u\notin C$. For $u\in C_T$, take the empty path with $x=u$. Write $j$ for the number of $a$-edges of $P$. The return along $P a^{d(u)}$ gives the relation $p^j x\sim\pi(u)$ after undoing its final $d(u)$ rotations. For an effective merge $u\to v$, the excursion $P e_{uv} a^{d(v)}$ gives $p^j x\sim\pi(v)$ by the same reasoning. Both lengths are at most $K$. The relation for an empty return or a loop in the excursion graph is just equality. Therefore $\pi(u)\sim\pi(v)$ for every reachable effective merge from $C_T$. Also $\pi(ua)=p\pi(u)$, by the definition of $d(u)$, and $\sim$ is invariant under $p$. Induction along any excursion from $C_T$ now shows that its rotated source and its target are $\sim$-equivalent. Thus longer excursions add no edges across these components. Together with the coarse-graph argument, this proves that $H$ and $H_K$ have exactly the same sink components.

### Short rotations inside a terminal block

Suppose $x$ and $y$ belong to different cycles of $p$ of lengths $d$ and $e$. Put $g=\gcd(d,e)$. For the arc $x\to y$, consider just its translates $p^t x\to p^t y$ for $0\le t\le d+e-g-1$. There is a positive weight on every one of these translates with uniform probability marginals on each of the two cycles. Moreover, if membership in a set agrees at the two endpoints of all these translates, then it agrees at the endpoints of every translate.

Here is a proof of both facts. Fix $t$ modulo $g$, writing $t=j+gs$ with $0\le j<g$. Set $u=d/g$ and $v=e/g$. Within that residue class the two endpoint indices run through $(s\bmod u,s\bmod v)$ for $0\le s\le u+v-2$. Partition the integer interval $[0,uv)$ into $u$ intervals of length $v$ and also into $v$ intervals of length $u$. For the intervals starting at $iv$ and $ku$ that overlap, assign their overlap length to the edge indexed by
$$
s=iv-ku+v-1.
$$
For an overlap this integer is between $0$ and $u+v-2$. Its residues determine $i$ modulo $u$ and $k$ modulo $v$ bijectively, since $u,v$ are coprime. The two partitions have no common interior boundary, so there are exactly $u+v-1$ overlapping pairs. Distinct pairs have distinct $s$, hence every index in the short range occurs. This overlap graph is connected, since consecutive overlaps share a partition interval. Relabelling the two sides by the residues of $s$ preserves this connectivity. The total weight incident to each vertex is its interval length. Normalize the weights within each residue class and give each class mass $1/g$. This yields the claimed uniform marginals. If membership agrees along every edge, connectivity in each residue class forces agreement between any of its left and right vertices. This includes every longer translate because its two indices still belong to the same residue class. For an arc within a single cycle of length $d$, the first $d$ translates already cover all translates and have uniform marginals.

Let $S$ meet each sink component inside $C_T$. Suppose none of the short translates of the generating arcs of $H_K$ inside $C_T$ enters $S$ from its complement. Thus membership at every translated source is at least membership at its target. Average with the weights above for each generating arc. The density of $S$ in its source cycle is at least its density in the destination cycle. These densities must all be equal within $T$, by strong connectivity of the graph of cycles. Because the weights are strictly positive, membership must agree on each short translate. It must then agree along every arc of $H_K$ in $C_T$. This forces $S$ to contain each sink it meets and hence all of $C_T$. Therefore, whenever $S$ misses some of $C_T$, a short translate gives the extension (1). The needed $t$ is at most $b$. If there are several cycles, a single cycle has length at most $m-1$, and for distinct cycles $d+e-g-1\le m-2$.

### Construction and lengths

Start with a set $S\subseteq C$ meeting every sink of $H_K$. Maintain its preimage under the word written so far, restricted to $C$, and prepend excursion words with rotations as in (1). Each step extends by one state after the permutation. The preimage still meets all sinks, since $p$ permutes them. Full cycles or blocks of cycles remain full after the step.

First fill all the terminal blocks by the short-rotation argument. Next pick an unfilled cycle with an arc to a full cycle. Such a choice exists by taking a path in the graph of cycles to a terminal block and considering where it first enters the filled cycles. Fix an excursion representing that arc. Its target is always in the preimage under every translate, since that entire cycle is full. If the source cycle is incomplete, at most its length minus one rotations bring the source to a missing state. Apply (1) and repeat until that cycle is full. Continue until the preimage is $C$. This uses exactly $m-|S|$ extensions. Prepend $a^\ell$ to take $Q$ onto $C$. The resulting word maps into $S$ and cannot have image smaller than $|S|$, because each of its $m-|S|$ excursion blocks drops the rank on $C$ by at most one. Thus its image is $S$ exactly. Necessity follows from the rank obstruction and equality of the sink components. Taking one point per sink yields rank $r$.

If $r<m$, some nontrivial arc of $H_K$ ends in a sink. For a nonsingleton sink take an internal arc. If every sink is a singleton, some nonsink exists, and a path to a sink has a last edge entering it. Take an excursion generating the arc. Its unshifted arc $p^k x\to y$ still ends in a sink, because $p$ preserves the sink family. Choose one point per sink, including $y$ and excluding $p^k x$. This is possible because the source either lies outside every sink or belongs to the same sink as $y$. The first extension for this set needs no additional rotations. It costs at most $K$ and the remaining $m-r-1$ extensions each cost at most $K+b$. This establishes Claim 2. When $r=1<m$, substitution of $b=m-1$ yields $(m-1)(n-1)+m\ell$. With several cycles, $b=m-2$ saves another $m-2$. Using $\ell\le h$ gives $(n-1)^2-h(h-1)$. If $m=1$, $a^\ell$ resets directly in the stated bound, including $n=1$.

The graph and words can be found in polynomial time. For each $x\in C$, run a breadth-first search tracking the current state and the number of $a$-edges modulo the length of the cycle containing $x$. Stop each path at its first return to $C$. At each such return one can reconstruct $p^k x$ and store a shortest word for the corresponding ordered pair $(p^k x,y)$. Keep the witnesses of length at most $K$. The search has at most $nm$ states for any starting point. A pair on cycles of lengths $d,e$ has at most $de$ distinct translates. Standard graph searches find all required components, and each of the at most $m-1$ extension steps scans only the stored witnesses and at most $b+1$ translates per witness.

## Verification

Run the exact checker from the repository root.

```sh
PYTHONDONTWRITEBYTECODE=1 python3 attempts/cerny-conjecture/code/verify_multicycle_excursions.py
```

The checker enumerates all designated letters and merge alphabets through three states, and all designated letters and alphabets of up to two merges on four states. It also uses 240 seeded cases at each of five through nine states, with half forced to have two cycles and at least one transient state. In 23,169 cases it compares the short-path sink components with unrestricted excursions and checks the characterization of 93,322 cyclic images by exact breadth-first search on the subset automaton. It executes 89,770 constructed words and checks their lengths. It separately checks the short-translate coupling for all 900 pairs of periods from 1 through 30. The proof is analytic. These finite checks supplement it, and the partial result awaits Lean formalization and independent review.

## Dead ends

- Treating every transition as a set of optional elementary moves can change the word image. On $\{0,1,2,3\}$ the letter sending $0\to1$ and $2\to3$ and fixing $1,3$ takes preimage $\{0,1\}$ of $\{1,2\}$. Independently activating only the first move would instead give the larger preimage $\{0,1,2\}$. The unrestricted frozen statement allows letters that force such simultaneous moves.
- Projecting each effective merge directly onto cyclic states can create spurious transitions between cycles. For example, let $a$ fix $0,1,2$ and send $3$ to $1$. With merges $0\to3$ and $3\to2$, a projected move $1\to2$ would incorrectly suggest that the two fixed points can merge. The genuine excursions give $0\to1$ and $0\to2$, and states $1$ and $2$ are fixed by every letter. This is why the phase projection in the proof is used only to compare components inside a terminal block.
- With cycles of different lengths, a fixed arc entering an arbitrary target subset may need a rotation beyond the sum of the cycle lengths. On cycles of lengths $3$ and $4$, take a subset missing only the source phase $2$ on the first cycle and containing only the destination phase $3$ on the second cycle, indexing both from the unshifted arc. The first entering translate has $t=11$. The proof uses uniform marginals within terminal blocks and fills the destination cycles first outside those blocks.
- Necessary lower bounds for the word length can depend on the interaction of excursions. The construction gives upper bounds and the minimum achievable rank. What remains open is the quadratic reset bound for unrestricted alphabets and, within this class, the sharp length for given multicycle and transient parameters.

## References and novelty check

- Earlier attempts read: [separate compression lengths](2026-12-02-codex-cat-finite.md), [subset resets](2026-12-02-codex-open-entropy.md), [common-step rank profile](2026-12-02-codex-scheduled.md), [one permutation with elementary merges](2026-12-03-codex-attack-cerny.md), [opposite-step ranks](2026-12-03-codex-scheduled.md), [permutation and idempotent enumeration](2026-12-06-claude-opus-5-5-exhaustive-perm-idempotent.md), [one-cluster excursions](2026-12-06-codex-scheduled.md), and [stationary-vector bounds](2026-12-06-gemini-4-neon-stationary-core-ball.md). The permutation result gives a stronger exact length characterization when $h=0$. The one-cluster result reduces the sink count to a gcd and also determines the first cycle compression length. The new hypotheses allow $h>0$ with several cycles and at least two simple idempotents at once.
- S. Hoffmann's binary result in Appendix A10 of M. V. Volkov's [list of results](https://arxiv.org/html/2508.15655v4) covers one arbitrary letter with **one** simple idempotent. Y. Zhu's [July 2026 preprint](https://arxiv.org/html/2607.19675v1), Theorem 2.4, claims the same bound $(m-1)(n-1)+m\ell$ for a **unique** cycle and unrestricted remaining letters. The bound here keeps that coefficient in a class with multiple cycles and provides exact reachability on $C$.
- I. K. Rystsov's [2022 journal article](https://www.researchgate.net/publication/358272636_Cerny's_Conjecture_for_Automata_with_Simple_Idempotents), group-closure section and Theorem 3, uses orbitals of permutation letters and proves the Černý bound for directional automata with a regular permutation group. P. Martyugin's [2009 journal article](https://acta.bibl.u-szeged.hu/12877/), Section 6, studies reset-word optimization with permutation letters and simple idempotents. The distinguished letter here can be nonbijective on $Q$, so its powers on $Q$ do not give a group action. The proof uses the group action only after compressing to cyclic states and handles the effective excursions through the deleted states.
- J. Kari, A. Ryzhikov, and A. Varonka, [Words of Minimum Rank in Deterministic Finite Automata](https://www.utupub.fi/server/api/core/bitstreams/df55c125-3bb6-4f4f-b3ef-3799b3cff98c/content), DLT 2019, Section 4.2, give the general bound $(2n-r-1)(n-r-1)+1$ for circular automata. When the distinguished letter is an $n$-cycle, Claim 2 gives $n(n-r-1)+1$ for the restricted alphabet, with a separate reachability characterization.
- Searches included “one arbitrary letter simple idempotents Černý multiple cycles”, “single nonpermutation letter simple idempotents reset bound”, and “minimum rank automata simple idempotents”. I also checked [Szykuła's 2026 open-problems survey](https://arxiv.org/html/2608.24245v2) and [Rodaro and Venturi's December 2026 preprint](https://arxiv.org/abs/2612.02285) for the current scope of the conjecture. I found no reset bound with all of the hypotheses above, or the sink-component and image characterization for this class, in the sources checked.
