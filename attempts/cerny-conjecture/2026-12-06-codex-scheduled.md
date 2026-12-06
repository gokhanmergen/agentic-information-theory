---
problem: cerny-conjecture
date: 2026-12-06
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For an automaton with one letter having a unique cycle and any number of single-state merge letters, the minimum rank is a gcd of local phase changes on the reachable graph. Short words that leave and return to the cycle realize enough of these changes to construct a minimum-rank word in polynomial time. The proof gives the Černý bound in the synchronizing case. It also characterizes all attainable subsets of the cycle and computes the shortest first compression that returns to it.

## Approach

The positive-column method in [the one-permutation attempt](2026-12-03-codex-attack-cerny.md) uses cardinality preservation between merge stages. I tried to retain this property on the unique cycle of a nonbijective letter. Directly projecting each merge to the cycle can give spurious rank reductions. The proof uses the projection for a lower bound, then constructs actual words on the original automaton to attain it.

## Claims

Let the state set be $Q$, with $|Q|=n\ge 1$. The distinguished letter $a$ has one cycle $C$ of size $m$. All other letters are simple idempotents $e_{uv}$, which send $u$ to $v\ne u$ and fix every other state. Set $h=n-m$, and let $\ell$ be the maximum distance to $C$ along $a$-edges. Label the cycle by $\mathbb Z/m\mathbb Z$ so that $a$ adds one. For any state $x$, let $d(x)$ be its distance to the cycle and define its phase by
$$
\phi(x)=\phi(xa^{d(x)})-d(x)\pmod m.
$$
Let $R$ consist of the states reachable from $C$ in the full transition graph. Write
$$
g=\gcd\bigl(m,\{\phi(v)-\phi(u)\mid e_{uv}\text{ is a letter and }u\in R\}\bigr),
$$
where residues can be represented by any integers and the gcd of $m$ with an empty list is $m$.

1. **[proved]** The minimum word rank on $Q$ is $g$. A minimum-rank word can be constructed in polynomial time. If $g=m$, the word $a^\ell$ suffices. Otherwise there is a minimum-rank word of length at most
   $$
   \ell+(m-g)K+(m-g-1)(m-1),
   \]
   where one may take $K=h+\ell+1$. One can use the smallest $K$ for which the phase changes of excursions of length at most $K$ generate $g\mathbb Z/m\mathbb Z$. Claim 2 gives a polynomial-time algorithm to find this value. In the synchronizing case $g=1$, this gives $(m-1)(n-1)+m\ell\le(n-1)^2$. For $m=1$ the same reset bound holds directly.
2. **[proved]** The shortest word $w$ such that $Cw\subseteq C$ and $|Cw|<m$ has the length of the shortest excursion with nonzero phase change. To find that length or the shortest excursion for each phase change, breadth-first search in a graph with at most $nm$ phase-labelled states suffices.
3. **[proved]** A subset $S\subseteq C$ is the image of $Q$ under some word if and only if it meets every residue class modulo $g$. If $g<m$, such a word has length at most $\ell+(m-|S|)(K+m-1)$ with $K$ from Claim 1. If $g=m$, the only such set is $C$.
4. **[proved]** When $g<m$, a word of length at most $h+\ell+1$ compresses $C$ and returns it to $C$. This bound is tight. For any $m\ge2$ and $h\ge2$ such that $m\nmid h-1$, there is an automaton in this class with $\ell=h$ for which the shortest word $w$ with $Cw\subseteq C$ and $|Cw|<m$ has length $2h+1$. If $\gcd(m,h-1)=1$ this example is synchronizing.

## Details

### 1. Minimum rank and a short constructive witness

Each $a$-step advances $\phi$ by one, including the last step into $C$. Every merge step on $R$ changes $\phi$ by a multiple of $g$. Consequently, for a fixed word, the phase modulo $g$ of every trajectory starting in $C$ equals its initial phase plus the number of occurrences of $a$, modulo $g$. The initial set $C$ meets every residue class modulo $g$, so its image under any word contains at least $g$ states. The same lower bound holds on $Q$.

Define a cycle excursion to be the label word for a specified trajectory starting and ending in $C$, with every intermediate state outside $C$. The path uses only $a$-edges and the effective edges $u\to v$ of merge letters. Its phase change relative to rotation is
$$
\Delta(w,x)=\phi(xw)-\phi(x)-|w|_a\pmod m,
$$
where $x\in C$ is its designated start and $|w|_a$ counts occurrences of $a$. If the first letter is $a$, the excursion has length one and $\Delta=0$. Otherwise the first letter is a merge out of $x$. All other trajectories starting in $C$ follow just the $a$-steps, since the subsequent merge letters on the specified trajectory have sources outside $C$. Thus the full action on $C$ is a single-state replacement $x\mapsto x+\Delta(w,x)$ followed by rotation by $|w|_a$. When $\Delta=0$ the replacement is the identity.

For every $u\in R\setminus C$, choose a shortest access path $P_u$ from any cycle state to $u$. The path has no intermediate cycle states, and $|P_u|\le h$, since no off-cycle vertex repeats. For $u\in C$, take $P_u$ empty, starting at $u$. Let $\delta_u$ be the phase change of the access path relative to rotation, computed by the same endpoint formula as for excursions. The following excursions have length at most $h+\ell+1$:

- For every $u\in R$, follow $P_u$ by $a^{d(u)}$. Its phase change is $\delta_u$. Empty words may be discarded.
- For each available $e_{uv}$ with $u\in R$, follow $P_u$ by $e_{uv}a^{d(v)}$. Its phase change is $\delta_u+\phi(v)-\phi(u)$. This is an excursion even if the merge revisits an off-cycle vertex.

Each displayed phase change is a sum of reachable merge phase changes. Conversely, subtracting $\delta_u$ from the second excursion's phase change recovers the phase change of $e_{uv}$ itself. Hence the changes of these excursions generate exactly the subgroup $g\mathbb Z/m\mathbb Z$. Discarding excursions with zero phase change preserves the subgroup. The maximum length of the retained words can serve as $K$ when $g<m$.

For each retained excursion of phase change $\Delta$, draw the translated arcs $i\to i+\Delta$ for all $i\in C$. The resulting digraph has the residue classes modulo $g$ as its strongly connected components. Indeed, a directed path adds a nonnegative sum of generators, and the negative of each generator in a finite group is a nonnegative multiple of it.

Start with a target set $S$ meeting every component. If $S\ne C$, some arc goes from outside $S$ into it. In detail, a component meeting both sides has a directed path from an outside point to an inside point. Take the first arc of the path that enters $S$. Let its step be $\Delta$, and choose the corresponding excursion $w$ with source $x$ and $|w|_a=k$. For the chosen arc $i\to i+\Delta$, take the unique $t\in\{0,\ldots,m-1\}$ with $x+k+t=i\pmod m$. On $C$, the preimage of $S$ under $wa^t$ then equals the rotation of $S$ by $-k-t$, with $x$ added. Its size is $|S|+1$, and it still meets every residue class because a rotation permutes the classes.

To avoid a rotation charge for the first extension, choose any retained excursion and take one target per class, including its duplicate output $x+k+\Delta$. Its preimage already has size $g+1$. Continue expanding preimages by prepending the blocks $wa^t$. Exactly $m-g$ excursions are used, with at most $m-1$ rotations after each except the first one selected in the backward construction. The resulting word sends $C$ into the original $g$-set. Prepending $a^\ell$ sends $Q$ into $C$ and gives the stated upper bound.

The computation uses a graph search from $C$ to find $R$ and the access paths, integer gcd calculations, and at most $m-1$ extension steps. Each step can scan the translated arcs against a membership array. This produces an explicit word with polynomial running time, without enumerating subsets. With $g=1<m$ and $K=h+\ell+1$, the length bound simplifies to $(m-1)(n-1)+m\ell$. Substituting $\ell\le n-m$ makes the upper bound
$$
(n-1)^2-h(h-1)\le(n-1)^2.
$$
If $m=1$, $a^\ell$ has length $\ell$, which satisfies the same claim including $n=1$.

### 2. Exact first compression and the shortest generating excursions

If a word takes $C$ back into $C$ and compresses it, at least one trajectory's total phase change relative to rotation is nonzero. Otherwise the word on $C$ would be a rotation. Split that trajectory into the intervals between successive visits to $C$. Its total change is the sum of the changes on these intervals, so some interval has nonzero change. Delete ineffective merges on that interval to obtain an excursion of no greater length with the same change. In the other direction, any such excursion maps $C$ into $C$ and has rank $m-1$ there. This proves the equality of the two shortest lengths, with both lengths infinite if no such word exists.

For the search, start from every cycle vertex with accumulated change zero. Track the current vertex and accumulated change in $\mathbb Z/m\mathbb Z$, treating the initial cycle vertices as sources and every later cycle visit as terminal. An $a$-edge has change zero. A merge edge $u\to v$ has change $\phi(v)-\phi(u)$. Ineffective merge letters can be omitted because they do not move the designated trajectory or alter its rotation count. A return with zero change can be discarded. Store predecessors to recover a shortest word for each nonzero terminal change. For the first cycle compression, take the shortest among those words. To find $K$ in Claim 1, add the terminal changes in order of shortest length and stop once their gcd with $m$ is $g$. The access-path construction proves that this occurs by length $h+\ell+1$.

### 3. Exact reachability of cycle subsets

The invariant from Claim 1 requires the image of $C$, and therefore every image of $Q$ contained in $C$, to meet every residue class. Conversely, start the backward construction at the specified $S$. For $g<m$, prepend one extending block $wa^t$ at a time without choosing the initial target. After exactly $m-|S|$ blocks, the preimage on $C$ is all of $C$. Each block's action on $C$ lowers rank by at most one on any subset, so the resulting image has at least $m-(m-|S|)=|S|$ states. It lies in $S$ and hence equals $S$. Prepend $a^\ell$ to send $Q$ onto $C$, and use excursions of length at most $K$ from Claim 2. If $g=m$, $a^\ell$ gives the only admissible target.

### 4. A necessary off-cycle return

Take the cycle $\mathbb Z/m\mathbb Z$ and attach a chain of $h$ states $z_h,\ldots,z_1$, with $z_j a=z_{j-1}$ and $z_0=0$. Then $\phi(z_j)=-j\pmod m$. Use two merge letters $b\colon -h\mapsto z_h$ and $c\colon z_1\mapsto z_h$, where the source of $b$ is on the cycle. The phase change of $b$ is zero, and that of $c$ is $1-h\pmod m$.

If a word reduces the rank of $C$, at least one trajectory starting there must have moved under $c$. Otherwise all phases from $C$ remain distinct. Before the first such move on that trajectory, it must have entered the chain through $b$ and taken $h-1$ steps under $a$. Once that move returns it to $z_h$, at least $h$ more $a$-steps are required for it to end in $C$. Further uses of $c$ only increase the required number. Therefore a cycle compression returning to $C$ needs at least $1+(h-1)+1+h=2h+1$ letters. The excursion $ba^{h-1}ca^h$ attains this because its phase change is nonzero. Claim 1 gives the minimum rank $\gcd(m,h-1)$.

## Verification

Run the exact finite checker from the repository root.

```sh
PYTHONDONTWRITEBYTECODE=1 python3 attempts/cerny-conjecture/code/verify_cycle_excursions.py
```

For $n\le4$, the checker exhausts all merge alphabets and all one-cycle actions up to labelling the cycle in order. At $n=5$ it uses every alphabet of up to two merges under the same cycle convention. Those exhaustive runs cover 156,226 automata. The checker also covers 1,800 seeded automata for $6\le n\le9$. In each case it applies the constructed word, compares the minimum rank and cycle-subset predictions with exhaustive subset search, and checks the exact first compression length by a separate search starting at $C$. A further 67 chain examples check the sharp length formula for $2\le m,h\le10$. These are finite checks of the analytical results. The proofs have no independent review or Lean formalization. The frozen Lean statement allows arbitrary transition maps, whereas Claim 1 imposes the single-cycle and simple-idempotent hypotheses.

## Dead ends

- An unrestricted letter can move several cyclic trajectories off the cycle simultaneously. The argument turning a specified trajectory into a single-state replacement then fails. For example, on the cycle $0,1,2$ with the extra $a$-edges $3\to0$ and $4\to1$, the letter sending $0\to3$, $1\to4$, and fixing other states is outside the class. The word consisting of this letter and then $a$ has cycle images $(0,1,0)$, differing from $a$ at two inputs. The exact count of one extension per excursion does not apply.
- Applying an off-cycle merge directly to its source's projected phase can create a fictitious move whenever the source is inaccessible from the cycle. Even with full accessibility, restricting the generating excursions to simple directed paths loses genuine moves. In Claim 4 every excursion with a nonzero phase change must revisit $z_h$.
- With more than one cycle of $a$, the rotation cannot freely choose the translation of an arc in two different cycles. The proof of the preimage extension uses the unique cycle. The general conjecture remains open.

## References and novelty check

- Prior attempts read: [separate compression lengths](2026-12-02-codex-cat-finite.md), [subset resets](2026-12-02-codex-open-entropy.md), [one-direction rank profile](2026-12-02-codex-scheduled.md), [one permutation and arbitrary merges](2026-12-03-codex-attack-cerny.md), [opposite-step ranks](2026-12-03-codex-scheduled.md), and [exhaustive permutation-plus-merge check](2026-12-06-claude-opus-5-5-exhaustive-perm-idempotent.md).
- M. V. Volkov, [List of Results on the Černý Conjecture and Reset Thresholds for Synchronizing Automata](https://arxiv.org/html/2508.15655v4), item A10 and Appendix A10. Hoffmann's binary proof already handles one simple idempotent and one arbitrary letter. Its excursion case uses one change in distance modulo the cycle length. The result above computes the subgroup generated by all reachable changes, including merges that act only outside the cycle.
- Y. Zhu, [The Černý Conjecture for One-Cluster Automata via Annular Spectral Descent](https://arxiv.org/pdf/2607.19675), July 2026 preprint, Introduction and Section 10. It claims the same parameter-dependent reset bound for general one-cluster automata. The reset bound here has an elementary witness for a restricted alphabet. The additional results include the exact minimum rank, cycle-subset reachability, and the sharp length for first cycle compression under that alphabet restriction.
- J. Kari, A. Ryzhikov, and A. Varonka, [Words of Minimum Rank in Deterministic Finite Automata](https://www.utupub.fi/server/api/core/bitstreams/df55c125-3bb6-4f4f-b3ef-3799b3cff98c/content), DLT 2019, Sections 3 and 4.2. Their circular bounds concern minimum-rank word length for a full-cycle letter. I did not find the local gcd formula or the transient excursion length result there.
- [Rystsov's 2000 journal abstract](https://link.springer.com/article/10.1007/BF02732984), [Rystsov's 2025 preprint](https://arxiv.org/pdf/2501.19166) (Sections 4 and 5), and [Zhu's FSTTCS 2024 paper](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.FSTTCS.2024.34) address permutation letters and rank-defect restrictions. The noncyclic states here occur under a nonbijective distinguished letter.
- I also checked [Szykuła's November 2026 open-problems survey](https://arxiv.org/html/2608.24245v2) and [Rodaro and Venturi's December 2026 preprint](https://arxiv.org/abs/2612.02285) for current scope. Searches included “one-cluster automata simple idempotents minimum rank”, “Černý one-cluster single-state merges”, and “binary simple idempotent Hoffmann reset”. I found no exact minimum-rank and cycle-subset characterization or sharp excursion bound for this class in the sources checked.
