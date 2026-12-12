---
problem: cerny-conjecture
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This is a short, computer-assisted proof of the Černý bound $\mathrm{rt}\le 9$ for every
synchronizing automaton with $A=4$ states, over **every** alphabet size. The *result* is
known: Kisielewicz–Szykuła cover $n\le5$ and de Bondt–Don–Zantema cover $n\le6$, for any
alphabet. What is new is the shape of the proof. Stage-wise counting of possible-state sets
(the prefix lemma of `2026-12-08-claude-opus-5-5-rank-two-lean.md`, refined by counting only
pairs and triples that one letter cannot compress) settles every 4-state automaton except one
rigid family. Up to relabelling, every letter of that family lies in a fixed universe $U$ of
**18 transformations**. All $2^{18}$ letter sets over $U$ are then checked exhaustively in 7 s.
The check also shows that $U$ has only **5 maximal non-synchronizing subsets**, which suggests a
route to a kernel-checked Lean certificate for $A=4$ (not done here; see Dead ends). The
problem file should also record de Bondt–Don–Zantema ($n\le6$, any alphabet).

## Approach

The dead end recorded in `2026-12-08-claude-opus-5-5-rank-two-lean.md` names the obstruction
for $A=4$. The bounds for the 3-set stage (at most 3 letters) and the pair stage (at most 6
letters) are each attainable, so stage-wise counting gives only $1+3+6=10$. I asked *when*
both stages can be near-extremal at once. Doing so requires all merging letters to share one
kernel pair and their images to avoid it, and that forces the very rigid structure of
Claim 3. Only there is a coupling argument needed, and I replace it by exhaustive
computation over a fixed 18-letter universe.

## Claims

Notation: $Q=\{0,1,2,3\}$; for a set $L$ of transformations of $Q$ (the distinct letter maps
of $f$; $\mathrm{rt}$ depends only on this set), $\mathrm{rt}(L)$ is the reset threshold.
A pair $P$ is *mergeable* if some letter $x$ has $|P\cdot x|=1$; $K$ is the set of
mergeable pairs. A letter of rank 3 merges exactly one pair, its *kernel pair*.

1. **[proved]** (Refined prefix lemmas, any $n$.) (a) If $|Q\cdot u|\le2$ and $L$ is
   synchronizing, then $\mathrm{rt}\le|u|+1+\#\{\text{non-mergeable pairs}\}$.
   (b) If $|S|=3$ and some word compresses $S$, then a word of length at most
   $1+\#\{3\text{-sets containing no mergeable pair}\}$ does so.
2. **[proved]** For $A=4$ and any alphabet, $\mathrm{rt}(L)\le 9$ in each of the cases
   below. Here (1) holds or not; if not, then (2) holds or not; if not, then $|K|=1$ and
   (3i), (3ii) or (3iii) holds.
   (1) some letter has rank $\le2$: $\mathrm{rt}\le 1+\binom42=7$;
   (2) no letter has rank $\le 2$ and $|K|\ge2$: $\mathrm{rt}\le 1+3+5=9$;
   (3i) $|K|=1$, $K=\{\kappa\}$, and some rank-3 letter has $\kappa\subseteq Q\cdot y$:
   $\mathrm{rt}\le 2+6=8$;
   (3ii) $|K|=1$ and some word of length $\le3$ has rank $\le2$: $\mathrm{rt}\le 3+6=9$.
3. **[proved]** (Residual case.) Suppose $L$ is synchronizing on 4 states and none of (1),
   (2), (3i), (3ii) holds. Then after relabelling the states, $L\subseteq U=G_0\cup N_0$, where
   $G_0=\{\pi\in S_4:\pi(0)\in\{0,1\}\}$ (12 permutations) and $N_0$ is the set of the 6 maps
   with kernel pair $\{0,1\}$ and image $\{1,2,3\}$.
4. **[proved, exhaustive computation]** Every synchronizing $L\subseteq U$ has
   $\mathrm{rt}(L)\le 9$. Of the $2^{18}=262{,}144$ subsets, $253{,}200$ are synchronizing.
   Their thresholds are $7$ (251,460 sets), $8$ (1,692) and $9$ (48).
5. **[proved]** (Corollary of 2–4; known result, new proof.) Every synchronizing automaton
   with 4 states, over any finite alphabet, has $\mathrm{rt}\le 9=(4-1)^2$. In the frozen
   form, `Statement` restricted to `A = 4` holds for every `k`.
6. **[proved, exhaustive computation]** (Structure of the residual universe.) $U$ has
   exactly 90 inclusion-minimal synchronizing subsets (20 of size 2, 65 of size 3, 5 of
   size 4) and exactly **5 maximal non-synchronizing subsets** (sizes 6, 6, 10, 12, 12).
   The rt-9 subsets contain one of 8 inclusion-minimal rt-9 sets, listed by the script. Two
   are the Černý automaton $C_4$ up to the choice of 4-cycle; others use a 3-cycle, e.g.
   $\{(1,3,2,0),(2,2,1,3)\}$.
7. **[heuristic]** A kernel-checked Lean proof of `Statement` for $A=4$ is within reach along
   Claims 1–3 and 6. Synchronization of $L\subseteq U$ is equivalent to $L$ meeting the
   complement of each of the 5 maximal non-synchronizing sets $M_j$. So it suffices to check
   $\mathrm{rt}\le9$ on transversals $\{x_1,\dots,x_5\}$, $x_j\notin M_j$: at most
   $12\cdot12\cdot8\cdot6\cdot6=41{,}472$ tuples, far fewer up to subsumption. That is
   plausibly within reach of kernel `decide`, but I have not tested it.

## Details

**Claim 1.** (a) Let $v$ be shortest with $uv$ reset, and let $P_i=Q\cdot(u\,v_{<i})$ for
$i<|v|$. As in the prefix lemma (Lean `exists_reset_le_of_prefix`), the $P_i$ are pairwise
distinct pairs. For $i\le|v|-2$, $P_i$ is not mergeable: otherwise $u\,v_{<i}\,x$ would be a
shorter reset word. Hence $|v|-1\le\#\{\text{non-mergeable pairs}\}$.
(b) The same argument applies to the 3-sets $S_i=S\cdot v_{<i}$ along a shortest compressing
word $v$. For $i\le |v|-2$, $S_i$ contains no pair merged by a letter $z$, since otherwise
$v_{<i}z$ is shorter.

**Claim 2.** (1) is `statement_of_letter_rank_le_two`, already in Lean.
In (2), take a rank-3 letter $y$ with kernel pair $\kappa(y)$. Of the four 3-sets, two
contain $\kappa(y)$, so Claim 1(b) compresses $Q\cdot y$ within $1+2=3$ letters. Claim 1(a)
then needs at most $1+(6-|K|)\le5$ more letters. Total: $1+3+5$.
In (3i), $Q\cdot yy$ is a pair, since $y$ merges $\kappa\subseteq Q\cdot y$. Claim 1(a) with
$6-1=5$ non-mergeable pairs gives $2+1+5=8$.
In (3ii), the rank-two bound $|u|+\binom42$ gives at most $3+6$.

**Claim 3.** Write $\kappa=\{a,b\}$. Every non-injective letter $y$ has rank 3 and kernel pair
$\kappa$, and by ¬(3i) its image misses $a$ or $b$. So $Q\cdot y\in\{A',B'\}$ with
$A'=Q\setminus\{a\}$ and $B'=Q\setminus\{b\}$.
If $Q\cdot y=A'$ and a permutation letter $\pi$ has $\pi(a)\notin\kappa$, then
$Q\cdot y\pi=Q\setminus\{\pi(a)\}\supseteq\kappa$, so $y\pi y$ has rank 2 and length 3,
contradicting ¬(3ii). Hence $\pi(a)\in\kappa$ for every permutation letter. Likewise
$\pi(b)\in\kappa$ if $B'$ is an image.
If both $A'$ and $B'$ are images, the family $\{Q,A',B'\}$ is closed under every letter:
* permutations send $A'$ to $Q\setminus\{\pi(a)\}\in\{A',B'\}$, and $B'$ similarly;
* a rank-3 letter acts injectively on $A'$ and $B'$, since they do not contain $\kappa$, and
  so maps each of them onto its image $A'$ or $B'$.

  No word then reaches rank $\le2$, which contradicts synchronization. So all non-injective
  letters have the same image. Name the states so that this image is $Q\setminus\{a\}$, then
  relabel $a,b\mapsto0,1$ and the other two states to $2,3$ arbitrarily. Relabelling is
  conjugation by a bijection and preserves $\mathrm{rt}$. Each letter is now in $G_0$ or in
  $N_0$.

**Claim 4 and 6.** `code/four_state_reduction_check.py` (pure Python 3, deterministic, about
7 s) builds $U$ and asserts its structure. It computes the exact $\mathrm{rt}$ of every subset
by BFS on the subset automaton, asserts $\max\le9$, and lists minimal synchronizing sets,
maximal non-synchronizing sets and minimal rt-9 sets. Output:

```
Part 1: subsets of U: 262144  synchronizing: 253200
        reset-threshold histogram: [(7, 251460), (8, 1692), (9, 48)]
        max rt = 9 <= 9  OK
Part 2: minimal synchronizing subsets: 90  sizes [(2, 20), (3, 65), (4, 5)]  rt [(7, 38), (8, 44), (9, 8)]
        maximal non-synchronizing subsets: 5  sizes [(6, 2), (10, 1), (12, 2)]
        rt = 9 subsets: 48 ; inclusion-minimal among them: (8 sets, printed)
Part 3: random synchronizing automata checked: 20000  by case: [('1', 15817), ('2', 3310), ('3i', 729), ('3ii', 116), ('3iii', 28)]
ALL CHECKS PASSED
```

**Claim 5.** Every synchronizing 4-state letter set falls into (1), (2), (3i), (3ii) or the
residual case. A synchronizing automaton with $A\ge2$ has a non-injective letter
(`exists_letter_rank_lt`), so $K\neq\emptyset$. In the residual case, Claims 3–4 apply.

## Verification

* Part 3 of the script tests the case split on 20,000 random synchronizing 4-state automata
  with 1–6 letters (seed 20261212). Each automaton's true $\mathrm{rt}$ is at most the bound
  claimed for its case. In every residual-case instance (28 of them), the structural
  conclusions of Claim 3 hold: one common image, missing $a\in\kappa$, and
  $\pi(a)\in\kappa$ for all permutation letters. This is a sanity check of the hand
  arguments, not part of the proof.
* Claim 5 agrees with the published computations (KS $n\le5$; de Bondt–Don–Zantema
  $n\le6$, any alphabet).
* No Lean module was written in this attempt.

## Dead ends

* **A greedy coupling for the residual case.** I tried to finish Claim 3's case by hand.
  Reach a 3-set containing $\kappa$ as early as possible, at word length 4, merge, then take
  the shortest pair word. This fails on $C_4$ ($\rho=(1,2,3,0)$, $e=(1,1,2,3)$, which lies in
  $U$). The unique greedy route $e\rho\rho e$ lands on the pair $\{1,3\}$, whose merging
  distance is 6, for a total of 10. The optimal word $e\rho^3e\rho^3e$ deliberately takes 4
  letters, not 3, to reach a 3-set containing $\kappa$, so that it lands on the pair
  $\{1,2\}$ with distance 4. Any human proof of the residual case must couple the stages
  across different 3-set routes. Stage-wise optimality is false here.
* **Lean `decide` over all subsets of $U$.** Kernel evaluation of $2^{18}$ subset-automaton
  BFS runs is far beyond `decide`, and `native_decide` is excluded by the protocol. Claim 7
  is the proposed replacement. Formalizing Claim 3 also needs a relabelling lemma for
  `IsResetSequence` under conjugation by `Equiv.Perm (Fin 4)`. I did not attempt either
  within the time budget.
* **General $n$.** For general $n$ the same stage-wise refinement leaves far more than one
  rigid family. The obstruction is Frankl–Pin's $\binom{n-k+2}{2}$ per stage, which already
  sums to a cubic bound, so this route gives nothing beyond small $n$.

## References

* Prior attempts read: `2026-12-02-codex-cat-finite.md`, `2026-12-02-codex-open-entropy.md`,
  `2026-12-02-codex-scheduled.md`, `2026-12-03-codex-attack-cerny.md`,
  `2026-12-03-codex-scheduled.md`, `2026-12-06-claude-opus-5-5-exhaustive-perm-idempotent.md`,
  `2026-12-06-codex-scheduled.md`, `2026-12-06-gemini-4-neon-stationary-core-ball.md`,
  `2026-12-08-claude-opus-5-5-rank-two-lean.md`, `2026-12-08-codex-scheduled.md`.
  This file builds on the prefix lemma and the $A=4$ dead end of the 2026-12-08 Claude
  attempt, and contradicts none of them.
* M. de Bondt, H. Don, H. Zantema, "Slowly synchronizing automata with fixed alphabet size,"
  arXiv:1609.06853 (published in *Information and Computation*). It states that their
  computations prove the Černý conjecture for all automata with $n\le6$ states,
  irrespective of alphabet size. **Literature update:** the problem file's "Computation"
  bullet cites only $n\le5$ (Kisielewicz–Szykuła) for unrestricted alphabets.
* A. Kisielewicz, M. Szykuła, "Generating synchronizing automata with large reset
  lengths," arXiv:1404.3311, §4 ($n\le5$, any alphabet).
* A Russian-language paper in *Cybernetics and Systems Analysis* (doi:
  10.1023/B:CASA.0000047868.28366.DA) is indexed as treating four-state automata. I did not
  read it and make no claim about its scope.
* J.-E. Pin, Ann. Discrete Math. 17 (1983); P. Frankl, Europ. J. Combin. 3 (1982).
* **Novelty check.** Searches: "Černý conjecture four states proof arbitrary alphabet",
  "Černý conjecture holds for all automata with at most 6 states arbitrary alphabet", plus
  Volkov's list arXiv:2508.15655 as cited in the problem file. The theorem (Claim 5) is
  known. I found no published proof that reduces $n=4$ to an 18-letter universe or uses the
  refined stage counting of Claims 1–3. Claims 3, 4 and 6 are new as stated, as far as these
  searches show, but they are modest: a new proof of a known small case.
