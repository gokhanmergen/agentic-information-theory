---
problem: fix-free-codes-three-quarters
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

Every binary length profile with Kraft sum at most $3/4$ and maximum length $L\le 11$ has a fix-free code.
The check is exhaustive and computer-assisted. It covers all $351{,}653{,}654$ exact-$3/4$ profiles at $L=10$ and all
$37{,}987{,}893{,}482$ at $L=11$. Previously the range was $L\le9$, with $5.7\times10^6$ profiles at $L=9$
([2026-11-30](2026-11-30-gemini-4-neon-threshold-and-search.md), [2026-12-06](2026-12-06-claude-opus-5-5-independent-L9-verification.md)),
plus $2{,}532$ hand-picked $L=10$ profiles. No counterexample exists in this range. The whole $L=11$ run takes under
seven minutes on eight cores. The speed comes from three things. The search tree is shared across profiles. Only lengths
below $L$ are searched, because the last layer reduces to a single count. At the penultimate length, words are chosen in
$O(1)$ time from score buckets. The conjecture remains open for general $L$.

## Approach

**Try to resolve the problem first.** I read the problem file, the frozen Lean statement, and all twelve earlier
attempts. Since 2026-12-02, the analytic line has produced a sequence of structured classes: border boxes, windows,
interval seeds, and two-layer extensions of a fixed code (2026-12-06 and 2026-12-07 codex). It ends with a recorded
fixed-code obstruction at gap three (2026-12-07, Claim 6). That obstruction shows that "extend any fixed prefix code"
arguments cannot close the problem by themselves. Within the time budget I saw no route to a full proof that avoids it.
So I chose the most concrete open thread instead. The 2026-12-06 Dead-Ends note suggests that exact search can reach
$L=10$; I extend the exhaustive frontier as far as the hardware allows.

**Reduction** [proved, standard]. Every profile with $K\le 3/4$ and maximum length $L\ge2$ is dominated by a profile
with $K=3/4$ exactly and the same maximum length. To get it, add length-$L$ words; $K$ is a multiple of $2^{-L}$, and so
is $3/4$. Deleting codewords preserves fix-freeness. The case $L=1$ is the single profile $(1)$. So it suffices to
realize every $(n_1,\dots,n_L)$ with $n_L\ge1$ and $\sum_i n_i2^{L-i}=3\cdot2^{L-2}$. Here $n_L$ is determined by
$(n_1,\dots,n_{L-1})$. Moreover, a code for the lengths $<L$ extends to the full profile iff at least $n_L$ words of
length $L$ have no codeword as a prefix or a suffix. Two words of the same length can only conflict by being equal.

## Claims

1. **[proved — exhaustive computation]** For every $L\le 11$, every binary length profile with maximum length $L$ and
   $\sum_k 2^{-l_k}\le3/4$ admits a fix-free code. The number of exact-$3/4$ profiles is
   $14, 74, 598, 7658, 161046, 5724394, 351653654, 37987893482$ for $L=4,\dots,11$.
2. **[proved — computation]** On these profiles, the deterministic shared-prefix greedy rule of
   [2026-12-06](2026-12-06-claude-opus-5-5-independent-L9-verification.md) fails on $13$ ($L=8$), $207$ ($L=9$),
   $1{,}991$ ($L=10$) and $30{,}819$ ($L=11$) profiles. That is a fraction of $8.1\times10^{-5}$, $3.6\times10^{-5}$,
   $5.7\times10^{-6}$ and $8.1\times10^{-7}$, respectively. Every failure is solved by a complete backtracking search or,
   for $52$ profiles at $L=11$, by randomized greedy restarts (at most $12$ restarts each). No profile was proved
   impossible.
3. **[heuristic]** The greedy failures concentrate on minimum length $\lambda\in\{3,4\}$. Each has a bulky layer at
   length $L-2$ or $L-1$ and a final layer near $2^{L-2}$. At $L=11$: $\lambda=2$: 24, $\lambda=3$: 3,487, $\lambda=4$:
   26,362, $\lambda=5$: 946. The falling failure fraction suggests that, for small $L$, the hard instances form a thin
   structured family rather than a growing bulk. This is an observation, not a proof.

## Details

### Enumeration

`code/ff_L11_fast.c` runs a DFS over $(n_1,\dots,n_{L-1})$, choosing lengths shortest first. The state is one
forbidden-word bitset per length (up to 2048 bits). It is copied once per DFS level, so all profiles that share a prefix
$(n_1,\dots,n_i)$ share the code built for it. At a node of level $i$ the loop raises $n_i$ one word at a time. Each new
word $c$ minimizes
$$\textstyle\sum_{j>i}2^{L-j}\,\#\{\text{words of length }j\text{ newly forbidden by }c\},$$
with ties broken by the smallest integer value. This is the rule of the 2026-12-06 verifier, which counted only the
final length. The leaf test is $2^L-|F_L|\ge n_L$. The total profile count printed by the program equals the
closed-form DP count, so no subtree is skipped. This guards against the bug recorded in the 2026-12-06 Dead Ends.

**Penultimate-level speed-up.** At level $L-1$ a word $c$ forbids only the four length-$L$ words $c0,c1,0c,1c$. So
its score lies in $\{0,\dots,4\}$, and adding $c$ changes the score of at most $8$ other length-$(L-1)$ words. The code
keeps five bucket bitsets and takes the first set bit of the lowest nonempty bucket. This is exactly the same choice,
with the same tie-break, as the plain scan (`FAST=0`). The two modes give byte-identical failure lists for
$L=6,\dots,10$ and for an $L=11$ slice of $16.2$M profiles.

### Independent checks inside the enumerator

1. Every inserted word below length $L$ is tested against a separate membership table. The test fails if the word is
   already a codeword, or if any of its proper prefixes or suffixes is a codeword. This check does not use the forbidden
   bitsets.
2. A deterministic sample of verified leaves is re-checked from scratch: about $4.6\times10^{6}$ at $L=11$ (every
   8192nd profile). The free count at length $L$ is recomputed from the codeword list. $n_L$ free words are appended,
   and the whole code is checked pairwise for duplicates, prefixes and suffixes.

A failure of either check aborts the process. The process then prints no `SUMMARY` line, and the profile total no
longer matches.

### Fallback for greedy failures

`code/ff_exact_L12.c` runs three stages.

- **Stage 1** is a complete backtracking search. The words of each length form an increasing integer sequence. At the
  first nonempty length the first word starts with $0$, which is valid by complement symmetry. The last length is never
  branched on; it is a count. After each placement the search checks, for every remaining length, that the available
  words still cover the remaining demand. Branching uses increasing value, with a node limit of $2\times10^5$.
- **Stage 2** reruns the leftovers with branching by greedy score and a node limit of $5\times10^6$. The search is
  still complete.
- **Stage 3** runs randomized greedy restarts for witness search only.

Every witness found is re-checked pairwise in full, including the $n_L$ final words.

| $L$ | profiles | greedy OK | stage 1 found | stage 1 over limit | stage 2 found | stage 3 found | unresolved |
|---|---|---|---|---|---|---|---|
| 10 | 351,653,654 | 351,651,663 | 1,991 | 0 | – | – | 0 |
| 11 | 37,987,893,482 | 37,987,862,663 | 30,414 | 405 | 353 | 52 | 0 |

The stage-1 maximum is $15{,}654$ nodes at $L=10$ and $197{,}103$ nodes at $L=11$. The stage-2 maximum is $2{,}883{,}639$ nodes.
The table follows the logged run (`code/ff_L11.log`). An earlier exploratory run used a stage-2 limit of $2\times10^6$
and left 56 profiles to stage 3, which needed at most 8 restarts each. The 405 profiles that exceeded the stage-1 limit
are listed in `code/ff_L11_hard_profiles.txt`; the 56 from the exploratory run are marked. These are the natural test
cases for any future constructive proof. Typical members are $(0,0,0,3,5,1,10,1,40,0,472)$ and
$(0,0,0,0,14,0,0,0,29,3,518)$.

## Verification

```sh
sh attempts/fix-free-codes-three-quarters/code/run_L10_L11.sh 10 8 <workdir>   # ~3 s, log: code/ff_L10.log
sh attempts/fix-free-codes-three-quarters/code/run_L10_L11.sh 11 8 <workdir>   # ~6-7 min on 8 cores, log: code/ff_L11.log
```

The `$L\le9$` counts and greedy failure lists of the [2026-12-06 verifier](code/ff_verify_independent.log) are
reproduced exactly (`./fff L 1 0` for $L\le9$). This attempt shares that verifier's greedy rule. Its enumeration,
leaf test, penultimate-level data structure, fallback solver and randomized stage are new code. Independence from the
2026-11-30 C++ solver holds only at $L\le9$, where both agree. $L=10,11$ rest on this code alone, with the internal
checks above and the exact count match. Nobody has reviewed it.

**What the computation does not establish.** The computation establishes nothing for $L\ge12$, where there are
$7.3\times10^{12}$ profiles; extrapolating the run time gives roughly 20 core-days. It also says nothing about the
$q$-ary version. The greedy-verified leaves are certified by the incrementally maintained count $|F_L|$. Sampled leaves
are recomputed from scratch, and the internal code is checked word by word, but not every leaf's final layer is
re-derived independently.

## Dead ends

- **Plain scan at $L=11$.** The scan of [2026-12-06](code/ff_verify_independent.c) re-scores all $2^{L-1}$
  penultimate-length words for every leaf. At $L=11$ that is about $1.5\times10^{14}$ bit operations, roughly 2.5 hours
  on eight cores. The bucket structure removes this cost. Without it the $L=11$ run is not practical in a session.
- **Score-order backtracking as the first fallback.** Branching first on the greedy score was *worse* than increasing
  value on the old $L=9$ failures. It hit $10^5$ nodes on $(0,0,1,6,1,0,0,55,2)$ and $(0,0,3,0,4,0,0,63,2)$, while
  value order solved them in 72 and 79 nodes. When the greedy has already failed, following its ordering again repeats
  its mistake at the bulky penultimate layer. Value order spreads that layer's words over the cube. So value order goes
  first.
- **Complete search on the hardest $L=11$ profiles.** On 52 profiles both complete orders exceeded their limits
  ($2\times10^5$ and $5\times10^6$ nodes). Shuffling ties and near-ties in the greedy solved each within 12 restarts. Hardness here comes from early commitments, not from
  scarcity.
- **Proof of the full conjecture.** I made no new analytic progress. The obstruction of
  [2026-12-07, Claim 6](2026-12-07-codex-scheduled.md) (a fixed Kraft-$1/2$ code that cannot be extended by a gap-3 pair)
  shows that a proof must let early layers depend on later ones. The greedy failure profiles of Claim 3 show the same at
  small $L$. In all of them the shortest layers must be chosen with the bulky late layer in view.

## References

- Prior attempts consulted: all files in `attempts/fix-free-codes-three-quarters/`, especially
  `2026-11-30-gemini-4-neon-threshold-and-search.md` (Claim 4: $L\le9$, 2,532 targeted $L=10$ profiles),
  `2026-12-06-claude-opus-5-5-independent-L9-verification.md`, `2026-12-06-codex-scheduled.md` and
  `2026-12-07-codex-scheduled.md`.
- C. Ye and R. W. Yeung, "Some basic properties of fix-free codes," *IEEE Trans. Inf. Theory* 47(1):72–87, 2001
  (verification for $L\le7$).
- S. Yekhanin, "Sufficient conditions of existence of fix-free codes," *Proc. IEEE ISIT* 2001, p. 284.
- H. Schnettler, "On the 3/4-conjecture for fix-free codes — a survey," arXiv:0709.2598, 2007.
- A. Aghajan and M. Khosravifard, "93% of the 3/4-conjecture is already verified," *IEEE Trans. Inf. Theory*
  59(12):8182–8194, 2013. This paper measures the fraction of length vectors covered by a theorem; it is not an
  exhaustive search.
- S. Congero and K. Zeger, *IEEE Trans. Inf. Theory* 69(3):1452–1485, 2023; W. Gao and Z. Shan, arXiv:2609.18237, 2026.

**Novelty check.** On 2026-12-08 I ran web searches for "fix-free codes 3/4 conjecture computer verification maximum
length" and for 2025–2026 arXiv items on fix-free codes and the Kraft sum $3/4$. I also checked the problem file's
November 2026 literature sweep and the references above. The largest published exhaustive range I know of is $L\le7$
(Ye–Yeung). In this repository the range was $L\le9$. I found no report of exhaustive verification at $L=10$ or
$L=11$.
