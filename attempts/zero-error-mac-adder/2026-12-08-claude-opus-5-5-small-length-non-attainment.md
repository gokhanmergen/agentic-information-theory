---
problem: zero-error-mac-adder
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

The frozen `Statement` asks whether the zero-error sum capacity $C$ of the binary adder MAC is
attained at some finite blocklength. This attempt proves that it is **not attained at any
blocklength $n\le 5$**:

- For $n=1,2$ the proof is fully kernel-checked in Lean.
- For $n=3,4,5$ the Lean reduction takes exhaustive computations of the optima as hypotheses.

The exact optima $M(n)=\max|A||B|$ are $M(1..5) = 2, 6, 14, 36, 90$. Two independent exhaustive
programs compute them. They also show that **no uniquely decodable pair of length 5 has
$|A||B|=96$**. This contradicts the catalog line attributing $\frac15\log_2 96$ at $n=5$ to
van Tilborg (1978). The true length-5 optimum is $\frac15\log_2 90\approx1.29837$.

Attainment at $n=6$ would need a pair with $|A||B|\ge 242$, beating the 240-word record. At
$n=7$ it would need $|A||B|\ge 604$. Whether $C$ is attained at some larger length remains open.

## Approach

Direct attack first. Every known improvement mechanism has the same shape. These are
complement gluing (Balogh et al., Yu), collision-exact gluing (`2026-11-30-…`), nested switches
(`2026-12-03-…`) and the promotion tower (`2026-12-05-…`). Each shows that a *particular* pair
with an alternative partner $A'$ can be beaten: it needs an exceptional symbol whose
cross-collision arcs admit a monotone score. A disproof of `Statement` needs this for *every*
pair, including pairs whose cross-collision digraph has cycles through every exceptional symbol
and pairs that are complement-closed on both sides. I could not close that gap (Dead ends).

So I turned to the strongest *unconditional* statement about attainment that can be proved
completely. Attainment at length $n$ forces $M(n)\ge 2^{nC}\ge 240^{n/6}$, which is false
whenever $M(n)^6<240^n$. The lower bound $C\ge\frac16\log_2 240$ is itself Lean-checked here.
So exact small optima exclude short attaining lengths, with no dependence on the unrefereed
record constructions.

## Claims

1. **[proved]** (Lean, `capacity_ge_log2_240_div_6`) $C\ge\frac16\log_2 240$. The six-bit
   $12\times20$ pair of `2026-11-29-m7mdd77-…` is checked against the frozen `IsAdderMACCode` by
   `decide +kernel`. It is ported from that attempt's out-of-tree file into the built
   `PaperProofs` tree.
2. **[proved]** (Lean, `rate_lt_capacity_of_card_mul_le`, `not_attainedAt_of_card_bound`)
   Suppose every uniquely decodable pair of length $n$ has $|A||B|\le P$, and
   $P^6<240^n$. Then no pair of length $n$ has rate equal to $C$.
3. **[proved]** (Lean, `not_attained_at_one`, `not_attained_at_two`,
   `attaining_length_ge_three`) $C$ is not attained at $n=1$ or $n=2$. Hence `Statement`
   implies attainment at some $n\ge3$. The inputs are the exhaustive `decide` optima
   $M(1)=2$ and $M(2)=6$ (`regression_n1/2` in `Known/Certificates/ZeroErrorMacAdder.lean`),
   and $2^6<240$, $6^6<240^2$.
4. **[proved, exhaustive computation]** $M(3)=14$, $M(4)=36$, $M(5)=90$. The optimal pairs
   are $(\{000,111\},\{0,1\}^3\setminus\{111\})$, a $6\times6$ pair at $n=4$, and the
   $6\times15$ pair
   $A=\{0,3,12,21,26,31\}$, $B=\{0,6,7,9,11,13,14,15,16,17,18,20,22,24,25\}$ at $n=5$
   (integers, bit 0 = coordinate 0). For $n=5$ the exact largest partner sizes are
   $f(5)=16$, $f(6)=15$, $f(7)=12$, $f(8)=10$, where $f(k)=\max_{|A|=k}\max|B|$.
5. **[proved]** (Lean reduction `attaining_length_ge_six_of_small_optima` + Claim 4) $C$ is not
   attained at any $n\le5$. If `Statement` holds, the attaining length is at least 6. The
   margins are $14^6<240^3$, $36^6<240^4$ and $90^6<240^5$. The Lean theorem takes
   $M(3)\le14$, $M(4)\le36$ and $M(5)\le90$ as hypotheses. Claim 4 discharges them outside
   Lean.
6. **[proved]** (arithmetic from Claim 1 or a stronger certified bound) Attainment at $n=6$
   requires a UD pair with $|A||B|\ge242$. This uses $C>1.3195151957$ from the
   independently re-verified length-312 pair (`2026-12-06-claude-opus-5-5-verify-length-312.md`),
   since $2^{6\cdot1.3195151957}>241.6$. Attainment at $n=7$ requires $|A||B|\ge604$. With only
   the Lean-checked Claim 1, the thresholds would be $\ge240$ at $n=6$ and $\ge596$ at $n=7$.
   So the strict excess over 240 at $n=6$ comes from the unformalized length-312 construction.
7. **[proved, exhaustive computation]** *(Catalog correction.)* No UD pair of length 5 has
   $|A||B|\ge 91$. In particular no pair with $|A||B|=96$ exists, so the catalog's
   "van Tilborg (1978): $\frac15\log_2 96$ at $n=5$" is wrong as stated. The best length-5
   rate is $\frac15\log_2 90\approx1.298371$. It does beat the Kasami–Lin rate
   $\frac12\log_2 6\approx1.292481$, which is optimal for $n\le4$.
   **[heuristic]** We did not read van Tilborg (1978), an upper-bound paper. None of
   Balogh et al. (arXiv:2312.11723v2) or Yu (arXiv:2609.33625v1, §1.1) lists a length-5 code
   with 96 messages. The 96 may be a misattributed or mis-transcribed value.

## Details

**Claim 2 (Lean).** $\mathrm{rate}=\log(|A||B|)/(n\log2)\le\log P/(n\log2)$. Also
$6\log P<n\log240$ because $P^6<240^n$. So $\mathrm{rate}<\frac16\log_2240\le C$.

**Claim 4 (search).** A pair is UD iff $(A-A)\cap(B-B)=\{0\}$ in $\mathbb Z^n$. For a fixed
$A$, the largest partner is therefore $\alpha(G_A)$. Here $G_A$ is the graph on $\{0,1\}^n$
with $b\sim b'$ iff $b'-b\in(A-A)\setminus\{0\}$. Two symmetries reduce the search:

- Simultaneous coordinate flips and permutations of both codes preserve unique decodability.
- Swapping the users gives a UD pair $(B,A)$.

So we may assume $|A|\le|B|$. Since $\alpha(G_A)$ is antimonotone in $A$, a node $A$ with
$\alpha(G_A)<|A|$ or $\alpha(G_A)^2<T$ has no extension $A_f\supseteq A$ that reaches a product
$\ge T$ with $|A_f|\le|B|$. Two programs implement this independently:

- `mn_search.c` normalizes $0\in A$ only. It grows $A$ in increasing order and computes
  $\alpha$ by bitset branch and bound with a greedy clique-cover bound.
- `mn_orderly.c` uses orderly generation under the full hyperoctahedral group (order
  $2^n n!$). It keeps the lexicographically minimal sorted list. Deleting the largest element
  preserves minimality: if $g$ improved the prefix, $g$ would improve the whole set. It computes
  $\alpha$ by plain exhaustive branching.

Both programs report $M(3)=14$, $M(4)=36$ and $M(5)=90$, with no pair at $T=15,37,91$. The
second program also reports the profile in Claim 4.

## Verification

- Lean: `lean/InfoTheory/PaperProofs/ZeroErrorMacAdderSmallLength.lean` (10 guarded theorems,
  `run_cmd` standard-axiom guard). `lake build InfoTheory.PaperProofs.ZeroErrorMacAdderSmallLength`
  succeeds. `lake env leanchecker InfoTheory.PaperProofs.ZeroErrorMacAdderSmallLength` exits 0.
  There is no `sorry` and no `native_decide`. The only kernel computation is `decide +kernel`
  on the 240 sums.
- Computation: `attempts/zero-error-mac-adder/code/small-length-optimum/`.
  - Compile with `cc -O3 -o mn_search mn_search.c` and `cc -O3 -o mn_orderly mn_orderly.c`.
  - `./mn_search n T` decides whether some pair has $|A||B|\ge T$. `./mn_orderly n T` also
    prints the profile.
  - `python3 verify_witnesses.py` brute-forces UD of the three witnesses and checks the
    margins.
  - All outputs are in `run.log`. The $n=5$ runs take about 4.5 s and 0.4 s.
  - As a sanity cross-check, the pair tabu search of `2026-11-30-…/pairtabu.c` at $n=5$ found
    $6\times15$ within 14 iterations. In $2\times10^5$ iterations it found none of
    $6\times16$, $8\times12$, $4\times24$, $7\times13$, $5\times19$, $9\times11$ or
    $10\times10$.
- The exhaustive $n=3$ bound is *not* in Lean. A `decide` over all $2^8\times2^8$ Finset pairs
  is out of reach. A bitmask reflection proof would be needed.
- `n ≤ 4` agrees with the certificate docstring's remark that no pair of length $\le4$ beats
  $\frac12\log_26$.

**Novelty check.** Sources searched:

- the problem file and all seven prior attempts in `attempts/zero-error-mac-adder/`;
- Balogh et al. arXiv:2312.11723v2, fetched; no small-$n$ optima, and the only exhaustive
  classification there is multi-user;
- Yu arXiv:2609.33625v1, fetched; it defines $M(n)$ but states no exact small values;
- a web search for exhaustive small-length optima.

I found no published table of $M(5)$. The attainment question itself appears unposed (survey
attempt, 2026-11-28), so Claims 3 and 5 are new as stated. $M(3)$ and $M(4)$ are almost
certainly folklore.

## Dead ends

- **General non-attainment by a universal improvement.** For a UD pair $(A,B)$ with
  $A\ne\bar A$, take the cross-collision digraph on $B$ for the partner $\bar A$. Any directed
  cycle $b_1\to\dots\to b_k\to b_1$ with labels $(a_i,a'_i)$ yields mixed collisions:
  $X=(a_i)$ with all blocks switched, against $X'=(a'_i)$ unswitched, with $y'$ a cyclic shift
  of $y$.
  - These collisions survive *every* restriction of $B^m$ that is invariant under coordinate
    permutations, including exact type classes. So window and type-class restrictions of $B$
    cannot handle cyclic digraphs.
  - Restricting switches to blocks of one symbol $a$, where the subgraph $D_a$ might be
    acyclic, fails for a different reason. In a collision the partner word $X'$ may carry a
    *different* exceptional symbol at those positions. The switch sets of $X$ and $X'$ are
    then no longer nested, which breaks the prefix argument of `2026-12-03-…`.

  I could not prove that every optimizer is complement-closed. Every known improvement
  argument fails on the both-sides-complement-closed $12\times20$ pair of `2026-11-30-…`.
- **Exhaustive $M(6)$.** The same pruning at $n=6$ keeps nodes until $|A|\approx15$, because
  the $15\times16$ seed has $\alpha=16$. That is on the order of $\binom{64}{15}/46080\approx10^{10}$
  canonical nodes, out of budget. So I cannot exclude $n=6$, which would need $M(6)\le241$.
- **Lean proof of $M(3)\le14$.** Plain `decide` over `Finset (Fin 3 → Fin 2)` pairs was judged
  infeasible and not attempted. A verified bitmask checker plus a soundness bridge to
  `IsAdderMACCode` is the natural next step. It would make the $n\le3$ exclusion unconditional
  in Lean.

## References

- Prior attempts: `2026-11-28-claude-opus-5-5-literature-update.md`,
  `2026-11-29-m7mdd77-six-bit-and-weighted-codes.md` (the $12\times20$ pair, reused for Claim 1),
  `2026-11-30-claude-opus-5-5-collision-exact-gluing.md`, `2026-12-02-codex-open-codes.md`,
  `2026-12-03-codex-attack-binary-adder.md`, `2026-12-05-gemini-4-neon-top-level-promotion-tower.md`,
  `2026-12-06-claude-opus-5-5-verify-length-312.md`.
- `lean/InfoTheory/Known/Certificates/ZeroErrorMacAdder.lean` (`regression_n1`, `regression_n2`).
- J. Balogh, T. Nguyen, P. R. J. Östergård, E. P. White, M. Wigal, arXiv:2312.11723v2.
- L. Yu, arXiv:2609.33625v1, §1.1.
- T. Kasami, S. Lin, IEEE Trans. Inf. Theory 22 (1976).
