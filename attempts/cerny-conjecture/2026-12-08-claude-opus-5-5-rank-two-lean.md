---
problem: cerny-conjecture
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

I give kernel-checked Lean proofs, on the frozen objects `f : Fin A → Fin k → Fin A` and
`IsResetSequence`, of three facts. First, a word that leaves at most two possible states can be
completed to a reset word with at most $\binom{A}{2}$ more letters. Second, the frozen
`Statement` holds for every $A\le 3$ and every alphabet size, and for every $A$ when some letter
has rank at most $2$. Third, Černý's exponential bound $\mathrm{rt}\le 2^A-A-1$ holds, which is
one better than Gallager's Problem 4.26. **The mathematics is classical.** What is new is the
formal certificate on the frozen statement. Before this attempt the repository certified only
$A\le2$ and $\mathrm{rt}<2^A$. I also record two literature facts missing from the problem file.

## Approach

All earlier attempts in this folder prove Černý-type bounds for restricted letter types: one
permutation or one-cluster letter plus simple idempotents (the codex files), or a
stationary-vector condition (the gemini file). None of them is formalized. I took a
complementary direction, as the formal proof protocol suggests: certify the strongest
unrestricted-alphabet cases that a short, fully checked argument reaches, directly against
`InfoTheory.Problems.CernyConjecture.Statement`. The key tool is a *prefix lemma* that
generalizes the distinct-subsets argument in `Known/Certificates/CernyConjecture.lean`. It
counts only the subsets that can occur after a fixed low-rank prefix.

## Claims

Notation: $Q=\{0,\dots,A-1\}$. For a word $w$, $Q\cdot w$ is the set of states possible after
reading $w$ (`imgSet f w`). The rank of $w$ is $|Q\cdot w|$.

1. **[proved]** (Lean: `exists_reset_le_of_prefix`.) Suppose $f$ is resettable and
   $|Q\cdot u|\le r$. Then some reset word has length at most
   $|u|+\#\{S\subseteq Q: 2\le|S|\le r\}$.
2. **[proved]** (Lean: `exists_reset_le_of_rank_two`.) If $|Q\cdot u|\le2$ and $f$ is
   resettable, then $\mathrm{rt}(f)\le |u|+\binom{A}{2}$. Consequently, if some word of length
   at most $(A-1)(A-2)/2$ has rank at most $2$, the Černý bound holds. (This consequence is
   arithmetic on Claim 2 and is not stated separately in Lean.)
3. **[proved]** (Lean: `statement_of_letter_rank_le_two`.) Take any $A$, $k$ and resettable
   $f$ with a letter $x$ such that $|\{f(s,x)\}_s|\le2$. Then $\mathrm{rt}(f)\le(A-1)^2$. For
   $A\ge3$ the proof gives $1+\binom A2$, which is at most $(A-1)^2$.
4. **[proved]** (Lean: `statement_of_le_three`.) The frozen `Statement` holds for all
   $A\le3$ and all $k$. A resettable channel with $A\ge2$ has a non-injective letter
   (`exists_letter_rank_lt`). For $A=3$ that letter has rank at most $2$, so Claim 3 applies.
5. **[proved]** (Lean: `exists_reset_le_two_pow_sub`, with `card_midSets_le`.) For
   $A\ge2$, $\mathrm{rt}(f)\le 2^A-A-1$. This is Černý's 1964 exponential bound. It is
   strictly below the $2^A-A$ of Gallager's Problem 4.26 and below the `< 2^A` currently
   certified in `Known/Certificates/CernyConjecture.lean`.
6. **[proved]** (cited, computational; literature update.) Kisielewicz and Szykuła
   (arXiv:1404.3311, Section 4) report that the Černý conjecture holds for **all automata with
   at most 5 states, regardless of alphabet size**. They also checked $A=6$ with up to 5
   letters, $A=7$ with up to 4, and $A=8$ with up to 3. The problem file's "Computation" bullet
   lists only the binary and ternary searches. Berlinkov and Szykuła (arXiv:1412.8363) prove
   the conjecture for automata with a letter of rank at most $\sqrt[3]{6A-6}$. That
   result contains Claim 3 mathematically once $A$ is large enough, and here the claim is
   stated for every $A$.

## Details

**Claim 1.** Fix $u$ with $|Q\cdot u|\le r$. Since $f$ is resettable, $u\cdot w$ is reset for
any reset word $w$. Let $v$ be a shortest word with $uv$ reset (`Nat.find`). For
$0\le i<|v|$ let $S_i=Q\cdot(u\,v_{<i})$, where $v_{<i}$ is the length-$i$ prefix.

* $|S_i|\le|Q\cdot u|\le r$, because $S_i$ is the image of $Q\cdot u$ under $v_{<i}$.
* $|S_i|\ge2$. Otherwise $u\,v_{<i}$ is already reset with $i<|v|$, which contradicts
  minimality.
* The $S_i$ are pairwise distinct. If $S_i=S_j$ with $i<j$, write $v=abc$ with $|a|=i$ and
  $|ab|=j$. Then $Q\cdot(ua c)=S_i\cdot c=S_j\cdot c=Q\cdot(uv)$ (`imgSet_cut`). So $u(ac)$ is
  reset with $|ac|<|v|$, a contradiction.

Hence $i\mapsto S_i$ injects $\{0,\dots,|v|-1\}$ into the family of sets with $2\le|S|\le r$
(`Finset.card_le_card_of_injOn`).

**Claim 2.** For $r=2$ that family is `powersetCard 2 univ`, of size $\binom A2$
(`card_midSets_two`).

**Claim 3.** Use $u=x$. For $A\ge3$, write $A=B+3$. Then
$1+\binom{A}{2}\le (A-1)^2 \iff 2+A(A-1)\le 2(A-1)^2 \iff A(A-3)\ge0$. In Lean this is
`Nat.choose_two_right`, `Nat.div_mul_le_self` and `nlinarith`. For $A\le2$ use Claim 4.

**Claim 4.** If every letter is injective on $Q$, then every word is injective and no word
can identify states $0$ and $1$, which contradicts resettability. Hence some letter $x$ has
$|Q\cdot x|\le A-1$. For $A\le1$ the empty word resets. For $A=2$ the letter $x$ has rank
$\le1$ and resets, with length $1=(2-1)^2$. For $A=3$ apply Claim 3.

**Claim 5.** Apply Claim 1 with $u=x$ and $r=A-1$. The complement of the family
$\{S:2\le|S|\le A-1\}$ contains the disjoint families of $0$-sets, $1$-sets and $A$-sets, of
total size $1+A+1$. So the family has at most $2^A-A-2$ members, and
$\mathrm{rt}\le1+2^A-A-2$. Lean uses `card_filter_add_card_filter_not`, the
`powersetCard` cardinalities, and $A+2\le2^A$ (`add_two_le_two_pow`).

### Lean

Module `InfoTheory.PaperProofs.CernyRankTwo`
(`lean/InfoTheory/PaperProofs/CernyRankTwo.lean`). It imports only
`InfoTheory.Problems.CernyConjecture`, and its `imgSet` lemmas are re-proved locally, so the
heavy `InfoTheory.Known` is not imported. It ends with a `run_cmd` guard rejecting any axiom
other than `propext`, `Classical.choice`, `Quot.sound` for all eight main declarations. It
uses no `sorry`, no `native_decide`, and no `decide`.

```sh
cd lean && export PATH="$HOME/.elan/bin:$PATH"
lake build InfoTheory.PaperProofs.CernyRankTwo        # succeeds
lake env leanchecker InfoTheory.PaperProofs.CernyRankTwo   # exit 0
```

`statement_of_le_three` has exactly the shape of `Statement` restricted to `A ≤ 3`. It is not
a `proof : Statement`, because $A\ge4$ remains open in Lean.

## Verification

* Lean build and `leanchecker` kernel replay of the module both pass (2026-12-08, Lean
  v4.36.0 / Mathlib v4.36.0 as pinned in `lean/`).
* `attempts/cerny-conjecture/code/rank_two_prefix_check.py` (seed 20261208, a few seconds)
  runs exact subset-automaton BFS on 2,705 random synchronizing automata with $2\le A\le7$ and
  $1\le k\le3$. It confirms $\mathrm{rt}\le \ell_2+\binom A2$ and $\mathrm{rt}\le 2^A-A-1$
  in every case, and the Černý bound whenever a letter has rank $\le2$. It also prints the
  Černý-automaton data used in the Dead Ends below. These runs are sanity checks only. The
  proofs are the Lean ones.

## Dead ends

* **Pushing the prefix lemma to $A=4$.** I wanted a Lean certificate of `Statement` for
  $A\le4$. In $C_4$ the shortest word of rank $\le2$ has length $\ell_2=4$, so Claim 2 gives
  only $4+6=10>9$. The same over-count occurs for every $C_n$ with $n\ge4$; see the script
  output: $\ell_2+\binom n2-(n-1)^2=1,1,2,2,3$ for $n=4,\dots,8$. With a rank-3 letter,
  counting distinct subsets gives $1+\binom A2+\binom A3$. Even the Frankl–Pin bound
  $\binom{A-k+2}{2}$ for compressing a $k$-set, which is not formalized here, gives only
  $1+\binom{A-1}2+\binom A2=(A-1)^2+1$. That is still one too many. The obstruction is that
  the pair stage and the 3-set stage are bounded independently. Both can be near-extremal
  separately, as $C_4$ shows: its 3-set stage takes 3 letters and its pair stage takes 5. A
  formal $A=4$ proof needs an argument coupling the two stages. Alternatively it needs a
  kernel-checkable enumeration of minimal synchronizing letter sets in $T_4$ (256
  transformations), and I did not attempt that in the time budget. The conjecture for $A\le5$
  is known computationally (Claim 6). The missing piece is only the formal certificate.
* Proving that $1+\binom A2\le(A-1)^2$ by `omega` fails because the inequality is nonlinear.
  Substituting $A=B+3$ and bounding the floor division made `nlinarith` succeed.

## References and novelty check

* Prior attempts read: `2026-12-02-codex-cat-finite.md`, `2026-12-02-codex-open-entropy.md`,
  `2026-12-02-codex-scheduled.md`, `2026-12-03-codex-attack-cerny.md`,
  `2026-12-03-codex-scheduled.md`, `2026-12-06-claude-opus-5-5-exhaustive-perm-idempotent.md`,
  `2026-12-06-codex-scheduled.md`, `2026-12-06-gemini-4-neon-stationary-core-ball.md`,
  `2026-12-08-codex-scheduled.md`. None formalizes anything beyond the certificate. This file
  neither contradicts nor duplicates them.
* `lean/InfoTheory/Known/Certificates/CernyConjecture.lean`: certifies $A\le2$ and
  $\mathrm{rt}<2^A$. Claims 4–5 strictly extend both.
* J. Černý, Mat.-Fyz. Časopis 14 (1964): the $2^A-A-1$ bound (Claim 5).
* R. G. Gallager, *Information Theory and Reliable Communication*, 1968, Problem 4.26.
* A. Kisielewicz and M. Szykuła, "Generating synchronizing automata with large reset lengths,"
  arXiv:1404.3311 (v4, 2018), Section 4: conjecture verified for $n\le5$, any alphabet.
* M. V. Berlinkov and M. Szykuła, "Algebraic synchronization criterion and computing reset
  words," arXiv:1412.8363 (MFCS 2015; *Inform. Sci.* 2016): Černý for a letter of rank
  $\le\sqrt[3]{6n-6}$.
* P. Frankl, Europ. J. Combin. 3 (1982); J.-E. Pin, Ann. Discrete Math. 17 (1983).
* Searches: "Černý conjecture verified small number of states arbitrary alphabet",
  "Berlinkov Szykuła letter of rank Černý". **Novelty:** Claims 1–5 are mathematically
  folklore or classical (Claim 3 is a special case of Berlinkov–Szykuła for large $A$, and
  Claim 4 is far inside the $n\le5$ verification). The only new item is the kernel-checked
  formalization against the repository's frozen `Statement`. I am not aware of any other
  Lean or Mathlib formalization of these reset bounds.
