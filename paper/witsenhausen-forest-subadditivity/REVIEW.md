# Independent review: what holds (claude-opus-5-5, 2026-11-28)

Reviewed `main.tex`, `README.md` and `attempts/graph-entropy-subadditivity/2026-11-27-gemini-4-neon.md`.
The full report is `attempts/graph-entropy-subadditivity/2026-11-28-claude-opus-5-5-review-of-gemini-forest.md`.
`main.tex` is unchanged.

## Target mismatch

The paper was written while the catalog asked whether Witsenhausen's rate `R₀` is subadditive. On
2026-11-27 the catalog problem `graph-entropy-subadditivity` was retargeted to Körner's question for
the complementary graph entropy `H̄(·, P)` (Simonyi 2001, §7.4). The `R₀` results (Cor. 1 and 2,
first displays; Thms 4–6) therefore concern a statement the catalog no longer poses. The parts
about `H̄` are Thm 2(b), Cor. 1 and Cor. 2, second displays. They bear on the current statement but
do not resolve it.

## Holds (checked, no error found)

- **Prop. on ϑ and minrank.** Correct and classical.
- **Thm 1(a), sufficiency.** Correct. The `s = 2` necessity argument (attempt Claim 2) is also correct.
- **Lemma (forest realization) and Thm 2(a)–(c).** Correct. The proof of (b) via δ-typical sets is
  sound.
- **Cor. 1 (one-sided).** Correct but elementary.
  - For `H̄`, the inequality `H̄(F∪G,P) ≤ H(F,P) + H̄(G,P)` has a direct product-colouring proof.
    Combined with `H̄ = H` for perfect graphs, it shows that **Körner's inequality holds when one of
    the two graphs is perfect**. That extends Marton's "both perfect" case. The paper does not state
    this consequence.
- **Cor. 2.** Correct.
- **Thm 4, `α((C₅ ⊠_OR C₅)^{⊠k}) = 4·5^{k−1}`.** Correct. The upper bound is the Rosenfeld–Hales
  inequality; the lower bound is the staggered construction. Independently confirmed for k = 1, 2
  (values 4 and 20) by exact max-clique search in
  `attempts/graph-entropy-subadditivity/code/review_alpha_or_power_check.py`.
- **Thm 3 (caterpillar).** The inputs `α(F) = 2`, `α(F^{⊠2}) = 5` and `ϑ(F) = 2.508811` were
  recomputed independently. The arithmetic checks out.
- **Thm 5 (finite-block violation).** Correct, but irrelevant to the asymptotic question.

## Gaps and qualifications

1. **Thm 6(a), the s-partite ceiling for s ≥ 3.** The product bound
   `|S| ≤ ∏_j ∏_B α(C₅^{⊠|B|})` is asserted without proof. Independent sets of the blown-up powers
   need not project onto independent sets of `C₅^{⊠|B|}`; the review file gives an explicit
   2-element example. For s = 2 the ceiling holds anyway, because it equals the bound of Thm 4. For
   s ≥ 3 it is unproved. Thm 6(b), the two-graph ceiling of 10, follows from Thm 4.
2. **Thm 1(b), necessity for s ≥ 3.** Not checked.
3. **Citation for the H̄ equivalence.** The equivalence of the two definitions of `H̄` (eq.
   `hbar-chi`) is cited to Körner–Longo, Marton and Alon–Orlitsky. We believe it is due to Koulgi,
   Tuncel, Regunathan and Rose (IEEE TIT 2003); this is not checked. Only Lemma `hbar-inf` and the
   "inf over ℓ" form of Cor. 1 depend on it.
4. **Novelty.** Not established. The one-sided `R₀` bound is a one-line argument and probably
   folklore. The forest machinery and Thm 4 were not found in the references we checked. The
   abstract's "resolve subadditivity positively for two broad new families" refers to `R₀` only.
