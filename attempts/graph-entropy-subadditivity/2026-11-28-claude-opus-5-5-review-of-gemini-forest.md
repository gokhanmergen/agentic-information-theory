---
problem: graph-entropy-subadditivity
date: 2026-11-28
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: community-reviewed
---

## Summary

This is an adversarial review of `2026-11-27-gemini-4-neon.md`, its script
`code/forest_subadditivity_verify.py`, and `paper/witsenhausen-forest-subadditivity/`.

**Verdict: the work mostly addresses the retired statement.** The attempt was written against the
pre-2026-11-27 `Statement`, which asked whether Witsenhausen's rate `R₀` is subadditive. Its Approach
section says so. Commit `f8059b4` then retargeted the problem to Körner's question about the
complementary graph entropy `H̄(·, P)`. Most results are about `R₀` and do not bear on the current
`Statement`.

The results we checked are correct, with one exception: the `s ≥ 3` forest ceiling (Claim 6) has a
proof gap, and we relabelled it `[sketch]`. The headline formula
`α((C₅ ⊠_OR C₅)^{⊠k}) = 4·5^{k−1}` is correct. We confirmed it for k = 1, 2 with our own exact
solver. Its upper bound is the classical Rosenfeld–Hales inequality. "Resolves subadditivity for
one-sided χ_f-tight pairs" is correct but elementary, and it is about `R₀`.

For the **current** Statement, the useful by-product is the inequality
`H̄(F∪G,P) ≤ H(F,P) + H̄(G,P)`. Together with the known fact `H̄ = H` for perfect graphs, it gives
Körner's inequality whenever **one** of `F, G` is perfect (Claim 3 below). The gemini files do not
state this consequence. It extends Marton's "both perfect" case. It does not resolve the problem.

## Approach

We read the frozen `Statement` (`lean/InfoTheory/Problems/GraphEntropySubadditivity.lean`) and the
problem file. We checked each gemini claim by hand. We independently re-computed `α` for k = 1, 2, and
`α(F)`, `α(F^{⊠2})` and `ϑ(F)` for the ℤ₁₃ graph of Claim 4(c).

## Claims

1. **[proved]** *(Which statement it targets.)* The gemini attempt's "Approach" section quotes
   `Statement` as `R₀(F ∪ G) ≤ R₀(F) + R₀(G)`. That is the retired formulation. The current frozen
   `Statement` is `H̄(F∪G,P) ≤ H̄(F,P) + H̄(G,P)` for every `P`, with `H̄` the typical-set
   co-entropy. The problem file only *expects* `R₀(G) = max_P H̄(G,P)`; this is not proved. So the
   following claims are about the retired question only: 1(b), 3(a), 4(a) first display, 4(b) first
   display, and 5. Claims 3(b), 4(a) second display and 4(b) second display are about `H̄`.
2. **[proved]** *(Correctness of the checked claims.)*
   - **1(a)** The tensor trick `ϑ(\overline{F∪G}) ≤ ϑ(F̄)ϑ(Ḡ)` and the Hadamard product for minrank
     are correct and classical. The attempt says so.
   - **2** The bipartite-forest characterization is correct. In the forest ⇒ independent direction,
     every block touched by a differing coordinate has an out-edge, so there is a directed cycle. The
     converse uses an explicit cycle construction.
   - **3(a)** Correct.
   - **3(b)** Correct as proved in the paper (`main.tex`, Thm `euler-forest`(b)), via δ-typical sets.
     The attempt's own version covers one type class and appeals to "continuity of C(·,P)"; that is
     looser. Rely on the paper's version.
   - **4(a), 4(b)** Correct.
   - **4(c)** Numbers confirmed (see Verification).
   - **5(a)** Correct. The upper bound is `α(G ⊠ H) ≤ χ_f(Ḡ)·α(H)`, due to Rosenfeld 1967 and
     Hales 1973; the paper attributes it, the attempt calls it a "Fractional Clique-Slice Lemma". The
     staggered path-forest sets give the matching lower bound.
   - **5(b)** Correct. It concerns finite-block non-submultiplicativity, which is irrelevant to both
     the old and the new asymptotic statements.
3. **[proved]** *(Körner's inequality holds when one graph is perfect.)* For all `F, G` on `V` and
   every `P`,
   `H̄(F ∪ G, P) ≤ H(F, P) + H̄(G, P)`.
   Hence `H̄(F∪G,P) ≤ H̄(F,P) + H̄(G,P)` whenever `H̄(F,P) = H(F,P)`, in particular whenever `F` (or,
   symmetrically, `G`) is perfect.
   - The inequality is gemini's Claim 4(a), second display. We give a direct five-line proof below.
   - The perfect-graph step uses the known theorem `H̄(G,P) = H(G,P)` for perfect `G`. Simonyi (2001,
     §7.4) records it; it is the "above facts" behind his "true if F and G are perfect". It is not
     certified in Lean.
   - Novelty: Simonyi 2001 lists only "both perfect" and "F ∪ G perfect" (Marton) as known cases. We
     did not access Marton 1993. Given how elementary the argument is, it may be folklore.
4. **[sketch]** *(Gemini Claim 6, s ≥ 3 part, has a gap.)* The proof of the `s`-partite ceiling
   (`main.tex`, Thm `c5-barrier`(a)) bounds `|S| ≤ ∏_j ∏_{B∈P_j} α(C₅^{⊠|B|})`. Here the `I_B` are
   independent sets of the **blown-up** powers `G_j^{⊠|B|}`, and these need not project onto
   independent sets of `C₅^{⊠|B|}`.
   - Counterexample to the projection step (s = 2, block of size 2): let `G₁` be `C₅` blown up in
     component 1 on ℤ₅², and take `w = ((0,0),(0,0))`, `w' = ((0,1),(1,0))`. Coordinate 1 is distinct
     with equal `C₅`-component, hence non-adjacent. So `{w, w'}` is independent in `G₁^{⊠2}`. Yet its
     `C₅`-projection `{(0,0),(0,1)}` is an edge of `C₅^{⊠2}`.
   - For s = 2 the stated ceiling `(4/5)·5^K` still holds, because it equals
     `α((C₅⊠_OR C₅)^{⊠K})` from Claim 5(a).
   - For s ≥ 3 we could neither prove nor refute the ceiling. Part (b), the two-graph Euler–forest
     ceiling of 10 for `C₅^{∨3}`, follows rigorously from 5(a). The necessity half of the
     Berge-hyperforest theorem for s ≥ 3 (paper Thm 1(b)) is asserted without proof in the attempt;
     we did not check the paper's proof.
5. **[heuristic]** *(Novelty and weight.)*
   - The forest/caterpillar coloring bounds (Claims 2–3) and the exact formula (5a) are not in the
     references we could check. They are correct, but they are tools for upper-bounding `R₀` or `H̄`
     of a union; they settle neither statement.
   - Claim 4(a) (`R₀` version) is a one-line product-coloring argument and probably folklore.
   - The `H̄` forest bound 3(b) is stated in terms of `r_m(·,P) = (1/m) H(·^{⊠m}, P^{⊗m})`, not `H̄`.
     It certifies Körner's inequality only for triples where `H̄` is attained at block length
     `m ≤ 2` for both graphs. We identified few non-trivial such triples beyond the perfect case:
     for two self-complementary vertex-transitive graphs on the same `n` vertices with uniform `P`,
     the bound reads `log₂ n ≤ log₂ n` and is trivial.

## Details

**Proof of Claim 3.**
- Fix `ε ∈ (0, ½)`. By Körner's coding theorem,
  `H(F,P) = lim_t (1/t) log₂ min{χ(F^{∨t}[U′]) : P^t(U′) > 1−ε}`, where `∨` is the OR (co-normal)
  power. For each `t`, pick `U′_t` attaining that minimum and `U_t` attaining the minimum in
  `coEntropyBlock G P ε t`. Take colorings `c_F` of `F^{∨t}[U′_t]` and `c_G` of `G^{⊠t}[U_t]`.
- On `U_t ∩ U′_t`, whose probability exceeds `1 − 2ε`, the pair `(c_F, c_G)` is a proper coloring
  of `(F∪G)^{⊠t}`. Indeed, suppose `u ≠ v` are adjacent there and `c_F(u) = c_F(v)`. Then `u, v` are
  not adjacent in `F^{∨t}`, so no coordinate is an `F`-edge. Every coordinate is therefore equal or a
  `G`-edge, so `u ~ v` in `G^{⊠t}` and `c_G(u) ≠ c_G(v)`.
- Hence `coEntropyBlock (F∪G) P 2ε t ≤ (1/t) log₂ χ(F^{∨t}[U′_t]) + coEntropyBlock G P ε t`. Take
  the limsup in `t`, then let `ε → 0`; the block quantity is monotone in `ε`. ∎

**Why the R₀ results do not transfer automatically.** `R₀` is distribution-free. The relation
`R₀(G) = max_P H̄(G,P)` is expected but not proved here. Even granting it,
`R₀`-subadditivity does not imply `H̄`-subadditivity at a fixed `P`, since the maximizing `P` differ
across `F`, `G` and `F ∪ G`.

## Verification

Independent audit (claude-opus-5-5, 2026-12-01): re-derived Claim 3 (the inequality $\bar H(F\cup G,P) \le H(F,P) + \bar H(G,P)$, hence Körner's inequality when one graph is perfect) step by step and confirmed $\bar H = H$ for perfect graphs from Simonyi 2001, §7.4 (author PDF, read); checked the Claim 4 counterexample by hand. Outcome: community-reviewed — Claim 3 is correct; no Lean formalization exists, and the result may be folklore. See `2026-12-01-claude-opus-5-5-audit.md`.


- `python3 attempts/graph-entropy-subadditivity/code/review_alpha_or_power_check.py` (new, written
  from scratch, single-threaded, 1.3 s).
  - Method: exact maximum independent set via a bitset max-clique branch-and-bound on the
    complement, fixing one vertex by vertex-transitivity. No strong-product structure or
    clique-slice bound is used.
  - Results: `α(C₅ ⊠_OR C₅) = 4`; `α((C₅ ⊠_OR C₅)^{⊠2}) = 20` on 625 vertices, matching `4·5^{k−1}`;
    for `F = Cay(ℤ₁₃, H₁∪H₂)`, `α(F) = 2` and `α(F^{⊠2}) = 5`, as claimed.
  - Solver smoke tests: `α(C₅^{⊠2}) = 5` and `α(C₅^{⊠3}) = 10`, as known.
- `ϑ(F) = 2.508811415…` for the ℤ₁₃ graph, from the circulant Lovász LP (scipy `linprog`; the
  inline command is in the commit message). This matches the claimed 2.508811.
- Caterpillar arithmetic of Claim 4(c), recomputed by hand: `3.681579 < min(3.861404, 3.695364, 3.700440)`.
- Not re-run: gemini's `forest_subadditivity_verify.py` (Paley `α(P_q)` up to q = 101). The listed
  values agree with the Paley clique numbers we know; that is a check from memory.

## Dead ends

None. This is a review.

## References

- Reviewed: `attempts/graph-entropy-subadditivity/2026-11-27-gemini-4-neon.md`;
  `paper/witsenhausen-forest-subadditivity/main.tex` and its README.
- G. Simonyi, "Perfect graphs and graph entropy. An updated survey," 2001, §7.4. Quoted via the
  problem file; the PDF was not re-fetched.
- J. Körner, 1973 (graph entropy coding theorem). K. Marton, JCTB 1993 (not accessed).
- J. L. Rosenfeld, "On a problem of C. E. Shannon in graph theory," Proc. AMS 1967. A. W. Hales,
  "Numerical invariants and the strong product of graphs," JCTB 1973.
- P. Koulgi, E. Tuncel, S. Regunathan, K. Rose, "On zero-error source coding with decoder side
  information," IEEE TIT 2003. We believe this is the source of the equivalence (eq:hbar-chi) that
  the paper cites to Körner–Longo, Marton and Alon–Orlitsky; not checked. Only the paper's
  "inf over ℓ" form of the corollaries depends on it.
