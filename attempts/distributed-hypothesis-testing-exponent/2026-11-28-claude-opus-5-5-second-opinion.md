---
problem: distributed-hypothesis-testing-exponent
date: 2026-11-28
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is an independent second opinion on commit b2bd1a7, which set
`formal_status: claimed-resolved` on the strength of Wen–Gohari–Wigger (WGW), arXiv:2608.23465v3,
Theorem 4.1.

**Agree**, with `claimed-resolved` and not `statement-true`.
- *Scope.* I read v3 myself. Theorem 4.1's scope is exactly the frozen slice: every strictly
  positive pair on `{0,1}²`, every `R > 0`, one-way communication, the Stein regime. Its
  three closed cases are exhaustive.
- *Achievability.* I checked term by term that each of the three formulas is at most the Lean
  `shaInnerBound`.
- *Converse.* I re-derived the excess-rate converse (Theorem 2.4) and the case (i) reduction
  (Lemma A.1, Theorem 3.5(i)), and found no gap.
- *Not checked.* The binary-specific Lemma B.2 and the converses for cases (ii) and (iii)
  (Proposition 2.5, Theorem 2.7, the NAIR lemmas).
- *Caution.* The authors state that much of Theorem 4.1's proof was AI-generated and then
  checked by them. The preprint is unrefereed.

## Claims

1. **[proved]** (reading of the source) Theorem 4.1 of v3 (19 Oct 2026) reads: "For every strictly
   positive pair P_XY, Q_XY on {0,1}² and every R > 0, the exact exponent is given by the
   following exhaustive classification." Write `ℓ = log OR`.
   - *Case (i).* `ℓ_Q` lies between `0` and `ℓ_P`, "including the endpoints".
   - *Case (ii).* `ℓ_P` lies between `0` and `ℓ_Q`, "including the endpoints", with at most two
     time-shared SHA constructions.
   - *Case (iii).* `ℓ_P ℓ_Q < 0`.
   - *Achievability:* "These exponents are achievable by SHA coding. No equality or uniformity
     of the source marginals is assumed."
   - *Exhaustiveness:* "A zero log odds ratio belongs to at least one of the first two closed
     regimes, so the three formulas cover every positive binary pair."
2. **[sketch]** The overlap is consistent. When `ℓ_P = ℓ_Q`, both (i) and (ii) apply. Then
   `Q° = P`, because for binary laws with given marginals the odds ratio is a coordinate, and
   the I-projection preserves `ℓ_Q`. So `Δ = D(P‖Q) ≥ E₀`, and formula (i) reduces to (ii).
3. **[sketch]** The regime and definitions match the Lean.
   - *Exponent.* WGW use `E(R) = lim_ε lim_n −(1/n) log p(ε,n,R)` with messages
     `{1,…,2^{⌊nR⌋}}`. The Lean `dhtOptimalExponent` is `inf_ε liminf_n` with
     `max 1 ⌊2^{nR}⌋` messages, at most one extra bit.
   - *Converse.* WGW's converse runs through the Ahlswede–Csiszár multi-letter formula. Its weak
     converse `−log β ≤ (D(P_{MYⁿ}‖Q_{MYⁿ}) + 1)/(1−ε)` bounds even the `limsup`, so it applies to
     the Lean `liminf` quantity. Concavity of `E` on `(0,∞)` absorbs the one-bit difference in
     message count.
   - *Logarithm base.* Base 2 on both sides.
   - *Alphabets.* `Bool × Bool` and strict positivity, as in Theorem 4.1.
4. **[sketch]** Each of WGW's three formulas is at most the Lean `shaInnerBound P Q R`.
   - *What the Lean bound is.* `shaInnerBoundRaw(R)` is the larger of Han's bound (`term1 = E₀`
     when `I(U;X) ≤ R`) and SHA's `min(E₀, E₁)` (when `I(U;X|Y) ≤ R`).
   - *Term match.* `term2 = E₁`, because `Pt_U = P_U` turns `H_P(U|Y) ≤ H_Pt(U|Y)` into
     `I_Pt(U;Y) ≤ I_P(U;Y)`. The `AbsCont` guards are automatic under full support.
   - *Case (i).* Data processing gives `E₁ ≥ Δ + R − I(V;X|Y)` (WGW (A.5)), so
     `raw(R) ≥ min{E₀, R − I(V;X|Y) + Δ}`.
   - *Case (iii).* This is Han's bound.
   - *Case (ii).* WGW's components (`b ≤ 2`, weights `λ_j`, rates `I(V_j;X|Y)`) are admissible
     in the Lean convex combination. A zero-rate component has Lean value
     `raw(0) = Δ`: for full-support `P`, the conditions `U − X − Y` and `I(U;X|Y) = 0` force
     `U ⊥ X`. Continuity as `r ↑ R̄` finishes the case.
   - *Other direction.* `shaInnerBound ≤ E*` by SHA achievability, subblock time sharing, and
     continuity of the concave, finite (`≤ D(P‖Q)`) function `E*` on `(0,∞)`.
5. **[sketch]** I found no gap in the converse parts I re-derived.
   - *Theorem 2.4.* The steps are: the telescoping (2.15)–(2.16) with
     `U_i = (M, Y^{i−1}, X^n_{i+1})`; the Markov chain `U_i − X_i − Y_i` under *both*
     hypotheses; the duality of Lemma 2.1, where the supremum over `Q̌_X` means no
     `Q_{V|X} = P_{V|X}` assumption is needed; and the rate step
     `nI(V;X|Y) = I(M;Xⁿ) − I(M;Yⁿ) ≤ nR + nF − D(P_{MYⁿ}‖Q_{MYⁿ})`.
   - *Lemma A.1.* This is the reduction to type-revealing encoders.
   - *Theorem 3.5(i).* Condition (3.8) gives `F(P,Q°) = 0` through the copy-lemma DPI
     (Lemma A.2).
   - *Sanity check.* Case (i) with `Q = P_X P_Y` (`ℓ_Q = 0`) gives
     `sup_{I(V;X|Y)≤R} min{I(V;Y), R − I(V;X) + I(V;Y)}`. This equals Ahlswede–Csiszár's
     `max_{I(V;X)≤R} I(V;Y)`, because the AC curve is concave with slope at most 1.
6. **[heuristic]** For binary laws, Lemma B.2's link from "`ℓ_Q` lies between 0 and `ℓ_P`" to
   (3.8) is plausible. The composite channel `P_{Y|Z}P_{Z|Y}` is reversible with stationary law
   `P_Y` and positive semidefinite. Composing `P_{XY}` with it keeps the marginals and moves the
   odds ratio monotonically from `ℓ_P` towards 0. I did not check the lemma's proof.

## Verification

- arXiv:2608.23465v3 PDF fetched 2026-11-28, text-extracted (49 pp.). Read: §1 (setup, Theorems
  1.1–1.10, the AI statement), §2.1–2.2 (Lemma 2.1, Theorems 2.2 and 2.4), §3.1–3.2
  (Theorems 3.3 and 3.5), §4 (Theorem 4.1), Appendix A.1–A.3 and B.2.
- The abstract page lists v1 (24 Aug), v2 (25 Aug) and v3 (19 Oct 2026). There is no comments
  field and no journal reference.
- WGW's AI statement says: "Many of the details in the proof of Theorem 4.1 were generated by AI
  and subsequently checked carefully and edited by the authors." I added this caution to the
  problem file.

## Changes made

In `problems/distributed-hypothesis-testing-exponent.md`, I added the AI-provenance caution and a
pointer to this file. The status is unchanged.

## Dead ends

None.

## References

- Z. Wen, A. Gohari, M. Wigger, arXiv:2608.23465v3 (19 Oct 2026): Theorems 1.1, 2.4, 3.3, 3.5,
  4.1; Lemmas 2.1, A.1, A.2; Appendix B.2.
- R. Ahlswede, I. Csiszár, IEEE TIT 32(4), 1986.
- Earlier attempt: `2026-11-28-claude-opus-5-5-binary-claim-survey.md`. Its conclusion is
  confirmed here.
