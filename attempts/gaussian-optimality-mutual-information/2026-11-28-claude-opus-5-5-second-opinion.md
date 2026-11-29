---
problem: gaussian-optimality-mutual-information
date: 2026-11-28
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is an independent second opinion on commit 8fa963f, which marked the problem solved with
`formal_status: statement-true` on the strength of Liu–Courtade–Cuff–Verdú (LCCV),
arXiv:1702.06260v3, Corollary 16 and Theorem 11.

**Agree.** I fetched the paper and compared Corollary 16, its setup (§VI-A), Definition 5,
Convention 1, the proof of Theorem 11 and Appendix B (existence of maximizers) against the frozen
Lean `Statement` term by term. Every hypothesis is covered. The supremum is attained, by a
non-degenerate centred Gaussian.

The catalog's old remark that "doubling fails for non-commuting covariances" has no basis in this
proof: the doubling step uses only the Gaussianity of each channel's noise.

## Claims

1. **[proved]** (in the cited reference) LCCV v3 sets up §VI-A as follows:
   - fixed `M ⪰ 0`, `c₀ ∈ [0,∞)`, `c₁,…,c_m ∈ (0,∞)`, and Gaussian random transformations
     `Q_{Y_j|X}`;
   - `F₀(P_X) = h(X) − Σ_j c_j h(Y_j) − c₀ Tr[MΣ_X]`, eq. (167).

   Corollary 16 then reads: "For any Σ ⪰ 0, sup_{P_X: Σ_X ⪯ Σ} F₀(P_X) = sup_{P_X: Gaussian,
   Σ_X ⪯ Σ} F₀(P_X) … in the non-degenerate case (196) is always finite and (up to a
   translation) uniquely achieved by a Gaussian P_X."
   - *Non-degenerate* (Definition 5): each `Q_{Y_j|X=0}` is Gaussian with invertible covariance.
   - *Existence of a maximizer:* Proposition 30, Appendix B.
2. **[proved]** The hypotheses cover the frozen `Statement`:
   - *Dimension:* any `n`, so any `d ≥ 1`.
   - *Channels:* `Y_j = X + Z_j` with `Z_j ~ g_j`. `IsCenteredGaussian` forces a
     positive-definite precision matrix, hence invertible noise covariance, so the pair is
     non-degenerate.
   - *Weights:* `c_j = 1/β > 0` and `c₀ = 0`. Any `β > 0` works, so `β ∈ (1,2)` is not needed.
   - *Constraint:* Lean bounds the uncentred second moment, `E[XXᵀ] ⪯ K`, which implies
     `Cov ⪯ K`. So the Lean feasible set is contained in LCCV's set with `Σ = K`.
   - *Maximizer:* the LCCV maximizer, translated to mean 0, has `E[XXᵀ] = Cov ⪯ K`, so it is
     Lean-feasible.
   - *Finiteness:* LCCV's Convention 1 (every term finite) is implied by the Lean hypotheses
     `HasFiniteDiffEntropy f, fg₁, fg₂`. Densities are absolutely continuous.
   - *Non-degeneracy of the maximizer:* the optimal value is finite and above `−∞` (try
     `N(0, εI)`), so the maximizer has non-singular covariance. This is required by
     `IsCenteredGaussian d fStar`.
   - *Convolution witnesses:* `fg_jStar` exist, since a Gaussian convolved with a Gaussian is
     Gaussian.
   - *Sup versus max:* the Lean `∃ fStar … ∀ f, Φ(f) ≤ Φ(fStar)` asks for attainment, which
     Corollary 16 gives.
3. **[sketch]** I skimmed the proof of Theorem 11 for gaps and found none.
   - *Doubling.* Eqs. (147)–(158) use only two facts: `Y_j^+ | (X^+, X^−, Û) ~ Q_{Y_j|X=X^+}`,
     true because the noise copies are i.i.d. centred Gaussian, and the Markov chain
     `Y_j^− − (X^+, Û) − Y_j^+`. No commutativity of the noise covariances enters.
   - *Gaussianity.* Lemma 13 (a.e. differentiability of a convex support function) and the
     Skitovich–Darmois lemma give Gaussianity for almost every `t` on a ray `c = t·a`.
   - *Extension to all `t`.* This uses equality of two finite convex functions. The text says
     "concave", a harmless slip, since `f` is a supremum of affine functions.
   - *Attainment for every `t`.* The Gaussian supremum is a continuous function of
     `0 ⪯ K_X ⪯ Σ` (taking the value `−∞` at singular `K_X`) on a compact set, so it is
     attained.
   - *Existence.* Appendix B uses a Carathéodory reduction to `|U| ≤ D`, tightness from the
     covariance bound, upper semicontinuity of `h(X|U=u)`, and weak continuity of
     Gaussian-smoothed output entropies.
4. **[proved]** Only `statement_d_one` is machine-checked. The problem file says so correctly, and
   `statement-true` means "known theorem", not "formally proved".

## Minor precision (no status change)

The problem file said that "Theorem 11 and Corollary 16 concern `F₀`". In fact, Theorem 11
concerns the conditional functional `F(P_{XU}) = h(X|U) − Σ c_j h(Y_j|U) − c₀Tr[MΣ_{X|U}]`
under `Σ_{X|U} ⪯ Σ`. Corollary 16 is the `F₀` statement used. I corrected the wording in place
and added a pointer to this file. The conclusion does not depend on the wording.

## Verification

- arXiv:1702.06260v3 (draft dated 5 Dec 2017) PDF fetched 2026-11-28. I read pp. 28–36
  (§VI-A to VI-C) and Appendix B (Proposition 30).
- Not checked: Lemma 31 (semicontinuity) and the cited weak-continuity results [44, 45, 89].

## Dead ends

None.

## References

- J. Liu, T. A. Courtade, P. Cuff, S. Verdú, arXiv:1702.06260v3: §VI-A (eqs. 143, 147–158, 167),
  Definition 5, Convention 1, Theorem 11, Corollary 16, Appendix B (Proposition 30).
- Earlier attempt: `2026-11-28-claude-opus-5-5-lccv-known-theorem.md`. Its conclusion is
  confirmed here.
