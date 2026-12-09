import Mathlib

/-!
# Algebraic obstruction lemmas for the index coding broadcast rate

Elementary real-analysis lemmas behind the attempt
`attempts/index-coding-single-letter/2026-12-08-claude-opus-5-5-no-semialgebraic-characterization.md`.

* `sign_eventually_const` / `singleton_root`: a point defined by a Boolean combination of sign
  conditions on finitely many real polynomials is a root of one of them.  With Tarski quantifier
  elimination this shows that a real defined by a first-order formula over `(ℝ,+,·,<)` is
  algebraic, with an annihilating polynomial computable from the formula.
* `finite_root_gap`: a finite set of candidate values above `K` has a positive gap above `K`.
* `rat_gap`: a rational `x ≥ K` (integer `K`) with denominator at most `Q` is either `K` or at
  least `K + 1/Q`.

The computability-theoretic part of the argument is not formalized.
-/

namespace InfoTheory.PaperProofs.IndexCodingAlgebraicObstruction

open Polynomial Filter Topology

/-- If no polynomial in `ps` vanishes at `x`, all their signs are locally constant near `x`. -/
theorem sign_eventually_const (ps : Finset (Polynomial ℝ)) (x : ℝ)
    (hx : ∀ p ∈ ps, p.eval x ≠ 0) :
    ∀ᶠ y in 𝓝 x, ∀ p ∈ ps, SignType.sign (p.eval y) = SignType.sign (p.eval x) := by
  rw [Filter.eventually_all_finset]
  intro p hp
  have hc : Tendsto (fun y => p.eval y) (𝓝 x) (𝓝 (p.eval x)) :=
    (Polynomial.continuous p).tendsto x
  rcases lt_or_gt_of_ne (hx p hp) with hneg | hpos
  · filter_upwards [hc.eventually_lt_const hneg] with y hy
    rw [sign_neg hy, sign_neg hneg]
  · filter_upwards [hc.eventually_const_lt hpos] with y hy
    rw [sign_pos hy, sign_pos hpos]

/-- A singleton cut out by sign conditions on finitely many real polynomials consists of a root
of one of them. -/
theorem singleton_root (ps : Finset (Polynomial ℝ)) (S : Set ℝ) (x : ℝ)
    (hinv : ∀ y z : ℝ, (∀ p ∈ ps, SignType.sign (p.eval y) = SignType.sign (p.eval z)) →
      (y ∈ S ↔ z ∈ S))
    (hS : S = {x}) : ∃ p ∈ ps, p.eval x = 0 := by
  by_contra hcon
  push Not at hcon
  have hev := sign_eventually_const ps x hcon
  rcases Metric.eventually_nhds_iff.mp hev with ⟨ε, hε, hball⟩
  have hy : dist (x + ε / 2) x < ε := by
    rw [Real.dist_eq]
    have : x + ε / 2 - x = ε / 2 := by ring
    rw [this, abs_of_pos (by linarith)]
    linarith
  have hmem : x + ε / 2 ∈ S := (hinv _ _ (hball hy)).mpr (by rw [hS]; rfl)
  rw [hS, Set.mem_singleton_iff] at hmem
  linarith

/-- A finite candidate set has a positive gap above any threshold `K`. -/
theorem finite_root_gap (R : Finset ℝ) (K : ℝ) :
    ∃ δ > 0, ∀ r ∈ R, K < r → K + δ ≤ r := by
  classical
  by_cases h : (R.filter (fun r => K < r)).Nonempty
  · obtain ⟨m, hm, hmin⟩ := (R.filter (fun r => K < r)).exists_min_image id h
    have hKm : K < m := (Finset.mem_filter.mp hm).2
    refine ⟨m - K, by linarith, ?_⟩
    intro r hr hKr
    have := hmin r (Finset.mem_filter.mpr ⟨hr, hKr⟩)
    simp only [id] at this
    linarith
  · refine ⟨1, one_pos, ?_⟩
    intro r hr hKr
    exact absurd ⟨r, Finset.mem_filter.mpr ⟨hr, hKr⟩⟩ h

/-- If `β` lies in a finite candidate set, `β ≥ K` and `β < K + δ` for the gap `δ`,
then `β = K`. -/
theorem eq_of_lt_gap (R : Finset ℝ) (K β δ : ℝ) (hβ : β ∈ R) (hK : K ≤ β)
    (hgap : ∀ r ∈ R, K < r → K + δ ≤ r) (hlt : β < K + δ) : β = K := by
  rcases eq_or_lt_of_le hK with h | h
  · exact h.symm
  · exact absurd (hgap β hβ h) (not_le.mpr hlt)

/-- Denominator gap: a rational `x = p/q ≥ K` with `0 < q ≤ Q` and integer `K` is either `K`
or at least `K + 1/Q`. -/
theorem rat_gap (K p : ℤ) (q Q : ℕ) (hq : 0 < q) (hqQ : q ≤ Q)
    (hK : (K : ℝ) ≤ (p : ℝ) / q) :
    (p : ℝ) / q = K ∨ (K : ℝ) + 1 / Q ≤ (p : ℝ) / q := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hQR : (0 : ℝ) < Q := by exact_mod_cast lt_of_lt_of_le hq hqQ
  have hqQR : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
  have hnum : (K : ℝ) * q ≤ p := by
    rw [le_div_iff₀ hqR] at hK; linarith
  have hnumZ : K * (q : ℤ) ≤ p := by exact_mod_cast hnum
  rcases eq_or_lt_of_le hnumZ with h | h
  · left
    have h' : (p : ℝ) = K * q := by exact_mod_cast h.symm
    rw [h', mul_div_assoc, div_self (ne_of_gt hqR), mul_one]
  · right
    have h1 : K * (q : ℤ) + 1 ≤ p := h
    have h1R : (K : ℝ) * q + 1 ≤ p := by exact_mod_cast h1
    have hinv : 1 / (Q : ℝ) ≤ 1 / q := one_div_le_one_div_of_le hqR hqQR
    have : (K : ℝ) + 1 / q ≤ (p : ℝ) / q := by
      rw [le_div_iff₀ hqR, add_mul, one_div, inv_mul_cancel₀ (ne_of_gt hqR)]
      linarith
    linarith

run_cmd do
  for result in #[``sign_eventually_const, ``singleton_root, ``finite_root_gap,
      ``eq_of_lt_gap, ``rat_gap] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.IndexCodingAlgebraicObstruction
