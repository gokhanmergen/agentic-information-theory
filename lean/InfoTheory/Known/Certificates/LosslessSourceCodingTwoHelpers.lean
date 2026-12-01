import InfoTheory.Problems.LosslessSourceCodingTwoHelpers
import InfoTheory.Known

/-!
# Certificate for `InfoTheory.Problems.LosslessSourceCodingTwoHelpers`

The frozen statement asks whether the weighted minimum achievable rate
`twoHelperWeightedMinRate P α₀ α₁ α₂ = inf_{(R₀, R₁, R₂)} (α₀ R₀ + α₁ R₁ + α₂ R₂)`
for lossless coding of `X` with two separate coded helpers `(Y₁, Y₂)` over a 3-DMS `P`
is algorithmically computable from rational weights `w` and positive integer weights `(α₀, α₁, α₂)`.

## Certified (about exactly these objects)
* `isTwoHelperAchievable_uncoded` — uncoded transmission of `X^n` with silent helpers achieves
  `(log₂ |X|, 0, 0)` with zero block error for every 3-DMS `P` (with nonempty `X`), so the
  `sInf` set is nonempty and contains `α₀ · log₂ |X|`.
* `twoHelperWeightedMinRate_nonneg`, `twoHelperWeightedMinRate_le` — for all `α₀, α₁, α₂ ≥ 0`,
  `0 ≤ twoHelperWeightedMinRate P α₀ α₁ α₂ ≤ α₀ · log₂ |X|`, certifying that the infimum is
  genuine (not a junk value of `Real.sInf`).
* `instance_bounds` — for every rational instance `source3OfWeights w hw` and positive integer
  weights `(α₀, α₁, α₂)` quantified in `Statement`, `0 ≤ r ≤ α₀ · log₂ kX`.
-/

open scoped BigOperators

namespace InfoTheory.Known.Certificates.LosslessSourceCodingTwoHelpers

open InfoTheory InfoTheory.Problems.LosslessSourceCodingTwoHelpers

variable {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [DecidableEq X]

/-- Uncoded bijective transmission of `X^n` with silent helpers achieves `(log₂ |X|, 0, 0)`
    with zero block error whenever `X` is nonempty. -/
theorem isTwoHelperAchievable_uncoded [Nonempty X] (P : ProbDist (X × Y₁ × Y₂)) :
    IsTwoHelperAchievable P (log2 (Fintype.card X : ℝ)) 0 0 := by
  have hcard1 : (1 : ℝ) ≤ (Fintype.card X : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := X)
  have hcardpos : (0 : ℝ) < (Fintype.card X : ℝ) := by linarith
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hR0nonneg : 0 ≤ log2 (Fintype.card X : ℝ) := by
    unfold log2
    exact div_nonneg (Real.log_nonneg hcard1) hlog2pos.le
  refine ⟨hR0nonneg, le_rfl, le_rfl, fun ε hε => ⟨0, fun n _ => ?_⟩⟩
  set M₀ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (log2 (Fintype.card X : ℝ) + ε))))
  set M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (0 + ε))))
  set M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (0 + ε))))
  have hcardn_le : (Fintype.card X) ^ n ≤ M₀ := by
    have hpow : (((Fintype.card X) ^ n : ℕ) : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) * (log2 (Fintype.card X : ℝ) + ε)) := by
      have h1 : (((Fintype.card X) ^ n : ℕ) : ℝ) =
          (2 : ℝ) ^ ((n : ℝ) * log2 (Fintype.card X : ℝ)) := by
        rw [Nat.cast_pow, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        unfold log2
        have hmul : Real.log 2 * ((n : ℝ) * (Real.log (Fintype.card X : ℝ) / Real.log 2)) =
            (n : ℝ) * Real.log (Fintype.card X : ℝ) := by
          field_simp [hlog2pos.ne']
        rw [hmul, mul_comm (n : ℝ), ← Real.rpow_def_of_pos hcardpos, Real.rpow_natCast]
      rw [h1]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    have hfloor : (Fintype.card X) ^ n ≤
        Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (log2 (Fintype.card X : ℝ) + ε))) :=
      Nat.le_floor hpow
    exact le_trans hfloor (le_max_right _ _)
  have hM1pos : 0 < M₁ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hM2pos : 0 < M₂ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hcard : Fintype.card (Fin n → X) = (Fintype.card X) ^ n := by simp
  let e : (Fin n → X) ≃ Fin ((Fintype.card X) ^ n) := Fintype.equivFinOfCardEq hcard
  let enc₀ : (Fin n → X) → Fin M₀ := fun x => ⟨(e x).1, lt_of_lt_of_le (e x).2 hcardn_le⟩
  let enc₁ : (Fin n → Y₁) → Fin M₁ := fun _ => ⟨0, hM1pos⟩
  let enc₂ : (Fin n → Y₂) → Fin M₂ := fun _ => ⟨0, hM2pos⟩
  let dec : Fin M₀ × Fin M₁ × Fin M₂ → Fin n → X := fun p =>
    if hk : p.1.1 < (Fintype.card X) ^ n
    then e.symm ⟨p.1.1, hk⟩
    else fun _ => Classical.arbitrary X
  refine ⟨enc₀, enc₁, enc₂, dec, ?_⟩
  have hinv : ∀ (x : Fin n → X) (a : Fin M₁) (b : Fin M₂), dec (enc₀ x, a, b) = x := by
    intro x a b
    have hk : (enc₀ x).1 < (Fintype.card X) ^ n := (e x).2
    simp [dec, enc₀, hk]
  have herr : twoHelperError P n M₀ M₁ M₂ enc₀ enc₁ enc₂ dec = 0 := by
    unfold twoHelperError
    refine Finset.sum_eq_zero fun s _ => ?_
    simp [hinv]
  rw [herr]
  exact hε.le

theorem twoHelperWeightedSet_nonempty [Nonempty X] (P : ProbDist (X × Y₁ × Y₂))
    (α₀ α₁ α₂ : ℝ) :
    ({ s : ℝ | ∃ R₀ R₁ R₂ : ℝ, α₀ * R₀ + α₁ * R₁ + α₂ * R₂ = s ∧
        IsTwoHelperAchievable P R₀ R₁ R₂ }).Nonempty :=
  ⟨α₀ * log2 (Fintype.card X : ℝ), log2 (Fintype.card X : ℝ), 0, 0, by ring,
    isTwoHelperAchievable_uncoded P⟩

theorem twoHelperWeightedSet_bddBelow (P : ProbDist (X × Y₁ × Y₂))
    {α₀ α₁ α₂ : ℝ} (hα0 : 0 ≤ α₀) (hα1 : 0 ≤ α₁) (hα2 : 0 ≤ α₂) :
    BddBelow { s : ℝ | ∃ R₀ R₁ R₂ : ℝ, α₀ * R₀ + α₁ * R₁ + α₂ * R₂ = s ∧
      IsTwoHelperAchievable P R₀ R₁ R₂ } := by
  refine ⟨0, fun s hs => ?_⟩
  rcases hs with ⟨R₀, R₁, R₂, rfl, h0, h1, h2, _⟩
  nlinarith

theorem twoHelperWeightedMinRate_nonneg [Nonempty X] (P : ProbDist (X × Y₁ × Y₂))
    {α₀ α₁ α₂ : ℝ} (hα0 : 0 ≤ α₀) (hα1 : 0 ≤ α₁) (hα2 : 0 ≤ α₂) :
    0 ≤ twoHelperWeightedMinRate P α₀ α₁ α₂ :=
  le_csInf (twoHelperWeightedSet_nonempty P α₀ α₁ α₂)
    fun _ ⟨_, _, _, hEq, h0, h1, h2, _⟩ => by nlinarith

theorem twoHelperWeightedMinRate_le [Nonempty X] (P : ProbDist (X × Y₁ × Y₂))
    {α₀ α₁ α₂ : ℝ} (hα0 : 0 ≤ α₀) (hα1 : 0 ≤ α₁) (hα2 : 0 ≤ α₂) :
    twoHelperWeightedMinRate P α₀ α₁ α₂ ≤ α₀ * log2 (Fintype.card X : ℝ) :=
  csInf_le (twoHelperWeightedSet_bddBelow P hα0 hα1 hα2)
    ⟨log2 (Fintype.card X : ℝ), 0, 0, by ring, isTwoHelperAchievable_uncoded P⟩

/-- Bounds for every rational 3-DMS instance and positive integer weights quantified in
    `Statement`. -/
theorem instance_bounds {kX kY₁ kY₂ : ℕ} (w : Fin kX → Fin kY₁ → Fin kY₂ → ℕ)
    (α₀ α₁ α₂ : ℕ)
    (hw : 0 < ∑ x : Fin kX, ∑ y₁ : Fin kY₁, ∑ y₂ : Fin kY₂, w x y₁ y₂)
    (hkX : 0 < kX) :
    0 ≤ twoHelperWeightedMinRate (source3OfWeights w hw) (α₀ : ℝ) (α₁ : ℝ) (α₂ : ℝ) ∧
      twoHelperWeightedMinRate (source3OfWeights w hw) (α₀ : ℝ) (α₁ : ℝ) (α₂ : ℝ) ≤
        (α₀ : ℝ) * log2 (kX : ℝ) := by
  have : Nonempty (Fin kX) := ⟨⟨0, hkX⟩⟩
  refine ⟨twoHelperWeightedMinRate_nonneg _ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _), ?_⟩
  simpa using twoHelperWeightedMinRate_le (source3OfWeights w hw)
    (Nat.cast_nonneg α₀) (Nat.cast_nonneg α₁) (Nat.cast_nonneg α₂)

end InfoTheory.Known.Certificates.LosslessSourceCodingTwoHelpers
