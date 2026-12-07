import InfoTheory.Problems.GaussianMacFeedbackLinearOptimality
import Mathlib.Tactic

/-! Restriction of the finite message set and its cost in average error and power. -/

open MeasureTheory
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.GaussianMacFeedbackCorner

open InfoTheory InfoTheory.Problems.GaussianMacFeedbackLinearOptimality

noncomputable section

private def liftTuple {M L : Fin 3 → ℕ} (hML : ∀ j, M j ≤ L j) :
    ((j : Fin 3) → Fin (M j)) ↪ ((j : Fin 3) → Fin (L j)) where
  toFun m j := Fin.castLE (hML j) (m j)
  inj' _ _ h := funext fun j => Fin.ext (congrArg (fun m => (m j).val) h)

private def truncateOutput {M L : ℕ} (hM : 0 < M) (x : Fin L) : Fin M :=
  if hx : x.val < M then ⟨x.val,hx⟩ else ⟨0,hM⟩

private def restrictMessages {n : ℕ} {M L : Fin 3 → ℕ} (C : MacFeedbackCode 3 n L)
    (hML : ∀ j, M j ≤ L j) (hM : ∀ j, 0 < M j) : MacFeedbackCode 3 n M where
  enc j i m := C.enc j i (Fin.castLE (hML j) m)
  causal j i m := C.causal j i (Fin.castLE (hML j) m)
  measurable_enc j i m := C.measurable_enc j i (Fin.castLE (hML j) m)
  dec j := truncateOutput (hM j) ∘ C.dec j
  measurable_dec j := (measurable_of_countable _).comp (C.measurable_dec j)

private theorem restrictMessages_linear {n : ℕ} {M L : Fin 3 → ℕ}
    (C : MacFeedbackCode 3 n L) (hC : C.IsLinear)
    (hML : ∀ j, M j ≤ L j) (hM : ∀ j, 0 < M j) :
    (restrictMessages C hML hM).IsLinear := by
  obtain ⟨w,B,hB,hw⟩ := hC
  exact ⟨fun j m => w j (Fin.castLE (hML j) m),B,hB,fun j i m y => hw j i _ y⟩

private theorem restrictMessages_error {n : ℕ} {M L : Fin 3 → ℕ}
    (C : MacFeedbackCode 3 n L) (hML : ∀ j, M j ≤ L j) (hM : ∀ j, 0 < M j)
    (N : ℝ) (m : (j : Fin 3) → Fin (M j)) :
    (restrictMessages C hML hM).errorProb N m ≤ C.errorProb N (liftTuple hML m) := by
  apply measure_mono
  intro z hz
  by_contra h
  obtain ⟨j,hj⟩ := hz
  have he : C.dec j (C.output (liftTuple hML m) z) = Fin.castLE (hML j) (m j) :=
    by_contra fun he => h ⟨j,he⟩
  have hout : (restrictMessages C hML hM).output m z = C.output (liftTuple hML m) z := rfl
  apply hj
  change truncateOutput (hM j) (C.dec j ((restrictMessages C hML hM).output m z)) = m j
  rw [hout,he]
  simp [truncateOutput, (m j).isLt]

private theorem average_restrict_le {M L : Fin 3 → ℕ}
    (hML : ∀ j, M j ≤ L j) (hM : ∀ j, 0 < M j)
    (f : ((j : Fin 3) → Fin (L j)) → ℝ≥0∞) :
    ((∏ j, M j : ℕ) : ℝ≥0∞)⁻¹ * (∑ m, f (liftTuple hML m)) ≤
      (((∏ j, L j : ℕ) : ℝ≥0∞) / ((∏ j, M j : ℕ) : ℝ≥0∞)) *
        (((∏ j, L j : ℕ) : ℝ≥0∞)⁻¹ * ∑ m, f m) := by
  have hL : (0 : ℝ≥0∞) < ((∏ j, L j : ℕ) : ℝ≥0∞) := by
    exact_mod_cast Finset.prod_pos (fun j _ => (hM j).trans_le (hML j))
  rw [ENNReal.div_eq_inv_mul, mul_assoc, ← mul_assoc
    (((∏ j, L j : ℕ) : ℝ≥0∞)) _, ENNReal.mul_inv_cancel hL.ne' (ENNReal.natCast_ne_top _), one_mul]
  apply mul_le_mul_right
  rw [← Finset.sum_map]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private theorem restricted_ratio_le {M L : Fin 3 → ℕ} (hM : ∀ j, 0 < M j)
    (hother : ∀ j, j ≠ 0 → L j = M j) {e : ℝ}
    (hratio : (L 0 : ℝ) ≤ e*(M 0 : ℝ)) :
    (((∏ j, L j : ℕ) : ℝ≥0∞) / ((∏ j, M j : ℕ) : ℝ≥0∞)) ≤ ENNReal.ofReal e := by
  have hm : (0 : ℝ) < (∏ j, M j : ℕ) := by exact_mod_cast Finset.prod_pos (fun j _ => hM j)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos hm]
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_iff₀ hm).2
  simp only [Fin.prod_univ_three, hother 1 (by decide), hother 2 (by decide),
    Nat.cast_mul]
  calc
    _ ≤ (e*(M 0 : ℝ))*(M 1 : ℝ)*(M 2 : ℝ) := by gcongr
    _ = _ := by ring

/-- Restrict the first user's message set without changing the feedback coefficients.
All three average energies and the average error inflate by at most the ratio of
the original and retained message counts. -/
theorem truncate_first_user {n : ℕ} {M L : Fin 3 → ℕ} (C : MacFeedbackCode 3 n L)
    (hC : C.IsLinear) (hM : ∀ j, 0 < M j) (hML : ∀ j, M j ≤ L j)
    (hother : ∀ j, j ≠ 0 → L j = M j) {e : ℝ}
    (hratio : (L 0 : ℝ) ≤ e*(M 0 : ℝ)) (N : ℝ) :
    ∃ D : MacFeedbackCode 3 n M, D.IsLinear ∧
      (∀ j, D.expectedEnergy N j ≤ ENNReal.ofReal e * C.expectedEnergy N j) ∧
      D.avgErrorProb N ≤ ENNReal.ofReal e * C.avgErrorProb N := by
  let D := restrictMessages C hML hM
  have hr := restricted_ratio_le hM hother hratio
  refine ⟨D,restrictMessages_linear C hC hML hM,?_,?_⟩
  · intro j
    let f (m : (j : Fin 3) → Fin (L j)) : ℝ≥0∞ :=
      ∫⁻ z, ENNReal.ofReal (∑ i, (C.input j m z i)^2) ∂awgnNoise n N
    change ((∏ j, M j : ℕ) : ℝ≥0∞)⁻¹ * (∑ m, f (liftTuple hML m)) ≤
      ENNReal.ofReal e * (((∏ j, L j : ℕ) : ℝ≥0∞)⁻¹ * ∑ m, f m)
    exact (average_restrict_le hML hM f).trans (mul_le_mul_left hr _)
  · unfold MacFeedbackCode.avgErrorProb
    have herr := Finset.sum_le_sum (s := Finset.univ)
      (fun m _ => restrictMessages_error C hML hM N m)
    exact (mul_le_mul_right herr _).trans
      ((average_restrict_le hML hM _).trans (mul_le_mul_left hr _))

end

end InfoTheory.PaperProofs.GaussianMacFeedbackCorner
