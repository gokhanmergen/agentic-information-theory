import InfoTheory.PaperProofs.MutualInformationSharpContinuitySupport.Dichotomy

/-! The cubic for the binary mutual-information optimizing family, and its feasible root. -/

open InfoTheory InfoTheory.Bridge InfoTheory.PaperProofs.MutualInformationSharpContinuity

namespace InfoTheory.PaperProofs.BinaryMiExactModuli

/-- The polynomial giving the stationary point of the binary MI objective. -/
noncomputable def binaryMiCubic (t b : ℝ) : ℝ := b ^ 3 + (t - 1) * b ^ 2 - t * b + t / 2

theorem binaryMiCubic_strictAnti {t : ℝ} (ht : 0 ≤ t) :
    StrictAntiOn (binaryMiCubic t) (Set.Icc 0 (1 / 2)) := by
  intro a ha b hb hab
  have ha0 := ha.1
  have hb0 : 0 < b := lt_of_le_of_lt ha0 hab
  have ha2 : a * a ≤ a * (1 / 2) := mul_le_mul_of_nonneg_left ha.2 ha0
  have hb2 : b * b ≤ b * (1 / 2) := mul_le_mul_of_nonneg_left hb.2 hb0.le
  have hab2 : a * b ≤ a * (1 / 2) := mul_le_mul_of_nonneg_left hb.2 ha0
  have ht' : 0 ≤ t * (1 - a - b) := mul_nonneg ht (by linarith [ha.2, hb.2])
  have h : b * b + a * b + a * a - a - b - t * (1 - a - b) < 0 := by linarith
  have heq : binaryMiCubic t b - binaryMiCubic t a =
      (b - a) * (b * b + a * b + a * a - a - b - t * (1 - a - b)) := by
    unfold binaryMiCubic
    ring
  apply sub_neg.mp
  rw [heq]
  exact mul_neg_of_pos_of_neg (sub_pos.mpr hab) h

private lemma cubic_at_upper {ε : ℝ} (hε : 0 < ε) (hε' : ε < Real.sqrt 2 - 1) :
    binaryMiCubic (ε / 2) (1 / 2 - ε / 2) < 0 := by
  have hr : (1 + ε) ^ 2 < 2 := by
    have hle : 1 + ε < Real.sqrt 2 := by linarith
    have h := mul_lt_mul_of_pos_left hle (show 0 < 1 + ε by linarith)
    have h' := mul_le_mul_of_nonneg_right hle.le (Real.sqrt_nonneg 2)
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  unfold binaryMiCubic
  have h : (1 / 2 - ε / 2) ^ 3 + (ε / 2 - 1) * (1 / 2 - ε / 2) ^ 2 -
      ε / 2 * (1 / 2 - ε / 2) + ε / 2 / 2 = ((1 + ε) ^ 2 - 2) / 8 := by ring
  rw [h]
  linarith

private lemma cubic_at_lower {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    0 < binaryMiCubic (ε / 2) (ε / 2) := by
  have h : binaryMiCubic (ε / 2) (ε / 2) = ε / 4 * (1 - ε) ^ 2 := by
    unfold binaryMiCubic
    ring
  rw [h]
  exact mul_pos (by positivity) (pow_pos (by linarith) _)

/-- Below saturation the unique root in the half interval is strictly inside the
feasibility interval for the attaining family. -/
theorem binary_mi_cubic_root {ε : ℝ} (hε : 0 < ε) (hε' : ε < Real.sqrt 2 - 1) :
    (∃! b : ℝ, b ∈ Set.Icc 0 (1 / 2) ∧ binaryMiCubic (ε / 2) b = 0) ∧
    ∃ b : ℝ, b ∈ Set.Ioo (ε / 2) (1 / 2 - ε / 2) ∧ binaryMiCubic (ε / 2) b = 0 := by
  have hεhalf : ε < 1 / 2 := by
    have hs : Real.sqrt 2 < (3 / 2 : ℝ) :=
      (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3 / 2)).mpr (by norm_num)
    linarith
  have hcont : Continuous (binaryMiCubic (ε / 2)) := by unfold binaryMiCubic; fun_prop
  obtain ⟨b, hb, hb0⟩ := intermediate_value_Icc' (f := binaryMiCubic (ε / 2))
    (show ε / 2 ≤ 1 / 2 - ε / 2 by linarith) hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨(cubic_at_upper hε hε').le,
      (cubic_at_lower hε (by linarith)).le⟩)
  have hlo : ε / 2 < b := by
    refine lt_of_le_of_ne hb.1 fun heq => ?_
    exact (cubic_at_lower hε (by linarith)).ne' (heq.symm ▸ hb0)
  have hhi : b < 1 / 2 - ε / 2 := by
    refine lt_of_le_of_ne hb.2 fun heq => ?_
    exact (cubic_at_upper hε hε').ne (heq ▸ hb0)
  have hbmem : b ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
  refine ⟨⟨b, ⟨hbmem, hb0⟩, ?_⟩, ⟨b, ⟨hlo, hhi⟩, hb0⟩⟩
  intro x hx
  exact (binaryMiCubic_strictAnti (show 0 ≤ ε / 2 by positivity)).injOn hx.1 hbmem
    (hx.2.trans hb0.symm)

end InfoTheory.PaperProofs.BinaryMiExactModuli
