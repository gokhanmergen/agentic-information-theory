import InfoTheory.Bridge.MrsGerber
import InfoTheory.PaperProofs.CeoSymmetricExactRegionSupport.SingleLetter

namespace InfoTheory.PaperProofs.CeoSymmetricExactRegion

open Real Set

noncomputable section

theorem binaryEntropy_concave :
    ConcaveOn ℝ (Icc 0 1) binaryEntropy := by
  have hlog : 0 ≤ (log 2)⁻¹ := inv_nonneg.mpr (Real.log_nonneg one_le_two)
  have h := Real.strictConcave_binEntropy.concaveOn.smul hlog
  refine h.congr ?_
  intro d hd
  rw [Known.binaryEntropy_eq_binEntropy hd.1 hd.2]
  simp only [smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem distortionCost_convexOn {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1 / 2) :
    ConvexOn ℝ (Icc p 1) (distortionCost p) := by
  let ρ := 1 - 2 * p
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  have hρ₁ : ρ ≤ 1 := by dsimp [ρ]; linarith
  let f : ℝ → ℝ := fun d => max (1 - 2 * d) 0 / ρ
  have hf : ConvexOn ℝ (Icc p 1) f := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro x hx y hy a b ha hb hab
    simp only [smul_eq_mul, f]
    apply (div_le_iff₀ hρ).mpr
    have hr : (a * (max (1 - 2 * x) 0 / ρ) + b * (max (1 - 2 * y) 0 / ρ)) * ρ =
        a * max (1 - 2 * x) 0 + b * max (1 - 2 * y) 0 := by field_simp
    rw [hr]
    apply max_le
    · have hax := mul_le_mul_of_nonneg_left (le_max_left (1 - 2 * x) (0 : ℝ)) ha
      have hby := mul_le_mul_of_nonneg_left (le_max_left (1 - 2 * y) (0 : ℝ)) hb
      linarith only [hab, hax, hby]
    · exact add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))
  have hsubset : f '' Icc p 1 ⊆ Icc 0 1 := by
    rintro _ ⟨d, hd, rfl⟩
    refine ⟨div_nonneg (le_max_right _ _) hρ.le, (div_le_one hρ).mpr ?_⟩
    exact max_le (by dsimp [ρ]; linarith only [hd.1]) hρ.le
  refine ⟨hf.1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hx' := hsubset (mem_image_of_mem f hx)
  have hy' := hsubset (mem_image_of_mem f hy)
  have ha' := hsubset (mem_image_of_mem f (hf.1 hx hy ha hb hab))
  have hb' := (convex_Icc (0 : ℝ) 1) hx' hy' ha hb hab
  exact ((biasCost_monotoneOn hρ.le hρ₁) ha' hb' (hf.2 hx hy ha hb hab)).trans
    ((biasCost_convexOn hρ.le hρ₁).2 hx' hy' ha hb hab)

theorem singleAgentRate_eq_entropy_deficit {p D : ℝ} (hp : p < 1 / 2) :
    singleAgentRate p D = psi ((1 - 2 * D) / (1 - 2 * p)) := by
  have hρ : 1 - 2 * p ≠ 0 := by linarith
  unfold singleAgentRate psi
  rw [Known.binaryEntropy_symm ((D - p) / (1 - 2 * p))]
  have h : 1 - (D - p) / (1 - 2 * p) = (1 + (1 - 2 * D) / (1 - 2 * p)) / 2 := by
    generalize hr : 1 - 2 * p = r at hρ ⊢
    field_simp [hρ]
    linarith only [hr]
  rw [h]

theorem distortionCost_cancel {p D : ℝ} (hp : p < 1 / 2) (hD : D ≤ 1 / 2) :
    1 - binaryEntropy D + distortionCost p D = singleAgentRate p D := by
  have hρ : 1 - 2 * p ≠ 0 := by linarith
  rw [singleAgentRate_eq_entropy_deficit hp]
  unfold distortionCost biasCost
  rw [max_eq_left (by linarith : 0 ≤ 1 - 2 * D), mul_div_cancel₀ _ hρ]
  have ha : psi (1 - 2 * D) = 1 - binaryEntropy D := by
    unfold psi
    rw [show (1 + (1 - 2 * D)) / 2 = 1 - D by ring, ← Known.binaryEntropy_symm D]
  rw [ha]
  ring

theorem singleAgentRate_antitoneOn {p : ℝ} (hp : p < 1 / 2) :
    AntitoneOn (singleAgentRate p) (Icc p (1 / 2)) := by
  have hρ : 0 < 1 - 2 * p := by linarith
  intro a ha b hb hab
  have hm (d : ℝ) (hd : d ∈ Icc p (1 / 2)) : (d - p) / (1 - 2 * p) ∈ Icc (0 : ℝ) (1 / 2) :=
    ⟨div_nonneg (sub_nonneg.mpr hd.1) hρ.le, (div_le_iff₀ hρ).mpr (by linarith only [hd.2])⟩
  exact sub_le_sub_left (Bridge.binaryEntropy_strictMonoOn.monotoneOn (hm a ha) (hm b hb)
    (div_le_div_of_nonneg_right (sub_le_sub_right hab _) hρ.le)) _

theorem singleAgentRate_continuousOn {p : ℝ} (hp : p < 1 / 2) :
    ContinuousOn (singleAgentRate p) (Icc p (1 / 2)) := by
  have hρ : 0 < 1 - 2 * p := by linarith
  unfold singleAgentRate
  refine continuousOn_const.sub (Bridge.binaryEntropy_continuousOn.comp (by fun_prop) ?_)
  intro d hd
  exact ⟨div_nonneg (sub_nonneg.mpr hd.1) hρ.le, (div_le_iff₀ hρ).mpr (by linarith only [hp, hd.2])⟩

end

end InfoTheory.PaperProofs.CeoSymmetricExactRegion
