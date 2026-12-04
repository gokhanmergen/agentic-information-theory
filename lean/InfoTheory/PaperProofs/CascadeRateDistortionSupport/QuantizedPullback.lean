import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Pulling a finite cascade code back along source quantizers

The first encoder and the relay are composed with the two quantizers.
The reconstruction and message alphabets are unchanged. Minkowski's
inequality gives the exact normalized quadratic-distortion transfer.
-/

open MeasureTheory
open scoped BigOperators ENNReal

namespace InfoTheory.PaperProofs.CascadeRateDistortion

private theorem sqrt_integral_norm_sq_eq {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} {f : Ω → E} (hf : MemLp f 2 μ) :
    Real.sqrt (∫ a, ‖f a‖ ^ 2 ∂μ) = (eLpNorm f 2 μ).toReal := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num), ENNReal.toReal_ofReal]
  · rw [Real.sqrt_eq_rpow]
    have h : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
    simp_rw [h, show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, Real.rpow_natCast,
      one_div]
  · positivity

private theorem sqrt_integral_norm_sq_add_le {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} {f g : Ω → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Real.sqrt (∫ a, ‖f a + g a‖ ^ 2 ∂μ) ≤
      Real.sqrt (∫ a, ‖f a‖ ^ 2 ∂μ) + Real.sqrt (∫ a, ‖g a‖ ^ 2 ∂μ) := by
  change Real.sqrt (∫ a, ‖(f+g) a‖ ^ 2 ∂μ) ≤ _
  rw [sqrt_integral_norm_sq_eq (hf.add hg), sqrt_integral_norm_sq_eq hf,
    sqrt_integral_norm_sq_eq hg, ← ENNReal.toReal_add hf.eLpNorm_lt_top.ne hg.eLpNorm_lt_top.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf.eLpNorm_lt_top.ne, hg.eLpNorm_lt_top.ne⟩)
    (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2))

/-- A quantized reconstruction at distortion (D) has continuous squared
distortion at most ((\sqrt D+\eta)^2) at the same blocklength, where (eta^2)
is the mean squared source quantization error per coordinate. -/
theorem cascade_quadratic_pullback {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    (X Xq Xhat : Ω → EuclideanSpace ℝ (Fin n)) {D η : ℝ} (hη : 0 ≤ η)
    (hq : MemLp (fun z => Xq z - Xhat z) 2 μ)
    (hX : MemLp (fun z => X z - Xq z) 2 μ)
    (hcode : (∫ z, ‖Xq z - Xhat z‖ ^ 2 ∂μ) / n ≤ D)
    (hquant : (∫ z, ‖X z - Xq z‖ ^ 2 ∂μ) / n ≤ η ^ 2) :
    (∫ z, ‖X z - Xhat z‖ ^ 2 ∂μ) / n ≤ (Real.sqrt D + η) ^ 2 := by
  have hroot := sqrt_integral_norm_sq_add_le hq hX
  have hsum (z : Ω) : Xq z - Xhat z + (X z - Xq z) = X z - Xhat z := by abel
  simp only [hsum] at hroot
  have hn : 0 ≤ (n : ℝ)⁻¹ := by positivity
  have hm := mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg ((n : ℝ)⁻¹))
  rw [mul_add, ← Real.sqrt_mul hn, ← Real.sqrt_mul hn, ← Real.sqrt_mul hn] at hm
  simp only [← div_eq_inv_mul] at hm
  have hsum' := hm.trans (add_le_add (Real.sqrt_le_sqrt hcode) (Real.sqrt_le_sqrt hquant))
  rw [Real.sqrt_sq hη] at hsum'
  have hn' : 0 ≤ (∫ z, ‖X z - Xhat z‖ ^ 2 ∂μ) / n :=
    div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by positivity)
  rw [← Real.sq_sqrt hn']
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsum' _

/-- Pulling back the encoders along Borel quantizers produces a Borel code
with the same first-hop and second-hop message alphabets. -/
theorem cascade_quantized_encoders {X Y Xq Yq M₁ M₂ : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Xq] [MeasurableSpace Yq]
    [MeasurableSpace M₁] [MeasurableSpace M₂]
    (q₁ : X → Xq) (q₂ : Y → Yq) (enc₁ : Xq → M₁) (enc₂ : M₁ × Yq → M₂)
    (hq₁ : Measurable q₁) (hq₂ : Measurable q₂)
    (he₁ : Measurable enc₁) (he₂ : Measurable enc₂) :
    ∃ (f₁ : X → M₁) (f₂ : M₁ × Y → M₂),
      Measurable f₁ ∧ Measurable f₂ ∧
      (∀ x, f₁ x = enc₁ (q₁ x)) ∧ (∀ m y, f₂ (m,y) = enc₂ (m,q₂ y)) := by
  exact ⟨enc₁ ∘ q₁, fun z => enc₂ (z.1,q₂ z.2), he₁.comp hq₁,
    he₂.comp (measurable_fst.prodMk (hq₂.comp measurable_snd)), fun _ => rfl, fun _ _ => rfl⟩

end InfoTheory.PaperProofs.CascadeRateDistortion
