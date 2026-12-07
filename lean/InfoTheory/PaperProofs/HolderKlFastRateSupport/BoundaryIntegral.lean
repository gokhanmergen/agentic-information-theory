import InfoTheory.PaperProofs.HolderKlFastRateSupport.CellCover
import InfoTheory.PaperProofs.HolderKlRadiusEnvelope
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! # Integrating powers of the boundary distance on the one-dimensional cube

For `p > -1`, the function `x ↦ min(x, 1-x)^p` is integrable on the
one-dimensional unit cube and its integral is at most `2/(p+1)`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.HolderKlFastRate

open InfoTheory.PaperProofs.HolderKlLogFreeRisk InfoTheory.PaperProofs.HolderKlRadiusThreshold

/-- Integrability on `[0,1]` transfers to the one-dimensional cube. -/
theorem integrable_unitCube_one {F : ℝ → ℝ} (hF : IntegrableOn F (Icc 0 1)) :
    Integrable (fun x : UnitCube 1 => F (x.1 0)) (cubeMeasure 1) := by
  have hpre : cube 1 = (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Icc 0 1 :=
    lineEquiv_preimage_Icc.symm
  have h1 : IntegrableOn (fun y : Ambient 1 => F (y 0)) (cube 1) := by
    rw [hpre]
    exact ((volume_preserving_funUnique (Fin 1) ℝ).integrableOn_comp_preimage
      (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding).2 hF
  exact (integrableOn_iff_comap_subtypeVal (measurableSet_cube 1)).1 h1

theorem boundaryDist_eq (x : UnitCube 1) : boundaryDist x = min (x.1 0) (1 - x.1 0) := rfl

theorem boundaryDist_nonneg (x : UnitCube 1) : 0 ≤ boundaryDist x :=
  le_min (unitCube_coord_mem x).1 (by linarith [(unitCube_coord_mem x).2])

theorem min_rpow_le_add {t p : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (min t (1 - t))^p ≤ t^p + (1 - t)^p := by
  have h1 : 0 ≤ t^p := Real.rpow_nonneg ht.1 _
  have h2 : 0 ≤ (1 - t)^p := Real.rpow_nonneg (by linarith [ht.2]) _
  rcases min_choice t (1 - t) with h | h <;> rw [h] <;> linarith

theorem intervalIntegrable_one_sub_rpow {p : ℝ} (hp : -1 < p) :
    IntervalIntegrable (fun t : ℝ => (1 - t)^p) volume 0 1 := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hp).comp_sub_left 1
  simp only [sub_zero, sub_self] at h
  exact h.symm

/-- **Integral of a power of the boundary distance.** -/
theorem boundaryDist_rpow_integral {p : ℝ} (hp : -1 < p) :
    Integrable (fun x : UnitCube 1 => boundaryDist x ^ p) (cubeMeasure 1) ∧
      (∫ x, boundaryDist x ^ p ∂cubeMeasure 1) ≤ 2 / (p+1) := by
  have hp1 : 0 < p + 1 := by linarith
  have hI1 := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hp
  have hI2 := intervalIntegrable_one_sub_rpow hp
  have hsum : IntervalIntegrable (fun t : ℝ => t^p + (1 - t)^p) volume 0 1 := hI1.add hI2
  have hmeas : Measurable fun t : ℝ => (min t (1 - t))^p :=
    (measurable_id.min (measurable_const.sub measurable_id)).pow_const p
  have hint : IntegrableOn (fun t : ℝ => (min t (1 - t))^p) (Icc 0 1) := by
    have hs := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1 hsum
    refine hs.mono' hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (le_min ht.1 (by linarith [ht.2])) _)]
    exact min_rpow_le_add ht
  refine ⟨integrable_unitCube_one hint, ?_⟩
  have he : (∫ x, boundaryDist x ^ p ∂cubeMeasure 1) = ∫ t in (0 : ℝ)..1, (min t (1 - t))^p :=
    integral_unitCube_one (fun t => (min t (1 - t))^p)
  rw [he]
  have hmono : (∫ t in (0 : ℝ)..1, (min t (1 - t))^p) ≤ ∫ t in (0 : ℝ)..1, (t^p + (1 - t)^p) :=
    intervalIntegral.integral_mono_on zero_le_one
      ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2 hint) hsum
      (fun t ht => min_rpow_le_add ht)
  have h1 : (∫ t in (0 : ℝ)..1, t^p) = 1/(p+1) := by
    rw [integral_rpow (Or.inl hp)]
    simp [Real.zero_rpow hp1.ne']
  have h2 : (∫ t in (0 : ℝ)..1, (1 - t)^p) = 1/(p+1) := by
    rw [intervalIntegral.integral_comp_sub_left (fun t => t^p) 1]
    simp only [sub_self, sub_zero]
    exact h1
  rw [intervalIntegral.integral_add hI1 hI2, h1, h2] at hmono
  have h22 : 1 / (p + 1) + 1 / (p + 1) = 2 / (p+1) := by ring
  linarith

run_cmd do
  for result in #[``integrable_unitCube_one, ``boundaryDist_rpow_integral] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.HolderKlFastRate
