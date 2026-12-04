import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianOperationalConverse
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianElementaryObservation

/-!
# Gaussian elementary converse without EPI

The first rate inequality and strict distortion slack are proved
independently of the sharpened entropy-power bound.
-/

open MeasureTheory MeasureTheory.Measure Set

namespace InfoTheory.PaperProofs.CascadeRateDistortion

private abbrev Block (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The Gaussian operational theorem's strict distortion slack and first
rate bound follow using only the lower bound by the noise entropy. -/
theorem cascade_gaussian_elementary_converse {n : ℕ} (hn : 0 < n)
    {M C : Type*} [Fintype M] [Nonempty M] [Fintype C] [Nonempty C]
    [MeasurableSpace M] [MeasurableSingletonClass M] [MeasurableSpace C] [MeasurableSingletonClass C]
    (f : Block n → M) (hf : Measurable f) (sel : M × Block n → C) (hsel : Measurable sel)
    (g : C → Block n) {v R₁ R₂ D : ℝ} (hv : 0 < v)
    (hR₁ : (Fintype.card M : ℝ) ≤ (2 : ℝ)^((n : ℝ)*R₁))
    (hR₂ : (Fintype.card C : ℝ) ≤ (2 : ℝ)^((n : ℝ)*R₂))
    (hD : (∫ z, ‖z.1-g (sel (f z.1,z.2))‖^2 ∂(gaussianCellJointLaw n univ v))/(n : ℝ) ≤ D) :
    let v₀ := (v/(1+v)) * (2 : ℝ)^(-2*R₁)
    v₀ < D ∧ (1/2 : ℝ) * InfoTheory.log2 (v₀^2/(v*(D-v₀))) ≤ R₂ := by
  intro v₀
  have hv₀ : v₀ = cascadeVarianceFloor v R₁ := by
    unfold v₀ cascadeVarianceFloor
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring_nf
  obtain ⟨hD₁,hb⟩ := cascade_gaussian_operational_rate hn f hf sel hsel g hv hv hR₁ hR₂ hD
    (cascade_gaussian_elementary_observation_entropy f hf hv)
  rw [← hv₀] at hD₁ hb
  have hslack : 0 < D-v₀ := sub_pos.mpr hD₁
  have hr : v*v₀^2/(v^2*(D-v₀)) = v₀^2/(v*(D-v₀)) := by field_simp
  exact ⟨hD₁, hr ▸ hb⟩

end InfoTheory.PaperProofs.CascadeRateDistortion
