import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianOperationalRate
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianObservationRate

/-!
# Gaussian operational converse for actual finite cascade codes

Both rate bounds and strict distortion slack hold on the actual iid
Gaussian source and side-information law, with the first-hop variance
floor in base two.
-/

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.CascadeRateDistortion

private abbrev Block (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The Gaussian operational part of manuscript Theorem 2, in bits.
The sole published EPI premise is O. Rioul, IEEE Transactions on
Information Theory 57(1), 2011, Proposition 2, equation (8a), with its
Gaussian coding form following equation (9). All finite encoder and
decoder reductions are proved here. -/
theorem cascade_gaussian_operational_converse (hEPI : CascadeGaussianVectorEPI)
    {n : ℕ} (hn : 0 < n)
    {M C : Type*} [Fintype M] [Nonempty M] [Fintype C] [Nonempty C]
    [MeasurableSpace M] [MeasurableSingletonClass M] [MeasurableSpace C] [MeasurableSingletonClass C]
    (f : Block n → M) (hf : Measurable f) (sel : M × Block n → C) (hsel : Measurable sel)
    (g : C → Block n) {v R₁ R₂ D : ℝ} (hv : 0 < v) (_hR₁₀ : 0 ≤ R₁) (_hR₂₀ : 0 ≤ R₂)
    (hR₁ : (Fintype.card M : ℝ) ≤ (2 : ℝ)^((n : ℝ)*R₁))
    (hR₂ : (Fintype.card C : ℝ) ≤ (2 : ℝ)^((n : ℝ)*R₂))
    (hD : (∫ z, ‖z.1-g (sel (f z.1,z.2))‖^2 ∂(gaussianCellJointLaw n univ v))/(n : ℝ) ≤ D) :
    let v₀ := (v/(1+v)) * (2 : ℝ)^(-2*R₁)
    v₀ < D ∧
    (1/2 : ℝ) * InfoTheory.log2 (v₀^2/(v*(D-v₀))) ≤ R₂ ∧
    (1/2 : ℝ) * InfoTheory.log2 ((v + (2 : ℝ)^(-2*R₁))*v₀^2/(v^2*(D-v₀))) ≤ R₂ := by
  intro v₀
  have hpow : (2 : ℝ)^(-2*R₁) = Real.exp (-(2*R₁*Real.log 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  have hv₀ : v₀ = cascadeVarianceFloor v R₁ := by
    dsimp [v₀,cascadeVarianceFloor]
    rw [hpow]
  have hObs := cascade_gaussian_observation_entropy_rate hEPI hn f hf hv hR₁
  obtain ⟨hBasic,he⟩ := hObs
  obtain ⟨hD₁,hb⟩ := cascade_gaussian_operational_rate hn f hf sel hsel g hv hv hR₁ hR₂ hD hBasic
  obtain ⟨_,hs⟩ := cascade_gaussian_operational_rate hn f hf sel hsel g hv
    (show 0 < v + Real.exp (-(2*R₁*Real.log 2)) by positivity) hR₁ hR₂ hD he
  rw [← hv₀] at hD₁ hb hs
  have hslack : 0 < D-v₀ := sub_pos.mpr hD₁
  have hr : v*v₀^2/(v^2*(D-v₀)) = v₀^2/(v*(D-v₀)) := by field_simp
  rw [hr] at hb
  rw [hpow]
  exact ⟨hD₁,hb,hs⟩

end InfoTheory.PaperProofs.CascadeRateDistortion
