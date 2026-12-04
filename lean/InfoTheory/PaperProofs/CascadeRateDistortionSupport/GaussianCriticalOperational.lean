import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianElementaryConverse

/-!
# Operational divergence at the Gaussian Wyner--Ziv threshold

Every family of finite Gaussian cascade codes at fixed distortion
approaching the Wyner--Ziv rate from above has diverging second-hop
rates.
-/

open MeasureTheory Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.CascadeRateDistortion

private abbrev Block (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A finite Gaussian cascade code for the two rate limits and one
distortion limit, with iid unit-variance source and independent
Gaussian observation noise of variance (v). -/
def CascadeGaussianFiniteCodeAt (v R₁ R₂ D : ℝ) : Prop :=
  ∃ (n m₁ m₂ : ℕ), 0 < n ∧ 0 < m₁ ∧ 0 < m₂ ∧
    ∃ (enc₁ : Block n → Fin m₁) (enc₂ : Fin m₁ × Block n → Fin m₂)
      (dec : Fin m₂ → Block n), Measurable enc₁ ∧ Measurable enc₂ ∧
      (m₁ : ℝ) ≤ (2 : ℝ)^((n : ℝ)*R₁) ∧
      (m₂ : ℝ) ≤ (2 : ℝ)^((n : ℝ)*R₂) ∧
      (∫ z, ‖z.1-dec (enc₂ (enc₁ z.1,z.2))‖^2 ∂(gaussianCellJointLaw n univ v))/(n : ℝ) ≤ D

/-- The exact critical-rate conclusion of manuscript Theorem 2 on
actual finite Gaussian operational codes. -/
theorem cascade_gaussian_operational_critical_limit {ι : Type*} {l : Filter ι}
    {v D : ℝ} (hv : 0 < v) (hD : 0 < D) (R₁ R₂ : ι → ℝ)
    (hr : Tendsto R₁ l (𝓝[>] ((1/2 : ℝ)*InfoTheory.log2 ((v/(1+v))/D))))
    (hCode : ∀ᶠ i in l, CascadeGaussianFiniteCodeAt v (R₁ i) (R₂ i) D) :
    Tendsto (fun i => D-cascadeVarianceFloor v (R₁ i)) l (𝓝[>] (0 : ℝ)) ∧ Tendsto R₂ l atTop := by
  obtain ⟨hδ,hRate⟩ := cascade_wyner_ziv_critical_limit hv hD
  refine ⟨hδ.comp hr,tendsto_atTop_mono' _ ?_ (hRate.comp hr)⟩
  filter_upwards [hCode] with i hi
  obtain ⟨n,m₁,m₂,hn,hm₁,hm₂,f,s,g,hf,hs,h₁,h₂,hDist⟩ := hi
  letI : Nonempty (Fin m₁) := ⟨⟨0,hm₁⟩⟩
  letI : Nonempty (Fin m₂) := ⟨⟨0,hm₂⟩⟩
  have h₁' : (Fintype.card (Fin m₁) : ℝ) ≤ (2 : ℝ)^((n : ℝ)*R₁ i) := by
    simpa only [Fintype.card_fin] using h₁
  have h₂' : (Fintype.card (Fin m₂) : ℝ) ≤ (2 : ℝ)^((n : ℝ)*R₂ i) := by
    simpa only [Fintype.card_fin] using h₂
  have hFloor : (v/(1+v))*(2 : ℝ)^(-2*R₁ i) = cascadeVarianceFloor v (R₁ i) := by
    rw [cascadeVarianceFloor, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  have hL := (cascade_gaussian_elementary_converse hn f hf s hs g hv h₁' h₂' hDist).2
  rw [hFloor] at hL
  exact hL

end InfoTheory.PaperProofs.CascadeRateDistortion
