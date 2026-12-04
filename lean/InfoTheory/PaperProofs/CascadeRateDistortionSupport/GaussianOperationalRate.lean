import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianCodebookAverage
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianResidualFloor

/-!
# The Gaussian operational rate step

An actual Borel cascade code obeys the rate inequality once the entropy
of the noisy source conditional on the finite first message is bounded.
The first-hop residual floor and the finite decoder entropy inequality
supply all other terms and give strict distortion slack.
-/

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.CascadeRateDistortion

private abbrev Block (n : ℕ) := EuclideanSpace ℝ (Fin n)

set_option maxHeartbeats 2000000 in
/-- Operational Gaussian rate reduction for either lower bound on the
observation entropy. The code, distortion and message sizes are those of
the finite-block Gaussian manuscript theorem. -/
theorem cascade_gaussian_operational_rate {n : ℕ} (hn : 0 < n)
    {M C : Type*} [Fintype M] [Nonempty M] [Fintype C] [Nonempty C]
    [MeasurableSpace M] [MeasurableSingletonClass M] [MeasurableSpace C] [MeasurableSingletonClass C]
    (f : Block n → M) (hf : Measurable f) (sel : M × Block n → C) (hsel : Measurable sel)
    (g : C → Block n) {v a R₁ R₂ D : ℝ} (hv : 0 < v) (ha : 0 < a)
    (hR₁ : (Fintype.card M : ℝ) ≤ (2 : ℝ)^((n : ℝ)*R₁))
    (hR₂ : (Fintype.card C : ℝ) ≤ (2 : ℝ)^((n : ℝ)*R₂))
    (hD : (∫ z, ‖z.1-g (sel (f z.1,z.2))‖^2 ∂(gaussianCellJointLaw n univ v)) / (n : ℝ) ≤ D)
    (hY : (n : ℝ)/2 * Real.log (2 * Real.pi * Real.exp 1 * a) ≤
      ∑ m, (gaussianBlock n 1 (f ⁻¹' {m})).toReal * -(∫ y, Real.log
        (gaussianCellObservationDensity (f ⁻¹' {m}) v y /
          (gaussianBlock n 1 (f ⁻¹' {m})).toReal) ∂(gaussianCellObservationLaw n (f ⁻¹' {m}) v))) :
    let v₀ := cascadeVarianceFloor v R₁
    v₀ < D ∧ (1/2 : ℝ)*InfoTheory.log2 (a*v₀^2 / (v^2*(D-v₀))) ≤ R₂ := by
  intro v₀
  let A := fun m => f ⁻¹' {m}
  let μ := fun m => (gaussianCellJointLaw n (A m) v).snd
  let T := fun m => gaussianObservationMean (A m) v
  let t := fun m y => ∫ x, ‖x-T m y‖^2 ∂(gaussianCellPosterior (A m) v y)
  let r := fun m y => ‖T m y-g (sel (m,y))‖^2
  let d := fun m y => Real.log (gaussianCellCovariance (A m) ((1+v⁻¹)/2) (v⁻¹ • y)).det
  let δ := (∑ m, ∫ y, r m y ∂(μ m)) / (n : ℝ)
  let G := fun z : Block n × Block n => g (sel (f z.1,z.2))
  let V := fun z : Block n × Block n => ‖z.1-G z‖^2
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hv₀ : 0 < v₀ := by unfold v₀ cascadeVarianceFloor; positivity
  have hA (m : M) : MeasurableSet (A m) := hf (measurableSet_singleton m)
  have hG : Measurable G := (measurable_of_finite g).comp
    (hsel.comp ((hf.comp measurable_fst).prodMk measurable_snd))
  have hFin : (range G).Finite := (finite_range g).subset
    (fun _ hx => by obtain ⟨z,hz⟩ := hx; exact ⟨sel (f z.1,z.2),hz⟩)
  have hV : Integrable V (gaussianCellJointLaw n univ v) :=
    cascade_gaussian_finite_reconstruction_integrable univ MeasurableSet.univ hv G hG hFin
  obtain ⟨hFloor,hLogFloor⟩ := cascade_gaussian_encoder_residual_floor f hf hv hR₁
  obtain ⟨hδ,hBook⟩ := cascade_gaussian_codebook_average hn f hf sel hsel g hv
  have hδ' : 0 < δ := hδ
  have hSplit (m : M) : (∫ z, V z ∂(gaussianCellJointLaw n (A m) v)) =
      (∫ y, t m y ∂(μ m)) + (∫ y, r m y ∂(μ m)) := by
    by_cases hm : volume (A m) = 0
    · have hnull := cascade_gaussian_null_cell (hA m) hm hv
      simp [μ, hnull, Measure.snd]
    have hL := cascade_gaussian_joint_restrict (hA m) hv
    have hMem : ∀ᵐ z ∂(gaussianCellJointLaw n (A m) v), z.1 ∈ A m := by
      rw [hL]
      exact ae_restrict_mem (measurable_fst (hA m))
    let g' := fun y => g (sel (m,y))
    have hG' : Measurable g' := (measurable_of_finite g).comp
      (hsel.comp (show Measurable (fun y : Block n => (m,y)) from measurable_prodMk_left))
    have hFin' : (range g').Finite := (finite_range g).subset
      (fun _ hx => by obtain ⟨y,hy⟩ := hx; exact ⟨sel (m,y),hy⟩)
    have hEq : V =ᵐ[gaussianCellJointLaw n (A m) v]
        (fun z => ‖z.1-g' z.2‖^2) := by
      filter_upwards [hMem] with z hz
      have hz' : f z.1 = m := hz
      simp only [V,G,g',hz']
    rw [integral_congr_ae hEq]
    exact (cascade_gaussian_cell_operational_distortion hn (A m) (hA m) hm hv g' hG' hFin').2.2
  have hAll : (∫ z, V z ∂(gaussianCellJointLaw n univ v)) =
      ∑ m, ∫ z, V z ∂(gaussianCellJointLaw n (A m) v) :=
    cascade_gaussian_encoder_integral_sum f hf hv V hV
  simp_rw [hSplit, Finset.sum_add_distrib] at hAll
  change (∫ z, V z ∂(gaussianCellJointLaw n univ v)) / (n : ℝ) ≤ D at hD
  rw [hAll, add_div] at hD
  have hDx : (n : ℝ)*v₀ ≤ ∑ m, ∫ y, t m y ∂(μ m) := hFloor
  have hDiv : v₀ ≤ (∑ m, ∫ y, t m y ∂(μ m)) / (n : ℝ) :=
    (le_div_iff₀ hn').2 (by simpa only [mul_comm] using hDx)
  have hδD : δ ≤ D-v₀ := by
    change (∑ m, ∫ y, t m y ∂(μ m))/(n : ℝ) + δ ≤ D at hD
    linarith only [hD,hDiv]
  have hD' : v₀ < D := by linarith only [hδ',hδD]
  refine ⟨hD', ?_⟩
  have hδLog : Real.log (2 * Real.pi * Real.exp 1 * δ) ≤
      Real.log (2 * Real.pi * Real.exp 1 * (D-v₀)) :=
    Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hδD (by positivity))
  let H := ∑ m, (gaussianBlock n 1 (A m)).toReal *
    -(∫ y, Real.log (gaussianCellObservationDensity (A m) v y / (gaussianBlock n 1 (A m)).toReal)
      ∂(gaussianCellObservationLaw n (A m) v))
  have hY' : (n : ℝ)/2 * Real.log (2 * Real.pi * Real.exp 1 * a) ≤ H := hY
  have hBook' : H + (∑ m, ∫ y, d m y ∂(μ m)) - (n : ℝ) * Real.log v ≤
      Real.log (Fintype.card C) + (n : ℝ)/2 * Real.log (2 * Real.pi * Real.exp 1 * δ) := hBook
  have hB := mul_le_mul_of_nonneg_left hδLog (show 0 ≤ (n:ℝ)/2 by positivity)
  have hCharge := cascade_gaussian_message_charge hR₂
  have hL : (n : ℝ)*Real.log v₀ ≤ (∑ m, ∫ y, d m y ∂(μ m)) := hLogFloor
  have hAux : (n : ℝ) * ((1/2 : ℝ)*Real.log (2 * Real.pi * Real.exp 1 * a) +
      Real.log v₀ - Real.log v -
      (1/2 : ℝ)*Real.log (2 * Real.pi * Real.exp 1 * (D-v₀))) ≤ (n : ℝ) * (R₂ * Real.log 2) := by
    linarith only [hY',hBook',hB,hCharge,hL]
  exact cascade_gaussian_rate_of_entropy hv hv₀ hD' ha
    ((mul_le_mul_iff_right₀ hn').1 hAux)

end InfoTheory.PaperProofs.CascadeRateDistortion
