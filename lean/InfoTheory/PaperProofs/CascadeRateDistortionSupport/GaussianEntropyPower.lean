import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianPriorEntropy

/-!
# The published vector entropy-power inequality on Gaussian encoder cells

The only literature input is Shannon's vector entropy-power inequality in
its published form for addition of independent Gaussian noise. The
conditional density, the variance normalization, and the finite message
averaging are separate assertions.
-/

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.CascadeRateDistortion

private abbrev Block (n : ℕ) := EuclideanSpace ℝ (Fin n)

private noncomputable def densityLaw {n : ℕ} (p : Block n → ℝ) : Measure (Block n) :=
  volume.withDensity (fun x => ENNReal.ofReal (p x))

private noncomputable def entropyNats {n : ℕ} (p : Block n → ℝ) : ℝ :=
  -(∫ x, Real.log (p x) ∂(densityLaw p))

/-- The positive and negative entropy parts are not both infinite. -/
def GaussianEntropyWellDefined {n : ℕ} (p : Block n → ℝ) : Prop :=
  (∫⁻ x, ENNReal.ofReal (-Real.log (p x)) ∂(densityLaw p)) ≠ ⊤ ∨
    (∫⁻ x, ENNReal.ofReal (Real.log (p x)) ∂(densityLaw p)) ≠ ⊤

/-- Entropy power with the published convention for infinite entropy. -/
noncomputable def cascadeEntropyPower {n : ℕ} (p : Block n → ℝ) : ℝ≥0∞ := by
  classical
  exact if Integrable (fun x => Real.log (p x)) (densityLaw p) then
    ENNReal.ofReal (Real.exp (2 * entropyNats p / (n : ℝ)) / (2 * Real.pi * Real.exp 1))
  else if (∫⁻ x, ENNReal.ofReal (-Real.log (p x)) ∂(densityLaw p)) = ⊤ then ⊤ else 0

/-- Shannon's vector entropy-power inequality with independent isotropic
Gaussian noise, in O. Rioul, “Information Theoretic Proofs of Entropy Power
Inequalities,” IEEE Transactions on Information Theory 57(1), 2011,
pp. 35–36, Proposition 2, equation (8a), with the additive-Gaussian
coding formulation stated immediately after equation (9). Entropy power
uses equation (4) and the generalized entropy in equation (1).
The laws of the source and noise have product joint law, and the density
r represents the exact output law of their sum. -/
def CascadeGaussianVectorEPI : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (v : ℝ), 0 < v →
    ∀ (p r : Block n → ℝ), Measurable p → Measurable r →
      (∀ x, 0 ≤ p x) → (∀ x, 0 ≤ r x) → IsProbabilityMeasure (densityLaw p) →
      Integrable (fun x => Real.log (p x)) (densityLaw p) →
      GaussianEntropyWellDefined r →
      ((densityLaw p).prod (gaussianBlock n v)).map (fun z => z.1 + z.2) = densityLaw r →
      cascadeEntropyPower p + cascadeEntropyPower (n := n) (gaussianBlockDensity v) ≤ cascadeEntropyPower r

private theorem gaussianEntropyWellDefined_of_integrable {n : ℕ} {p : Block n → ℝ}
    (h : Integrable (fun x => Real.log (p x)) (densityLaw p)) :
    GaussianEntropyWellDefined p := by
  left
  have h' := (h.neg.hasFiniteIntegral)
  rw [hasFiniteIntegral_iff_enorm] at h'
  refine ne_of_lt ((lintegral_mono fun x => ?_).trans_lt h')
  change ENNReal.ofReal (-Real.log (p x)) ≤ ‖-Real.log (p x)‖ₑ
  exact Real.ofReal_le_eNorm _

set_option maxHeartbeats 900000 in
/-- Applying the published EPI to the exact normalized source cell and
the independent Gaussian noise gives the conditional observation entropy
bound with its original dimension and normalization. -/
theorem cascade_gaussian_cell_entropy_power (hEPI : CascadeGaussianVectorEPI)
    {n : ℕ} (hn : 0 < n) {A : Set (Block n)} (hA : MeasurableSet A) (hAv : volume A ≠ 0)
    {v : ℝ} (hv : 0 < v) :
    let px := cascadeGaussianPriorCellDensity A
    let py := fun y => gaussianCellObservationDensity A v y / (gaussianBlock n 1 A).toReal
    let hx := -(∫ x, Real.log (px x) ∂(cascadeGaussianPriorCell A))
    let hy := -(∫ y, Real.log (py y) ∂(gaussianCellObservationLaw n A v))
    (n : ℝ)/2 * Real.log (Real.exp (2*hx/(n : ℝ)) +
      2 * Real.pi * Real.exp 1 * v) ≤ hy := by
  intro px py hx hy
  let C := 2 * Real.pi * Real.exp 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hμα : densityLaw px = cascadeGaussianPriorCell A :=
    (cascade_gaussian_prior_cell_density hA hAv).symm
  have hν : densityLaw py = gaussianCellObservationLaw n A v :=
    (gaussianCellObservationLaw_eq_density n hA hAv hv).symm
  have hνq : densityLaw (gaussianBlockDensity (E := Block n) v) = gaussianBlock n v :=
    (gaussianBlock_eq_density n hv).symm
  have hpX : Measurable px :=
    ((continuous_gaussianBlockDensity 1).div_const _).measurable.indicator hA
  have hZ : Continuous (gaussianCellPartition A ((1+v⁻¹)/2)) :=
    continuous_iff_continuousAt.2 fun θ =>
      (hasFDerivAt_gaussianCellPartition A (by positivity : 0 < (1+v⁻¹)/2) θ).continuousAt
  have hpY : Measurable py := by
    unfold py gaussianCellObservationDensity
    exact ((((continuous_gaussianBlockDensity v).const_mul _).mul
      (hZ.comp (continuous_const_smul _))).div_const _).measurable
  have hpX₀ (x : Block n) : 0 ≤ px x := by
    by_cases hx' : x ∈ A
    · rw [show px x = gaussianBlockDensity 1 x / (gaussianBlock n 1 A).toReal from indicator_of_mem hx' _]
      unfold gaussianBlockDensity
      positivity
    · simp [px,cascadeGaussianPriorCellDensity,hx']
  have hpY₀ (y : Block n) : 0 ≤ py y := by
    have h := gaussianCellPartition_pos A (by positivity : 0 < (1+v⁻¹)/2) hAv (v⁻¹ • y)
    unfold py gaussianCellObservationDensity gaussianBlockDensity
    positivity
  have hProb : IsProbabilityMeasure (densityLaw px) :=
    hμα.symm ▸ cascade_gaussian_prior_cell_probability hA hAv
  have hI₁ : Integrable (fun x => Real.log (px x)) (densityLaw px) := by
    rw [hμα]
    exact (cascade_gaussian_prior_cell_integrability hA hAv).2
  have hI₂ : Integrable (fun x => Real.log (py x)) (densityLaw py) := by
    rw [hν]
    exact cascade_gaussian_observation_log_integrable hA hAv hv
  have hIN : Integrable (fun x => Real.log (gaussianBlockDensity v x))
      (densityLaw (gaussianBlockDensity (E := Block n) v)) := by
    rw [hνq]
    exact integrable_gaussianBlock_log_density n hv
  have hSum : ((densityLaw px).prod (gaussianBlock n v)).map (fun z => z.1 + z.2) =
      densityLaw py := by
    rw [hμα,hν]
    exact cascade_gaussian_cell_convolution A v
  have h := hEPI n hn v hv px py hpX hpY hpX₀ hpY₀ hProb hI₁
    (gaussianEntropyWellDefined_of_integrable hI₂) hSum
  have hN : entropyNats (gaussianBlockDensity (E := Block n) v) =
      (n : ℝ)/2 * Real.log (C*v) := by
    unfold entropyNats
    rw [hνq]
    exact cascade_gaussianBlock_entropy n hv
  have hX : entropyNats px = hx := by unfold entropyNats hx; rw [hμα]
  have hY : entropyNats py = hy := by unfold entropyNats hy; rw [hν]
  have hExpN : Real.exp (2*((n : ℝ)/2 * Real.log (C*v))/(n : ℝ)) = C*v := by
    rw [show 2*((n : ℝ)/2 * Real.log (C*v))/(n : ℝ) = Real.log (C*v) by field_simp,
      Real.exp_log (mul_pos hC hv)]
  simp only [cascadeEntropyPower,hI₁,hIN,hI₂,if_pos,hX,hN,hY,hExpN] at h
  change ENNReal.ofReal (Real.exp (2*hx/(n : ℝ))/C) + ENNReal.ofReal (C*v/C) ≤
    ENNReal.ofReal (Real.exp (2*hy/(n : ℝ))/C) at h
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), ← add_div,
    div_le_div_iff_of_pos_right hC] at he
  have helog := Real.log_le_log (by positivity : 0 < Real.exp (2*hx/(n : ℝ)) + C*v) he
  rw [Real.log_exp] at helog
  change (n : ℝ)/2 * Real.log (Real.exp (2*hx/(n : ℝ)) + C*v) ≤ hy
  calc
    _ ≤ (n : ℝ)/2 * (2*hy/(n : ℝ)) := mul_le_mul_of_nonneg_left helog (by positivity)
    _ = _ := by field_simp

end InfoTheory.PaperProofs.CascadeRateDistortion
