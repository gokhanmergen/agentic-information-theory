import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianTwoGridParameters
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianGridAsymptoticGap

/-!
# Finite-alphabet Gaussian separation, manuscript Theorem 3

The analytical theorem handles all sufficiently refined auxiliary
quantizers on the stated primary grid. The explicit example uses
only the numerical comparisons reproduced by the certified script.
-/

open Filter Set
open InfoTheory.Problems.CascadeRateDistortionSideInfo
open scoped Topology

namespace InfoTheory.PaperProofs.CascadeRateDistortion

/-- The full analytical operational gap of manuscript Theorem 3(1),
at the actual finite-grid witness and with the exact asymptotic
coefficient. -/
theorem cascade_manuscript_theorem_three_unbounded :
    let l := 𝓝[>] (0 : ℝ)
    Tendsto (fun Δ => cascadeGaussianGridGap Δ -
      ((1/2 : ℝ)*log2 (1/Δ)-(1/2 : ℝ)*log2 (6*(22+3*Real.sqrt 2)))) l (𝓝 0) ∧
    Tendsto cascadeGaussianGridGap l atTop ∧
    ∀ᶠ Δ in l, ∃ ε R : ℝ, 0 < ε ∧
      ∀ (δ : ℝ) (K : ℕ), 0 < δ → δ < ε → R ≤ (K : ℝ)*δ →
        let M := cascadeGaussianMainGridSize Δ
        let P := cascadeGaussianGridSource Δ M
        let a := cascadeGridValue Δ M
        let d := cascadeRealSquaredDistortion a a
        let W := cascadeGaussianGridWitnessPoint Δ M δ K
        W.1 ∈ cascadeOuterBound P d W.2 ∧
          ∀ r₂, IsCascadeAchievable P d W.1.1 r₂ W.2 →
            cascadeGaussianGridGap Δ ≤ r₂-W.1.2 := by
  intro l
  obtain ⟨hAsy,hInf⟩ := cascade_gaussian_grid_gap_asymptotic
  refine ⟨hAsy,hInf,?_⟩
  let L := cascadeGaussianMainGridRadius
  let slack := fun Δ => cascadeGridVarianceSlack Δ (L Δ)+Δ^2
  have hs : Tendsto (fun Δ => slack Δ/Δ) l (𝓝 cascadeGridSlackCoefficient) :=
    cascade_gaussian_grid_slack_tendsto.1
  have hs₀ : ∀ᶠ Δ in l, 0 < slack Δ/Δ :=
    hs.eventually (Ioi_mem_nhds (show 0 < cascadeGridSlackCoefficient by
      unfold cascadeGridSlackCoefficient; positivity))
  filter_upwards [@self_mem_nhdsWithin _ _ (0 : ℝ) (Ioi 0),hs₀] with Δ hΔ hsΔ
  have hp : 0 < Δ := hΔ
  have hSlack : 0 < slack Δ := (div_pos_iff_of_pos_right hp).1 hsΔ
  let M := cascadeGaussianMainGridSize Δ
  have h := cascade_gaussian_grid_operational_closed_bounds (l := cascadeAuxiliaryGridFilter)
    hp (sq_pos_of_pos hp) M hSlack Prod.fst Prod.snd
    (cascade_auxiliary_grid_spacing_right.eventually self_mem_nhdsWithin)
    (cascade_auxiliary_grid_spacing_right.mono_right nhdsWithin_le_nhds)
    cascade_auxiliary_grid_radius
  obtain ⟨ε,R,hε,hBounds⟩ := cascade_auxiliary_grid_thresholds _ h
  refine ⟨ε,R,hε,?_⟩
  intro δ K hp' hδε hRK
  obtain ⟨hWitness,hRate⟩ := hBounds δ K hp' hδε hRK
  refine ⟨cascade_gaussian_grid_witness_in_outer Δ M δ K,?_⟩
  intro r₂ hr₂
  have hLow := (hRate r₂ hr₂).1
  change (cascadeGaussianGridWitnessPoint Δ M δ K).1.2 <
    cascadeGridRateUpper₂ Δ (L Δ)+Δ^2 at hWitness
  change cascadeGridElementaryRateLower Δ (L Δ) (Δ^2) ≤ r₂ at hLow
  change cascadeGridElementaryRateLower Δ (L Δ) (Δ^2)-cascadeGridRateUpper₂ Δ (L Δ)-Δ^2 ≤
    r₂-(cascadeGaussianGridWitnessPoint Δ M δ K).1.2
  linarith only [hWitness,hLow]

/-- Arbitrarily large finite-alphabet gaps, with the exact same
finite source laws, distortion and witness rates as the theorem. -/
theorem cascade_manuscript_theorem_three_unbounded_exists (B : ℝ) (_hB : 0 < B) :
    ∃ (Δ δ : ℝ) (K : ℕ), 0 < Δ ∧ 0 < δ ∧ 0 < K ∧
      let M := cascadeGaussianMainGridSize Δ
      let P := cascadeGaussianGridSource Δ M
      let a := cascadeGridValue Δ M
      let d := cascadeRealSquaredDistortion a a
      let W := cascadeGaussianGridWitnessPoint Δ M δ K
      W.1 ∈ cascadeOuterBound P d W.2 ∧ ¬ IsCascadeAchievable P d W.1.1 (W.1.2+B) W.2 := by
  obtain ⟨_,hInf,hEv⟩ := cascade_manuscript_theorem_three_unbounded
  have heg : ∀ᶠ Δ : ℝ in 𝓝[>] (0 : ℝ), 0 < Δ ∧ B < cascadeGaussianGridGap Δ ∧
      ∃ ε R : ℝ, 0 < ε ∧ ∀ (δ : ℝ) (K : ℕ), 0 < δ → δ < ε → R ≤ (K : ℝ)*δ →
        let M := cascadeGaussianMainGridSize Δ
        let P := cascadeGaussianGridSource Δ M
        let a := cascadeGridValue Δ M
        let d := cascadeRealSquaredDistortion a a
        let W := cascadeGaussianGridWitnessPoint Δ M δ K
        W.1 ∈ cascadeOuterBound P d W.2 ∧
          ∀ r₂, IsCascadeAchievable P d W.1.1 r₂ W.2 →
            cascadeGaussianGridGap Δ ≤ r₂-W.1.2 := by
    filter_upwards [@self_mem_nhdsWithin _ _ (0 : ℝ) (Ioi 0),hEv,
      (tendsto_atTop.1 hInf) (B+1)] with Δ hΔ hΔ' hBΔ
    exact ⟨hΔ,(lt_add_one B).trans_le hBΔ,hΔ'⟩
  obtain ⟨Δ,hΔ,hG,ε,R,hε,hBounds⟩ := heg.exists
  obtain ⟨δ,K,hδ,hδε,hK,hR⟩ := cascade_auxiliary_grid_has_points hε R
  obtain ⟨hOut,hL⟩ := hBounds δ K hδ hδε hR
  refine ⟨Δ,δ,K,hΔ,hδ,hK,hOut,?_⟩
  intro h
  have hB := hL _ h
  linarith only [hB,hG]

/-- The exact comparisons needed to transfer the displayed finite
numerical margins through auxiliary-grid refinement. -/
def CascadeGaussianGridNumericalConditions (Δ L : ℝ) : Prop :=
  0 < cascadeGridVarianceSlack Δ L ∧
    cascadeGridRateUpper₂ Δ L < 1.29534 ∧
    1.45337 < cascadeGridElementaryRateLower Δ L 0 ∧
    1.74457 < cascadeGridSharpRateLower Δ L 0 ∧
    0.44924 < cascadeGridSharpRateLower Δ L 0 - cascadeGridRateUpper₂ Δ L

/-- The exact scalar comparisons certified by
`verification/certify_closed_form_bounds.py` at `Δ = 1/200` and
`L = 9`, with outward rounding by Arb. -/
def CascadeGaussianGridNumericalCertificate : Prop :=
  CascadeGaussianGridNumericalConditions (1/200) 9

set_option maxHeartbeats 1200000 in
private theorem explicit_grid_of_certified_comparisons (Δ : ℝ) (M : ℕ)
    (hΔ : 0 < Δ) (hNum : CascadeGaussianGridNumericalConditions Δ ((M : ℝ)*Δ)) :
    ∃ ε A : ℝ, 0 < ε ∧
      ∀ (δ : ℝ) (K : ℕ), 0 < δ → δ < ε → A ≤ (K : ℝ)*δ →
        let P := cascadeGaussianGridSource Δ M
        let a := cascadeGridValue Δ M
        let d := cascadeRealSquaredDistortion a a
        let W := cascadeGaussianGridWitnessPoint Δ M δ K
        W.1 ∈ cascadeOuterBound P d W.2 ∧ W.1.2 ≤ 1.29534 ∧
          ∀ r₂, IsCascadeAchievable P d W.1.1 r₂ W.2 →
            (1.45337 : ℝ) ≤ r₂ ∧ (0.15803 : ℝ) < r₂-W.1.2 ∧
              (CascadeGaussianVectorEPI → (1.74457 : ℝ) ≤ r₂ ∧ (0.44924 : ℝ) < r₂-W.1.2) := by
  let L : ℝ := (M : ℝ)*Δ
  let V := cascadeGridVarianceLower Δ L
  let A := cascadeGridRateArgument₁ Δ L
  let s := cascadeGridVarianceSlack Δ L
  let U := cascadeGridRateUpper₂ Δ L
  have hV : 0 < V := by unfold V cascadeGridVarianceLower cascadeGridRateArgument₁; positivity
  have hA : 0 < A := by unfold A cascadeGridRateArgument₁; positivity
  obtain ⟨hs,hU,hB,hP,hGap⟩ := hNum
  have hs' : 0 < s := hs
  have hS0 : s+0 ≠ 0 := by rw [add_zero]; exact hs'.ne'
  have hSc : ContinuousAt (fun γ : ℝ => s+γ) 0 := by fun_prop
  have hBasic : ContinuousAt (cascadeGridElementaryRateLower Δ L) 0 := by
    let k := fun γ => V^2/(s+γ)
    have hc : ContinuousAt (fun _ : ℝ => V^2) 0 := continuousAt_const
    have hk : ContinuousAt k 0 := hc.div hSc hS0
    have hk₀ : k 0 ≠ 0 := by unfold k; positivity
    exact continuousAt_const.mul (((Real.continuousAt_log hk₀).comp hk).div_const _)
  have hSharp : ContinuousAt (cascadeGridSharpRateLower Δ L) 0 := by
    let k := fun γ => (1+1/A)*V^2/(s+γ)
    have hc : ContinuousAt (fun _ : ℝ => (1+1/A)*V^2) 0 := continuousAt_const
    have hk : ContinuousAt k 0 := hc.div hSc hS0
    have hk₀ : k 0 ≠ 0 := by unfold k; positivity
    exact continuousAt_const.mul (((Real.continuousAt_log hk₀).comp hk).div_const _)
  have hLim : ∀ᶠ γ : ℝ in 𝓝[>] (0 : ℝ), 0 < γ ∧ U+γ < 1.29534 ∧
      1.45337 < cascadeGridElementaryRateLower Δ L γ ∧
      1.74457 < cascadeGridSharpRateLower Δ L γ ∧
      0.44924 < cascadeGridSharpRateLower Δ L γ - (U+γ) := by
    have hR : ContinuousAt (fun γ : ℝ => U+γ) 0 := by fun_prop
    have hU' : U+0 < 1.29534 := by rw [add_zero]; exact hU
    have hGap' : 0.44924 < cascadeGridSharpRateLower Δ L 0 - (U+0) := by
      rw [add_zero]
      exact hGap
    filter_upwards [@self_mem_nhdsWithin _ _ (0 : ℝ) (Ioi 0),
      (hR.tendsto.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds hU'),
      (hBasic.tendsto.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds hB),
      (hSharp.tendsto.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds hP),
      ((hSharp.sub hR).tendsto.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds hGap')]
      with γ hg₀ hg₁ hg₂ hg₃ hg₄
    exact ⟨hg₀,hg₁,hg₂,hg₃,hg₄⟩
  obtain ⟨γ,hγ,hUγ,hBγ,hPγ,hGapγ⟩ := hLim.exists
  have hS : 0 < cascadeGridVarianceSlack Δ ((M : ℝ)*Δ)+γ := add_pos hs' hγ
  have h := cascade_gaussian_grid_operational_closed_bounds (l := cascadeAuxiliaryGridFilter)
    hΔ hγ M hS Prod.fst Prod.snd
    (cascade_auxiliary_grid_spacing_right.eventually self_mem_nhdsWithin)
    (cascade_auxiliary_grid_spacing_right.mono_right nhdsWithin_le_nhds)
    cascade_auxiliary_grid_radius
  obtain ⟨ε,A₀,hε,hBounds⟩ := cascade_auxiliary_grid_thresholds _ h
  refine ⟨ε,A₀,hε,?_⟩
  intro δ K hδ hδε hAδ
  obtain ⟨hRate,hAll⟩ := hBounds δ K hδ hδε hAδ
  change (cascadeGaussianGridWitnessPoint Δ M δ K).1.2 < U+γ at hRate
  have hWit : (cascadeGaussianGridWitnessPoint Δ M δ K).1.2 < 1.29534 := hRate.trans hUγ
  refine ⟨cascade_gaussian_grid_witness_in_outer Δ M δ K,hWit.le,?_⟩
  intro r₂ hr₂
  obtain ⟨hC,hC'⟩ := hAll r₂ hr₂
  have hR := hBγ.trans_le hC
  refine ⟨hR.le,by linarith only [hR,hWit],?_⟩
  intro hEPI
  have hSharp := hC' hEPI
  have hR' := hPγ.trans_le hSharp
  refine ⟨hR'.le,?_⟩
  change (0.44924 : ℝ) < r₂-(cascadeGaussianGridWitnessPoint Δ M δ K).1.2
  linarith only [hSharp,hRate,hGapγ]

/-- The elementary and EPI-sharpened explicit finite-alphabet
disproofs of manuscript Theorem 3(2), from the certified comparisons. -/
theorem cascade_manuscript_theorem_three_explicit (hNum : CascadeGaussianGridNumericalCertificate) :
    ∃ ε A : ℝ, 0 < ε ∧
      ∀ (δ : ℝ) (K : ℕ), 0 < δ → δ < ε → A ≤ (K : ℝ)*δ →
        let Δ : ℝ := 1/200
        let M := 1800
        let P := cascadeGaussianGridSource Δ M
        let a := cascadeGridValue Δ M
        let d := cascadeRealSquaredDistortion a a
        let W := cascadeGaussianGridWitnessPoint Δ M δ K
        W.1 ∈ cascadeOuterBound P d W.2 ∧ W.1.2 ≤ 1.29534 ∧
          ∀ r₂, IsCascadeAchievable P d W.1.1 r₂ W.2 →
            (1.45337 : ℝ) ≤ r₂ ∧ (0.15803 : ℝ) < r₂-W.1.2 ∧
              (CascadeGaussianVectorEPI → (1.74457 : ℝ) ≤ r₂ ∧ (0.44924 : ℝ) < r₂-W.1.2) := by
  have hL : ((1800 : ℕ) : ℝ)*(1/200) = 9 := by norm_num
  have h := explicit_grid_of_certified_comparisons (1/200) 1800 (by norm_num)
  rw [hL] at h
  exact h hNum

end InfoTheory.PaperProofs.CascadeRateDistortion
