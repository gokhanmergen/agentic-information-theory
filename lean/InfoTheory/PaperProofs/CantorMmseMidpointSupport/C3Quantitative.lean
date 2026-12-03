import InfoTheory.PaperProofs.CantorMmseMidpointSupport.C3PeriodFloor
import InfoTheory.PaperProofs.CantorMmseMidpointSupport.GaussianClusterTail

open MeasureTheory Real Set
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.CantorMmseMidpoint

noncomputable section

/-- The finite upper midpoint expression, including the remainder on
the omitted half-line. -/
def finiteCantorMidpointUpper (M m r : ℕ) (γ h : ℝ) (K : ℕ) : ℝ :=
  let A := (M : ℝ)^m
  let c := √γ*A/2
  let f := finiteMMSEIntegrand (finiteCantorAtom M m r)
    (finiteGaussianWeights (finiteCantorMass m r)) (√γ)
  let C (k : ℕ) := (deriv (deriv f)) '' Icc (c-(k+1 : ℝ)*h) (c-(k : ℝ)*h)
  let L := (K : ℝ)*h-c
  2*γ*((∑ k ∈ Finset.range K,
    (h*f (c-(k+1/2 : ℝ)*h)+h^3/24*sSup (C k)))+A^2/4*Real.exp (-L^2/2))

private def troughSNR : ℝ := 34851219/10000000

private def troughCluster : ℝ :=
  let c := √troughSNR*9
  let a := c/2
  let p := Real.exp (-a^2/2)
  let m₁ := √(2/Real.pi)*p
  4*(p+a*m₁)+4*c*m₁+c^2*p

private def troughFine : ℝ :=
  troughSNR*(1/(8*(9:ℝ)^7))*max 1 ((troughSNR*(81/4)-1)^2)

/-- The single finite upper comparison certified in Arb, at the exact
trough SNR, 577 observation cells, and the two analytical error terms. -/
def C3TroughCertificate : Prop :=
  finiteCantorMidpointUpper 3 2 7 troughSNR (1/40) 577 +
    troughCluster + troughFine ≤ 0.621592728651

private theorem varianceFactor_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    max 1 ((a-1)^2) ≤ max 1 ((b-1)^2) := by
  by_cases h : 1 ≤ a
  · exact max_le_max le_rfl (pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_sub_right hab 1) _)
  · have hsq : (a-1)^2 ≤ 1 := by nlinarith [mul_nonneg ha (sub_nonneg.mpr (le_of_not_ge h))]
    rw [max_eq_left hsq]
    exact le_max_left _ _

/-- The finite midpoint and both analytical truncation errors bound
the cluster profile from above at the base-three trough. -/
theorem cantor3_profile_trough (hcert : C3TroughCertificate) :
    cantorClusterProfile 3 troughSNR ≤ ENNReal.ofReal 0.621592728651 := by
  change finiteCantorMidpointUpper 3 2 7 troughSNR (1/40) 577 +
    troughCluster + troughFine ≤ 0.621592728651 at hcert
  have hγ : 0 < troughSNR := by norm_num [troughSNR]
  have hS : √troughSNR ≤ 2 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by norm_num [troughSNR])
  have hL : 0 < (577 : ℝ)*(1/40) - √troughSNR*((3 : ℝ)^2)/2 := by norm_num; linarith
  have hquad := (cantorClusterProfile_midpoint_enclosure (by decide : 3 ≤ 3)
    2 7 troughSNR hγ (by norm_num : (0 : ℝ) < 1/40) 577).2.2 hL
  change troughSNR*(mmse (finiteCantorLaw 3 2 7) troughSNR).toReal ≤
    finiteCantorMidpointUpper 3 2 7 troughSNR (1/40) 577 at hquad
  have hprob : IsProbabilityMeasure (finiteCantorLaw 3 2 7) := ⟨by
    simp only [finiteCantorLaw, finiteAtomicLaw, sum_apply,
      smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (finiteCantorMass_pos 2 7 i).le),
      finiteCantorMass_sum, ENNReal.ofReal_one]⟩
  have hfin : mmse (finiteCantorLaw 3 2 7) troughSNR ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (mmse_le_inv _ hγ)
  have hquad' := ENNReal.ofReal_le_ofReal hquad
  rw [ENNReal.ofReal_mul hγ.le, ENNReal.ofReal_toReal hfin] at hquad'
  let variance (y : ℝ) := posteriorVariance (fun n =>
    gaussianPosteriorMoment (finiteCantorAtom 3 2 7)
      (finiteGaussianWeights (finiteCantorMass 2 7)) (√troughSNR) n y)
  let V := ⨆ y, variance y
  have hvar (y : ℝ) : variance y ∈ Icc 0 (((3:ℝ)^2)^2/4) := by
    simpa only [sub_zero,variance] using finite_posteriorVariance_mem_Icc
      (finiteCantorAtom 3 2 7) (finiteGaussianWeights (finiteCantorMass 2 7))
      (finiteGaussianWeights_pos _ (finiteCantorMass_pos 2 7)) (√troughSNR) y 0 ((3:ℝ)^2)
        (fun i => (finiteCantorAtom_mem_Icc 3 2 7 (by decide) i).1)
        (fun i => (finiteCantorAtom_mem_Icc 3 2 7 (by decide) i).2)
  have hbdd : BddAbove (Set.range variance) :=
    ⟨81/4, by rintro _ ⟨y,rfl⟩; exact (hvar y).2.trans (by norm_num)⟩
  have hv : 0 ≤ V := (hvar 0).1.trans (le_ciSup hbdd 0)
  have hv' : V ≤ 81/4 := ciSup_le fun y => (hvar y).2.trans (by norm_num)
  have hfactor := varianceFactor_mono (mul_nonneg hγ.le hv)
    (mul_le_mul_of_nonneg_left hv' hγ.le)
  have hfine := (cantorClusterLaw_scaled_mmse_fineTail (by decide : 2 ≤ 3)
    2 7 troughSNR hγ).2.2.2
  change ENNReal.ofReal troughSNR * mmse (cantorClusterLaw 3 2) troughSNR ≤
    ENNReal.ofReal troughSNR * mmse (finiteCantorLaw 3 2 7) troughSNR +
    ENNReal.ofReal (troughSNR * (((3:ℝ)-1)/(4*((3:ℝ)+1))) * (((3:ℝ)^7)⁻¹)^2) *
      ENNReal.ofReal (max 1 ((troughSNR*V-1)^2)) at hfine
  rw [show troughSNR * (((3:ℝ)-1)/(4*((3:ℝ)+1))) * (((3:ℝ)^7)⁻¹)^2 =
      troughSNR * (1/(8*(9:ℝ)^7)) by unfold troughSNR; norm_num] at hfine
  have hfine' : ENNReal.ofReal troughSNR * mmse (cantorClusterLaw 3 2) troughSNR ≤
      ENNReal.ofReal troughSNR * mmse (finiteCantorLaw 3 2 7) troughSNR +
        ENNReal.ofReal troughFine := by
    refine hfine.trans (add_le_add le_rfl ?_)
    unfold troughFine
    refine (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hfactor)).trans_eq ?_
    exact (ENNReal.ofReal_mul (by positivity)).symm
  have hcluster : ENNReal.ofReal troughSNR * clusterRiskTail 9 9 (√troughSNR) ≤
      ENNReal.ofReal troughCluster :=
    scaled_clusterRiskTail_le _ _ _ hγ (by norm_num) (by norm_num)
  have hquad₀ : 0 ≤ finiteCantorMidpointUpper 3 2 7 troughSNR (1/40) 577 :=
    (mul_nonneg hγ.le ENNReal.toReal_nonneg).trans hquad
  have hfine₀ : 0 ≤ troughFine := by unfold troughFine; positivity
  have hcluster₀ : 0 ≤ troughCluster := by unfold troughCluster; positivity
  calc
    _ ≤ ENNReal.ofReal troughSNR * mmse (cantorClusterLaw 3 2) troughSNR +
      ENNReal.ofReal troughSNR * clusterRiskTail 9 9 (√troughSNR) := by
      simpa only [Nat.cast_ofNat, show (3 : ℝ)^2 = 9 by norm_num,
        show ((3 : ℝ)-2)*9 = 9 by norm_num] using
        cantorClusterProfile_le_cluster_tail (by decide : 3 ≤ 3) 2 troughSNR hγ
    _ ≤ (ENNReal.ofReal (finiteCantorMidpointUpper 3 2 7 troughSNR (1/40) 577) +
          ENNReal.ofReal troughFine) + ENNReal.ofReal troughCluster :=
      add_le_add (hfine'.trans (add_le_add hquad' le_rfl)) hcluster
    _ ≤ _ := by
      rw [← ENNReal.ofReal_add hquad₀ hfine₀, ← ENNReal.ofReal_add (add_nonneg hquad₀ hfine₀) hcluster₀]
      exact ENNReal.ofReal_le_ofReal (by simpa only [add_right_comm] using hcert)

/-- The lower MMSE dimension is bounded by any point in one period,
using the audited definition of the Wu–Verdú limit profile. -/
theorem lowerMmseDim_le_clusterProfile_at {M : ℕ} (hM : 2 ≤ M) {ψ : ℝ → ℝ}
    (hp : WuVerduGaussianProfile M (fun γ => (mmse (cantorLaw M) γ).toReal)
      (lowerMmseDim (cantorLaw M)) (upperMmseDim (cantorLaw M)) ψ)
    {γ : ℝ} (hγ : γ ∈ Icc 1 ((M : ℝ)^2)) :
    lowerMmseDim (cantorLaw M) ≤ cantorClusterProfile M γ := by
  have hpos : 0 < γ := zero_lt_one.trans_le hγ.1
  rw [hp.2.2.2.2.1, cantorClusterProfile_eq_wuVerdu hM hp γ hpos]
  apply ENNReal.ofReal_le_ofReal
  apply csInf_le ⟨0, by rintro _ ⟨u,_,rfl⟩; exact (hp.2.1 u).1⟩
  apply mem_image_of_mem
  have hh := Real.log_le_log hpos hγ.2
  rw [Real.log_pow, Nat.cast_ofNat] at hh
  exact ⟨Real.log_nonneg hγ.1, hh⟩

/-- Quantitative base-three dimension enclosure and midpoint discrepancy.
All numerical premises are the finite midpoint, truncation, and log
comparisons checked by the directed Arb certificate. -/
theorem theorem2_base3_quantitative {ψ : ℝ → ℝ}
    (hp : WuVerduGaussianProfile 3 (fun γ => (mmse (cantorLaw 3) γ).toReal)
      (lowerMmseDim (cantorLaw 3)) (upperMmseDim (cantorLaw 3)) ψ)
    (hcross : ∀ m r, GaussianSingleCrossing (fun γ => (mmse (finiteCantorLaw 3 m r) γ).toReal))
    (hfloor : C3PeriodMidpointCertificate) (htrough : C3TroughCertificate)
    (hpeak : (0.640861973342 : ℝ) ≤
      finiteCantorMidpointLower 3 2 5 (11412365/10000000) (1/70) 722)
    (hlog : (0.621017740525+0.640861973342)/2 - Real.log 2/Real.log 3 ≥ 1.010336e-5) :
    let lower := (lowerMmseDim (cantorLaw 3)).toReal
    let upper := (upperMmseDim (cantorLaw 3)).toReal
    0.621017740525 ≤ lower ∧ lower ≤ 0.621592728651 ∧ 0.640861973342 ≤ upper ∧
      1.010336e-5 ≤ (lower+upper)/2 - Real.log 2/Real.log 3 := by
  dsimp only
  obtain ⟨hlone,huone⟩ := cantor_dims_le_one (by decide : 2 ≤ 3)
  have hufin := ne_top_of_le_ne_top ENNReal.one_ne_top huone
  have hlfin := ne_top_of_le_ne_top hufin hlone
  have hlo := ENNReal.toReal_mono hlfin (cantor3_lower_dimension_floor hp hfloor hcross)
  have hhi := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((lowerMmseDim_le_clusterProfile_at (by decide : 2 ≤ 3) hp
      (by norm_num [troughSNR, Set.mem_Icc])).trans (cantor3_profile_trough htrough))
  obtain ⟨h₁,h₂,h₃⟩ := theorem2_base3_peak hp hpeak
  have hu := ENNReal.toReal_mono hufin (h₃.trans (h₂.trans h₁))
  rw [ENNReal.toReal_ofReal (by norm_num)] at hlo hhi hu
  exact ⟨hlo, hhi, hu, by linarith only [hlo, hu, hlog]⟩

end
end InfoTheory.PaperProofs.CantorMmseMidpoint
