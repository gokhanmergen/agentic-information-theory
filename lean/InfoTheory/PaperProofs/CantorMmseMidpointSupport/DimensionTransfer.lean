import InfoTheory.PaperProofs.CantorMmseMidpointSupport.ClusterProfile

open MeasureTheory Real Set
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.CantorMmseMidpoint

noncomputable section

/-- Every cluster value in the positive-SNR period is bounded above
by the upper MMSE dimension. -/
theorem cantorClusterProfile_le_upper_at {M : ℕ} (hM : 2 ≤ M) {ψ : ℝ → ℝ}
    (hprofile : WuVerduGaussianProfile M (fun γ => (mmse (cantorLaw M) γ).toReal)
      (lowerMmseDim (cantorLaw M)) (upperMmseDim (cantorLaw M)) ψ)
    {γ : ℝ} (hγ : γ ∈ Icc 1 ((M : ℝ)^2)) :
    cantorClusterProfile M γ ≤ upperMmseDim (cantorLaw M) := by
  have hγpos := zero_lt_one.trans_le hγ.1
  have hEq := cantorClusterProfile_eq_wuVerdu hM hprofile γ hγpos
  rcases hprofile with ⟨_, hrange, _, _, _, hupper, _⟩
  have hlog := Real.log_le_log hγpos hγ.2
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  have hmem : ψ (Real.log γ) ∈ ψ '' Icc 0 (2 * Real.log (M : ℝ)) :=
    mem_image_of_mem _ ⟨Real.log_nonneg hγ.1, hlog⟩
  have hbounded : BddAbove (ψ '' Icc 0 (2 * Real.log (M : ℝ))) :=
    ⟨1, by rintro _ ⟨u, _, rfl⟩; exact (hrange u).2⟩
  rw [hEq, hupper]
  exact ENNReal.ofReal_le_ofReal (le_csSup hbounded hmem)

/-- The real midpoint lower expression checked by the Arb certificate.
The cell extrema refer to the second derivative of the exact finite-law
posterior-variance density. -/
def finiteCantorMidpointLower (M m r : ℕ) (γ h : ℝ) (K : ℕ) : ℝ :=
  let c := √γ * (M : ℝ)^m / 2
  let f := finiteMMSEIntegrand (finiteCantorAtom M m r)
    (finiteGaussianWeights (finiteCantorMass m r)) (√γ)
  let C (k : ℕ) := (deriv (deriv f)) '' Icc (c-(k+1 : ℝ)*h) (c-(k : ℝ)*h)
  2*γ*(∑ k ∈ Finset.range K,
    max 0 (h*f (c-(k+1/2 : ℝ)*h)+h^3/24*sInf (C k)))

/-- Convert the certified finite quadrature comparison to the actual scaled
finite-law risk. -/
theorem finiteCantorMidpointLower_le_scaledMmse {M : ℕ} (hM : 3 ≤ M)
    (m r : ℕ) (γ : ℝ) (hγ : 0 < γ) {h : ℝ} (hh : 0 < h) (K : ℕ) :
    ENNReal.ofReal (finiteCantorMidpointLower M m r γ h K) ≤
      ENNReal.ofReal γ * mmse (finiteCantorLaw M m r) γ := by
  obtain ⟨_, hlo, _⟩ := cantorClusterProfile_midpoint_enclosure hM m r γ hγ hh K
  have hlo' : finiteCantorMidpointLower M m r γ h K ≤
      γ * (mmse (finiteCantorLaw M m r) γ).toReal := hlo
  have hfin : ENNReal.ofReal γ * mmse (finiteCantorLaw M m r) γ ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      ((scaled_finiteCantorLaw_le_clusterProfile (show 2 ≤ M by omega) m r γ hγ).trans
        (cantorClusterProfile_le_one γ hγ))
  calc
    _ ≤ ENNReal.ofReal (γ * (mmse (finiteCantorLaw M m r) γ).toReal) :=
      ENNReal.ofReal_le_ofReal hlo'
    _ = _ := by
      have hr : (ENNReal.ofReal γ * mmse (finiteCantorLaw M m r) γ).toReal =
          γ * (mmse (finiteCantorLaw M m r) γ).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hγ.le]
      rw [← hr, ENNReal.ofReal_toReal hfin]

/-- The base-four portion of Theorem 2. The only numerical input is the
finite lower midpoint comparison for the eight actual atoms, 240 cells of
width 1/40 over [-4,2]. Wu and Verdú (2011), Theorems 4 and 16 and Appendix F
Lemma 9 supply the log-profile facts. Guo et al. (2011), Proposition 7 supplies
positive-SNR continuity. -/
theorem theorem2_base4 {ψ : ℝ → ℝ}
    (hprofile : WuVerduGaussianProfile 4 (fun γ => (mmse (cantorLaw 4) γ).toReal)
      (lowerMmseDim (cantorLaw 4)) (upperMmseDim (cantorLaw 4)) ψ)
    (hcontinuous : ContinuousOn (fun γ => (mmse (cantorLaw 4) γ).toReal) (Ioi 0))
    (hcertificate : (0.53637197433 : ℝ) ≤ finiteCantorMidpointLower 4 1 2 1 (1/40) 240) :
    let finite := ENNReal.ofReal 1 * mmse (finiteCantorLaw 4 1 2) 1
    let d := ENNReal.ofReal (Real.log 2 / Real.log 4)
    cantorClusterProfile 4 1 ≤ upperMmseDim (cantorLaw 4) ∧
      finite ≤ cantorClusterProfile 4 1 ∧ ENNReal.ofReal 0.53637197433 ≤ finite ∧
      d = ENNReal.ofReal (1/2) ∧ d < ENNReal.ofReal 0.53637197433 ∧
      lowerMmseDim (cantorLaw 4) < d ∧ d < upperMmseDim (cantorLaw 4) := by
  dsimp only
  have htop := cantorClusterProfile_le_upper_at (by decide : 2 ≤ 4) hprofile
    (show (1 : ℝ) ∈ Icc 1 ((4 : ℝ)^2) by norm_num [Set.mem_Icc])
  have hmiddle := scaled_finiteCantorLaw_le_clusterProfile (by decide : 2 ≤ 4) 1 2 1 one_pos
  have hfloor := (ENNReal.ofReal_le_ofReal hcertificate).trans
    (finiteCantorMidpointLower_le_scaledMmse (by decide : 3 ≤ 4) 1 2 1 one_pos
      (by norm_num : (0 : ℝ) < 1/40) 240)
  have hd : Real.log 2 / Real.log 4 = 1/2 := by
    rw [show (4 : ℝ) = (2 : ℝ)^2 by norm_num, Real.log_pow]
    field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
    norm_num
  have hdlt : ENNReal.ofReal (Real.log 2 / Real.log 4) < ENNReal.ofReal 0.53637197433 := by
    rw [hd]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)).mpr (by norm_num)
  have hu := hdlt.trans_le (hfloor.trans (hmiddle.trans htop))
  exact ⟨htop, hmiddle, hfloor, congrArg ENNReal.ofReal hd, hdlt,
    cantor_lower_lt_dimension_of_profile (by decide : 3 ≤ 4) hprofile hcontinuous hu, hu⟩

/-- The base-three peak in Theorem 2, from the finite Arb midpoint lower
comparison with 128 atoms and 722 cells of width 1/70. The profile premise
is Wu and Verdú (2011), Theorems 4 and 16 and Appendix F, Lemma 9. -/
theorem theorem2_base3_peak {ψ : ℝ → ℝ}
    (hprofile : WuVerduGaussianProfile 3 (fun γ => (mmse (cantorLaw 3) γ).toReal)
      (lowerMmseDim (cantorLaw 3)) (upperMmseDim (cantorLaw 3)) ψ)
    (hcertificate : (0.640861973342 : ℝ) ≤
      finiteCantorMidpointLower 3 2 5 (11412365/10000000) (1/70) 722) :
    let γ := (11412365/10000000 : ℝ)
    let finite := ENNReal.ofReal γ * mmse (finiteCantorLaw 3 2 5) γ
    cantorClusterProfile 3 γ ≤ upperMmseDim (cantorLaw 3) ∧
      finite ≤ cantorClusterProfile 3 γ ∧ ENNReal.ofReal 0.640861973342 ≤ finite := by
  have hpos : (0 : ℝ) < 11412365/10000000 := by norm_num
  dsimp only
  exact ⟨cantorClusterProfile_le_upper_at (by decide : 2 ≤ 3) hprofile
      (show (11412365/10000000 : ℝ) ∈ Icc 1 ((3 : ℝ)^2) by norm_num [Set.mem_Icc]),
    scaled_finiteCantorLaw_le_clusterProfile (by decide : 2 ≤ 3) 2 5 _ hpos,
    (ENNReal.ofReal_le_ofReal hcertificate).trans
      (finiteCantorMidpointLower_le_scaledMmse (by decide : 3 ≤ 3) 2 5 _ hpos
        (by norm_num : (0 : ℝ) < 1/70) 722)⟩

/-- The strict oscillation at base three follows from the certified peak
and log-dimension comparison, using the published profile average. -/
theorem theorem2_base3_strict_oscillation {ψ : ℝ → ℝ}
    (hprofile : WuVerduGaussianProfile 3 (fun γ => (mmse (cantorLaw 3) γ).toReal)
      (lowerMmseDim (cantorLaw 3)) (upperMmseDim (cantorLaw 3)) ψ)
    (hcontinuous : ContinuousOn (fun γ => (mmse (cantorLaw 3) γ).toReal) (Ioi 0))
    (hcertificate : (0.640861973342 : ℝ) ≤
      finiteCantorMidpointLower 3 2 5 (11412365/10000000) (1/70) 722)
    (hlog : Real.log 2 / Real.log 3 < 0.640861973342) :
    lowerMmseDim (cantorLaw 3) < ENNReal.ofReal (Real.log 2 / Real.log 3) ∧
      ENNReal.ofReal (Real.log 2 / Real.log 3) < upperMmseDim (cantorLaw 3) := by
  obtain ⟨hupper, hprofilePeak, hfinitePeak⟩ := theorem2_base3_peak hprofile hcertificate
  have hd : 0 ≤ Real.log 2 / Real.log 3 :=
    div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))
  have hu := ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hd).mpr hlog).trans_le
    (hfinitePeak.trans (hprofilePeak.trans hupper))
  exact ⟨cantor_lower_lt_dimension_of_profile (by decide : 3 ≤ 3) hprofile hcontinuous hu, hu⟩

end

end InfoTheory.PaperProofs.CantorMmseMidpoint
