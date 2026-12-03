import InfoTheory.PaperProofs.CantorMmseMidpointSupport.FiniteClusterLaw
import InfoTheory.PaperProofs.CantorMmseMidpointSupport.Faithfulness
import InfoTheory.PaperProofs.CantorMmseMidpointSupport.Profile

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

namespace InfoTheory.PaperProofs.CantorMmseMidpoint

noncomputable section

/-- The cluster profile is the limit of the increasing finite-cluster
risks at fixed SNR, with the original noise variance one. -/
def cantorClusterProfile (M : ℕ) (γ : ℝ) : ℝ≥0∞ :=
  ⨆ k, ENNReal.ofReal γ * mmse (cantorClusterLaw M k) γ

theorem cantorClusterProfile_limit {M : ℕ} (hM : 2 ≤ M) (γ : ℝ) :
    Tendsto (fun k : ℕ => ENNReal.ofReal γ * mmse (cantorClusterLaw M k) γ)
      atTop (𝓝 (cantorClusterProfile M γ)) :=
  tendsto_atTop_iSup (fun _ _ h => mul_le_mul' le_rfl (cantorClusterLaw_mmse_monotone hM γ h))

/-- The lower quadrature bracket transfers to the infinite-cluster profile
by the exact law comparison, for every finite approximation. -/
theorem scaled_finiteCantorLaw_le_clusterProfile {M : ℕ} (hM : 2 ≤ M)
    (m r : ℕ) (γ : ℝ) (hγ : 0 < γ) :
    ENNReal.ofReal γ * mmse (finiteCantorLaw M m r) γ ≤ cantorClusterProfile M γ :=
  (cantorClusterLaw_scaled_mmse_fineTail hM m r γ hγ).2.2.1.trans
    (le_iSup (fun k => ENNReal.ofReal γ * mmse (cantorClusterLaw M k) γ) m)

/-- The estimator (y/sqrt{gamma}) bounds every cluster profile by one. -/
theorem cantorClusterProfile_le_one {M : ℕ} (γ : ℝ) (hγ : 0 < γ) :
    cantorClusterProfile M γ ≤ 1 := by
  refine iSup_le fun k => ?_
  have hprob : IsProbabilityMeasure (cantorClusterLaw M k) := by
    unfold cantorClusterLaw cantorLaw
    infer_instance
  calc
    _ ≤ ENNReal.ofReal γ * ENNReal.ofReal γ⁻¹ :=
      mul_le_mul' le_rfl (mmse_le_inv _ hγ)
    _ = 1 := by rw [← ENNReal.ofReal_mul hγ.le, mul_inv_cancel₀ hγ.ne', ENNReal.ofReal_one]

/-- The profile floor and the finite quadrature enclosures in Lemma 3,
using the actual infinite and finite laws with unit Gaussian noise. -/
theorem cantorClusterProfile_midpoint_enclosure {M : ℕ} (hM : 3 ≤ M)
    (m r : ℕ) (γ : ℝ) (hγ : 0 < γ) {h : ℝ} (hh : 0 < h) (K : ℕ) :
    let A := (M : ℝ)^m
    let c := √γ * A / 2
    let f := finiteMMSEIntegrand (finiteCantorAtom M m r)
      (finiteGaussianWeights (finiteCantorMass m r)) (√γ)
    let C (k : ℕ) := (deriv (deriv f)) '' Icc (c-(k+1 : ℝ)*h) (c-(k : ℝ)*h)
    let L := (K : ℝ)*h-c
    let risk := γ * (mmse (finiteCantorLaw M m r) γ).toReal
    risk ≤ (cantorClusterProfile M γ).toReal ∧
    2*γ*(∑ k ∈ Finset.range K,
      max 0 (h*f (c-(k+1/2 : ℝ)*h)+h^3/24*sInf (C k))) ≤ risk ∧
    (0 < L → risk ≤ 2*γ*((∑ k ∈ Finset.range K,
      (h*f (c-(k+1/2 : ℝ)*h)+h^3/24*sSup (C k)))+A^2/4*Real.exp (-L^2/2))) := by
  have h12 : 1 ≤ M := by omega
  obtain ⟨hlo,hhi⟩ := finiteCantorLaw_midpoint_enclosure M m r h12 γ hγ.le hh K
  refine ⟨?_, hlo, fun hL => hhi hL.le⟩
  have h := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
    (cantorClusterProfile_le_one γ hγ))
    (scaled_finiteCantorLaw_le_clusterProfile (show 2 ≤ M by omega) m r γ hγ)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hγ.le] using h

theorem cantorClusterProfile_le_cluster_tail {M : ℕ} (hM : 3 ≤ M)
    (m : ℕ) (γ : ℝ) (hγ : 0 < γ) :
    cantorClusterProfile M γ ≤
      ENNReal.ofReal γ * mmse (cantorClusterLaw M m) γ +
      ENNReal.ofReal γ * clusterRiskTail ((M : ℝ)^m) (((M : ℝ)-2)*(M : ℝ)^m) (√γ) := by
  apply iSup_le
  intro k
  let n := k-m
  have hk : k ≤ m+n := by dsimp [n]; omega
  have hM₂ : 2 ≤ M := by omega
  have hcmp := (cantor_scaled_mmse_cluster_bounds hM m n γ hγ).2
  rw [← cantorClusterLaw_scaled_mmse_eq hM₂ (m+n) γ hγ.le] at hcmp
  exact (mul_le_mul' le_rfl (cantorClusterLaw_mmse_monotone hM₂ γ hk)).trans hcmp

/-- The cluster limit and the published Wu–Verdú log-SNR profile are the
same function, after exponentiating the latter's log-SNR coordinate. -/
theorem cantorClusterProfile_eq_wuVerdu {M : ℕ} (hM : 2 ≤ M) {ψ : ℝ → ℝ}
    (hprofile : WuVerduGaussianProfile M (fun v => (mmse (cantorLaw M) v).toReal)
      (lowerMmseDim (cantorLaw M)) (upperMmseDim (cantorLaw M)) ψ)
    (γ : ℝ) (hγ : 0 < γ) :
    cantorClusterProfile M γ = ENNReal.ofReal (ψ (Real.log γ)) := by
  let τ := 2*Real.log (M : ℝ)
  let u (k : ℕ) := (k : ℝ)*τ+Real.log γ
  let f := logSnrMmse (fun v => (mmse (cantorLaw M) v).toReal)
  have hM₁ : (1 : ℝ) < M := by exact_mod_cast (show 1 < M by omega)
  have hM₀ : (0 : ℝ) < M := zero_lt_one.trans hM₁
  have hτ : 0 < τ := mul_pos two_pos (Real.log_pos hM₁)
  have hν : IsProbabilityMeasure (cantorLaw M) := by unfold cantorLaw; infer_instance
  obtain ⟨hper,_,happrox,_,_,_,_⟩ := hprofile
  have hu : Tendsto u atTop atTop :=
    tendsto_atTop_add_const_right _ _ (Tendsto.atTop_mul_const hτ tendsto_natCast_atTop_atTop)
  have hp (k : ℕ) : ψ (u k) = ψ (Real.log γ) := by
    simpa only [u, add_comm ((k : ℝ)*τ), nsmul_eq_mul] using
      (hper.nsmul k) (Real.log γ)
  have hreal : Tendsto (fun k => f (u k)) atTop (𝓝 (ψ (Real.log γ))) := by
    have h := (happrox.comp hu).add (tendsto_const_nhds (x := ψ (Real.log γ)))
    simpa only [Function.comp_apply, hp, sub_add_cancel, zero_add, f] using h
  have hseq (k : ℕ) : Real.exp (u k) = γ*((M : ℝ)^k)^2 := by
    rw [show u k = ((k : ℝ)*Real.log (M : ℝ)) + ((k : ℝ)*Real.log (M : ℝ)) + Real.log γ by dsimp [u,τ]; ring,
      Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_log hM₀, Real.exp_log hγ]
    ring
  have hs (k : ℕ) :
      ENNReal.ofReal (f (u k)) = ENNReal.ofReal γ * mmse (cantorClusterLaw M k) γ := by
    have hfin : mmse (cantorLaw M) (Real.exp (u k)) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (mmse_le_inv _ (Real.exp_pos _))
    rw [show f (u k) = Real.exp (u k)*(mmse (cantorLaw M) (Real.exp (u k))).toReal from rfl,
      ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_toReal hfin, hseq,
      cantorClusterLaw_scaled_mmse_eq hM k γ hγ.le]
  have hlim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  exact tendsto_nhds_unique (cantorClusterProfile_limit hM γ)
    (hlim.congr (fun k => hs k))

end

end InfoTheory.PaperProofs.CantorMmseMidpoint
