module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixStageAbortBound
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentRestart
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixPhaseAExit

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis

noncomputable section

universe u

variable {H A Y : Type u} [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
    [MeasurableSpace H] [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y]
    {M : MacroscopicExperiment H A Y} {i : H} (B : FixedChernoffBasis M i)

/-- Select the constant in the stage margin uniformly from the
local exponential moments of the original likelihoods. -/
theorem exists_launchStage_probability_constants (start : B.support) (r : ℕ) (hr : 0<r)
    (hExp : ∀ a (k : Rival i), 0 ∈ interior (integrableExpSet (B.deploymentGain a k) (M.law i a))) :
    ∃ b K C : ℝ, 0 < b ∧ 0 < K ∧ 0 < C ∧
      144*K*(16*(r:ℝ))^2 ≤ C^2 ∧
      ∀ (t : ℝ), t ∈ Icc (0:ℝ) b → ∀ (c : B.support) a,
        (∫⁻ y, ENNReal.ofReal (Real.exp (t*B.launchCenteredReward (Sum.inl c) a y)) ∂M.law i a) ≤
          ENNReal.ofReal (Real.exp (K*t^2)) ∧
        (∫⁻ y, ENNReal.ofReal (Real.exp (-t*B.launchCenteredReward (Sum.inl c) a y)) ∂M.law i a) ≤
          ENNReal.ofReal (Real.exp (K*t^2)) := by
  letI : Nonempty A := ⟨start.val⟩
  letI : Nonempty (B.support ⊕ Rival i) := ⟨Sum.inl start⟩
  let P (a : A) := M.law i a
  letI (a : A) : IsProbabilityMeasure (P a) := inferInstanceAs (IsProbabilityMeasure (M.law i a))
  obtain ⟨b,K,hb,hK,hMGF⟩ := exists_uniform_centered_reward_exponential_bound P
    B.launchCenteredReward (fun j a => B.launchCenteredReward_interior j a hExp)
    B.launchCenteredReward_mean
  let c := 144*K*(16*(r:ℝ))^2
  have h₀ : 0≤c := by dsimp only [c]; positivity
  let C := Real.sqrt c+1
  have hC : 0<C := by dsimp only [C]; linarith [Real.sqrt_nonneg c]
  have hMargin : c≤C^2 := by
    have hs := Real.sq_sqrt h₀
    dsimp only [C]
    nlinarith [Real.sqrt_nonneg c]
  refine ⟨b,K,C,hb,hK,hC,hMargin,?_⟩
  intro t ht c a
  exact hMGF t ht (Sum.inl c) a

/-- A bound of order (x₀ L)⁻¹² for the first stage implies the
restart budget of order (L+1)⁻⁴. -/
theorem stageZero_probability_le_restart_scale {x₀ L : ℝ} (hx₀ : 0<x₀) (hL : 1≤L) :
    (x₀*L)^(-12:ℤ) ≤ (16*x₀^(-12:ℤ))/(L+1)^4 := by
  have hL₀ : 0<L := zero_lt_one.trans_le hL
  rw [mul_zpow]
  have h : L^(-12:ℤ) ≤ 16/(L+1)^4 := by
    have hpow : (L+1)^4 ≤ (2*L)^4 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 4
    have hpow' : L^4 ≤ L^12 := pow_le_pow_right₀ hL (by norm_num)
    have he : (L+1)^4 ≤ 16*L^12 := by
      calc
        _ ≤ (2*L)^4 := hpow
        _ = 16*L^4 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow' (by norm_num)
    rw [zpow_neg]
    change (L^12)⁻¹ ≤ _
    rw [← one_div]
    exact (div_le_div_iff₀ (by positivity : (0:ℝ)<L^12) (by positivity : 0<(L+1)^4)).2
      (by simpa only [one_mul] using he)
  calc
    _ ≤ x₀^(-12:ℤ)*(16/(L+1)^4) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

variable (start : B.support) (st : FixedPrefixDeploymentStages A) (q : ℝ≥0∞) (L : ℝ)

local notation "T" => B.fixedPrefixLaunch start st q L
local notation "tr" => launchTrace (Y := Y)
local notation "gain" => B.deploymentGain
local notation "hG" => B.deploymentGain_measurable
local notation "ν" => B.launchPrefixLaw start st q L i

/-- Restrict the probability estimate to the mass of reaching the
stage, rather than using the probability of the full sample space. -/
theorem launchStageBad_conditional_le (k : ℕ) (u C K : ℝ)
    (reference : LaunchOutcomes Y) (hr : 0 < st.core.length)
    (hu : 1 < u) (hK : 0 < K)
    (hC : 144*K*(16*(st.core.length:ℝ))^2 ≤ C^2)
    (hCore : ∀ a ∈ st.core, a ∈ B.support)
    (hLocalCap : st.localCap k = ⌈2*u⌉₊)
    (hRad : st.radius k = phaseAMargin C u/(16*(st.core.length:ℝ)))
    (hMom : let t := st.radius k/(2*K*(st.localCap k:ℝ))
      0 < t ∧ ∀ (c : B.support) a,
        (∫⁻ y, ENNReal.ofReal (Real.exp (t*B.launchCenteredReward (Sum.inl c) a y)) ∂M.law i a) ≤
          ENNReal.ofReal (Real.exp (K*t^2)) ∧
        (∫⁻ y, ENNReal.ofReal (Real.exp (-t*B.launchCenteredReward (Sum.inl c) a y)) ∂M.law i a) ≤
          ENNReal.ofReal (Real.exp (K*t^2))) :
    ν (B.launchStageBad start st q L k) ≤
      ENNReal.ofReal ((2*(st.core.length:ℝ)*(Fintype.card B.support:ℝ))*u^(-12:ℤ)) *
        ν ((T).epochReached tr gain hG k 0) := by
  let J := Fin st.core.length × B.support
  let E := (T).epochReached tr gain hG k 0
  let F (p : J) := (T).epochReached tr gain hG k p.1.val ∩
    {ω | ∃ s : ℕ, (T).epochEntry tr gain hG k p.1.val ω+s ≤ (T).epochExit tr gain hG k p.1.val ω ∧
      st.radius k < |(T).observedCoordinate tr gain hG p.2.val ((T).epochEntry tr gain hG k p.1.val ω+s) ω-
        (T).observedCoordinate tr gain hG p.2.val ((T).epochEntry tr gain hG k p.1.val ω) ω+
          (if p.2.val = (T).stageAction k p.1.val then (s:ℝ) else 0)|}
  have hSub : B.launchStageBad start st q L k ⊆ ⋃ j : J, F j := by
    rintro ω ⟨j,hj,hLive,c,hc,s,hS,hBad⟩
    exact mem_iUnion.mpr ⟨(⟨j,hj⟩,⟨c,hCore c hc⟩),hLive,s,hS,hBad⟩
  have hEach (p : J) : ν (F p) ≤ ENNReal.ofReal (2*u^(-12:ℤ))*ν E := by
    have hAct : (T).stageAction k p.1.val ∈ B.support :=
      hCore _ ((T).stageAction_mem_core k p.1.val hr)
    have hProb := B.launch_phaseA_epoch_bound start st q L k p.1.val p.2 reference u C K hr hu hK hC
      hLocalCap hRad hAct ⟨hMom.1,hMom.2 p.2⟩
    refine hProb.trans (mul_le_mul_of_nonneg_left (measure_mono ?_) bot_le)
    intro ω hω
    exact ((T).epochFirstEntry_le_entry_of_reached tr gain hG ω k p.1.val hr hω).trans_lt hω
  calc
    _ ≤ ν (⋃ j : J,F j) := measure_mono hSub
    _ ≤ ∑' j : J,ν (F j) := measure_iUnion_le F
    _ ≤ ∑' _j : J, ENNReal.ofReal (2*u^(-12:ℤ))*ν E := tsum_le_tsum hEach
    _ = _ := by
      simp only [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      rw [← mul_assoc,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
      congr 2
      simp only [J,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
      ring

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis
