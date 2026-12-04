module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixActualStageBound
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixStageLanding

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis

noncomputable section

universe u

variable {H A Y : Type u} [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
    [MeasurableSpace H] [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y]
    {M : MacroscopicExperiment H A Y} {i : H} (B : FixedChernoffBasis M i)

variable (start : B.support) (st : FixedPrefixDeploymentStages A) (q : ℝ≥0∞) (L : ℝ)

local notation "T" => B.fixedPrefixLaunch start st q L
local notation "tr" => launchTrace (Y := Y)
local notation "gain" => B.deploymentGain
local notation "hG" => B.deploymentGain_measurable
local notation "ν" => B.launchPrefixLaw start st q L i

/-- A violation realized on one of this stage's live epochs. An epoch
that the stopped controller never reaches has no contribution. -/
def launchStageBad (k : ℕ) : Set (LaunchOutcomes Y) :=
  {ω | ∃ j < st.core.length, ω ∈ (T).epochReached tr gain hG k j ∧
    ∃ c ∈ st.core, ∃ s : ℕ,
      (T).epochEntry tr gain hG k j ω+s ≤ (T).epochExit tr gain hG k j ω ∧
      st.radius k < |(T).observedCoordinate tr gain hG c ((T).epochEntry tr gain hG k j ω+s) ω-
        (T).observedCoordinate tr gain hG c ((T).epochEntry tr gain hG k j ω) ω+
        (if c = (T).stageAction k j then (s:ℝ) else 0)|}

theorem launchStageBad_probability_le (k : ℕ) (u C K : ℝ)
    (reference : LaunchOutcomes Y) (hr : 0 < st.core.length)
    (hu : 1 < u) (hK : 0 < K)
    (hC : 144*K*(16*(st.core.length:ℝ))^2 ≤ C^2)
    (hCore : ∀ a ∈ st.core, a ∈ B.support)
    (hLocalCap : st.localCap k = ⌈2*u⌉₊)
    (hRad : st.radius k = phaseAMargin C u/(16*(st.core.length:ℝ)))
    (hMom : let t := st.radius k/(2*K*(st.localCap k:ℝ))
      0 < t ∧ ∀ (c : B.support) a,
        (∫⁻ y, ENNReal.ofReal (Real.exp (t * B.launchCenteredReward (Sum.inl c) a y)) ∂M.law i a) ≤
          ENNReal.ofReal (Real.exp (K*t^2)) ∧
        (∫⁻ y, ENNReal.ofReal (Real.exp (-t * B.launchCenteredReward (Sum.inl c) a y)) ∂M.law i a) ≤
          ENNReal.ofReal (Real.exp (K*t^2))) :
    (ν).real (B.launchStageBad start st q L k) ≤
      (2*(st.core.length:ℝ)*(Fintype.card B.support:ℝ))*u^(-12:ℤ) := by
  let J := Fin st.core.length × B.support
  let F (p : J) := (T).epochReached tr gain hG k p.1.val ∩
    {ω | ∃ s : ℕ, (T).epochEntry tr gain hG k p.1.val ω+s ≤ (T).epochExit tr gain hG k p.1.val ω ∧
      st.radius k < |(T).observedCoordinate tr gain hG p.2.val ((T).epochEntry tr gain hG k p.1.val ω+s) ω-
        (T).observedCoordinate tr gain hG p.2.val ((T).epochEntry tr gain hG k p.1.val ω) ω+
          (if p.2.val = (T).stageAction k p.1.val then (s:ℝ) else 0)|}
  have hSub : B.launchStageBad start st q L k ⊆ ⋃ j : J, F j := by
    rintro ω ⟨j,hj,hLive,c,hc,s,hS,hBad⟩
    exact mem_iUnion.mpr ⟨(⟨j,hj⟩,⟨c,hCore c hc⟩),hLive,s,hS,hBad⟩
  have hEach (p : J) : ν (F p) ≤ ENNReal.ofReal (2*u^(-12:ℤ)) := by
    have hAct : (T).stageAction k p.1.val ∈ B.support :=
      hCore _ ((T).stageAction_mem_core k p.1.val hr)
    have hProb := B.launch_phaseA_epoch_bound start st q L k p.1.val p.2 reference u C K hr hu hK hC
      hLocalCap hRad hAct ⟨hMom.1,hMom.2 p.2⟩
    letI : IsProbabilityMeasure ν := B.launchPrefixLaw_probability start st q L i
    exact hProb.trans (by simpa only [mul_one] using
      (mul_le_mul_of_nonneg_left (prob_le_one (μ := ν) (s := (T).epochReached tr gain hG k p.1.val))
        (show (0:ℝ≥0∞) ≤ ENNReal.ofReal (2*u^(-12:ℤ)) from bot_le)))
  have hBound :
      ν (B.launchStageBad start st q L k) ≤
        ENNReal.ofReal ((2*(st.core.length:ℝ)*(Fintype.card B.support:ℝ))*u^(-12:ℤ)) := by
    calc
      _ ≤ ν (⋃ j : J,F j) := measure_mono hSub
      _ ≤ ∑' j : J,ν (F j) := measure_iUnion_le F
      _ ≤ ∑' _j : J, ENNReal.ofReal (2*u^(-12:ℤ)) := ENNReal.tsum_le_tsum hEach
      _ = _ := by
        simp only [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
        congr 1
        simp only [J,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
        ring
  rw [measureReal_def]
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound
  rwa [ENNReal.toReal_ofReal (by positivity)] at h

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis
