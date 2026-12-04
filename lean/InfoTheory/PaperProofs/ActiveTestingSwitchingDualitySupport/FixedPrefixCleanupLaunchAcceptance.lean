module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixCleanupLaunchRetention

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis

noncomputable section

universe u

variable {H A Y : Type u} [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
    [MeasurableSpace H] [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y]
    {M : MacroscopicExperiment H A Y} {i : H} (B : FixedChernoffBasis M i)

local notation "tr" => launchTrace (Y := Y)
local notation "gain" => B.deploymentGain
local notation "hGain" => B.deploymentGain_measurable

/-- Given a budget for phase-departure magnitudes, the actual terminal
core magnitude on the acceptance event costs at most that budget plus
the mean absolute variation of cyclic cleanup. If cyclic cleanup was
skipped, retention applies directly from the departure clock. -/
theorem exists_launchCoreTerminal_acceptance_bound (start : B.support)
    (hExp : ∀ a (j : Rival i), 0 ∈ interior (integrableExpSet (gain a j) (M.law i a))) :
    ∃ Cdur Cterm : ℝ≥0∞, Cdur ≠ ⊤ ∧ Cterm ≠ ⊤ ∧
    ∀ (st : FixedPrefixDeploymentStages A) (q : ℝ≥0∞) (L : ℝ),
      0 < st.core.length → st.core.Nodup →
      (∀ c ∈ st.core, c ∈ B.coreActions) →
      ∀ (X : LaunchOutcomes Y → ℝ), Measurable X → (∀ ω, 0 ≤ X ω) →
      let T := B.fixedPrefixLaunch start st q L
      let ν := B.launchPrefixLaw start st q L i
      let e := T.cleanupEntry tr gain hGain
      let f := T.cleanupExit tr gain hGain
      let d := T.cleanupDuration tr gain hGain
      let stop := (FiniteController.stopped
        (B.fixedPrefixLaunchController (R := LaunchSeed) start st q L) tr).time
      (∀ ω, 0 < d ω → ∀ c ∈ st.core, T.observedCoordinate tr gain hGain c (e ω) ω ≤ X ω) →
      ∀ (σ : LaunchOutcomes Y → ℕ) (E : Set (LaunchOutcomes Y)), MeasurableSet E →
      (∀ ω ∈ E, σ ω ≤ stop ω) →
      (∀ ω ∈ E, 0 < d ω → σ ω = e ω) →
      (∀ ω ∈ E, (∑ c ∈ st.core.toFinset, |T.observedCoordinate tr gain hGain c (σ ω) ω|) ≤ X ω) →
      (∀ ω ∈ E, ∀ n, (if 0 < d ω then f ω else σ ω) ≤ n → n < stop ω →
        ∃ b : B.support, b ∉ B.core ∧ B.launchAction start st q L n ω = b.val) →
      let v := 1+(∫⁻ ω, ENNReal.ofReal (X ω) ∂ν)
      (∫⁻ ω, (d ω:ℝ≥0∞) ∂ν) ≤ Cdur*v ∧
      (∫⁻ ω in E, ∑ c ∈ st.core.toFinset, ‖T.observedCoordinate tr gain hGain c (stop ω) ω‖ₑ ∂ν)
        ≤ Cterm*v := by
  classical
  obtain ⟨Cdur,J,hCdur,hJ,hMom,hDur⟩ := B.exists_launchCoreCleanup_duration_bounds start hExp
  let R := (Fintype.card A:ℝ≥0∞)
  let Cterm := 1+R*J*Cdur
  have hCterm : Cterm ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hJ) hCdur⟩
  refine ⟨Cdur,Cterm,hCdur,hCterm,?_⟩
  intro st q L hSize hUnique hCore X hX hX₀
  dsimp only
  intro hBudget σ E hE hσ hEntry hNorm hRoute
  let T := B.fixedPrefixLaunch start st q L
  let ν := B.launchPrefixLaw start st q L i
  let e := T.cleanupEntry tr gain hGain
  let f := T.cleanupExit tr gain hGain
  let d := T.cleanupDuration tr gain hGain
  let stop := (FiniteController.stopped
    (B.fixedPrefixLaunchController (R := LaunchSeed) start st q L) tr).time
  let seed := Measure.dirac (PUnit.unit : LaunchSeed)
  letI : IsProbabilityMeasure ν := B.launchPrefixLaw_probability start st q L i
  letI : IsProbabilityMeasure seed := by dsimp [seed]; infer_instance
  let pol := (T.controller gain hGain).policy seed
  let inc (c : A) := fun a y => B.fullReward a c y
  let U (c : A) (ω : LaunchOutcomes Y) :=
    ∑ n ∈ Finset.Ico (e ω) (f ω), ‖(tr).sampledReward pol (inc c) n ω‖ₑ
  let V := 1+(∫⁻ ω, ENNReal.ofReal (X ω) ∂ν)
  let after (ω : LaunchOutcomes Y) := if 0 < d ω then f ω else σ ω
  have hSupport (c : A) (hc : c ∈ st.core) : c ∈ B.support :=
    B.coreActions_subset (hCore c hc)
  have hD : (∫⁻ ω, (d ω:ℝ≥0∞) ∂ν) ≤ Cdur*V :=
    hDur st q L hSize hUnique hSupport X hX hX₀ hBudget
  refine ⟨hD,?_⟩
  have hIn (c : A) : Measurable (Function.uncurry (inc c)) :=
    measurable_from_prod_countable_right (fun a => B.fullReward_measurable a c)
  have hLaw := B.launchPrefixLaw_hasCausalLaw start st q L i
  have hU (c : A) (hc : c ∈ st.core) :
      (∫⁻ ω, U c ω ∂ν) ≤ J*(∫⁻ ω, (d ω:ℝ≥0∞) ∂ν) :=
    (tr).stopped_interval_absoluteReward_lintegral_le pol (M.law i) hLaw
      (hIn c) hJ (hMom c (hSupport c hc)) (T.cleanup_interval_predictable tr gain hGain)
  have hUm (c : A) : Measurable (U c) := by
    let G (n : ℕ) := {ω | e ω ≤ n ∧ n < f ω}
    have hU' : U c = (tr).selectedAbsoluteReward pol (inc c) G := by
      funext ω
      unfold CausalTrace.selectedAbsoluteReward
      rw [tsum_eq_sum (s := Finset.Ico (e ω) (f ω))]
      · apply Finset.sum_congr rfl
        intro n hn
        rw [indicator_of_mem (show ω ∈ G n from Finset.mem_Ico.mp hn)]
      · intro n hn
        exact indicator_of_notMem (fun hw : ω ∈ G n => hn (Finset.mem_Ico.mpr hw)) _
    rw [hU']
    exact (tr).measurable_selectedAbsoluteReward pol (hIn c) (T.cleanup_interval_predictable tr gain hGain)
  have hPoint : ∀ᵐ ω ∂ν, ω ∈ E →
      (∑ c ∈ st.core.toFinset, ‖T.observedCoordinate tr gain hGain c (stop ω) ω‖ₑ) ≤
        ENNReal.ofReal (X ω)+(∑ c ∈ st.core.toFinset, U c ω) := by
    filter_upwards [B.launchCoreCoordinate_ae_retained_interval start st q L] with ω hRet hw
    have ha : after ω ≤ stop ω := by
      by_cases h : 0 < d ω
      · rw [show after ω = f ω from ite_eq_left h]
        exact T.cleanupExit_le_stop tr gain hGain ω
      · rw [show after ω = σ ω from ite_eq_right h]
        exact hσ ω hw
    have hTerm (c : A) (hc : c ∈ st.core) :
        T.observedCoordinate tr gain hGain c (stop ω) ω =
          T.observedCoordinate tr gain hGain c (after ω) ω := by
      obtain ⟨hcSupp,hcCore⟩ := (B.mem_coreActions_iff c).mp (hCore c hc)
      exact hRet ⟨c,hcSupp⟩ hcCore (after ω) (stop ω) ha (hRoute ω hw)
    have hLoc (c : A) (hc : c ∈ st.core) :
        ‖T.observedCoordinate tr gain hGain c (stop ω) ω‖ₑ ≤
          ‖T.observedCoordinate tr gain hGain c (σ ω) ω‖ₑ + U c ω := by
      rw [hTerm c hc]
      by_cases h : 0 < d ω
      · have hEq := T.observedCoordinate_eq_reward_sum tr gain hGain seed (e ω) (d ω) ω c
          B.fullReward (B.launch_coordinate_affine start st q L)
        rw [T.cleanupEntry_add_duration tr gain hGain ω] at hEq
        simp only [after,ite_eq_left h, hEntry ω hw h]
        rw [hEq]
        refine (eNorm_add_le _ _).trans (add_le_add_right (eNorm_sum_le _ _) _ |>.trans ?_)
        dsimp only [U,inc,pol,d]
        rw [Finset.sum_Ico_eq_sum_range]
        simp only [add_comm]
        rfl
      · rw [show after ω = σ ω from ite_eq_right h]
        exact le_add_right le_rfl
    calc
      _ ≤ ∑ c ∈ st.core.toFinset,
          (‖T.observedCoordinate tr gain hGain c (σ ω) ω‖ₑ + U c ω) :=
        Finset.sum_le_sum fun c hc => hLoc c (List.mem_toFinset.mp hc)
      _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        have hh := ENNReal.ofReal_le_ofReal (hNorm ω hw)
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)] at hh
        simpa only [Real.eNorm_eq_ofReal_abs] using add_le_add_left hh (∑ c ∈ st.core.toFinset, U c ω)
  rw [← ae_restrict_iff' hE] at hPoint
  have hCard : (st.core.toFinset.card:ℝ≥0∞) ≤ R := Nat.cast_le.mpr st.core.toFinset.card_le_univ
  calc
    _ ≤ ∫⁻ ω in E, ENNReal.ofReal (X ω) + (∑ c ∈ st.core.toFinset,U c ω) ∂ν := lintegral_mono_ae hPoint
    _ ≤ ∫⁻ ω, ENNReal.ofReal (X ω) + (∑ c ∈ st.core.toFinset,U c ω) ∂ν := setLIntegral_le_lintegral E _
    _ = (∫⁻ ω, ENNReal.ofReal (X ω) ∂ν) + ∑ c ∈ st.core.toFinset, ∫⁻ ω, U c ω ∂ν := by
      rw [lintegral_add_left hX.ennreal_ofReal, lintegral_finsetSum _ fun c _ => hUm c]
    _ ≤ (∫⁻ ω, ENNReal.ofReal (X ω) ∂ν) + ∑ _c ∈ st.core.toFinset, J*(Cdur*V) := by
      apply add_le_add_right
      exact Finset.sum_le_sum fun c hc => (hU c (List.mem_toFinset.mp hc)).trans (by gcongr)
    _ = (∫⁻ ω, ENNReal.ofReal (X ω) ∂ν) + (st.core.toFinset.card:ℝ≥0∞)*(J*(Cdur*V)) := by
      simp only [Finset.sum_const,nsmul_eq_mul]
    _ ≤ V + R*(J*(Cdur*V)) := by
      have hV : (∫⁻ ω, ENNReal.ofReal (X ω) ∂ν) ≤ V := le_add_left le_rfl
      gcongr
    _ = _ := by
      change V + R*(J*(Cdur*V)) = (1+R*J*Cdur)*V
      rw [add_mul,one_mul]
      ac_rfl

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis

open Lean Elab Command

run_cmd do
  let result := ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.exists_launchCoreTerminal_acceptance_bound
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"
