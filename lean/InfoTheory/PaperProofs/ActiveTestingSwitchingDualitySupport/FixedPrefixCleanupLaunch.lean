module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixActualStageBound
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixCleanupExpectationProcess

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

private theorem launch_fullReward_centered (a c : A) (hc : c ∈ B.support) (y : Y) :
    B.fullReward a c y - (∫ v, B.fullReward a c v ∂M.law i a) =
      B.launchCenteredReward (Sum.inl ⟨c,hc⟩) a y := by
  rw [B.fullReward_of_support a c hc]
  rfl

private theorem launch_uniform_abs_reward_moment :
    ∃ J : ℝ≥0∞, J ≠ ⊤ ∧ ∀ c ∈ B.support, ∀ a, (∫⁻ y, ‖B.fullReward a c y‖ₑ ∂M.law i a) ≤ J := by
  let f (ac : A × B.support) := ∫⁻ y, ‖B.reward ac.1 ac.2 y‖ₑ ∂M.law i ac.1
  let J := ∑ ac : A × B.support, f ac
  refine ⟨J, ENNReal.sum_ne_top.mpr (fun ac _ => ?_), ?_⟩
  · exact ((B.reward_memLp ac.2 ac.1).integrable (by norm_num)).hasFiniteIntegral.ne
  · intro c hc a
    rw [B.fullReward_of_support a c hc]
    exact Finset.single_le_sum (f := f) (fun _ _ => zero_le) (Finset.mem_univ (a, (⟨c,hc⟩ : B.support)))

/-- The actual launch has a uniform mean duration bound in terms
of any measurable nonnegative envelope for the live entry scores.
The witness also supplies a finite uniform absolute increment moment. -/
theorem exists_launchCoreCleanup_duration_bounds (start : B.support)
    (hExp : ∀ a (j : Rival i), 0 ∈ interior (integrableExpSet (gain a j) (M.law i a))) :
    ∃ Cdur J : ℝ≥0∞, Cdur ≠ ⊤ ∧ J ≠ ⊤ ∧
      (∀ c ∈ B.support, ∀ a, (∫⁻ y, ‖B.fullReward a c y‖ₑ ∂M.law i a) ≤ J) ∧
      ∀ (st : FixedPrefixDeploymentStages A) (q : ℝ≥0∞) (L : ℝ),
      0 < st.core.length → st.core.Nodup → (∀ a ∈ st.core, a ∈ B.support) →
      ∀ (X : LaunchOutcomes Y → ℝ), Measurable X → (∀ ω, 0 ≤ X ω) →
      (let T := B.fixedPrefixLaunch start st q L
       ∀ ω, 0 < T.cleanupDuration tr gain hGain ω → ∀ c ∈ st.core,
         T.observedCoordinate tr gain hGain c (T.cleanupEntry tr gain hGain ω) ω ≤ X ω) →
      let T := B.fixedPrefixLaunch start st q L
      let ν := B.launchPrefixLaw start st q L i
      (∫⁻ ω, (T.cleanupDuration tr gain hGain ω:ℝ≥0∞) ∂ν) ≤
        Cdur*(1+(∫⁻ ω, ENNReal.ofReal (X ω) ∂ν)) := by
  classical
  letI : Nonempty A := ⟨start.val⟩
  letI : Nonempty (B.support ⊕ Rival i) := ⟨Sum.inl start⟩
  let P (a : A) := M.law i a
  letI (a : A) : IsProbabilityMeasure (P a) := inferInstanceAs (IsProbabilityMeasure (M.law i a))
  obtain ⟨b,K,hb,hK,hMGF⟩ := exists_uniform_centered_reward_exponential_bound P
    B.launchCenteredReward (fun j a => B.launchCenteredReward_interior j a hExp)
    B.launchCenteredReward_mean
  obtain ⟨J,hJ,hAbs⟩ := B.launch_uniform_abs_reward_moment
  let rmax := Fintype.card A
  let r := (rmax : ℝ)
  let R := (rmax : ℝ≥0∞)
  have hr : 0 < r := Nat.cast_pos.mpr (Fintype.card_pos (α := A))
  let t := min b (1/(4*K*r))
  have ht : 0 < t := lt_min hb (div_pos one_pos (by positivity))
  have htb : t ∈ Icc 0 b := ⟨ht.le,min_le_left _ _⟩
  have htSmall : K*t*r ≤ 1/4 := by
    have h := (le_div_iff₀ (show 0 < 4*K*r by positivity)).mp (min_le_right b (1/(4*K*r)))
    linarith only [show t*(4*K*r) ≤ 1 from h]
  let Q := ENNReal.ofReal (Real.exp (-t/4))
  have hQ : Q < 1 := by
    change ENNReal.ofReal (Real.exp (-t/4)) < 1
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2
      (Real.exp_lt_one_iff.mpr (by linarith))
  let W := ENNReal.ofReal (2*r) * Q*(1-Q)⁻¹
  have hW : W ≠ ⊤ := by
    have hG : (1-Q)⁻¹ < ⊤ := by
      rw [← ENNReal.tsum_geometric]
      exact tsum_geometric_lt_top.mpr hQ
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hQ.trans ENNReal.one_lt_top).ne) hG.ne
  let Cdur := R*(3+W)
  have hCdur : Cdur ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top rmax) (ENNReal.add_ne_top.mpr ⟨ENNReal.ofNat_ne_top,hW⟩)
  refine ⟨Cdur,J,hCdur,hJ,hAbs,?_⟩
  intro st q L hCore hUnique hSupport budget hBudgetMeas hBudgetNonneg hBudget
  dsimp only
  let T := B.fixedPrefixLaunch start st q L
  let ν := B.launchPrefixLaw start st q L i
  let seed := Measure.dirac (PUnit.unit : LaunchSeed)
  letI : IsProbabilityMeasure seed := by dsimp [seed]; infer_instance
  letI : IsProbabilityMeasure ν := B.launchPrefixLaw_probability start st q L i
  let reference := Classical.choice (nonempty_of_isProbabilityMeasure ν)
  let mean (a c : A) := ∫ y, B.fullReward a c y ∂M.law i a
  let X := ∫⁻ ω, ENNReal.ofReal (budget ω) ∂ν
  let V := ∫⁻ ω, (T.cleanupDuration tr gain hGain ω:ℝ≥0∞) ∂ν
  let q₁ := ENNReal.ofReal (Real.exp (-t/2+K*t^2*(st.core.length:ℝ)))
  let B₁ := ENNReal.ofReal (2*(st.core.toFinset.card:ℝ))
  have hLaw := B.launchPrefixLaw_hasCausalLaw start st q L i
  have hMean (a : A) (ha : a ∈ T.core) (c : A) (hc : c ∈ T.core) :
      mean a c = -(if a=c then 1 else 0) := by
    simpa [mean,eq_comm] using B.fullReward_mean a c (hSupport a ha) (hSupport c hc)
  have hCenter (c : A) (hc : c ∈ T.core) (a : A) (y : Y) :
      B.fullReward a c y - mean a c = B.launchCenteredReward (Sum.inl ⟨c,hSupport c hc⟩) a y :=
    B.launch_fullReward_centered a c (hSupport c hc) y
  have hDur := T.cleanup_process_expected_duration_le tr gain hGain seed hLaw start.val reference
    hCore hUnique hBudgetMeas hBudgetNonneg hBudget
    B.fullReward (B.launch_coordinate_affine start st q L) mean hMean
    (fun c hc => by
      simpa only [Function.uncurry,hCenter c hc] using
        B.launchCenteredReward_measurable (Sum.inl ⟨c,hSupport c hc⟩))
    t K ht hK.le
    (fun c hc a => by simpa only [hCenter c hc] using (hMGF t htb (Sum.inl ⟨c,hSupport c hc⟩) a).1)
    (fun c hc a => by simpa only [hCenter c hc] using (hMGF t htb (Sum.inl ⟨c,hSupport c hc⟩) a).2)
  change V ≤ (st.core.length:ℝ≥0∞)*(1+2*X+B₁*q₁*(1-q₁)⁻¹) at hDur
  have hCard : st.core.length ≤ rmax := hUnique.length_le_card
  have hCard' : st.core.toFinset.card ≤ rmax := (List.toFinset_card_of_nodup hUnique).trans_le hCard
  have hq₁ : q₁ ≤ Q := by
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have h1 := mul_le_mul_of_nonneg_left (show (st.core.length:ℝ) ≤ r from Nat.cast_le.mpr hCard)
      (show 0 ≤ K*t^2 by positivity)
    have h2 := mul_le_mul_of_nonneg_right htSmall ht.le
    nlinarith only [h1,h2]
  have hB₁ : B₁ ≤ ENNReal.ofReal (2*r) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (show (st.core.toFinset.card:ℝ) ≤ r from Nat.cast_le.mpr hCard') (by norm_num))
  have hGeom : q₁*(1-q₁)⁻¹ ≤ Q*(1-Q)⁻¹ := by
    rw [← ENNReal.tsum_geometric_add_one, ← ENNReal.tsum_geometric_add_one]
    exact tsum_le_tsum fun _ => by gcongr
  have hTail : B₁*q₁*(1-q₁)⁻¹ ≤ W := by
    dsimp only [W]
    rw [mul_assoc, mul_assoc]
    gcongr
  have hC1 : 1 ≤ 1+X := le_add_right le_rfl
  have hC2 : X ≤ 1+X := le_add_left le_rfl
  have hInner : 1+2*X+W ≤ (3+W)*(1+X) := calc
    _ ≤ (1+X)+2*(1+X)+W*(1+X) := by nth_rw 1 [← mul_one W]; gcongr
    _ = _ := by ring
  show V ≤ Cdur*(1+X)
  calc
    _ ≤ (st.core.length:ℝ≥0∞)*(1+2*X+B₁*q₁*(1-q₁)⁻¹) := hDur
    _ ≤ R*(1+2*X+W) := by gcongr; exact Nat.cast_le.mpr hCard
    _ ≤ _ := by dsimp only [Cdur]; rw [mul_assoc]; gcongr

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis

open Lean Elab Command

run_cmd do
  let result := ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.exists_launchCoreCleanup_duration_bounds
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"
