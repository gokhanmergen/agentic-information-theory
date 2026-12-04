module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentCapControl

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis

noncomputable section

universe u

variable {H A Y : Type u} [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
  [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y]
  {M : MacroscopicExperiment H A Y} {i : H} (B : FixedChernoffBasis M i)

/-- Positive choices of the abort scale and deviation allowance exist,
even when there are zero core actions. -/
theorem exists_launchCap_small_tolerances (start : B.support) (r : ℕ) :
    ∃ d ε₀ : ℝ, 0 < d ∧ 0 < ε₀ ∧ ∀ ε ∈ Icc (0:ℝ) ε₀,
      (B.support.card:ℝ)*ε+(r:ℝ)*(d+4*ε) < ∑ a ∈ B.support, B.count a := by
  let s := ∑ a ∈ B.support, B.count a
  let k := (B.support.card:ℝ)
  have hs : 0 < s := by
    refine (B.count_positive start.val start.property).trans_le ?_
    exact Finset.single_le_sum (fun a ha => (B.count_positive a ha).le) start.property
  let d := s/(4*((r:ℝ)+1))
  let ε₀ := s/(4*(k+4*(r:ℝ)+1))
  have hd : 0 < d := by dsimp only [d]; positivity
  have hε₀ : 0 < ε₀ := by dsimp only [ε₀,k]; positivity
  refine ⟨d,ε₀,hd,hε₀,?_⟩
  intro ε hε
  have hD : (r:ℝ)*d ≤ s/4 := by
    dsimp only [d]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < 4*((r:ℝ)+1))).mpr
    nlinarith only [hs]
  have hE : (k+4*(r:ℝ))*ε ≤ s/4 := by
    have h : (k+4*(r:ℝ))*ε ≤ (k+4*(r:ℝ))*ε₀ :=
      mul_le_mul_of_nonneg_left hε.2 (by dsimp only [k]; positivity)
    refine h.trans ?_
    dsimp only [ε₀]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by dsimp only [k]; positivity : 0 < 4*(k+4*(r:ℝ)+1))).mpr
    nlinarith only [hs]
  change k*ε+(r:ℝ)*(d+4*ε) < s
  nlinarith only [hD,hE,hs]

private theorem eventually_launchProbe_count_bound (start : B.support) {q : ℝ≥0∞}
    (hq : 0 < q) (hQ : q < 1) {ε : ℝ} (hε : 0 ≤ ε) :
    ∀ᶠ L : ℝ in atTop, ∀ a : B.support, ((B.launchProbeActions q L).length:ℝ) ≤
      B.count a.val * fixedPrefixThreshold H L+ε*L+1 := by
  classical
  letI : Nonempty (B.support) := ⟨start⟩
  let x (a : B.support) := B.count a.val
  let m := Finset.univ.inf' Finset.univ_nonempty x
  have hm : 0 < m := by
    obtain ⟨a,_,h⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x
    change m = x a at h
    exact h ▸ B.count_positive a.val a.property
  have hR := (B.launchProbeLength_ratio_tendsto_zero hq hQ).eventually (eventually_lt_nhds hm)
  filter_upwards [hR,eventually_ge_atTop (1:ℝ)] with L hR hL
  intro a
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hN : ((B.launchProbeActions q L).length:ℝ) < m*L := (div_lt_iff₀ hL₀).mp hR
  have hT : L ≤ fixedPrefixThreshold H L := by
    letI : Nonempty H := ⟨i⟩
    have hh : (1:ℝ) ≤ Fintype.card H := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card H)
    exact le_add_of_nonneg_right (Real.log_nonneg (by linarith))
  calc
    _ ≤ m*L := hN.le
    _ ≤ x a * L := mul_le_mul_of_nonneg_right (Finset.inf'_le x (Finset.mem_univ a)) hL₀.le
    _ ≤ x a * fixedPrefixThreshold H L := mul_le_mul_of_nonneg_left hT
      (B.count_positive a.val a.property).le
    _ ≤ _ := by dsimp only [x]; linarith [mul_nonneg hε hL₀.le]

/-- For fixed stage and deviation tolerances with positive slack, the
actual path cannot reach the global cap on the good event when the
stage and cleanup conditions hold up to its stop. -/
theorem eventually_launchPrefix_stops_before_cap
    (start : B.support) {q : ℝ≥0∞} (hq : 0 < q) (hQ : q < 1) (r : ℕ)
    {ε d u : ℝ} (hε : 0 ≤ ε) (hd : 0 ≤ d) (hu : 0 ≤ u)
    (hSlack : (B.support.card:ℝ)*ε+(r:ℝ)*(d+4*ε) < ∑ a ∈ B.support, B.count a) :
    ∀ᶠ L : ℝ in atTop, ∀ st : FixedPrefixDeploymentStages A, st.core.length = r →
      (∀ a ∈ st.core, a ∈ B.support) → (∀ a ∈ st.noncore, a ∈ B.support) → st.core.Nodup →
      ∀ ω ∈ B.launchGoodEvent start st q L ε,
      let p := B.fixedPrefixLaunchController (R := LaunchSeed) start st q L
      let N := (p.stopped (launchTrace (Y := Y))).time ω
      ∀ e f : ℕ, e ≤ f → f ≤ N → (st.core = [] → f=e) →
      (∀ k < N, (B.launchProbeActions q L).length ≤ k → k < e ∨ f ≤ k →
        ∀ a : B.support, B.launchAction start st q L k ω = a.val →
          0 < B.launchCoordinate start st q L a k ω) →
      (e < N → ∀ a : B.support, a.val ∈ st.core →
        B.launchCoordinate start st q L a e ω ≤ d*L+2*(ε*L)+u) →
      (∀ k < f-e, B.launchAction start st q L (e+k) ω =
        listedSchedule start.val st.core (k%st.core.length)) →
      (∀ k : ℕ, 0 < k → st.core.length*k < f-e → ∃ a : B.support,
        a.val ∈ st.core ∧ 0 < B.launchCoordinate start st q L a (e+st.core.length*k) ω) →
      N < B.launchCap L := by
  filter_upwards [B.eventually_launchDuration_lt_cap (u := u) r hSlack,
    B.eventually_launchProbe_count_bound start hq hQ hε,eventually_ge_atTop (0:ℝ)] with L hUpper hProbe hL
  intro st hr hCore hNoncore hNoDup ω hG p N e f he hf hEmpty hOutside hEntry hSchedule hContinue
  have hN : N ≤ B.launchCap L :=
    (B.fixedPrefixLaunch start st q L).controller_stops_by_cap
      B.deploymentGain B.deploymentGain_measurable (launchTrace (Y := Y)) ω
  apply hUpper N
  have h := B.launchDuration_le_of_good start st q L hCore hNoncore hNoDup hε
    (show 0 ≤ d*L+2*(ε*L)+u by positivity) hL hG e f N he hf hN hEmpty hProbe
    hOutside hEntry hSchedule hContinue
  rw [hr] at h
  exact h.trans_eq (by ring)

section Launch

variable (start : B.support) (st : FixedPrefixDeploymentStages A) (q : ℝ≥0∞) (L : ℝ)

local notation "T" => B.fixedPrefixLaunch start st q L
local notation "p" => B.fixedPrefixLaunchController (R := LaunchSeed) start st q L
local notation "tr" => launchTrace (Y := Y)
local notation "sd" => FiniteController.stopped (p) (tr)
local notation "s" => B.launchReplay start st q L

/-- A cleared, uncapped actual path that reached the terminal check
accepts on the good event, including all inactive likelihood rows. -/
theorem launchAccept_of_cleared_terminal_check
    (hCore : ∀ a ∈ st.core, a ∈ B.support) (hNoncore : ∀ a ∈ st.noncore, a ∈ B.support)
    {ε : ℝ} (hL : 0 ≤ L)
    (hSlack : ∀ (j : Rival i), j ∉ B.active →
      (ε*L)*(1+∑ a : B.support, M.divergence a.val i j.val) ≤ fixedPrefixThreshold H L *
        ((∑ a : B.support, M.divergence a.val i j.val * B.count a.val)-1))
    {ω : LaunchOutcomes Y} (hGood : ω ∈ B.launchGoodEvent start st q L ε)
    (hCap : (sd).time ω < B.launchCap L)
    (hCheck : (((s) ((sd).time ω) ω).1) =
      (T).nextNoncore [] (((s) ((sd).time ω) ω).2.2.1))
    (hClear : ∀ a : B.support, B.launchCoordinate start st q L a ((sd).time ω) ω ≤ 0) :
    (sd).report ω = 0 := by
  classical
  let n := (sd).time ω
  have hPass : (T).terminalPasses (((s) n ω).2.2.1) :=
    B.launchTerminal_passes_of_good start st q L hCore hNoncore hL hSlack hCap.le hGood hClear
  have hMode : (((s) n ω).1) = .done true := by
    change (((s) n ω).1) = (T).nextNoncore [] (((s) n ω).2.2.1) at hCheck
    simpa [FixedPrefixPlan.nextNoncore,hPass] using hCheck
  have hTime : (((s) n ω).2.1) = n :=
    (T).controller_replay_count B.deploymentGain B.deploymentGain_measurable n ((tr).atTime n ω)
  have hNoCap : ¬ (T).globalCap ≤ (((s) n ω).2.1) := by
    rw [hTime]
    exact not_le.mpr hCap
  have hAnn := (p).announcement_at_stop (tr) ω
  change (T).announcement ((s) n ω) = (sd).report ω+1 at hAnn
  rw [FixedPrefixPlan.announcement,if_neg hNoCap,hMode] at hAnn
  change 1 = (sd).report ω+1 at hAnn
  omega

end Launch

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis

run_cmd do
  let results := #[
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.exists_launchCap_small_tolerances,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.eventually_launchPrefix_stops_before_cap,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchAccept_of_cleared_terminal_check]
  for result in results do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
