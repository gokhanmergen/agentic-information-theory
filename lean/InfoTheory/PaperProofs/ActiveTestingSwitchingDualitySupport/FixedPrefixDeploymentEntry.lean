module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentTerminal

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis

noncomputable section

universe u

variable {H A Y : Type u} [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
  [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y]
  {M : MacroscopicExperiment H A Y} {i : H} (B : FixedChernoffBasis M i)

theorem launchPullCount_le (start : B.support) (st : FixedPrefixDeploymentStages A)
    (q : ℝ≥0∞) (L : ℝ) (a : A) (n : ℕ) (ω : LaunchOutcomes Y) :
    B.launchPullCount start st q L a n ω ≤ n := by
  rw [launchPullCount,fixedPullCount]
  calc
    _ ≤ ∑ _k ∈ Finset.range n, (1:ℕ) := Finset.sum_le_sum fun _ _ => by split <;> omega
    _ = _ := by simp

theorem launchProbeLength_ratio_tendsto_zero {q : ℝ≥0∞} (hq : 0 < q) (hQ : q < 1) :
    Tendsto (fun L : ℝ => ((B.launchProbeActions q L).length:ℝ)/L) atTop (𝓝 0) := by
  simpa only [B.launchProbeActions_length,Nat.cast_mul,mul_div_assoc,mul_zero] using
    (fixedPrefixProbe_ratio_tendsto_zero hq hQ).const_mul (B.support.card:ℝ)

private theorem launchCap_ge_linear (L : ℝ) :
    2*(∑ a : B.support, B.count a.val)*L ≤ (B.launchCap L:ℝ) := by
  have hh := Nat.le_ceil (2*L*(∑ a : B.support, B.count a.val)+L^(3/4:ℝ))
  by_cases hl : L < 0
  · have hs : 0 ≤ ∑ a : B.support, B.count a.val := Finset.sum_nonneg fun a _ =>
      (B.count_positive a.val a.property).le
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hl.le) (by positivity)
  · have hp := Real.rpow_nonneg (le_of_not_gt hl) (3/4:ℝ)
    change 2*L*(∑ a : B.support, B.count a.val)+L^(3/4:ℝ) ≤ (B.launchCap L:ℝ) at hh
    linarith only [hh,hp]

/-- For fixed sufficiently small tolerance, the common good event places
every post-probe support coordinate in one positive linear interval.
This establishes the actual deterministic Phase A entry test. -/
theorem exists_launchProbe_positive_entry
    (start : B.support) {q : ℝ≥0∞} (hq : 0 < q) (hQ : q < 1) :
    ∃ K fraction ε₀ : ℝ, 0 < K ∧ 0 < fraction ∧ 0 < ε₀ ∧ B.count start.val < K ∧
      ∀ᶠ (L : ℝ) in atTop, (B.launchProbeActions q L).length < B.launchCap L ∧
        ∀ (st : FixedPrefixDeploymentStages A),
          (∀ a ∈ st.core, a ∈ B.support) → (∀ a ∈ st.noncore, a ∈ B.support) →
          ∀ ε ∈ Icc (0:ℝ) ε₀, ∀ ω ∈ B.launchGoodEvent start st q L ε, ∀ a : B.support,
            fraction*(K*L) ≤ B.launchCoordinate start st q L a (B.launchProbeActions q L).length ω ∧
              B.launchCoordinate start st q L a (B.launchProbeActions q L).length ω ≤ K*L := by
  classical
  letI : Nonempty (B.support) := ⟨start⟩
  let m := Finset.univ.inf' Finset.univ_nonempty (fun a : B.support => B.count a.val)
  let s := ∑ a : B.support, B.count a.val
  let K := 2*s+2
  have hm : 0 < m := by
    obtain ⟨a,_,he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun a : B.support => B.count a.val)
    change m = B.count a.val at he
    exact he ▸ B.count_positive a.val a.property
  have hmc (a : B.support) : m ≤ B.count a.val := Finset.inf'_le _ (Finset.mem_univ a)
  have hcs (a : B.support) : B.count a.val ≤ s :=
    Finset.single_le_sum (f := fun a : B.support => B.count a.val)
      (fun a _ => (B.count_positive a.val a.property).le) (Finset.mem_univ _)
  have hs : 0 < s := hm.trans_le ((hmc start).trans (hcs start))
  have hk : 0 < K := by dsimp only [K]; positivity
  have hsk : B.count start.val < K := (hcs start).trans_lt (by dsimp only [K]; linarith)
  let ε₀ := min (m/4) 1
  have hε₀ : 0 < ε₀ := lt_min (by positivity) zero_lt_one
  refine ⟨K,m/(2*K),ε₀,hk,by positivity,hε₀,hsk,?_⟩
  have hRatio := (B.launchProbeLength_ratio_tendsto_zero hq hQ).eventually
    (eventually_lt_nhds (show 0 < m/4 by positivity))
  let c := Real.log (2*(Fintype.card H:ℝ))
  have hc : 0 ≤ c := by
    letI : Nonempty H := ⟨i⟩
    have hh : (1:ℝ) ≤ Fintype.card H := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card H)
    exact Real.log_nonneg (by linarith)
  filter_upwards [hRatio,eventually_ge_atTop (max 1 c)] with L hR hL
  have hL₀ : 0 < L := zero_lt_one.trans_le ((le_max_left _ _).trans hL)
  have hThr : L ≤ fixedPrefixThreshold H L ∧ fixedPrefixThreshold H L ≤ 2*L := by
    have hh : c ≤ L := (le_max_right _ _).trans hL
    change L ≤ L+c ∧ L+c ≤ 2*L
    constructor <;> linarith
  let n := (B.launchProbeActions q L).length
  have hN : (n:ℝ) < (m/4)*L := (div_lt_iff₀ hL₀).mp hR
  have hcap : n < B.launchCap L := by
    have hm' : m ≤ s := (hmc start).trans (hcs start)
    have hh : (n:ℝ) < (B.launchCap L:ℝ) := hN.trans_le
      ((mul_le_mul_of_nonneg_right (show m/4 ≤ 2*s by linarith only [hm',hs]) hL₀.le).trans
        (B.launchCap_ge_linear L))
    exact_mod_cast hh
  refine ⟨hcap,?_⟩
  intro st hCore hNoncore ε hε ω hw a
  have hεm : ε ≤ m/4 := hε.2.trans (min_le_left _ _)
  have hε1 : ε ≤ 1 := hε.2.trans (min_le_right _ _)
  have hU := abs_le.mp (hw (Sum.inl a) n hcap.le)
  rw [B.launchCenteredDeviation_inl start st q L hCore hNoncore] at hU
  have hp : (B.launchPullCount start st q L a.val n ω:ℝ) ≤ (n:ℝ) := by
    exact_mod_cast B.launchPullCount_le start st q L a.val n ω
  have hp₀ : (0:ℝ) ≤ B.launchPullCount start st q L a.val n ω := by positivity
  have hInitLower : m*L ≤ fixedPrefixThreshold H L*B.count a.val := calc
    _ ≤ B.count a.val*L := mul_le_mul_of_nonneg_right (hmc a) hL₀.le
    _ ≤ _ := by
      rw [mul_comm (B.count a.val) L]
      exact mul_le_mul_of_nonneg_right hThr.1 (B.count_positive a.val a.property).le
  have hInitUpper : fixedPrefixThreshold H L*B.count a.val ≤ 2*s*L := calc
    _ ≤ (2*L)*B.count a.val := mul_le_mul_of_nonneg_right hThr.2 (B.count_positive a.val a.property).le
    _ ≤ (2*L)*s := mul_le_mul_of_nonneg_left (hcs a) (by positivity)
    _ = _ := by ring
  have hFraction : m/(2*K)*(K*L) = m*L/2 := by
    field_simp [hk.ne']
  rw [hFraction]
  have hErrLow := mul_le_mul_of_nonneg_right hεm hL₀.le
  have hErrUp := mul_le_mul_of_nonneg_right hε1 hL₀.le
  constructor
  · nlinarith only [hU.1,hInitLower,hN,hp,hErrLow]
  · change B.launchCoordinate start st q L a n ω ≤ (2*s+2)*L
    nlinarith only [hU.2,hInitUpper,hp₀,hErrUp,hL₀]


/-- At the end of a successful probe, the actual controller starts its
first rotation whenever the proven entry interval covers the core. -/
theorem launchMode_first_stage_of_probe
    (start : B.support) (st : FixedPrefixDeploymentStages A) (q : ℝ≥0∞) (L : ℝ)
    (hStages : st.stages ≠ 0) (hCore : ∀ a ∈ st.core, a ∈ B.support)
    (ω : LaunchOutcomes Y) :
    let n := (B.launchProbeActions q L).length
    let plan := B.fixedPrefixLaunch start st q L
    let p := B.fixedPrefixLaunchController (R := LaunchSeed) start st q L
    let state := p.replay n ((launchTrace (Y := Y)).atTime n ω)
    plan.probePasses state.2.2.1 →
    (∀ a : B.support, a.val ∈ st.core →
      st.entryLower ≤ B.launchCoordinate start st q L a n ω ∧
        B.launchCoordinate start st q L a n ω ≤ st.entryUpper) →
    state.1 = .stage 0 0 0 := by
  intro n plan p state hProbe hBounds
  have hEntry : plan.probeEntry state.2.2.1 := by
    intro a ha
    have h := hBounds ⟨a,hCore a ha⟩ ha
    rw [B.launchCoordinate_eq_controller start st q L] at h
    exact h
  have he := plan.controller_mode_at_probeEnd (R := LaunchSeed) B.deploymentGain B.deploymentGain_measurable n
    ((launchTrace (Y := Y)).atTime n ω) (by rfl)
  change state.1 = plan.afterProbe state.2.2.1 at he
  change plan.stages ≠ 0 at hStages
  simpa [FixedPrefixPlan.afterProbe,hProbe,hStages,hEntry] using he

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis

run_cmd do
  let results := #[
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchPullCount_le,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchProbeLength_ratio_tendsto_zero,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.exists_launchProbe_positive_entry,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchMode_first_stage_of_probe]
  for result in results do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
