module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixLaunchStagePath
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixLaunchStageProbability
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixStageConfiguration

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

/-- Choose the two small parameters for the simultaneous likelihood
event and the late-stage threshold within the cap margin. -/
theorem exists_cyclic_cap_margins (k r S x₀ ε₀ ε₁ : ℝ)
    (hk : 0≤k) (hr : 0≤r) (hS : 0<S) (hx : 0<x₀) (h₀ : 0<ε₀) (h₁ : 0<ε₁) :
    ∃ d ε : ℝ, 0<d ∧ d<x₀ ∧ 0<ε ∧ ε≤ε₀ ∧ ε≤ε₁ ∧ k*ε+r*(d+4*ε)<S := by
  let d := min (x₀/2) (S/(4*(r+1)))
  let ε := min (min ε₀ ε₁) (S/(4*(k+4*r+1)))
  have hd : 0<d := lt_min (by positivity) (by positivity)
  have hε : 0<ε := lt_min (lt_min h₀ h₁) (by positivity)
  have hrd : d* (4*(r+1)) ≤ S := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hkε : ε * (4*(k+4*r+1)) ≤ S := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  exact ⟨d,ε,hd,(min_le_left _ _).trans_lt (by linarith),hε,
    (min_le_left _ _).trans (min_le_left _ _),(min_le_left _ _).trans (min_le_right _ _),by
      nlinarith only [hrd,hkε,hS,hd,hε]⟩

namespace FixedChernoffBasis

universe u

variable {H A Y : Type u} [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
    [MeasurableSpace H] [MeasurableSingletonClass H] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace Y]
    {M : MacroscopicExperiment H A Y} {i : H} (B : FixedChernoffBasis M i)

/-- The fixed numerical parameters and exact controller data of a
cyclic launch. Its stage and tour geometry is shared by the restart,
cleanup, and switching estimates. -/
structure CyclicLaunchSchedule where
  start : B.support
  affinity : ℝ≥0∞
  affinity_pos : 0 < affinity
  affinity_lt_one : affinity < 1
  affinity_bound : ∀ a u v, M.law u a ≠ M.law v a →
    CausalPolicy.halfAffinity (M.law u) (M.law v) a ≤ affinity
  core : List A
  core_nodup : core.Nodup
  core_exact : ∀ a, a ∈ core ↔ a ∈ B.coreActions
  core_pos : 0 < core.length
  core_size : core.length = Fintype.card B.coreActions
  tour_weight : (∑ n ∈ Finset.range core.length,
    M.transition (listedSchedule start.val core (n%core.length))
      (listedSchedule start.val core ((n+1)%core.length))) =
      minimumHamiltonianWeight (fun a b : B.coreActions => M.transition a.val b.val)
        (by rw [← core_size]; exact core_pos)
  order : List B.support
  order_nodup : order.Nodup
  order_exact : ∀ a : B.support, a ∈ order ↔ a ∉ B.core
  order_pairwise : order.Pairwise (fun a b => ¬ B.transverseEdge b a)
  configs : ℝ → FixedPrefixDeploymentStages A
  x₀ : ℝ
  x₀_pos : 0<x₀
  ratio : ℝ
  ratio_pos : 0<ratio
  cutoff : ℝ
  cutoff_gt_one : 1<cutoff
  margin : ℝ
  mK : ℝ
  mK_pos : 0<mK
  cap_slack : ℝ
  cap_slack_pos : 0<cap_slack
  tolerance : ℝ
  tolerance_pos : 0<tolerance
  time_allowance : ℝ
  radius_coefficient : 144*mK*(16*(core.length:ℝ))^2 ≤ margin^2
  config_data : ∀ L, let st := configs L
    st.core = core ∧ st.noncore = order.map Subtype.val ∧
    st.entryLower = ratio*(x₀*L) ∧ st.entryUpper = x₀*L ∧
    ∀ k, st.target k = phaseAMargin margin (phaseAScale margin (x₀*L) k) ∧
      st.radius k = st.target k/(16*(core.length:ℝ)) ∧
      st.localCap k = ⌈2*phaseAScale margin (x₀*L) k⌉₊ ∧
      (st.largeStage k = true ↔ cap_slack*L < phaseAScale margin (x₀*L) k)
  scale_data : ∀ᶠ L : ℝ in atTop,
    let n := (configs L).stages
    2 ≤ n ∧
    (∀ k<n, cutoff ≤ phaseAScale margin (x₀*L) k ∧
      4 ≤ phaseAMargin margin (phaseAScale margin (x₀*L) k) ∧
      phaseAMargin margin (phaseAScale margin (x₀*L) k) ≤ phaseAScale margin (x₀*L) k/16 ∧
      phaseAMargin margin (phaseAScale margin (x₀*L) k) ≤ ratio*phaseAScale margin (x₀*L) k/4) ∧
    phaseAScale margin (x₀*L) n < cutoff ∧
    (∀ k, 1 ≤ k → k ≤ n → phaseAScale margin (x₀*L) k ≤ cap_slack*L) ∧
    (n:ℝ) ≤ Real.log (Real.log L)/Real.log 2+time_allowance
  active_data : ∀ᶠ L : ℝ in atTop,
    let st := configs L
    st.largeStage 0 = true ∧
    (∀ k<st.stages, let t := st.radius k/(2*mK*(st.localCap k:ℝ))
      0 < t ∧ ∀ (c : B.support) a,
        (∫⁻ y, ENNReal.ofReal (Real.exp (t*B.launchCenteredReward (Sum.inl c) a y)) ∂M.law i a) ≤
          ENNReal.ofReal (Real.exp (mK*t^2)) ∧
        (∫⁻ y, ENNReal.ofReal (Real.exp (-t*B.launchCenteredReward (Sum.inl c) a y)) ∂M.law i a) ≤
          ENNReal.ofReal (Real.exp (mK*t^2)))
  concentration_margin : (B.support.card:ℝ)*tolerance+
    (core.length:ℝ)*(cap_slack+4*tolerance) < ∑ a ∈ B.support, B.count a
  terminal_margin : ∀ᶠ L : ℝ in atTop, ∀ (j : Rival i), j ∉ B.active →
    (tolerance*L)*(1+∑ a : B.support, M.divergence a.val i j.val) ≤ fixedPrefixThreshold H L *
      ((∑ a : B.support, M.divergence a.val i j.val * B.count a.val)-1)
  probe_margin : ∀ᶠ L : ℝ in atTop, let st := configs L
    (B.launchProbeActions affinity L).length < B.launchCap L ∧
    ∀ ω ∈ B.launchGoodEvent start st affinity L tolerance, ∀ a : B.support,
      st.entryLower ≤ B.launchCoordinate start st affinity L a (B.launchProbeActions affinity L).length ω ∧
        B.launchCoordinate start st affinity L a (B.launchProbeActions affinity L).length ω ≤ st.entryUpper

/-- Choose all cyclic controller parameters from the experiment and the
fixed target. The choices are independent of the realized observations. -/
theorem exists_cyclicLaunchSchedule (start : B.support) (hCore : B.coreActions.Nonempty)
    (hExp : ∀ a (k : Rival i), 0 ∈ interior (integrableExpSet (B.deploymentGain a k) (M.law i a))) :
    Nonempty (B.CyclicLaunchSchedule) := by
  classical
  have hc : 0<Fintype.card B.coreActions := by rw [Fintype.card_coe]; exact Finset.card_pos.mpr hCore
  obtain ⟨core,hSize,hNu,hCoreMem,hWeight⟩ :=
    exists_minimumHamiltonianList B.coreActions hc M.transition start.val
  have hr : 0<core.length := hSize.symm ▸ hc
  have hCS : ∀ a ∈ core, a ∈ B.support := fun a ha => B.coreActions_subset ((hCoreMem a).mp ha)
  obtain ⟨order,hNoDup,hOrder,hPair⟩ := B.exists_launchNoncore_order
  obtain ⟨q,hq,hQ,hA⟩ := M.exists_affinity_of_distinguishing
  have hAff a u v := hA u v a
  obtain ⟨x₀,ratio,ε₀,hx,hRatio,hε₀,_,hProbe⟩ := B.exists_launchProbe_positive_entry start hq hQ
  obtain ⟨ε₁,hε₁,hSlack⟩ := B.exists_launchTerminal_slack_allowance
  obtain ⟨b,K,C,hb,hK,hC,hMargin,hMom⟩ := B.exists_launchStage_probability_constants start core.length hr hExp
  have hS : 0 < ∑ a ∈ B.support, B.count a :=
    Finset.sum_pos' (fun a ha => (B.count_positive a ha).le) ⟨start.val,start.property,B.count_positive _ start.property⟩
  obtain ⟨d,ε,hd,hdx,hε,hε₀',hε₁',hCap⟩ := exists_cyclic_cap_margins (B.support.card:ℝ)
    (core.length:ℝ) _ x₀ ε₀ ε₁ (by positivity) (by positivity) hS hx hε₀ hε₁
  obtain ⟨configs,cutoff,E,hCut,hM,hCfg,hSched⟩ :=
    exists_fixedPrefixStageConfiguration core (order.map Subtype.val) C K b ratio x₀ d
      hC hK hb hRatio hx hd hr
  refine ⟨{
    start := start, affinity := q, affinity_pos := hq, affinity_lt_one := hQ, affinity_bound := hAff
    core := core, core_nodup := hNu, core_exact := hCoreMem, core_pos := hr, core_size := hSize
    tour_weight := hWeight
    order := order, order_nodup := hNoDup, order_exact := hOrder, order_pairwise := hPair
    configs := configs, x₀ := x₀, x₀_pos := hx, ratio := ratio, ratio_pos := hRatio
    cutoff := cutoff, cutoff_gt_one := hCut, margin := C, mK := K, mK_pos := hK
    cap_slack := d, cap_slack_pos := hd, tolerance := ε, tolerance_pos := hε
    time_allowance := E, radius_coefficient := hMargin, config_data := hCfg
    scale_data := ?_, active_data := ?_, concentration_margin := hCap, terminal_margin := ?_
    probe_margin := ?_ }⟩
  · filter_upwards [hSched] with L hs
    exact ⟨hs.1,fun k hk => ⟨hs.2.1 k hk,(hM _ (hs.2.1 k hk)).1,
      (hM _ (hs.2.1 k hk)).2.1,(hM _ (hs.2.1 k hk)).2.2.1⟩,hs.2.2⟩
  · filter_upwards [hSched,eventually_gt_atTop (0:ℝ)] with L hs hL
    refine ⟨((hCfg L).2.2.2.2 0).2.2.2.mpr (by
      change d*L < x₀*L
      exact mul_lt_mul_of_pos_right hdx hL),?_⟩
    intro k hk
    obtain ⟨hT,hR,hN,_⟩ := (hCfg L).2.2.2.2 k
    obtain ⟨_,_,_,ht,ht'⟩ := hM _ (hs.2.1 k hk)
    dsimp only
    rw [hR,hT,hN]
    exact ⟨ht,hMom _ ⟨ht.le,ht'⟩⟩
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with L hL
    exact hSlack ε L hε.le hε₁' hL
  · filter_upwards [hProbe] with L hp
    obtain ⟨hCoreL,hNonCoreL,hLower,hUpper,_⟩ := hCfg L
    refine ⟨hp.1,fun ω hw a => ?_⟩
    have hNS : ∀ a ∈ (configs L).noncore, a ∈ B.support := by
      rw [hNonCoreL]
      intro a ha
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp ha
      exact c.property
    rw [hLower,hUpper]
    exact hp.2 (configs L) (by rw [hCoreL]; exact hCS) hNS ε ⟨hε.le,hε₀'⟩ ω hw a

namespace CyclicLaunchSchedule

variable {B} (D : B.CyclicLaunchSchedule)

def scale (L : ℝ) (k : ℕ) := phaseAScale D.margin (D.x₀*L) k

def lower (L : ℝ) (k : ℕ) := if k=0 then D.ratio*(D.x₀*L) else D.scale L k/4

theorem config_core_support (L : ℝ) :
    ∀ a ∈ (D.configs L).core, a ∈ B.support := by
  rw [(D.config_data L).1]
  exact fun a ha => B.coreActions_subset ((D.core_exact a).mp ha)

theorem config_noncore_support (L : ℝ) :
    ∀ a ∈ (D.configs L).noncore, a ∈ B.support := by
  rw [(D.config_data L).2.1]
  intro a ha
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp ha
  exact c.property

theorem config_geometry (L : ℝ) :
    let st := D.configs L
    st.core.length = D.core.length ∧ st.core.Nodup ∧ st.noncore = D.order.map Subtype.val ∧
      (∀ a ∈ st.core, a ∈ B.support) ∧ (∀ a : B.support, a.val ∈ st.core ↔ a ∈ B.core) ∧
      (st.core = [] → st.stages = 0) := by
  dsimp only
  have he := (D.config_data L).1
  refine ⟨congrArg List.length he,he.symm ▸ D.core_nodup,(D.config_data L).2.1,D.config_core_support L,?_,?_⟩
  · intro a
    rw [he,D.core_exact,B.mem_coreActions_iff]
    exact ⟨fun ⟨h,hh⟩ => hh,fun h => ⟨a.property,h⟩⟩
  · intro hn
    have hf : D.core = [] := he.symm.trans hn
    have h := D.core_pos
    rw [hf] at h
    simp at h

theorem config_entry (L : ℝ) :
    D.lower L 0 = (D.configs L).entryLower ∧ D.scale L 0 = (D.configs L).entryUpper :=
  ⟨by simp [lower,(D.config_data L).2.2.1],
   by simp only [scale,phaseAScale,(D.config_data L).2.2.2.1]⟩

theorem config_epoch_margins :
    ∀ᶠ L : ℝ in atTop, let st := D.configs L
      (∀ k < st.stages, 4≤st.target k ∧ st.target k≤D.lower L k/4 ∧
        st.radius k=st.target k/(16*(st.core.length:ℝ)) ∧ 2*D.scale L k≤(st.localCap k:ℝ)) ∧
      (∀ k, D.lower L (k+1)≤st.target k/2 ∧ 2*st.target k≤D.scale L (k+1)) := by
  filter_upwards [D.scale_data] with L hs
  dsimp only at hs ⊢
  refine ⟨?_,?_⟩
  · intro k hk
    obtain ⟨_,hG,h16,hRatio⟩ := hs.2.1 k hk
    obtain ⟨hT,hRad,hN,_⟩ := (D.config_data L).2.2.2.2 k
    refine ⟨hT.symm ▸ hG,?_,by simpa only [(D.config_data L).1] using hRad,?_⟩
    · rw [hT]
      by_cases h : k=0
      · subst k
        simpa [lower,phaseAScale] using hRatio
      · rw [lower,if_neg h]
        change _ ≤ phaseAScale D.margin (D.x₀*L) k/4/4
        linarith only [h16]
    · rw [hN]
      exact Nat.le_ceil _
  · intro k
    have hT := ((D.config_data L).2.2.2.2 k).1
    rw [hT]
    simp only [lower,Nat.succ_ne_zero,if_false,scale,phaseAScale]
    constructor <;> linarith

theorem config_large_iff_zero :
    ∀ᶠ L : ℝ in atTop, let st := D.configs L
      st.largeStage 0 = true ∧ (∀ k<st.stages, st.largeStage k = true → k=0) := by
  filter_upwards [D.scale_data,D.active_data] with L hs ha
  dsimp only at hs ha ⊢
  refine ⟨ha.1,?_⟩
  intro k hk hLarge
  by_contra h
  exact (not_lt_of_ge (hs.2.2.2.1 k (Nat.pos_of_ne_zero h) hk.le))
    (((D.config_data L).2.2.2.2 k).2.2.2.mp hLarge)

/-- The actual cyclic prefix restarts only with fourth-power-small
probability, including its cap and terminal decision checks. -/
theorem actual_restart_bound
    (hExp : ∀ a (k : Rival i), 0 ∈ interior (integrableExpSet (B.deploymentGain a k) (M.law i a))) :
    ∃ R ≥ (0:ℝ), ∀ᶠ L : ℝ in atTop,
      (B.launchPrefixLaw D.start (D.configs L) D.affinity L i).real
        {ω | ((B.fixedPrefixLaunchController (R := LaunchSeed) D.start (D.configs L) D.affinity L).stopped
          (launchTrace (Y := Y))).report ω = 1} ≤ R/(L+1)^4 := by
  letI := B.launchPrefixLaw_probability D.start (D.configs 0) D.affinity 0 i
  let X : LaunchOutcomes Y := Classical.choice
    (nonempty_of_isProbabilityMeasure (B.launchPrefixLaw D.start (D.configs 0) D.affinity 0 i))
  let bad (L : ℝ) := B.launchStageBad D.start (D.configs L) D.affinity L 0
  let K := (2*(D.core.length:ℝ)*(Fintype.card B.support:ℝ))*(16*D.x₀^(-12:ℤ))
  have hK : 0≤K := by dsimp only [K]; positivity
  have hBad : ∀ᶠ L : ℝ in atTop, (B.launchPrefixLaw D.start (D.configs L) D.affinity L i).real
      (bad L) ≤ K/(L+1)^4 := by
    filter_upwards [D.scale_data,D.active_data,eventually_ge_atTop (1:ℝ)] with L hs ha hL
    let st := D.configs L
    have hr : 0<st.core.length := by rw [(D.config_data L).1]; exact D.core_pos
    have hc : 144*D.mK*(16*(st.core.length:ℝ))^2≤D.margin^2 := by
      rw [(D.config_data L).1]
      exact D.radius_coefficient
    have h₀ : 0<st.stages := by have h := hs.1; change 2≤st.stages at h; omega
    have hu : 1<D.scale L 0 := D.cutoff_gt_one.trans_le (hs.2.1 0 h₀).1
    obtain ⟨hT,hR,hN,_⟩ := (D.config_data L).2.2.2.2 0
    have hRad : st.radius 0 = phaseAMargin D.margin (D.scale L 0)/(16*(st.core.length:ℝ)) := by
      rw [hR,hT,(D.config_data L).1]
      rfl
    have hBound := B.launchStageBad_probability_le D.start st D.affinity L 0 (D.scale L 0)
      D.margin D.mK X hr hu D.mK_pos hc (D.config_core_support L) hN hRad (ha.2 0 h₀)
    refine hBound.trans ?_
    rw [(D.config_data L).1]
    have hh := mul_le_mul_of_nonneg_left (stageZero_probability_le_restart_scale D.x₀_pos hL)
      (show 0≤2*(D.core.length:ℝ)*(Fintype.card B.support:ℝ) by positivity)
    simpa only [K,scale,phaseAScale,mul_div_assoc] using hh
  refine B.exists_launchPrefix_rare_restart_of_stage_route D.start D.affinity_pos D.affinity_lt_one
    D.affinity_bound hExp D.order D.order_nodup D.order_pairwise D.order_exact
    D.configs D.core.length D.tolerance_pos D.cap_slack_pos.le (by norm_num : (0:ℝ)≤0)
    hK D.concentration_margin (Eventually.of_forall D.config_geometry) D.terminal_margin bad hBad ?_
  filter_upwards [D.probe_margin,D.scale_data,D.config_epoch_margins,D.config_large_iff_zero] with L hp hs hBounds hl
  let st := D.configs L
  have hr : 0<st.core.length := by rw [(D.config_data L).1]; exact D.core_pos
  have hNu : st.core.Nodup := (D.config_geometry L).2.1
  dsimp only
  intro ω hG hProbe hNot
  have h := B.launch_stage_route_conditions D.start st D.affinity L (D.scale L) (D.lower L)
    D.tolerance D.cap_slack ω hr hNu (D.config_core_support L) (D.config_noncore_support L)
    (D.config_entry L) hBounds.1 hBounds.2 hs.1 hl.1
    (fun k hk hPos => hs.2.2.2.1 k hPos hk.le) hl.2
    (fun a _ => hp.2 ω hG a) hG hNot
  simpa only [add_zero,fixedPrefixLaunchController,st] using h

end CyclicLaunchSchedule

end FixedChernoffBasis

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
