module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixCleanupLaunch
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixLateAbortMomentProcess
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixStageBounds
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixStageExit

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis

noncomputable section

universe u

variable {H A Y : Type u} [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
    [MeasurableSpace H] [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y]
    {M : MacroscopicExperiment H A Y} {i : H} (B : FixedChernoffBasis M i)

local notation "tr" => launchTrace (Y := Y)
local notation "gain" => B.deploymentGain
local notation "hGain" => B.deploymentGain_measurable

private theorem launch_uniform_squared_reward_moment :
    ∃ J : ℝ≥0∞, J ≠ ⊤ ∧ ∀ c ∈ B.support, ∀ a,
      (∫⁻ y, ‖B.fullReward a c y‖ₑ^2 ∂M.law i a) ≤ J := by
  let f (ac : A × B.support) := ∫⁻ y, ‖B.reward ac.1 ac.2 y‖ₑ^2 ∂M.law i ac.1
  let J := ∑ ac : A × B.support, f ac
  refine ⟨J, ENNReal.sum_ne_top.mpr (fun ac _ => ?_), ?_⟩
  · have hi := (B.reward_memLp ac.2 ac.1).integrable_norm_pow' (p := 2)
    have he (z : ℝ) : ‖(‖z‖^2 : ℝ)‖ₑ = ‖z‖ₑ^2 := by
      simp only [Real.eNorm_eq_ofReal_abs,Real.norm_eq_abs,abs_pow,abs_abs,
        ENNReal.ofReal_pow (abs_nonneg _)]
    exact lt_top_iff_ne_top.mp (by
      simpa only [f, hasFiniteIntegral_iff_eNorm, he] using hi.hasFiniteIntegral)
  · intro c hc a
    rw [B.fullReward_of_support a c hc]
    exact Finset.single_le_sum (f := f) (fun _ _ => zero_le) (Finset.mem_univ (a, (⟨c,hc⟩ : B.support)))

set_option maxHeartbeats 650000 in
/-- A rare event within an actual reached Phase A stage contributes at
most a uniform multiple of the inverse fifth power of its entry scale
to the expected summed core magnitude at the actual stopped stage exit. -/
theorem exists_launch_stageExit_lateAbort_charge (start : B.support) :
    ∃ J : ℝ≥0∞, J ≠ ⊤ ∧
      ∀ (st : FixedPrefixDeploymentStages A) (q : ℝ≥0∞) (L : ℝ) (l u : ℕ → ℝ) (k : ℕ),
      0 < st.core.length → st.core.Nodup → (∀ c ∈ st.core, c ∈ B.support) →
      k < st.stages → 1 ≤ u k → st.localCap k = ⌈2*u k⌉₊ →
      let T := B.fixedPrefixLaunch start st q L
      let ν := B.launchPrefixLaw start st q L i
      let e := T.epochEntry tr gain hGain k 0
      let f := T.stageExit tr gain hGain k
      let E := T.epochReached tr gain hGain k 0
      (∀ ω ∈ T.epochReached tr gain hGain 0 0, ∀ c ∈ st.core,
        l 0 ≤ T.observedCoordinate tr gain hGain c (T.epochEntry tr gain hGain 0 0 ω) ω ∧
        T.observedCoordinate tr gain hGain c (T.epochEntry tr gain hGain 0 0 ω) ω ≤ u 0) →
      (∀ j < st.stages, 4 ≤ st.target j ∧ st.target j ≤ l j/4 ∧
        st.radius j = st.target j/(16*(st.core.length:ℝ)) ∧ 2*u j ≤ (st.localCap j:ℝ)) →
      (∀ j, l (j+1) ≤ st.target j/2 ∧ 2*st.target j ≤ u (j+1)) →
      ∀ (F : Set (LaunchOutcomes Y)), MeasurableSet F → F ⊆ E → ∀ D : ℝ≥0∞,
      ν F ≤ D*ENNReal.ofReal (((u k)^12)⁻¹)*ν E →
      (∫⁻ ω in F, ∑ c ∈ st.core.toFinset, ‖T.observedCoordinate tr gain hGain c (f ω) ω‖ₑ ∂ν) ≤
        (st.core.toFinset.card:ℝ≥0∞)*(2+2*ENNReal.ofReal ((3*(Fintype.card A:ℝ))^2)*J+D)*
          ENNReal.ofReal (((u k)^5)⁻¹)*ν E := by
  obtain ⟨J,hJ,hMom⟩ := B.launch_uniform_squared_reward_moment
  refine ⟨J,hJ,?_⟩
  intro st q L l u k hr hUnique hCore hk hu hCap
  dsimp only
  intro hEntry hScale hNext F hF hSub D hRare
  let T := B.fixedPrefixLaunch start st q L
  let ν := B.launchPrefixLaw start st q L i
  let e := T.epochEntry tr gain hGain k 0
  let f := T.stageExit tr gain hGain k
  let E := T.epochReached tr gain hGain k 0
  let S := st.core.toFinset
  let seed := Measure.dirac (PUnit.unit : LaunchSeed)
  let pol := (T.controller gain hGain).policy seed
  let N := st.core.length*st.localCap k
  let x (c : A) (ω : LaunchOutcomes Y) := T.observedCoordinate tr gain hGain c (e ω) ω
  let y (c : A) (ω : LaunchOutcomes Y) := T.observedCoordinate tr gain hGain c (f ω) ω
  let Z (c : A) := fun a w => B.fullReward a c w
  letI : IsProbabilityMeasure ν := B.launchPrefixLaw_probability start st q L i
  letI : IsProbabilityMeasure seed := by dsimp [seed]; infer_instance
  have hEcover : (⋃ n : ℕ, E ∩ {ω | e ω = n}) = E := by
    ext ω
    simp only [mem_iUnion,mem_inter_iff,mem_ofPred_eq]
    exact ⟨fun ⟨_,h,_⟩ => h,fun h => ⟨e ω,h,rfl⟩⟩
  have hEm : MeasurableSet E := hEcover ▸ MeasurableSet.iUnion
    (fun n => (tr).historySigma_le n _ (T.epochReached_slice tr gain hGain k 0 n))
  have hSlice (n : ℕ) : MeasurableSet[(tr).historySigma n] (E ∩ {ω | e ω = n}) :=
    T.epochReached_slice tr gain hGain k 0 n
  have hExitSlice (n : ℕ) : MeasurableSet[(tr).historySigma n] {ω | f ω = n} :=
    T.stageExit_slice tr gain hGain k n
  have hLive (n : ℕ) :
      MeasurableSet[(tr).historySigma n] (E ∩ {ω | e ω ≤ n ∧ n < f ω}) :=
    (tr).stageEntryEvent_predictable_inside hSlice hExitSlice n
  have hFm : Measurable f := measurable_to_countable' fun n => (tr).historySigma_le n _ (hExitSlice n)
  have hObs (c : A) (n : ℕ) : Measurable (T.observedCoordinate tr gain hGain c n) := by
    have hProj : Measurable (fun s : FixedPrefixPlan.State (Rival i) A => s.2.2.1) :=
      measurable_fst.comp (measurable_snd.comp measurable_snd)
    exact ((T.coordinate_measurable c).comp
      (hProj.comp ((T.controller gain hGain).measurable_replay n))).comp ((tr).measurable_atTime n)
  have hy (c : A) : Measurable (y c) := by
    intro U hU
    have he : (y c) ⁻¹' U =
        ⋃ n : ℕ, f ⁻¹' ({n} : Set ℕ) ∩ (T.observedCoordinate tr gain hGain c n) ⁻¹' U := by
      ext ω
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
      constructor
      · intro h
        exact ⟨f ω,rfl,h⟩
      · rintro ⟨n,hn,hw⟩
        change T.observedCoordinate tr gain hGain c (f ω) ω ∈ U
        rwa [hn]
    rw [he]
    exact MeasurableSet.iUnion fun n => (hFm (measurableSet_singleton n)).inter (hObs c n hU)
  have hRk : 0 ≤ T.radius k := by
    change 0 ≤ st.radius k
    rw [(hScale k hk).2.2.1]
    exact div_nonneg ((show (0:ℝ) ≤ 4 by norm_num).trans (hScale k hk).1) (by positivity)
  have hCapPos : 0 < T.localCap k := by
    change 0 < st.localCap k
    rw [hCap,Nat.ceil_pos]
    linarith
  have hN (ω : LaunchOutcomes Y) (_ : ω ∈ E) : f ω-e ω ≤ N := by
    have h := T.stageExit_le_stageEntry_add tr gain hGain ω k hr hRk hCapPos
    change f ω ≤ e ω+N at h
    omega
  have hNbound : (N:ℝ) ≤ (3*(Fintype.card A:ℝ))*u k := by
    have hn : (st.localCap k:ℝ) ≤ 3*u k := by
      rw [hCap]
      linarith only [Nat.ceil_lt_add_one (show 0 ≤ 2*u k by positivity),hu]
    have hr' : (st.core.length:ℝ) ≤ Fintype.card A := Nat.cast_le.mpr hUnique.length_le_card
    calc
      (N:ℝ) = (st.core.length:ℝ)*(st.localCap k:ℝ) := Nat.cast_mul ..
      _ ≤ (Fintype.card A:ℝ)*(3*u k) := by gcongr
      _ = _ := by ring
  have hx (c : A) (hc : c ∈ S) (ω : LaunchOutcomes Y) (hω : ω ∈ E) : |x c ω| ≤ u k := by
    have hc' := List.mem_toFinset.mp hc
    have hi := T.actual_stageStart_interval tr gain hGain ω k hr hUnique l u (hEntry ω)
      hScale hNext hω c hc'
    have hl := (hScale k hk).1.trans (hScale k hk).2.1
    have hx0 : 0 ≤ x c ω := (show 0 ≤ l k by linarith).trans hi.1
    simpa only [abs_of_nonneg hx0] using hi.2
  have hScore (c : A) (_ : c ∈ S) (ω : LaunchOutcomes Y) (_ : ω ∈ E) :
      y c ω = x c ω + ∑ n ∈ Finset.Ico (e ω) (f ω), (tr).sampledReward pol (Z c) n ω := by
    rw [Finset.sum_Ico_eq_sum_range]
    have hClock : e ω+(f ω-e ω)=f ω := Nat.add_sub_of_le (T.stageEntry_le_exit tr gain hGain k ω)
    change T.observedCoordinate tr gain hGain c (f ω) ω =
      T.observedCoordinate tr gain hGain c (e ω) ω + _
    nth_rw 1 [← hClock]
    simpa only [add_comm] using
      T.observedCoordinate_eq_reward_sum tr gain hGain seed (e ω) (f ω-e ω) ω c
        B.fullReward (B.launch_coordinate_affine start st q L)
  exact CausalTrace.staged_lateAbort_exit_sum_charge_le S tr pol (M.law i)
    (μ := ν) (Z := Z) (B := J) (E := E) (F := F) (start := e) (finish := f) (x := x) (y := y)
    (B.launchPrefixLaw_hasCausalLaw start st q L i)
    (fun c _ => measurable_from_prod_countable_right (fun a => B.fullReward_measurable a c))
    hJ (fun c hc => hMom c (hCore c (List.mem_toFinset.mp hc))) hEm hF hSub
    hLive N hN (fun c _ => hy c) (zero_lt_one.trans_le hu) hNbound hx hScore D hRare

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis

open Lean Elab Command

run_cmd do
  let result := ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.exists_launch_stageExit_lateAbort_charge
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"
