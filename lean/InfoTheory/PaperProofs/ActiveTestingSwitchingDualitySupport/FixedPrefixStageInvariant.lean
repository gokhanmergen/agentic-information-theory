module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixStageLanding
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixStageProgress

@[expose] public section

open MeasureTheory Set

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan

noncomputable section

universe u

variable {Ω H : Type*} {A R Y : Type u}
    [MeasurableSpace Ω] [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace H]
    [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A] [DecidableEq A] [Countable H]
    (T : FixedPrefixPlan H A) (tr : CausalTrace Ω R Y)
    (gain : A → H → Y → ℝ) (hGain : ∀ a j, Measurable (gain a j))

def epochMonitorGood (ω : Ω) (k j : ℕ) : Prop :=
  ∀ (s : ℕ), T.epochEntry tr gain hGain k j ω+s ≤ T.epochExit tr gain hGain k j ω →
    ∀ c ∈ T.core,
      |T.observedCoordinate tr gain hGain c (T.epochEntry tr gain hGain k j ω+s) ω-
        T.observedCoordinate tr gain hGain c (T.epochEntry tr gain hGain k j ω) ω+
        (if c=T.stageAction k j then (s:ℝ) else 0)| ≤ T.radius k

theorem epochMonitorGood_of_exit (ω : Ω) (k j : ℕ) (hRadius : 0 ≤ T.radius k)
    (hEnd : ∀ c ∈ T.core,
      let e := T.epochEntry tr gain hGain k j ω
      let f := T.epochExit tr gain hGain k j ω
      |T.observedCoordinate tr gain hGain c f ω-T.observedCoordinate tr gain hGain c e ω+
        (if c=T.stageAction k j then ((f-e:ℕ):ℝ) else 0)| ≤ T.radius k) :
    T.epochMonitorGood tr gain hGain ω k j := by
  intro s hs c hc
  rcases lt_or_eq_of_le hs with h | h
  · exact T.monitor_good_inside_epoch tr gain hGain ω k j s hRadius h c hc
  · have he : s = T.epochExit tr gain hGain k j ω-T.epochEntry tr gain hGain k j ω := by omega
    rw [h]
    simpa only [he] using hEnd c hc

theorem previous_epoch_in_stage (ω : Ω) (k j : ℕ) (hr : 0 < T.core.length)
    (hRadius : 0 ≤ T.radius k) (hLive : ω ∈ T.epochReached tr gain hGain k (j+1)) :
    (ω ∈ T.epochReached tr gain hGain k j) ∧
      T.epochExit tr gain hGain k j ω = T.epochEntry tr gain hGain k (j+1) ω ∧
      T.epochExit tr gain hGain k j ω < T.globalCap ∧
      T.epochMonitorGood tr gain hGain ω k j ∧
      T.observedCoordinate tr gain hGain (T.stageAction k j) (T.epochExit tr gain hGain k j ω) ω ≤ T.target k := by
  obtain ⟨k',j',hPrev,hReach,hTime,hCross,hMonitor⟩ :=
    T.previous_live_stage_exit tr gain hGain ω k (j+1) hr (Or.inr (Nat.succ_ne_zero j)) hLive
  rcases hPrev with ⟨rfl,h⟩ | h
  · have he : j=j' := by omega
    subst j'
    have hL : T.epochEntry tr gain hGain k (j+1) ω < ((T.controller gain hGain).stopped tr).time ω := hLive
    have hCap := hL.trans_le (T.controller_stops_by_cap gain hGain tr ω)
    exact ⟨hReach,hTime,hTime ▸ hCap,T.epochMonitorGood_of_exit tr gain hGain ω k j hRadius hMonitor,hCross⟩
  · omega

theorem earlier_epochs_in_stage (ω : Ω) (k j : ℕ) (hr : 0 < T.core.length)
    (hRadius : 0 ≤ T.radius k) (hLive : ω ∈ T.epochReached tr gain hGain k j) :
    ∀ l<j, (ω ∈ T.epochReached tr gain hGain k l) ∧
      T.epochExit tr gain hGain k l ω = T.epochEntry tr gain hGain k (l+1) ω ∧
      T.epochExit tr gain hGain k l ω < T.globalCap ∧
      T.epochMonitorGood tr gain hGain ω k l ∧
      T.observedCoordinate tr gain hGain (T.stageAction k l) (T.epochExit tr gain hGain k l ω) ω ≤ T.target k := by
  induction j with
  | zero => simp
  | succ j ih =>
    intro l hl
    have h := T.previous_epoch_in_stage tr gain hGain ω k j hr hRadius hLive
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hl) with rfl | hlt
    · exact h
    · exact ih h.1 l hlt

theorem previous_stage_end (ω : Ω) (k : ℕ) (hr : 0 < T.core.length)
    (hRadius : 0 ≤ T.radius k) (hLive : ω ∈ T.epochReached tr gain hGain (k+1) 0) :
    T.epochExit tr gain hGain k (T.core.length-1) ω = T.epochEntry tr gain hGain (k+1) 0 ω ∧
    ∀ j<T.core.length, (ω ∈ T.epochReached tr gain hGain k j) ∧
      T.epochExit tr gain hGain k j ω < T.globalCap ∧
      T.epochMonitorGood tr gain hGain ω k j := by
  obtain ⟨k',j',hPrev,hReach,hTime,_,hMonitor⟩ :=
    T.previous_live_stage_exit tr gain hGain ω (k+1) 0 hr (Or.inl (Nat.succ_ne_zero k)) hLive
  rcases hPrev with h | ⟨hh,_,hLen⟩
  · omega
  · have hk : k=k' := by omega
    subst k'
    have hj : T.core.length-1=j' := by omega
    rw [hj]
    refine ⟨hTime,?_⟩
    intro j hj'
    rcases eq_or_lt_of_le (show j≤j' by omega) with rfl | hlt
    · have hL : T.epochEntry tr gain hGain (k+1) 0 ω < ((T.controller gain hGain).stopped tr).time ω := hLive
      have hCap := hL.trans_le (T.controller_stops_by_cap gain hGain tr ω)
      exact ⟨hReach,hTime ▸ hCap,T.epochMonitorGood_of_exit tr gain hGain ω k j hRadius hMonitor⟩
    · have hA := T.earlier_epochs_in_stage tr gain hGain ω k j' hr hRadius hReach j hlt
      exact ⟨hA.1,hA.2.2.1,hA.2.2.2.1⟩

/-- A currently live epoch inherits its own entry interval from the
beginning of its stage and preceding inactive displacements. This works
even when a later sample reaches the global cap or triggers an abort. -/
theorem epoch_start_margins (ω : Ω) (k j : ℕ) (l u : ℝ)
    (hr : 0 < T.core.length) (hUnique : T.core.Nodup)
    (hG : 4 ≤ T.target k) (hMargin : T.target k ≤ l/4)
    (hRadius : T.radius k = T.target k/(16*(T.core.length:ℝ)))
    (hLocal : 2*u ≤ (T.localCap k:ℝ))
    (hLive : ω ∈ T.epochReached tr gain hGain k j)
    (hStart : ∀ c ∈ T.core, l ≤ T.observedCoordinate tr gain hGain c
        (T.epochEntry tr gain hGain k 0 ω) ω ∧
      T.observedCoordinate tr gain hGain c (T.epochEntry tr gain hGain k 0 ω) ω ≤ u) :
    let x := T.observedCoordinate tr gain hGain (T.stageAction k j)
      (T.epochEntry tr gain hGain k j ω) ω
    T.target k < x ∧ x+T.radius k-(T.localCap k:ℝ) ≤ T.target k := by
  let r := T.core.length
  let g := T.target k
  let d := T.radius k
  let c := T.stageAction k j
  let θ (n : ℕ) := T.observedCoordinate tr gain hGain c (T.epochEntry tr gain hGain k n ω) ω
  have hMode := T.observedState_at_epochEntry tr gain hGain k j ω hLive
  have hv := T.phaseAValid_observedMode tr gain hGain hr ω (T.epochEntry tr gain hGain k j ω)
  rw [hMode] at hv
  have hj : j<r := hv.2
  have hd : 0 ≤ d := by change 0≤T.radius k; rw [hRadius]; positivity
  have hdr : (r:ℝ)*d = g/16 := by
    change (r:ℝ)*T.radius k = g/16
    rw [hRadius]
    change (r:ℝ)*(g/(16*(r:ℝ))) = g/16
    field_simp [(show 0 < (r:ℝ) by exact_mod_cast hr).ne']
  have hc := T.stageAction_mem_core k j hr
  have hShift (m : ℕ) (hm : m<j) : |θ (m+1)-θ m| ≤ d := by
    have hA := T.earlier_epochs_in_stage tr gain hGain ω k j hr hd hLive m hm
    have hNe : c ≠ T.stageAction k m := by
      intro h
      exact hm.ne ((T.stageAction_injOn k hr hUnique) (hm.trans hj) hj h.symm)
    let e := T.epochEntry tr gain hGain k m ω
    let f := T.epochExit tr gain hGain k m ω
    have he : e+(f-e)=f :=
      Nat.add_sub_of_le (T.epochEntry_lt_exit tr gain hGain k m ω hA.1).le
    have hGood := hA.2.2.2.1 (f-e) he.le c hc
    change |T.observedCoordinate tr gain hGain c (e+(f-e)) ω-θ m+
      (if c=T.stageAction k m then ((f-e:ℕ):ℝ) else 0)| ≤ d at hGood
    have hf : f = T.epochEntry tr gain hGain k (m+1) ω := hA.2.1
    rw [he,hf,if_neg hNe,add_zero] at hGood
    exact hGood
  have hDisp := dist_le_Ico_sum_of_dist_le (f := θ) (Nat.zero_le j) (d := fun _ => d)
    (fun {m} _ hm => by simpa only [Real.dist_eq,abs_sub_comm] using hShift m hm)
  have hDisp' : |θ j-θ 0| ≤ (j:ℝ)*d := by
    simpa only [Real.dist_eq,abs_sub_comm,Finset.sum_const,Nat.card_Ico,Nat.sub_zero,nsmul_eq_mul] using hDisp
  have hJ : (j:ℝ)*d ≤ g/16 := by
    rw [← hdr]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le) hd
  have hNear := abs_le.mp (hDisp'.trans hJ)
  have hd' : d≤g/16 := by
    rw [← hdr]
    exact le_mul_of_one_le_left hd (by exact_mod_cast hr)
  have hInit : l≤θ 0 ∧ θ 0≤u := hStart c hc
  change g < θ j ∧ θ j+d-(T.localCap k:ℝ)≤g
  constructor <;> linarith only [hNear.1,hNear.2,hInit.1,hInit.2,hG,hMargin,hLocal,hd']

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan
