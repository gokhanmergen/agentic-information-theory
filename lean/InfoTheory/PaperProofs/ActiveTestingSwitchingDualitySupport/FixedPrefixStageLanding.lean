module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixStageClock

@[expose] public section

open MeasureTheory Set

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan

noncomputable section

universe u

variable {H : Type*} {A : Type u} [DecidableEq A] (T : FixedPrefixPlan H A)

private theorem stageAction_eq_getElem (k j : ℕ) (hr : 0 < T.core.length) :
    T.stageAction k j = T.core[(k*(T.core.length-1)+j)%T.core.length]'(Nat.mod_lt _ hr) := by
  simp [stageAction,listedSchedule,List.getElem?_eq_getElem (Nat.mod_lt _ hr)]

theorem stageAction_mem_core (k j : ℕ) (hr : 0 < T.core.length) :
    T.stageAction k j ∈ T.core := by
  rw [T.stageAction_eq_getElem k j hr]
  exact List.getElem_mem _

theorem stageAction_injOn (k : ℕ) (hr : 0 < T.core.length) (hNodup : T.core.Nodup) :
    Set.InjOn (T.stageAction k) (Set.Iio T.core.length) := by
  intro j hj j' hj' he
  rw [T.stageAction_eq_getElem k j hr,T.stageAction_eq_getElem k j' hr] at he
  have he' := hNodup.getElem_inj_iff.mp he
  have hMod := Nat.ModEq.add_left_cancel' (k*(T.core.length-1)) (show
    k*(T.core.length-1)+j ≡ k*(T.core.length-1)+j' [MOD T.core.length] from he')
  change j%T.core.length = j'%T.core.length at hMod
  rwa [Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hj'] at hMod

theorem stageAction_surj_core (k : ℕ) (hr : 0 < T.core.length) {a : A} (ha : a ∈ T.core) :
    ∃ j < T.core.length, T.stageAction k j = a := by
  obtain ⟨m,hm,ha⟩ := List.mem_iff_getElem.mp ha
  let r := T.core.length
  let x := k*(r-1)
  let j := (m+r-x%r)%r
  have hj : j < r := Nat.mod_lt _ hr
  have hx : x%r < r := Nat.mod_lt _ hr
  have hMod : (x+j)%r = m := by
    change (x+((m+r-x%r)%r))%r = m
    calc
      _ = (x%r+((m+r-x%r)%r))%r := by rw [Nat.add_mod x,Nat.mod_mod]
      _ = (x%r+(m+r-x%r))%r := by
        rw [Nat.add_mod (x%r) (m+r-x%r)]
        simp only [Nat.mod_mod]
      _ = m := by
        have he : x%r+(m+r-x%r) = m+r := by omega
        rw [he,Nat.add_mod_right,Nat.mod_eq_of_lt hm]
  refine ⟨j,hj,?_⟩
  rw [T.stageAction_eq_getElem k j hr]
  simpa only [show (k*(T.core.length-1)+j)%T.core.length = m from hMod] using ha

private theorem stage_inactive_bound (f : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n)
    {d : ℝ} (hstep : ∀ j, m ≤ j → j < n → |f (j+1)-f j| ≤ d) :
    |f n-f m| ≤ ((n-m:ℕ):ℝ)*d := by
  have h := dist_le_Ico_sum_of_dist_le (f := f) hmn (d := fun _ => d)
    (fun {j} hj hjn => by simpa only [Real.dist_eq,abs_sub_comm] using hstep j hj hjn)
  simpa only [Real.dist_eq,abs_sub_comm,Finset.sum_const,Nat.card_Ico,nsmul_eq_mul] using h

variable {Ω : Type*} {R Y : Type u}
    [MeasurableSpace Ω] [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace H]
    [MeasurableSpace A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Countable A] [Countable H]
    (tr : CausalTrace Ω R Y)
    (gain : A → H → Y → ℝ) (hGain : ∀ a j, Measurable (gain a j))

/-- On a stage whose reached epochs all stay within the monitor and
below the global cap, every tour epoch is actually reached. The stage
lands in the next interval and enters the next stage or cleanup at its
last epoch's exit. -/
theorem actual_stage_landing (ω : Ω) (k : ℕ) (l u : ℝ)
    (hr : 0 < T.core.length) (hUnique : T.core.Nodup)
    (hG : 4 ≤ T.target k) (hMargin : T.target k ≤ l/4)
    (hRadius : T.radius k = T.target k/(16*(T.core.length:ℝ)))
    (hLocal : 2*u ≤ (T.localCap k:ℝ))
    (hReached : ω ∈ T.epochReached tr gain hGain k 0)
    (hStart : ∀ c ∈ T.core, l ≤ T.observedCoordinate tr gain hGain c
        (T.epochEntry tr gain hGain k 0 ω) ω ∧
      T.observedCoordinate tr gain hGain c (T.epochEntry tr gain hGain k 0 ω) ω ≤ u)
    (hCap : ∀ j<T.core.length, ω ∈ T.epochReached tr gain hGain k j →
      T.epochExit tr gain hGain k j ω < T.globalCap)
    (hGood : ∀ j<T.core.length, ω ∈ T.epochReached tr gain hGain k j →
      ∀ (s : ℕ), T.epochEntry tr gain hGain k j ω+s ≤ T.epochExit tr gain hGain k j ω →
      ∀ c ∈ T.core,
      |T.observedCoordinate tr gain hGain c (T.epochEntry tr gain hGain k j ω+s) ω-
        T.observedCoordinate tr gain hGain c (T.epochEntry tr gain hGain k j ω) ω+
        (if c = T.stageAction k j then (s:ℝ) else 0)| ≤ T.radius k) :
    let f := T.epochExit tr gain hGain k (T.core.length-1) ω
    let st := T.observedState tr gain hGain f ω
    (∀ j<T.core.length, ω ∈ T.epochReached tr gain hGain k j) ∧
    (∀ c ∈ T.core, T.target k/2 ≤ T.observedCoordinate tr gain hGain c f ω ∧
      T.observedCoordinate tr gain hGain c f ω ≤ 2*T.target k) ∧
    st.1 = if k+1<T.stages then .stage (k+1) 0 0 else T.enterCleanup st.2.2.1 := by
  let r := T.core.length
  let g := T.target k
  let d := T.radius k
  let a := T.stageAction k
  let e (j : ℕ) := T.epochEntry tr gain hGain k j ω
  let f (j : ℕ) := T.epochExit tr gain hGain k j ω
  let θ (j : ℕ) (c : A) := T.observedCoordinate tr gain hGain c (if j<r then e j else f (r-1)) ω
  have hθ (j : ℕ) (hj : j<r) (c : A) :
      θ j c = T.observedCoordinate tr gain hGain c (e j) ω := by simp only [θ,if_pos hj]
  have hd : 0 ≤ d := by
    change 0 ≤ T.radius k
    rw [hRadius]
    positivity
  have hrd : (r:ℝ)*d = g/16 := by
    change (r:ℝ)*T.radius k = g/16
    rw [hRadius]
    change (r:ℝ)*(g/(16*(r:ℝ))) = g/16
    field_simp [(show 0 < (r:ℝ) from by exact_mod_cast hr).ne']
  have hcount {n : ℕ} (hn : n≤r) : (n:ℝ)*d ≤ g/16 := by
    rw [← hrd]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hd
  have hd' : d ≤ g/16 := by simpa using hcount hr
  have hEach (j : ℕ) (hj : j<r) :
      (ω ∈ T.epochReached tr gain hGain k j) ∧
      (j+1<r → ω ∈ T.epochReached tr gain hGain k (j+1)) ∧
      g-1-2*d < θ (j+1) (a j) ∧ θ (j+1) (a j) ≤ g ∧
      ∀ c ∈ T.core, c ≠ a j → |θ (j+1) c-θ j c| ≤ d := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      have hLive : ω ∈ T.epochReached tr gain hGain k j := by
        cases j with
        | zero => exact hReached
        | succ i => exact ((ih i (Nat.lt_succ_self i) (by omega)).2.1 hj)
      have ha := T.stageAction_mem_core k j hr
      have hPre : |θ j (a j)-θ 0 (a j)| ≤ (j:ℝ)*d := by
        simpa only [Nat.sub_zero] using stage_inactive_bound (fun n => θ n (a j))
          (Nat.zero_le j) (fun n _ hn => (ih n hn (hn.trans hj)).2.2.2.2 (a j) ha
            (fun he => (Nat.ne_of_lt hn).symm ((T.stageAction_injOn k hr hUnique) hj (hn.trans hj) he)))
      have hNear := abs_le.mp (hPre.trans (hcount hj.le))
      have hInit := hStart (a j) ha
      have lh : g < θ j (a j) := by
        rw [hθ 0 hr] at hNear
        linarith only [hNear.1,hInit.1,hG,hMargin]
      have uh : θ j (a j)+d-(T.localCap k:ℝ) ≤ g := by
        rw [hθ 0 hr] at hNear
        linarith only [hNear.2,hInit.1,hInit.2,hd',hG,hMargin,hLocal]
      rw [hθ j hj] at lh uh
      have hLand := T.actual_epoch_landing_interval tr gain hGain k j ω hLive
        (hCap j hj hLive) ha lh uh (hGood j hj hLive)
      dsimp only at hLand
      have hEndGood (c : A) (hc : c ∈ T.core) :
          |T.observedCoordinate tr gain hGain c (f j) ω-
            T.observedCoordinate tr gain hGain c (e j) ω+
            (if c=a j then ((f j-e j:ℕ):ℝ) else 0)| ≤ d := by
        have he : e j+(f j-e j)=f j :=
          Nat.add_sub_of_le (T.epochEntry_lt_exit tr gain hGain k j ω hLive).le
        have hg := hGood j hj hLive (f j-e j) he.le c hc
        change |T.observedCoordinate tr gain hGain c (e j+(f j-e j)) ω-
          T.observedCoordinate tr gain hGain c (e j) ω+
          (if c=a j then ((f j-e j:ℕ):ℝ) else 0)| ≤ d at hg
        rwa [he] at hg
      have hMode := T.observedMode_at_good_epochExit tr gain hGain ω k j hLive hLand.2.1 hEndGood
      have hNext (h : j+1<r) :
          e (j+1) = f j ∧ ω ∈ T.epochReached tr gain hGain k (j+1) :=
        T.epochEntry_eq_previous_exit tr gain hGain hr ω k j k (j+1) (hCap j hj hLive)
          (by
            have h' : j+1<T.core.length := h
            simpa only [if_pos h'] using hMode)
      have hAgree (c : A) : θ (j+1) c = T.observedCoordinate tr gain hGain c (f j) ω := by
        dsimp only [θ]
        by_cases h : j+1<r
        · rw [if_pos h,(hNext h).1]
        · rw [if_neg h,show r-1 = j by omega]
      refine ⟨hLive,fun h => (hNext h).2,?_,?_,?_⟩
      · rw [hAgree]; exact hLand.1
      · rw [hAgree]; exact hLand.2.1
      · intro c hc hne
        rw [hAgree,hθ j hj]
        exact hLand.2.2 c hc hne
  dsimp only
  refine ⟨fun j hj => (hEach j hj).1,?_,?_⟩
  · intro c hc
    obtain ⟨j,hj,haj⟩ := T.stageAction_surj_core k hr hc
    change a j = c at haj
    have hTail : |θ r c-θ (j+1) c| ≤ ((r-(j+1):ℕ):ℝ)*d := by
      apply stage_inactive_bound (fun n => θ n c) (Nat.succ_le_of_lt hj)
      intro n hn hn'
      apply (hEach n hn').2.2.2.2 c hc
      intro he
      exact (Nat.ne_of_lt (show j<n by omega)) (T.stageAction_injOn k hr hUnique hj hn' (haj.trans he))
    have hLast := abs_le.mp (hTail.trans (hcount (Nat.sub_le _ _)))
    have hLand := (hEach j hj).2.2
    rw [haj] at hLand
    change g/2 ≤ T.observedCoordinate tr gain hGain c (f (r-1)) ω ∧
      T.observedCoordinate tr gain hGain c (f (r-1)) ω ≤ 2*g
    have he : θ r c = T.observedCoordinate tr gain hGain c (f (r-1)) ω := by simp [θ]
    rw [← he]
    constructor <;> linarith only [hLast.1,hLast.2,hLand.1,hLand.2.1,hd',hG]
  · have hj : r-1<r := Nat.sub_lt hr (by decide)
    have hLive := (hEach (r-1) hj).1
    have hLand := (hEach (r-1) hj).2.2.2.1
    have heq : r-1+1 = r := by omega
    rw [heq] at hLand
    have he : θ r (a (r-1)) = T.observedCoordinate tr gain hGain (a (r-1)) (f (r-1)) ω := by
      simp [θ]
    rw [he] at hLand
    have he' : e (r-1)+(f (r-1)-e (r-1)) = f (r-1) :=
      Nat.add_sub_of_le (T.epochEntry_lt_exit tr gain hGain k (r-1) ω hLive).le
    have hEnd (c : A) (hc : c ∈ T.core) :=
      hGood (r-1) hj hLive (f (r-1)-e (r-1)) he'.le c hc
    have heq' : ¬ r-1+1<r := by omega
    apply (Eq.trans (T.observedMode_at_good_epochExit tr gain hGain ω k (r-1) hLive hLand
      (fun c hc => by simpa only [e,he'] using hEnd c hc)) _)
    simp [heq',r]

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan
