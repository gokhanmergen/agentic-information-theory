module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixCleanupClock
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixCenteredEpoch

@[expose] public section

open MeasureTheory Set

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan

noncomputable section

universe u

variable {Ω H : Type*} {R Y A : Type u}
    [MeasurableSpace Ω] [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace A]
    [MeasurableSpace H] [Fintype A] [MeasurableSingletonClass A] [Countable H] [DecidableEq A]
    (T : FixedPrefixPlan H A) (tr : CausalTrace Ω R Y)
    (gain : A → H → Y → ℝ) (hGain : ∀ a j, Measurable (gain a j))
    (seed : Measure R) [IsProbabilityMeasure seed]

private theorem sum_indicators_list_eq_count (xs : List A) (c : A) :
    (xs.map fun a => if a=c then (1:ℝ) else 0).sum = xs.count c := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    by_cases h : a=c
    · subst a
      simp [List.count_cons,ih,add_comm]
    · simp [List.count_cons,h,Ne.symm h,ih]

private theorem periodic_full_sweeps {f : ℕ → ℝ} {r : ℕ}
    (h : Function.Periodic f r) (n : ℕ) :
    (∑ j ∈ Finset.range (r*n), f j) = (n:ℝ)*(∑ j ∈ Finset.range r, f j) := by
  have hShift (k j : ℕ) : f (r*k+j) = f j := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show r*(k+1)+j = (r*k+j)+r by rw [Nat.mul_succ]; omega, h, ih]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,Finset.sum_range_add,ih]
    simp only [hShift,Nat.cast_succ,add_mul,one_mul]

/-- Every complete sweep contributes drift minus one to each core
coordinate when the list is a permutation of the core. -/
theorem cleanup_mean_sum (ω : Ω) (n : ℕ) (c : A)
    (hCore : 0 < T.core.length) (hUnique : T.core.Nodup) (hc : c ∈ T.core)
    (hEnd : T.cleanupEntry tr gain hGain ω+T.core.length*n ≤ T.cleanupExit tr gain hGain ω)
    (mean : A → ℝ) (hMean : ∀ a ∈ T.core, mean a = -(if a=c then 1 else 0)) :
    let e := T.cleanupEntry tr gain hGain ω
    let p := (T.controller gain hGain).policy seed
    (∑ j ∈ Finset.range (T.core.length*n), mean (tr.sampleAction p (e+j) ω)) = -(n:ℝ) := by
  dsimp only
  let f (j : ℕ) := mean (listedSchedule T.initialAction T.core (j%T.core.length))
  have hp : Function.Periodic f T.core.length := by
    intro k
    dsimp only [f]
    rw [Nat.add_mod_right]
  have he : (∑ j ∈ Finset.range (T.core.length*n),
      mean (tr.sampleAction ((T.controller gain hGain).policy seed)
        (T.cleanupEntry tr gain hGain ω+j) ω)) = ∑ j ∈ Finset.range (T.core.length*n), f j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [T.cleanup_action_at_offset tr gain hGain seed ω j
      ((Nat.add_lt_add_left (Finset.mem_range.mp hj) _).trans_le hEnd)]
  have hSum : (∑ j ∈ Finset.range T.core.length, f j) = -1 := by
    calc
      _ = ∑ j ∈ Finset.range T.core.length, mean (listedSchedule T.initialAction T.core j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        dsimp only [f]
        rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hj)]
      _ = (T.core.map mean).sum := listedSchedule_sum _ _ _
      _ = -(T.core.map fun a => if a=c then (1:ℝ) else 0).sum := by
        have he : T.core.map mean = T.core.map (fun a => -(if a=c then (1:ℝ) else 0)) :=
          List.map_congr_left hMean
        rw [he]
        have hNeg (xs : List ℝ) : (xs.map Neg.neg).sum = -xs.sum := by
          induction xs with
          | nil => simp
          | cons x xs ih => simp [ih, add_comm]
        simpa only [List.map_map, Function.comp_def] using
          hNeg (T.core.map fun a => if a=c then (1:ℝ) else 0)
      _ = -1 := by
        rw [sum_indicators_list_eq_count,List.count_eq_one_of_mem hUnique hc,Nat.cast_one]
  rw [he,periodic_full_sweeps hp,hSum]
  ring

theorem observedCoordinate_eq_reward_sum (e n : ℕ) (ω : Ω) (c : A)
    (inc : A → A → Y → ℝ)
    (hAffine : ∀ score a y c, T.coordinate (fun j => score j+gain a j y) c =
      T.coordinate score c+inc a c y) :
    let p := (T.controller gain hGain).policy seed
    T.observedCoordinate tr gain hGain c (e+n) ω =
      T.observedCoordinate tr gain hGain c e ω+
        ∑ j ∈ Finset.range n, tr.sampledReward p (fun a => inc a c) (e+j) ω := by
  dsimp only
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [← Nat.add_assoc,Finset.sum_range_succ]
    rw [T.observedCoordinate_add_reward tr gain hGain seed inc hAffine,ih,add_assoc]

/-- The live all-core test after a full sweep forces a positive
centered reward in some coordinate whose entry magnitude was small. -/
theorem cleanup_survival_requires_deviation (ω : Ω) (n : ℕ) (hn : 0 < n)
    (hCore : 0 < T.core.length) (hUnique : T.core.Nodup)
    (hInside : T.cleanupEntry tr gain hGain ω+T.core.length*n < T.cleanupExit tr gain hGain ω)
    (hStart : ∀ c ∈ T.core, T.observedCoordinate tr gain hGain c (T.cleanupEntry tr gain hGain ω) ω ≤ (n:ℝ)/2)
    (inc : A → A → Y → ℝ)
    (hAffine : ∀ score a y c, T.coordinate (fun j => score j+gain a j y) c =
      T.coordinate score c+inc a c y)
    (mean : A → A → ℝ) (hMean : ∀ a ∈ T.core, ∀ c ∈ T.core,
      mean a c = -(if a=c then 1 else 0)) :
    ∃ c ∈ T.core, (n:ℝ)/2 < ∑ j ∈ Finset.range (T.core.length*n),
      tr.sampledReward ((T.controller gain hGain).policy seed)
        (fun a y => inc a c y-mean a c) (T.cleanupEntry tr gain hGain ω+j) ω := by
  let e := T.cleanupEntry tr gain hGain ω
  let N := T.core.length*n
  let p := (T.controller gain hGain).policy seed
  have hNot := T.core_not_cleared_inside_full_cycles tr gain hGain ω n hn hCore hInside
  have hpos : ∃ c ∈ T.core, 0 < T.observedCoordinate tr gain hGain c (e+N) ω := by
    unfold coreCleared at hNot
    push_neg at hNot
    exact hNot
  obtain ⟨c,hc,hpos⟩ := hpos
  have hRaw := T.observedCoordinate_eq_reward_sum tr gain hGain seed e N ω c inc hAffine
  have hD := T.cleanup_mean_sum tr gain hGain seed ω n c hCore hUnique hc hInside.le
    (fun a => mean a c) (fun a ha => hMean a ha c hc)
  have hSum : (∑ j ∈ Finset.range N,
      tr.sampledReward p (fun a y => inc a c y-mean a c) (e+j) ω) =
      (∑ j ∈ Finset.range N, tr.sampledReward p (fun a => inc a c) (e+j) ω) +
        (n:ℝ) := by
    simp only [CausalTrace.sampledReward,tr.coherent,CausalTrace.sampleAction] at hD ⊢
    rw [Finset.sum_sub_distrib]
    rw [show ∑ j ∈ Finset.range N, mean (p.next (e+j) (tr.atTime (e+j) ω)) c = -(n:ℝ) from hD,sub_neg_eq_add]
  refine ⟨c,hc,?_⟩
  change _ < ∑ j ∈ Finset.range N, tr.sampledReward p
    (fun a y => inc a c y-mean a c) (e+j) ω
  rw [hSum]
  linarith only [hStart c hc,hpos,hRaw]

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan
