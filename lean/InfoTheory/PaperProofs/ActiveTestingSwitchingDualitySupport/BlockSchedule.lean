module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.ScheduledDecision
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.OperationalCost

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators ProbabilityTheory

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

variable {A : Type*}

/-- Visit each action in the list for one contiguous block of observations. -/
def blockSchedule (fallback : A) (actions : List A) (len time : ℕ) : A :=
  (actions[time/len]?).getD fallback

theorem blockSchedule_at (fallback : A) (actions : List A) {len k j : ℕ}
    (h : k < len) (hj : j < actions.length) :
    blockSchedule fallback actions len (len*j+k) = actions[j] := by
  have hlen : 0 < len := (Nat.zero_le k).trans_lt h
  have he : (len*j+k)/len = j := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hlen, Nat.div_eq_of_lt h, zero_add]
  simp [blockSchedule,he,hj]

/-- Every action occurring in the list contributes at least one full
block of occurrences to the deterministic schedule. -/
theorem blockSchedule_occurs [DecidableEq A] (fallback : A) (actions : List A)
    (len : ℕ) {a : A} (ha : a ∈ actions) :
    len ≤ ((Finset.range (len*actions.length)).filter fun k =>
      blockSchedule fallback actions len k = a).card := by
  obtain ⟨j,hj,hr⟩ := List.mem_iff_getElem.mp ha
  have hmaps : Set.MapsTo (fun k => len*j+k) (Finset.range len : Set ℕ)
      ((Finset.range (len*actions.length)).filter fun k => blockSchedule fallback actions len k = a) := by
    intro k hk
    have hlt := Finset.mem_range.mp hk
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr ?_, (blockSchedule_at fallback actions hlt hj).trans hr⟩
    have hh := Nat.mul_le_mul_left len (Nat.succ_le_of_lt hj)
    rw [Nat.mul_succ] at hh
    change len*j+k < len*actions.length
    omega
  simpa using Finset.card_le_card_of_injOn (fun k => len*j+k) hmaps
    (fun _ _ _ _ h => Nat.add_left_cancel h)


/-- No switch takes place within an action block. -/
theorem blockSchedule_pred_eq (fallback : A) (actions : List A) {len n : ℕ}
    (hlen : 0 < len) (h : ¬len ∣ n) :
    blockSchedule fallback actions len (n-1) = blockSchedule fallback actions len n := by
  have hmod : 0 < n%len := Nat.pos_of_ne_zero (fun hz => h (Nat.dvd_iff_mod_eq_zero.mpr hz))
  have hn : n-1 = (n%len-1) + len*(n/len) := by
    have hh := Nat.mod_add_div n len
    omega
  have hquot : (n-1)/len = n/len := by
    conv_lhs => rw [hn, Nat.add_mul_div_left _ _ hlen,
      Nat.div_eq_of_lt ((Nat.sub_le _ _).trans_lt (Nat.mod_lt _ hlen)), zero_add]
  rw [blockSchedule, blockSchedule, hquot]

/-- The block schedule pays at most one transition per block.
This keeps its cost linear in the confidence scale even when
every transition costs a constant multiple of that scale. -/
theorem blockSchedule_cost_le (fallback : A) (actions : List A) {len : ℕ} (hlen : 0 < len)
    (s : A → ℝ) (w : A → A → ℝ) (a₀ : A) {smax wmax : ℝ}
    (hs : ∀ a, s a ≤ smax) (hw : ∀ a b, w a b ≤ wmax)
    (hd : ∀ a, w a a = 0) (hw₀ : 0 ≤ wmax) :
    actionCost s w a₀ (blockSchedule fallback actions len) (len*actions.length) ≤
      (len*actions.length : ℕ)*smax + (actions.length:ℝ)*wmax := by
  let N := len*actions.length
  let act := blockSchedule fallback actions len
  let switches := (Finset.range N).filter fun k => len ∣ k
  have hc : switches.card ≤ actions.length := by
    rw [← Finset.card_range actions.length]
    apply Finset.card_le_card_of_injOn (fun k : ℕ => k/len)
    · intro k hk
      have hk₀ := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      apply Finset.mem_range.mpr
      exact (Nat.div_lt_iff_lt_mul hlen).mpr (by simpa only [N,Nat.mul_comm] using hk₀)
    · intro j hj k hk h
      have hj' := Nat.div_mul_cancel (Finset.mem_filter.mp hj).2
      have hk' := Nat.div_mul_cancel (Finset.mem_filter.mp hk).2
      change j/len = k/len at h
      exact hj'.symm.trans ((congrArg (fun x => x*len) h).trans hk')
  have hstep (k : ℕ) : stepCost s w a₀ act k ≤
      smax + (if len ∣ k then wmax else 0) := by
    unfold stepCost
    apply add_le_add (hs _)
    by_cases h : len ∣ k
    · rw [ite_eq_left h]
      exact hw _ _
    · have hk : k ≠ 0 := fun hk => h (hk ▸ dvd_zero _)
      rw [ite_eq_right h, ite_eq_right hk]
      change w (blockSchedule fallback actions len (k-1)) (blockSchedule fallback actions len k) ≤ 0
      rw [blockSchedule_pred_eq fallback actions hlen h, hd]
  calc
    _ ≤ ∑ k ∈ Finset.range N, (smax + if len ∣ k then wmax else 0) :=
      Finset.sum_le_sum (fun k _ => hstep k)
    _ = (N:ℝ)*smax + (switches.card:ℝ)*wmax := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      have hc' : (switches.card : ℝ) ≤ actions.length := by exact_mod_cast hc
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hc' hw₀)

variable {H R Y : Type u} [Fintype H] [DecidableEq H] [MeasurableSpace H]
  [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace A]
  [Countable A] [MeasurableSingletonClass A]

/-- A fixed block schedule followed by a measurable pairwise score
decision has error at most the number of competing labels times the
affinity contraction from a single distinguishing block. -/
theorem exists_blockSchedule_decision (policy : CausalPolicy R Y A)
    (P : H → Kernel A Y) [∀ i, IsMarkovKernel (P i)]
    (hAC : ∀ i j a, P i a ≪ P j a) (fallback : A) (actions : List A)
    (len : ℕ) (default : H) {q : ℝ≥0∞} (hq : q ≤ 1)
    (hSep : ∀ i j, i ≠ j →
      ∃ a ∈ actions, CausalPolicy.halfAffinity (P i) (P j) a ≤ q) :
    let schedule := policy.schedulePolicy (blockSchedule fallback actions len)
    let n := len*actions.length
    ∃ decide : CausalHistory R Y n → H, Measurable decide ∧ ∀ i,
      schedule.historyLaw (P i) n {x | decide x ≠ i} ≤
        (Fintype.card {j // j ≠ i} : ℝ≥0∞)*q^len := by
  classical
  dsimp only
  let act := blockSchedule fallback actions len
  let schedule := policy.schedulePolicy act
  let n := len*actions.length
  obtain ⟨decide,hm,hd⟩ := schedule.exists_measurable_score_decision P hAC n default
  refine ⟨decide,hm,fun i => (hd i).trans ?_⟩
  have hs (j : {j // j ≠ i}) :
      schedule.historyLaw (P i) n {x | schedule.logLikelihood (P i) (P j.val) n x ≤ 0} ≤ q^len := by
    obtain ⟨a,ha,haq⟩ := hSep i j.val j.property.symm
    have hAll : ∀ k x, x ∈ schedule.followedSchedule act k := by
      intro k
      induction k with
      | zero => exact fun _ => Set.mem_univ _
      | succ k ih =>
        intro x
        exact ⟨⟨ih x.1,rfl⟩,Set.mem_univ _⟩
    have h := schedule.historyLaw_scheduled_branch_error_le_pow (P i) (P j.val)
      (hAC i j.val) (hAC j.val i) act n a
      (measurableSet_le (schedule.measurable_logLikelihood _ _ _) measurable_const)
      (fun x _ => hAll n x) (fun _ hx => hx)
    have hc : len ≤ ((Finset.range n).filter fun k => act k = a).card :=
      blockSchedule_occurs fallback actions len ha
    refine h.trans ((pow_le_pow_left' haq _).trans ?_)
    exact pow_le_pow_right_of_le_one' hq hc
  calc
    _ ≤ ∑ _j : {j // j ≠ i}, q^len := Finset.sum_le_sum fun j _ => hs j
    _ = _ := by simp [nsmul_eq_mul]

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
