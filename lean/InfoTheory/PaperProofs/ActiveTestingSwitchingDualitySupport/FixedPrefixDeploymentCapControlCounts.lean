module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedCostCap
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.RouteSchedule
public import Mathlib.Data.List.Nodup

@[expose] public section

open scoped BigOperators

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

variable {A : Type*} [DecidableEq A]

private theorem listedSchedule_count (fallback a : A) (xs : List A)
    (hNoDup : xs.Nodup) (ha : a ∈ xs) :
    (∑ k ∈ Finset.range xs.length, if listedSchedule fallback xs k = a then (1:ℕ) else 0) = 1 := by
  rw [listedSchedule_sum fallback xs (fun b => if b = a then (1:ℕ) else 0)]
  have he (ys : List A) : (ys.map (fun b => if b = a then (1:ℕ) else 0)).sum = ys.count a := by
    induction ys with
    | nil => simp
    | cons b bs ih =>
      by_cases hb : b = a <;> simp [List.count_cons,hb,ih,Nat.add_comm]
  rw [he]
  exact List.count_eq_one_of_mem hNoDup ha

/-- At a completed cleanup sweep, each listed action's pull count has
increased by exactly the number of complete sweeps since entry. -/
theorem fixedCleanup_completeCycle_pullCount (act : ℕ → A) (fallback a : A) (xs : List A)
    (hNoDup : xs.Nodup) (ha : a ∈ xs) (e m : ℕ)
    (hSchedule : ∀ k < xs.length*m, act (e+k) = listedSchedule fallback xs (k%xs.length)) :
    fixedPullCount act (fun _ => true) a (e+xs.length*m) =
      fixedPullCount act (fun _ => true) a e+m := by
  classical
  induction m with
  | zero => simp
  | succ m ih =>
    let b := xs.length
    change fixedPullCount act (fun _ => true) a (e+b*(m+1)) =
      fixedPullCount act (fun _ => true) a e+(m+1)
    have he : e+b*(m+1) = (e+b*m)+b := by rw [Nat.mul_succ,Nat.add_assoc]
    rw [he]
    have hBase : fixedPullCount act (fun _ => true) a (e+b*m) =
        fixedPullCount act (fun _ => true) a e+m :=
      ih (fun k hk => hSchedule k (hk.trans_le (Nat.mul_le_mul_left _ (Nat.le_succ _))))
    unfold fixedPullCount at hBase ⊢
    simp only [true_and] at hBase ⊢
    rw [Finset.sum_range_add,hBase,Nat.add_assoc]
    have hc (k : ℕ) (hk : k < b) :
        act (e+b*m+k) = listedSchedule fallback xs k := by
      rw [Nat.add_assoc,hSchedule (b*m+k) (by change b*m+k < b*(m+1); rw [Nat.mul_succ]; omega)]
      congr 1
      change (b*m+k)%b = k
      rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hk]
    have hStep : (∑ k ∈ Finset.range b, if act (e+b*m+k) = a then (1:ℕ) else 0) = 1 := by
      calc
        _ = ∑ k ∈ Finset.range b, if listedSchedule fallback xs k = a then (1:ℕ) else 0 :=
          Finset.sum_congr rfl fun k hk => by rw [hc k (Finset.mem_range.mp hk)]
        _ = _ := listedSchedule_count fallback a xs hNoDup ha
    rw [hStep]

/-- The support-indexed counts outside a cleanup interval, together with
the length of that interval, equal the actual number of observations. -/
theorem fixedCleanup_partition_counts (act : ℕ → A) (S : Finset A) (e f N : ℕ)
    (hef : e ≤ f) (hfN : f ≤ N) (hSupport : ∀ k < N, act k ∈ S) :
    (∑ a ∈ S, fixedPullCount act (fun k => decide (k < e ∨ f ≤ k)) a N)+(f-e) = N := by
  classical
  let outside (k : ℕ) : ℕ := if k < e ∨ f ≤ k then 1 else 0
  have hSwitch :
      (∑ a ∈ S, fixedPullCount act (fun k => decide (k < e ∨ f ≤ k)) a N) =
        ∑ k ∈ Finset.range N, outside k := by
    unfold fixedPullCount
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    have hMem := hSupport k (Finset.mem_range.mp hk)
    by_cases h : k < e ∨ f ≤ k
    · simp only [h,decide_true,true_and,outside,if_true]
      rw [Finset.sum_eq_single (act k)]
      · simp
      · intro b _ hba
        simp [Ne.symm hba]
      · exact fun hn => (hn hMem).elim
    · simp [outside,h]
  have hSplit (p n : ℕ) : (∑ k ∈ Finset.range (p+n), outside k) =
      (∑ k ∈ Finset.range p, outside k) + ∑ k ∈ Finset.range n, outside (p+k) :=
    Finset.sum_range_add outside p n
  have h₁ : ∑ k ∈ Finset.range e, outside k = e := by
    calc
      _ = ∑ _k ∈ Finset.range e, (1:ℕ) :=
        Finset.sum_congr rfl fun k hk => if_pos (Or.inl (Finset.mem_range.mp hk))
      _ = _ := by simp
  have h₂ : ∑ k ∈ Finset.range (f-e), outside (e+k) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have h : k < f-e := Finset.mem_range.mp hk
    exact if_neg (by omega)
  have h₃ : ∑ k ∈ Finset.range (N-f), outside (f+k) = N-f := by
    calc
      _ = ∑ _k ∈ Finset.range (N-f), (1:ℕ) :=
        Finset.sum_congr rfl fun _ _ => if_pos (Or.inr (Nat.le_add_right _ _))
      _ = _ := by simp
  have ha : (∑ k ∈ Finset.range f, outside k) = e := by
    have hh := hSplit e (f-e)
    rw [Nat.add_sub_of_le hef,h₁,h₂,Nat.add_zero] at hh
    exact hh
  have hb := hSplit f (N-f)
  rw [Nat.add_sub_of_le hfN,ha,h₃] at hb
  rw [hSwitch,hb]
  omega

/-- The last started cyclic sweep has an index that bounds the whole
cleanup duration, allowing the final sweep to be incomplete. -/
theorem fixedCleanup_duration_le_of_cycle_bounds {r duration : ℕ} (hr : 0 < r) {B : ℝ}
    (hB : 0 ≤ B) (hBound : ∀ k : ℕ, 0 < k → r*k < duration → (k:ℝ) ≤ B) :
    (duration:ℝ) ≤ (r:ℝ)*(B+1) := by
  by_cases hz : duration = 0
  · rw [hz,Nat.cast_zero]
    positivity
  let k := (duration-1)/r
  have hEq : (duration-1)%r+r*k = duration-1 := Nat.mod_add_div (duration-1) r
  have hMod : (duration-1)%r < r := Nat.mod_lt _ hr
  have hk : r*k < duration := by omega
  have hUpper : duration ≤ r*(k+1) := by rw [Nat.mul_succ]; omega
  have hkB : (k:ℝ) ≤ B := by
    by_cases hkz : k = 0
    · simpa [hkz] using hB
    · exact hBound k (Nat.pos_of_ne_zero hkz) hk
  have hUpper' : (duration:ℝ) ≤ (r:ℝ)*((k:ℝ)+1) := by exact_mod_cast hUpper
  exact hUpper'.trans (mul_le_mul_of_nonneg_left (add_le_add hkB le_rfl) (by positivity))

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

run_cmd do
  let results := #[
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.fixedCleanup_completeCycle_pullCount,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.fixedCleanup_partition_counts,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.fixedCleanup_duration_le_of_cycle_bounds]
  for result in results do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
