module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixStageLogic

@[expose] public section

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

namespace FixedPrefixPlan

variable {H A : Type*} [DecidableEq A] (T : FixedPrefixPlan H A)

private theorem nextNoncore_ne_stage (pending : List A) (score : FixedPrefixScore H)
    (k j n : ℕ) : T.nextNoncore pending score ≠ .stage k j n := by
  classical
  induction pending with
  | nil => simp [nextNoncore]
  | cons a as ih =>
    by_cases h : T.coordinate score a ≤ 0 <;> simp [nextNoncore,h,ih]

theorem enterCleanup_ne_stage (score : FixedPrefixScore H) (k j n : ℕ) :
    T.enterCleanup score ≠ .stage k j n := by
  classical
  unfold enterCleanup
  split
  · exact T.nextNoncore_ne_stage _ _ _ _ _
  · simp

theorem stageAbort_ne_stage (score : FixedPrefixScore H) (k k' j n : ℕ) :
    T.stageAbort k score ≠ .stage k' j n := by
  unfold stageAbort
  split
  · simp
  · exact T.enterCleanup_ne_stage _ _ _ _

/-- When the controller stays in Phase A, its tour index either stays
fixed or advances by one directed edge. A stage boundary keeps the
index fixed, because its first action is the preceding last action. -/
theorem stage_tourIndex_step (k j n k' j' n' : ℕ) (entry : A → ℝ) (score : FixedPrefixScore H)
    (hj : j < T.core.length) (hk : k < T.stages)
    (h : T.advanceMode (.stage k j n) entry score = .stage k' j' n') :
    j' < T.core.length ∧ k' < T.stages ∧
      (k'*(T.core.length-1)+j' = k*(T.core.length-1)+j ∨
       k'*(T.core.length-1)+j' = k*(T.core.length-1)+j+1) := by
  classical
  by_cases hd : T.stageDeviation k j (n+1) entry score
  · rw [T.stageStep_deviates k j n entry score hd] at h
    exact (T.stageAbort_ne_stage score k k' j' n' h).elim
  by_cases hc : T.coordinate score (T.stageAction k j) ≤ T.target k
  · rw [T.stageStep_crosses k j n entry score hd hc] at h
    by_cases hj' : j+1 < T.core.length
    · simp only [if_pos hj',FixedPrefixMode.stage.injEq] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      exact ⟨hj',hk,Or.inr (by omega)⟩
    · by_cases hk' : k+1 < T.stages
      · simp only [if_neg hj',if_pos hk',FixedPrefixMode.stage.injEq] at h
        obtain ⟨rfl,rfl,rfl⟩ := h
        refine ⟨by omega,hk',Or.inl ?_⟩
        rw [Nat.add_mul,one_mul,add_zero]
        omega
      · rw [if_neg hj',if_neg hk'] at h
        exact (T.enterCleanup_ne_stage score k' j' n' h).elim
  · by_cases hcap : T.localCap k ≤ n+1
    · rw [T.stageStep_cap k j n entry score hd (lt_of_not_ge hc) hcap] at h
      exact (T.stageAbort_ne_stage score k k' j' n' h).elim
    · rw [T.stageStep_continues k j n entry score hd (lt_of_not_ge hc) (lt_of_not_ge hcap)] at h
      injection h
      subst_vars
      exact ⟨hj,hk,Or.inl rfl⟩

end FixedPrefixPlan

/-- Repeating a tour action incurs zero cost. Therefore the actual cost
on any segment with a monotone unit-step tour index is exactly a sum of
the tour edges visited over that segment. -/
theorem rotation_cost_of_unit_steps {A : Type*} {r : ℕ} (hr : 0 < r) (v : Fin r → A)
    (w : A → A → ℝ) (hDiag : ∀ a, w a a = 0) (p : ℕ → ℕ) (N : ℕ)
    (hStart : p 0 = 0)
    (hStep : ∀ n < N, p (n+1) = p n ∨ p (n+1) = p n+1) :
    (∑ n ∈ Finset.range N,
      w (cyclicTourAction hr v (p n)) (cyclicTourAction hr v (p (n+1)))) =
      ∑ n ∈ Finset.range (p N), w (cyclicTourAction hr v n) (cyclicTourAction hr v (n+1)) := by
  induction N with
  | zero => simp [hStart]
  | succ N ih =>
    have hPrevious := ih (fun n hn => hStep n (hn.trans (Nat.lt_succ_self N)))
    have hNext := hStep N (Nat.lt_succ_self N)
    rw [Finset.sum_range_succ,hPrevious]
    rcases hNext with h | h
    · rw [h,hDiag,add_zero]
    · rw [h,Finset.sum_range_succ]

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
