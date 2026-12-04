module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixAcceptance

@[expose] public section

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan

noncomputable section

variable {H A : Type*} [DecidableEq A] (T : FixedPrefixPlan H A)

theorem stageStep_deviates (k j n : ℕ) (entry : A → ℝ) (score : FixedPrefixScore H)
    (h : T.stageDeviation k j (n+1) entry score) :
    T.advanceMode (.stage k j n) entry score = T.stageAbort k score := by
  classical
  simp [advanceMode,h]

theorem stageStep_continues (k j n : ℕ) (entry : A → ℝ) (score : FixedPrefixScore H)
    (hDev : ¬T.stageDeviation k j (n+1) entry score)
    (hNotCross : T.target k < T.coordinate score (T.stageAction k j))
    (hCap : n+1 < T.localCap k) :
    T.advanceMode (.stage k j n) entry score = .stage k j (n+1) := by
  classical
  simp [advanceMode,hDev,not_le_of_gt hNotCross,not_le_of_gt hCap]

theorem stageStep_crosses (k j n : ℕ) (entry : A → ℝ) (score : FixedPrefixScore H)
    (hDev : ¬T.stageDeviation k j (n+1) entry score)
    (hCross : T.coordinate score (T.stageAction k j) ≤ T.target k) :
    T.advanceMode (.stage k j n) entry score =
      if j+1<T.core.length then .stage k (j+1) 0
      else if k+1<T.stages then .stage (k+1) 0 0
      else T.enterCleanup score := by
  classical
  simp [advanceMode,hDev,hCross]

theorem stageStep_cap (k j n : ℕ) (entry : A → ℝ) (score : FixedPrefixScore H)
    (hDev : ¬T.stageDeviation k j (n+1) entry score)
    (hNotCross : T.target k < T.coordinate score (T.stageAction k j))
    (hCap : T.localCap k ≤ n+1) :
    T.advanceMode (.stage k j n) entry score = T.stageAbort k score := by
  classical
  simp [advanceMode,hDev,not_le_of_gt hNotCross,hCap]

/-- During a surviving epoch, the coordinate monitor is still measured
relative to the same entry score. A new epoch starts with zero elapsed
samples and resets this monitor. -/
theorem stageEntry_on_continuation (k j n : ℕ) (entry : A → ℝ) (score : FixedPrefixScore H) :
    T.setEntry (.stage k j (n+1)) score entry = entry := rfl

theorem stageEntry_on_new_epoch (k j : ℕ) (entry : A → ℝ) (score : FixedPrefixScore H) :
    T.setEntry (.stage k j 0) score entry = T.coordinate score := rfl

theorem coreCleanupStep_checks_only_at_boundary (n : ℕ) (entry : A → ℝ) (score : FixedPrefixScore H)
    (h : (n+1)%T.core.length ≠ 0) :
    T.advanceMode (.coreCleanup n) entry score = .coreCleanup (n+1) := by
  classical
  simp [advanceMode,h]

theorem coreCleanupStep_at_clear_boundary (n : ℕ) (entry : A → ℝ) (score : FixedPrefixScore H)
    (h : (n+1)%T.core.length=0) (hClear : T.coreCleared score) :
    T.advanceMode (.coreCleanup n) entry score = T.nextNoncore T.noncore score := by
  classical
  simp [advanceMode,h,hClear]

/-- Before it reports or enters a non-core run, the controller checks
the head of the list and drops exactly those leading coordinates that
are already nonpositive. -/
theorem nextNoncore_observedHead_positive (pending new : List A) (score : FixedPrefixScore H)
    (h : T.nextNoncore pending score = .noncoreCleanup new) :
    ∃ a as, new = a::as ∧ new <:+ pending ∧ 0 < T.coordinate score a := by
  classical
  induction pending with
  | nil => simp [nextNoncore] at h
  | cons a as ih =>
    by_cases he : T.coordinate score a ≤ 0
    · obtain ⟨b,bs,hb,hS,hPos⟩ := ih (by simpa [nextNoncore,he] using h)
      exact ⟨b,bs,hb,hS.trans (List.suffix_cons ..),hPos⟩
    · have hn : a::as = new := by simpa [nextNoncore,he] using h
      refine ⟨a,as,hn.symm,?_,lt_of_not_ge he⟩
      rw [← hn]

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan
