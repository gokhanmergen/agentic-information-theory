module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentNoncoreRetention

@[expose] public section

open MeasureTheory

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan

noncomputable section

variable {H A : Type*} [DecidableEq A] (T : FixedPrefixPlan H A)

/-- The five chronological phases of the deployed finite prefix. -/
def billPhase : FixedPrefixMode A → ℕ
  | .probe _ => 0
  | .stage _ _ _ => 1
  | .coreCleanup _ => 2
  | .noncoreCleanup _ => 3
  | .done _ => 4

/-- A non-core action is charged only when a visit ends and the
remaining schedule decreases. -/
def billNoncore : FixedPrefixMode A → ℕ
  | .noncoreCleanup xs => xs.length
  | .done _ => 0
  | _ => T.noncore.length

theorem billPhase_le_four (m : FixedPrefixMode A) : billPhase m ≤ 4 := by
  cases m <;> simp [billPhase]

private theorem billNoncore_of_within {xs : List A} {m : FixedPrefixMode A}
    (hm : noncoreWithin xs m) :
    3 ≤ billPhase m ∧ T.billNoncore m ≤ xs.length := by
  rcases hm with ⟨ys,front,rfl,rfl⟩ | ⟨_,rfl⟩
  · simp [billPhase,billNoncore]
  · simp [billPhase,billNoncore]

private theorem bill_enterCleanup (score : FixedPrefixScore H) :
    2 ≤ billPhase (T.enterCleanup score) ∧
      T.billNoncore (T.enterCleanup score) ≤ T.noncore.length := by
  classical
  unfold enterCleanup
  split
  · have hh := T.billNoncore_of_within (T.nextNoncore_within T.noncore score)
    exact ⟨(by decide : 2 ≤ 3).trans hh.1,hh.2⟩
  · simp [billPhase,billNoncore]

private theorem bill_stageAbort (k : ℕ) (score : FixedPrefixScore H) :
    2 ≤ billPhase (T.stageAbort k score) ∧
      T.billNoncore (T.stageAbort k score) ≤ T.noncore.length := by
  cases h : T.largeStage k with
  | false => simpa only [stageAbort,h,Bool.false_eq_true,if_false] using T.bill_enterCleanup score
  | true => simp [stageAbort,h,billPhase,billNoncore]

private theorem bill_afterProbe (score : FixedPrefixScore H) :
    T.billNoncore (T.afterProbe score) ≤ T.noncore.length ∧
      (billPhase (T.afterProbe score) = 1 → T.afterProbe score = .stage 0 0 0) := by
  classical
  unfold afterProbe
  split
  · split
    · obtain ⟨ha,hb⟩ := T.bill_enterCleanup score
      exact ⟨hb,fun h => by omega⟩
    · split <;> simp [billPhase,billNoncore]
  · simp [billPhase,billNoncore]

theorem initialMode_stage_eq (h : billPhase T.initialMode = 1) :
    T.initialMode = .stage 0 0 0 := by
  by_cases he : T.probeActions.isEmpty = true
  · simp only [initialMode,if_pos he] at h ⊢
    exact (T.bill_afterProbe _).2 h
  · simp [initialMode,he,billPhase] at h

theorem billNoncore_initialMode :
    T.billNoncore T.initialMode ≤ T.noncore.length := by
  unfold initialMode
  split
  · exact (T.bill_afterProbe _).1
  · simp [billNoncore]

/-- The machine moves forward through its phases and uses up the
non-core action list. If it enters the stage phase, its stage, epoch,
and within-epoch sample counters start at zero. -/
theorem bill_advanceMode (old : FixedPrefixMode A) (entry : A → ℝ)
    (score : FixedPrefixScore H) :
    let new := T.advanceMode old entry score
    billPhase old ≤ billPhase new ∧ T.billNoncore new ≤ T.billNoncore old ∧
      (billPhase old < 1 → billPhase new = 1 → new = .stage 0 0 0) := by
  classical
  dsimp only
  cases old with
  | probe n =>
    simp only [advanceMode]
    split
    · simp [billPhase,billNoncore]
    · exact ⟨Nat.zero_le _,(T.bill_afterProbe score).1,fun _ => (T.bill_afterProbe score).2⟩
  | stage k j n =>
    suffices 1 ≤ billPhase (T.advanceMode (.stage k j n) entry score) ∧
        T.billNoncore (T.advanceMode (.stage k j n) entry score) ≤ T.noncore.length by
      exact ⟨this.1,this.2,fun h => (Nat.lt_irrefl 1 h).elim⟩
    have hAbort := T.bill_stageAbort k score
    have hCleanup := T.bill_enterCleanup score
    simp only [advanceMode]
    split
    · exact ⟨(by decide : 1 ≤ 2).trans hAbort.1,hAbort.2⟩
    · split
      · split
        · simp [billPhase,billNoncore]
        · split
          · simp [billPhase,billNoncore]
          · exact ⟨(by decide : 1 ≤ 2).trans hCleanup.1,hCleanup.2⟩
      · split
        · exact ⟨(by decide : 1 ≤ 2).trans hAbort.1,hAbort.2⟩
        · simp [billPhase,billNoncore]
  | coreCleanup n =>
    suffices 2 ≤ billPhase (T.advanceMode (.coreCleanup n) entry score) ∧
        T.billNoncore (T.advanceMode (.coreCleanup n) entry score) ≤ T.noncore.length by
      exact ⟨this.1,this.2,fun h => ((by decide : ¬ (2:ℕ) < 1) h).elim⟩
    simp only [advanceMode]
    split
    · have hh := T.billNoncore_of_within (T.nextNoncore_within T.noncore score)
      exact ⟨(by decide : 2 ≤ 3).trans hh.1,hh.2⟩
    · simp [billPhase,billNoncore]
  | noncoreCleanup xs =>
    have hh := T.billNoncore_of_within
      (T.advanceMode_noncoreWithin entry score (Or.inl ⟨xs,[],rfl,rfl⟩ : noncoreWithin xs (.noncoreCleanup xs)))
    refine ⟨hh.1,hh.2,?_⟩
    simp [billPhase]
  | done b => simp [advanceMode,billPhase,billNoncore]

/-- Changing actions within the non-core phase consumes at least one
element of the pending list. -/
theorem noncore_bill_decreases_of_action_change (xs ys : List A) (entry : A → ℝ)
    (score : FixedPrefixScore H)
    (hm : T.advanceMode (.noncoreCleanup xs) entry score = .noncoreCleanup ys)
    (ha : T.phaseAction (.noncoreCleanup xs) ≠ T.phaseAction (.noncoreCleanup ys)) :
    ys.length < xs.length := by
  have hh := T.advanceMode_noncoreWithin entry score
    (Or.inl ⟨xs,[],rfl,rfl⟩ : noncoreWithin xs (.noncoreCleanup xs))
  rw [hm] at hh
  rcases hh with ⟨zs,pre,hEq,hxs⟩ | ⟨_,he⟩
  · obtain rfl : ys = zs := FixedPrefixMode.noncoreCleanup.inj hEq
    cases pre with
    | nil =>
      rw [List.nil_append] at hxs
      exact (ha (congrArg (T.phaseAction ∘ FixedPrefixMode.noncoreCleanup) hxs)).elim
    | cons p ps =>
      rw [hxs,List.length_append,List.length_cons]
      omega
  · contradiction


/-- Restrict an edge cost to two successive samples of the indicated phase. -/
def billWithin (phase : ℕ) (old new : FixedPrefixMode A) (cost : ℝ) : ℝ :=
  if billPhase old = phase ∧ billPhase new = phase then cost else 0

theorem billWithin_nonneg (phase : ℕ) (old new : FixedPrefixMode A) {cost : ℝ}
    (hc : 0 ≤ cost) : 0 ≤ billWithin phase old new cost := by
  classical
  unfold billWithin
  split <;> simp_all

private theorem phaseAction_eq_initial_of_billPhase_four (m : FixedPrefixMode A)
    (h : billPhase m = 4) : T.phaseAction m = T.initialAction := by
  cases m <;> simp_all [billPhase,phaseAction]

private theorem exists_noncoreCleanup_of_billPhase_three (m : FixedPrefixMode A)
    (h : billPhase m = 3) : ∃ xs, m = .noncoreCleanup xs := by
  cases m <;> simp_all [billPhase]

/-- Outside probes and Phase A, the actual directed edge is paid by
entering a new phase, by a core cleanup step, or by removing a
non-core action from the pending list. -/
theorem bill_edge_le (w : A → A → ℝ) (W : ℝ) (hW : 0 ≤ W)
    (hw : ∀ a b, 0 ≤ w a b) (hwW : ∀ a b, w a b ≤ W) (hw₀ : ∀ a, w a a = 0)
    (old : FixedPrefixMode A) (entry : A → ℝ) (score : FixedPrefixScore H) :
    let new := T.advanceMode old entry score
    let c := w (T.phaseAction old) (T.phaseAction new)
    c ≤ billWithin 0 old new c + billWithin 1 old new c + billWithin 2 old new W +
      W*((billPhase new:ℝ)-(billPhase old:ℝ)) +
      W*((T.billNoncore old:ℝ)-(T.billNoncore new:ℝ)) := by
  classical
  dsimp only
  obtain ⟨hMon,hFuel,_⟩ := T.bill_advanceMode old entry score
  generalize hNew : T.advanceMode old entry score = new at hMon hFuel ⊢
  let c := w (T.phaseAction old) (T.phaseAction new)
  let p := billPhase old
  let q := billPhase new
  let f := T.billNoncore old
  let g := T.billNoncore new
  change p ≤ q at hMon
  change g ≤ f at hFuel
  change c ≤ billWithin 0 old new c + billWithin 1 old new c + billWithin 2 old new W +
    W*((q:ℝ)-(p:ℝ)) + W*((f:ℝ)-(g:ℝ))
  have hc := hw (T.phaseAction old) (T.phaseAction new)
  have hcW := hwW (T.phaseAction old) (T.phaseAction new)
  have hp : 0 ≤ W*((q:ℝ)-(p:ℝ)) := mul_nonneg hW (sub_nonneg.mpr (by exact_mod_cast hMon))
  have hf : 0 ≤ W*((f:ℝ)-(g:ℝ)) := mul_nonneg hW (sub_nonneg.mpr (by exact_mod_cast hFuel))
  have h0 := billWithin_nonneg 0 old new hc
  have h1 := billWithin_nonneg 1 old new hc
  have h2 := billWithin_nonneg 2 old new hW
  by_cases he : p = q
  · have hp' : p ≤ 4 := billPhase_le_four old
    interval_cases hpv : p
    · have hqv : q = 0 := he.symm
      have hh : billWithin 0 old new c = c := if_pos ⟨hpv,hqv⟩
      linarith [hh]
    · have hqv : q = 1 := he.symm
      have hh : billWithin 1 old new c = c := if_pos ⟨hpv,hqv⟩
      linarith [hh]
    · have hqv : q = 2 := he.symm
      have hh : billWithin 2 old new W = W := if_pos ⟨hpv,hqv⟩
      linarith [hh]
    · have hqv : q = 3 := he.symm
      by_cases ha : T.phaseAction old = T.phaseAction new
      · have hh : c = 0 := by dsimp only [c]; rw [ha,hw₀]
        linarith
      · obtain ⟨xs,hxs⟩ := exists_noncoreCleanup_of_billPhase_three old hpv
        obtain ⟨ys,hys⟩ := exists_noncoreCleanup_of_billPhase_three new hqv
        have hh := T.noncore_bill_decreases_of_action_change xs ys entry score
          (by simpa [hxs,hys] using hNew) (by simpa [hxs,hys] using ha)
        have hg : g < f := by simpa [f,g,hxs,hys,billNoncore] using hh
        have hfg : (g:ℝ)+1 ≤ (f:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hg
        have hwf : W ≤ W*((f:ℝ)-(g:ℝ)) := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left (show 1 ≤ (f:ℝ)-(g:ℝ) by linarith) hW
        linarith
    · have hqv : q = 4 := he.symm
      have hh : c = 0 := by
        dsimp only [c]
        rw [T.phaseAction_eq_initial_of_billPhase_four old hpv,
          T.phaseAction_eq_initial_of_billPhase_four new hqv,hw₀]
      linarith
  · have hlt : p < q := lt_of_le_of_ne hMon he
    have hqp : (p:ℝ)+1 ≤ (q:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hwp : W ≤ W*((q:ℝ)-(p:ℝ)) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (show 1 ≤ (q:ℝ)-(p:ℝ) by linarith) hW
    linarith


end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan
