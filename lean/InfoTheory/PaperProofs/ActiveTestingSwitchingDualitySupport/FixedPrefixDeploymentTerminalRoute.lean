module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentTerminalReady

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

namespace FixedPrefixPlan

variable {H A : Type*} [DecidableEq A] (T : FixedPrefixPlan H A)

def beforeNoncore : FixedPrefixMode A → Prop
  | .probe _ => True
  | .stage _ _ _ => True
  | .coreCleanup _ => True
  | _ => False

/-- The next-mode computation either continues before non-core cleanup,
or starts that cleanup with every core coordinate already cleared. -/
def beginsNoncore (m : FixedPrefixMode A) (score : FixedPrefixScore H) : Prop :=
  T.coreCleared score ∧ m = T.nextNoncore T.noncore score

theorem enterCleanup_before_or_begins (score : FixedPrefixScore H) :
    beforeNoncore (T.enterCleanup score) ∨ T.beginsNoncore (T.enterCleanup score) score := by
  classical
  unfold enterCleanup
  split
  · rename_i h
    exact Or.inr ⟨h,rfl⟩
  · exact Or.inl trivial

theorem afterProbe_before_or_begins (score : FixedPrefixScore H)
    (hProbe : T.probePasses score) (hEnter : T.stages ≠ 0 → T.probeEntry score) :
    beforeNoncore (T.afterProbe score) ∨ T.beginsNoncore (T.afterProbe score) score := by
  classical
  by_cases hStages : T.stages = 0
  · simpa [afterProbe,hProbe,hStages] using T.enterCleanup_before_or_begins score
  · simp [afterProbe,hProbe,hStages,hEnter hStages,beforeNoncore]

private theorem stageAbort_before_or_begins (k : ℕ) (score : FixedPrefixScore H)
    (h : T.largeStage k ≠ true) :
    beforeNoncore (T.stageAbort k score) ∨ T.beginsNoncore (T.stageAbort k score) score := by
  classical
  simpa [stageAbort,h] using T.enterCleanup_before_or_begins score

theorem advanceMode_before_or_begins (old : FixedPrefixMode A) (entry : A → ℝ)
    (score : FixedPrefixScore H) (hBefore : beforeNoncore old)
    (hProbe : ∀ n, old = .probe n → T.probeActions.length ≤ n+1 →
      T.probePasses score ∧ (T.stages ≠ 0 → T.probeEntry score))
    (hLarge : ∀ k j n, old = .stage k j n → T.largeStage k = true →
      ¬ T.stageDeviation k j (n+1) entry score ∧
        (T.coordinate score (T.stageAction k j) ≤ T.target k ∨ n+1 < T.localCap k)) :
    beforeNoncore (T.advanceMode old entry score) ∨
      T.beginsNoncore (T.advanceMode old entry score) score := by
  classical
  cases old with
  | probe n =>
    by_cases h : n+1 < T.probeActions.length
    · simp [advanceMode,h,beforeNoncore]
    · obtain ⟨hPass,hEnter⟩ := hProbe n rfl (Nat.le_of_not_gt h)
      simpa only [advanceMode,if_neg h] using T.afterProbe_before_or_begins score hPass hEnter
  | stage k j n =>
    simp only [advanceMode]
    split
    · rename_i hDev
      exact T.stageAbort_before_or_begins k score (fun h => (hLarge k j n rfl h).1 hDev)
    · split
      · split
        · exact Or.inl trivial
        · split
          · exact Or.inl trivial
          · exact T.enterCleanup_before_or_begins score
      · rename_i hPos
        split
        · rename_i hCap
          exact T.stageAbort_before_or_begins k score (fun h =>
            (hLarge k j n rfl h).2.elim hPos (not_lt_of_ge hCap))
        · exact Or.inl trivial
  | coreCleanup n =>
    simp only [advanceMode]
    split
    · rename_i h
      exact Or.inr ⟨h.2,rfl⟩
    · exact Or.inl trivial
  | noncoreCleanup as => exact hBefore.elim
  | done b => exact hBefore.elim

end FixedPrefixPlan

namespace FixedChernoffBasis

universe u

variable {H A Y : Type u} [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
  [MeasurableSpace H] [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y]
  {M : MacroscopicExperiment H A Y} {i : H} (B : FixedChernoffBasis M i)
  (start : B.support) (st : FixedPrefixDeploymentStages A) (q : ℝ≥0∞) (L : ℝ)

local notation "T" => B.fixedPrefixLaunch start st q L
local notation "p" => B.fixedPrefixLaunchController (R := LaunchSeed) start st q L
local notation "tr" => launchTrace (Y := Y)
local notation "sd" => FiniteController.stopped (p) (tr)
local notation "s" => B.launchReplay start st q L

/-- An uncapped path that passes the probe and never aborts a large
stage must enter topological cleanup with all core coordinates
cleared at or before its actual stopping time. -/
theorem launch_has_cleared_noncore_entry
    (ω : LaunchOutcomes Y)
    (hCap : (sd).time ω < B.launchCap L)
    (hProbe : (T).probePasses (((s) (B.launchProbeActions q L).length ω).2.2.1))
    (hEnter : st.stages ≠ 0 → (T).probeEntry (((s) (B.launchProbeActions q L).length ω).2.2.1))
    (hLarge : ∀ t < (sd).time ω, ∀ k j n,
      ((s) t ω).1 = .stage k j n → st.largeStage k = true →
      ¬ (T).stageDeviation k j (n+1) (((s) t ω).2.2.2) (((s) (t+1) ω).2.2.1) ∧
        ((T).coordinate (((s) (t+1) ω).2.2.1) ((T).stageAction k j) ≤ st.target k ∨
          n+1 < st.localCap k)) :
    ∃ n ≤ (sd).time ω, (T).coreCleared (((s) n ω).2.2.1) ∧
      ((s) n ω).1 = (T).nextNoncore st.noncore (((s) n ω).2.2.1) := by
  classical
  by_contra hNoEntry
  let t := (sd).time ω
  have hBefore : ∀ k ≤ t, FixedPrefixPlan.beforeNoncore (((s) k ω).1) := by
    intro k
    induction k with
    | zero =>
      intro _
      change FixedPrefixPlan.beforeNoncore (T).initialMode
      by_cases hEmpty : (B.launchProbeActions q L).length = 0
      · have he : (T).probeActions.isEmpty = true := by
          have hh : (T).probeActions = [] := List.length_eq_zero_iff.mp hEmpty
          simp [hh]
        simp only [FixedPrefixPlan.initialMode,he,if_true]
        rw [hEmpty] at hProbe hEnter
        rcases (T).afterProbe_before_or_begins (fun _ => 0) hProbe hEnter with h | h
        · exact h
        · have hMode0 : ((s) 0 ω).1 = (T).afterProbe (fun _ => 0) := by
            change (T).initialMode = _
            simp [FixedPrefixPlan.initialMode,he]
          have hScore0 : ((s) 0 ω).2.2.1 = fun _ => 0 := rfl
          apply False.elim
          apply hNoEntry
          refine ⟨0,Nat.zero_le _,?_⟩
          rw [hMode0,hScore0]
          exact ⟨h.1,h.2⟩
      · have he : (T).probeActions.isEmpty ≠ true := by
          intro h
          apply hEmpty
          change (T).probeActions.length = 0
          exact List.isEmpty_iff_length_eq_zero.mp h
        simp [FixedPrefixPlan.initialMode,he,FixedPrefixPlan.beforeNoncore]
    | succ k ih =>
      intro hk
      have hPrev := ih ((Nat.le_succ _).trans hk)
      have hProbe' (n : ℕ) (hn : ((s) k ω).1 = .probe n)
          (hLen : (T).probeActions.length ≤ n+1) :
          (T).probePasses (((s) (k+1) ω).2.2.1) ∧
            ((T).stages ≠ 0 → (T).probeEntry (((s) (k+1) ω).2.2.1)) := by
        have h := (T).controller_probe_index B.deploymentGain B.deploymentGain_measurable k
          ((tr).atTime k ω) n hn
        have hEq : k+1 = (B.launchProbeActions q L).length := by
          change (B.launchProbeActions q L).length ≤ n+1 at hLen
          have hl : k < (B.launchProbeActions q L).length := h.2
          omega
        rw [hEq]
        exact ⟨hProbe,hEnter⟩
      have h := (T).advanceMode_before_or_begins _ _ _ hPrev hProbe'
        (hLarge k (by omega))
      rw [← B.launchMode_succ start st q L k ω] at h
      exact h.resolve_right (fun he => hNoEntry ⟨k+1,hk,he⟩)
  have h := hBefore t le_rfl
  have hTime : ((s) t ω).2.1 = t :=
    (T).controller_replay_count B.deploymentGain B.deploymentGain_measurable t ((tr).atTime t ω)
  have hNoCap : ¬ (T).globalCap ≤ ((s) t ω).2.1 := by
    rw [hTime]
    exact hCap.not_ge
  have hAnn := (p).announcement_at_stop (tr) ω
  change (T).announcement ((s) t ω) = (sd).report ω+1 at hAnn
  cases hMode : ((s) t ω).1 <;>
    simp [hMode,FixedPrefixPlan.announcement,hNoCap,FixedPrefixPlan.beforeNoncore] at h hAnn

/-- The terminal likelihood test accepts on every good, uncapped
continuation that enters topological cleanup from a cleared core,
up to the null set of nonzero increments in cleared coordinates. -/
theorem launchAccept_ae_of_noncore_route
    (hCore : ∀ b ∈ st.core, b ∈ B.support) (hNoncore : ∀ b ∈ st.noncore, b ∈ B.support)
    (hCover : ∀ a : B.support, a.val ∈ st.core ∨ a.val ∈ st.noncore)
    (hProtect : ∀ front b as, st.noncore = front++b::as →
      ∀ a : B.support, a.val ∈ st.core ∨ a.val ∈ front →
        ∃ c : B.support, c.val = b ∧ c ≠ a ∧ ¬ B.transverseEdge c a)
    {ε : ℝ} (hL : 0 ≤ L)
    (hSlack : ∀ (j : Rival i), j ∉ B.active →
      (ε*L)*(1+∑ a : B.support, M.divergence a.val i j.val) ≤ fixedPrefixThreshold H L *
        ((∑ a : B.support, M.divergence a.val i j.val * B.count a.val)-1)) :
    ∀ᵐ ω ∂B.launchPrefixLaw start st q L i, ω ∈ B.launchGoodEvent start st q L ε →
      (sd).time ω < B.launchCap L →
      (∃ n ≤ (sd).time ω, (T).coreCleared (((s) n ω).2.2.1) ∧
        ((s) n ω).1 = (T).nextNoncore st.noncore (((s) n ω).2.2.1)) →
      (sd).report ω = 0 := by
  filter_upwards [B.launchTerminal_cleared_ae_from_noncore_entry start st q L
    hCore hNoncore hCover hProtect] with ω hRoute hGood hCap hEntry
  obtain ⟨hCheck,hClear⟩ := hRoute hCap hEntry
  exact B.launchAccept_of_cleared_terminal_check start st q L hCore hNoncore hL hSlack
    hGood hCap hCheck hClear


end FixedChernoffBasis

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

run_cmd do
  let results := #[
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan.advanceMode_before_or_begins,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launch_has_cleared_noncore_entry,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchAccept_ae_of_noncore_route]
  for result in results do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
