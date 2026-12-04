module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentTerminalCoreExit

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

namespace FixedPrefixPlan

variable {H A : Type*} [DecidableEq A] (T : FixedPrefixPlan H A)

/-- At and after the first non-core check, the core is cleared and
either a prefix of the non-core list has been cleared, or the test has
checked the terminal score after clearing that entire list. -/
def cleanupReady (m : FixedPrefixMode A) (score : FixedPrefixScore H) : Prop :=
  T.coreCleared score ∧
    ((∃ (front : List A) (b : A) (rest : List A),
      T.noncore = front++b::rest ∧ (∀ a ∈ front, T.coordinate score a ≤ 0) ∧
        m = .noncoreCleanup (b::rest)) ∨
      ((∀ a ∈ T.noncore, T.coordinate score a ≤ 0) ∧ m = T.nextNoncore [] score))

theorem cleanupReady_nextNoncore (front rest : List A) (score : FixedPrefixScore H)
    (hList : T.noncore = front++rest) (hCore : T.coreCleared score)
    (hCleared : ∀ a ∈ front, T.coordinate score a ≤ 0) :
    T.cleanupReady (T.nextNoncore rest score) score := by
  classical
  induction rest generalizing front with
  | nil =>
    refine ⟨hCore,Or.inr ⟨?_,rfl⟩⟩
    simpa only [hList,List.append_nil] using hCleared
  | cons b bs ih =>
    by_cases hb : T.coordinate score b ≤ 0
    · rw [nextNoncore,if_pos hb]
      apply ih (front++[b])
      · simpa [List.append_assoc] using hList
      · intro a ha
        rcases List.mem_append.mp ha with h | h
        · exact hCleared a h
        · have he := List.mem_singleton.mp h
          simpa only [he] using hb
    · rw [nextNoncore,if_neg hb]
      exact ⟨hCore,Or.inl ⟨front,b,bs,hList,hCleared,rfl⟩⟩

/-- A new non-core observation cannot undo clearing if its action
preserves the previously cleared prefix and the core coordinates. -/
theorem cleanupReady_step (old : FixedPrefixMode A) (entry : A → ℝ)
    (prior score : FixedPrefixScore H) (hReady : T.cleanupReady old prior)
    (hLive : ∀ b, old ≠ .done b)
    (hPreserve : ∀ front b as, T.noncore = front++b::as → old = .noncoreCleanup (b::as) →
      ∀ a, a ∈ T.core ∨ a ∈ front → T.coordinate score a = T.coordinate prior a) :
    T.cleanupReady (T.advanceMode old entry score) score := by
  classical
  obtain ⟨hCore,hPending⟩ := hReady
  rcases hPending with ⟨front,b,as,hList,hCleared,hMode⟩ | ⟨_,hTerminal⟩
  · have hCore' : T.coreCleared score := by
      intro a ha
      rw [hPreserve front b as hList hMode a (Or.inl ha)]
      exact hCore a ha
    have hCleared' (a : A) (ha : a ∈ front) : T.coordinate score a ≤ 0 := by
      rw [hPreserve front b as hList hMode a (Or.inr ha)]
      exact hCleared a ha
    rw [hMode]
    simp only [advanceMode]
    split
    · rename_i hb
      apply T.cleanupReady_nextNoncore (front++[b]) as score (by simpa [List.append_assoc] using hList) hCore'
      intro a ha
      rcases List.mem_append.mp ha with h | h
      · exact hCleared' a h
      · have he := List.mem_singleton.mp h
        simpa only [he] using hb
    · exact ⟨hCore',Or.inl ⟨front,b,as,hList,hCleared',rfl⟩⟩
  · exact (hLive (decide (T.terminalPasses prior)) hTerminal).elim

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

/-- In the descending peeling order, the current action has zero
noise and drift in each already cleared coordinate. -/
theorem launchCleanup_preservation_pairs
    (order : List B.support) (hNoDup : order.Nodup)
    (hOrder : order.Pairwise (fun a b => ¬B.transverseEdge b a))
    (hPure : ∀ b ∈ order, b ∉ B.core) (hList : st.noncore = order.map Subtype.val)
    (hCore : ∀ a : B.support, a.val ∈ st.core → a ∈ B.core) :
    ∀ front b as, st.noncore = front++b::as → ∀ a : B.support, a.val ∈ st.core ∨ a.val ∈ front →
      ∃ c : B.support, c.val = b ∧ c ≠ a ∧ ¬B.transverseEdge c a := by
  intro front b as hSplit a ha
  rcases ha with hc | hEarlier
  · have hMem : b ∈ order.map Subtype.val := by
      rw [← hList,hSplit]
      exact List.mem_append_right front List.mem_cons_self
    obtain ⟨c,hcm,hcv⟩ := List.mem_map.mp hMem
    have hPure' := hPure c hcm
    refine ⟨c,hcv,fun he => hPure' (he ▸ hCore a hc),?_⟩
    exact no_edge_from_peeled_to_core B.transverseEdge (Finset.mem_univ c) hPure' (hCore a hc)
  · obtain ⟨pre,post,hFront⟩ := List.append_of_mem hEarlier
    have hEq : st.noncore = pre++a.val::(post++b::as) := by
      simpa [hFront,List.append_assoc] using hSplit
    exact B.launchNoncore_order_avoids_earlier order hNoDup hOrder st hList a pre
      (post++b::as) hEq b (List.mem_append_right post List.mem_cons_self)

private theorem launchMode_not_done_before_stop (ω : LaunchOutcomes Y) (n : ℕ)
    (hn : n < (sd).time ω) (b : Bool) :
    ((s) n ω).1 ≠ .done b := by
  intro hMode
  have hAnn := (p).announcement_before_stop (tr) ω n hn
  change (T).announcement ((s) n ω) = 0 at hAnn
  by_cases hCap : (T).globalCap ≤ ((s) n ω).2.1 <;>
    cases b <;> simp [FixedPrefixPlan.announcement,hCap,hMode] at hAnn

/-- Once a cleared core launches topological cleanup, the actual
terminal check has every coordinate cleared on the common full-measure
preservation event, provided the global cap does not interrupt it. -/
theorem launchTerminal_cleared_ae_from_noncore_entry
    (hCore : ∀ b ∈ st.core, b ∈ B.support) (hNoncore : ∀ b ∈ st.noncore, b ∈ B.support)
    (hCover : ∀ a : B.support, a.val ∈ st.core ∨ a.val ∈ st.noncore)
    (hProtect : ∀ front b as, st.noncore = front++b::as →
      ∀ a : B.support, a.val ∈ st.core ∨ a.val ∈ front →
        ∃ c : B.support, c.val = b ∧ c ≠ a ∧ ¬ B.transverseEdge c a) :
    ∀ᵐ ω ∂B.launchPrefixLaw start st q L i,
      (sd).time ω < B.launchCap L →
      (∃ n ≤ (sd).time ω, (T).coreCleared (((s) n ω).2.2.1) ∧
        ((s) n ω).1 = (T).nextNoncore st.noncore (((s) n ω).2.2.1)) →
      (((s) ((sd).time ω) ω).1 = (T).nextNoncore [] (((s) ((sd).time ω) ω).2.2.1)) ∧
      (∀ a : B.support, B.launchCoordinate start st q L a ((sd).time ω) ω ≤ 0) := by
  classical
  filter_upwards [B.launchCoordinate_ae_preserved_block start st q L] with ω hPres hCap hEntry
  obtain ⟨n,hn,hCoreCleared,hMode⟩ := hEntry
  let t := (sd).time ω
  have hReady0 : (T).cleanupReady (((s) n ω).1) (((s) n ω).2.2.1) := by
    rw [hMode]
    exact (T).cleanupReady_nextNoncore [] st.noncore _ rfl hCoreCleared (by simp)
  have hReady : (T).cleanupReady (((s) t ω).1) (((s) t ω).2.2.1) := by
    have hThrough : ∀ m, n ≤ m → m ≤ t → (T).cleanupReady (((s) m ω).1) (((s) m ω).2.2.1) := by
      intro m hnm
      induction m, hnm using Nat.le_induction with
      | base => exact fun _ => hReady0
      | succ m _ ih =>
        intro hm
        rw [B.launchMode_succ start st q L]
        apply (T).cleanupReady_step _ _ _ _ (ih (by omega))
          (B.launchMode_not_done_before_stop start st q L ω m (by omega))
        intro front b as hList hMode a ha
        have haMem : a ∈ B.support := by
          rcases ha with h | h
          · exact hCore a h
          · apply hNoncore a
            change a ∈ (T).noncore
            rw [hList]
            exact List.mem_append_left _ h
        let aa : B.support := ⟨a,haMem⟩
        obtain ⟨bb,hb,hDiff,hEdge⟩ := hProtect front b as hList aa ha
        have hAction : B.launchAction start st q L m ω = bb.val := by
          change (T).phaseAction (((s) m ω).1) = _
          rw [hMode,hb]
          rfl
        have he := hPres aa m (m+1) (Nat.le_succ _) (fun k hk hk' => by
          have hEq : k=m := by omega
          exact ⟨bb,hDiff,hEdge,hEq.symm ▸ hAction⟩)
        rw [B.launchCoordinate_eq_controller start st q L,
          B.launchCoordinate_eq_controller start st q L] at he
        exact he
    exact hThrough t hn le_rfl
  obtain ⟨hCoreDone,hDone⟩ := hReady
  rcases hDone with ⟨front,b,as,_,_,hMode⟩ | ⟨hOthers,hMode⟩
  · have hn : ((s) t ω).2.1 = t := (T).controller_replay_count B.deploymentGain B.deploymentGain_measurable
      t ((tr).atTime t ω)
    have hNoCap : ¬ (T).globalCap ≤ ((s) t ω).2.1 := by
      rw [hn]
      exact hCap.not_ge
    have hAnn := (p).announcement_at_stop (tr) ω
    change (T).announcement ((s) t ω) = (sd).report ω+1 at hAnn
    simp [FixedPrefixPlan.announcement,hNoCap,hMode] at hAnn
  · refine ⟨hMode,?_⟩
    intro a
    rw [B.launchCoordinate_eq_controller start st q L]
    exact (hCover a).elim (hCoreDone a.val) (hOthers a.val)

end FixedChernoffBasis

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

run_cmd do
  let results := #[
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan.cleanupReady_nextNoncore,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan.cleanupReady_step,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchCleanup_preservation_pairs,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchTerminal_cleared_ae_from_noncore_entry]
  for result in results do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
