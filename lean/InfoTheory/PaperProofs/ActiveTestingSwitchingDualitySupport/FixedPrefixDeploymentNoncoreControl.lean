module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentNoncoreEntry

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

namespace FixedPrefixPlan

variable {H A : Type*} [DecidableEq A] [Countable A] (T : FixedPrefixPlan H A)

/-- A possible non-core state consists of a nonempty suffix of the
original list whose first coordinate is still positive. -/
def noncoreInvariant (xs : List A) (mode : FixedPrefixMode A) (score : FixedPrefixScore H) : Prop :=
  ∀ pending, mode = .noncoreCleanup pending → ∃ a as dropped,
    pending = a::as ∧ xs = dropped ++ pending ∧ 0 < T.coordinate score a

theorem noncoreInvariant_of_not_noncore {xs : List A} {m : FixedPrefixMode A}
    {score : FixedPrefixScore H} (h : ∀ pending, m ≠ .noncoreCleanup pending) :
    T.noncoreInvariant xs m score := fun pending he => (h pending he).elim

theorem noncoreInvariant_append {xs pre : List A} {m : FixedPrefixMode A}
    {score : FixedPrefixScore H} (h : T.noncoreInvariant xs m score) :
    T.noncoreInvariant (pre++xs) m score := by
  intro pending hp
  obtain ⟨a,as,dropped,he,hx,hPos⟩ := h pending hp
  exact ⟨a,as,pre++dropped,he,by rw [List.append_assoc,← hx],hPos⟩

theorem nextNoncore_invariant (xs : List A) (score : FixedPrefixScore H) :
    T.noncoreInvariant xs (T.nextNoncore xs score) score := by
  classical
  induction xs with
  | nil =>
    apply T.noncoreInvariant_of_not_noncore
    intro pending
    simp [nextNoncore]
  | cons a xs ih =>
    by_cases h : T.coordinate score a ≤ 0
    · simpa only [nextNoncore,if_pos h,List.singleton_append] using
        (T.noncoreInvariant_append (pre := [a]) ih)
    · rw [nextNoncore,if_neg h]
      intro pending he
      have hp : pending = a::xs := (FixedPrefixMode.noncoreCleanup.inj he).symm
      exact ⟨a,xs,[],hp,by simpa only [List.nil_append] using hp.symm,lt_of_not_ge h⟩

theorem enterCleanup_noncoreInvariant (score : FixedPrefixScore H) :
    T.noncoreInvariant T.noncore (T.enterCleanup score) score := by
  classical
  unfold enterCleanup
  split
  · exact T.nextNoncore_invariant _ _
  · exact T.noncoreInvariant_of_not_noncore (by simp)

theorem afterProbe_noncoreInvariant (score : FixedPrefixScore H) :
    T.noncoreInvariant T.noncore (T.afterProbe score) score := by
  classical
  unfold afterProbe
  split
  · split
    · exact T.enterCleanup_noncoreInvariant _
    · split <;> exact T.noncoreInvariant_of_not_noncore (by simp)
  · exact T.noncoreInvariant_of_not_noncore (by simp)

theorem stageAbort_noncoreInvariant (k : ℕ) (score : FixedPrefixScore H) :
    T.noncoreInvariant T.noncore (T.stageAbort k score) score := by
  classical
  unfold stageAbort
  split
  · exact T.noncoreInvariant_of_not_noncore (by simp)
  · exact T.enterCleanup_noncoreInvariant _

private theorem advanceMode_noncoreInvariant (old : FixedPrefixMode A) (entry : A → ℝ)
    (before score : FixedPrefixScore H) (hOld : T.noncoreInvariant T.noncore old before) :
    T.noncoreInvariant T.noncore (T.advanceMode old entry score) score := by
  classical
  cases old with
  | probe n =>
    simp only [advanceMode]
    split
    · exact T.noncoreInvariant_of_not_noncore (by simp)
    · exact T.afterProbe_noncoreInvariant _
  | stage k j n =>
    simp only [advanceMode]
    split
    · exact T.stageAbort_noncoreInvariant _ _
    · split
      · split
        · exact T.noncoreInvariant_of_not_noncore (by simp)
        · split
          · exact T.noncoreInvariant_of_not_noncore (by simp)
          · exact T.enterCleanup_noncoreInvariant _
      · split
        · exact T.stageAbort_noncoreInvariant _ _
        · exact T.noncoreInvariant_of_not_noncore (by simp)
  | coreCleanup n =>
    simp only [advanceMode]
    split
    · exact T.nextNoncore_invariant _ _
    · exact T.noncoreInvariant_of_not_noncore (by simp)
  | noncoreCleanup pending =>
    obtain ⟨a,as,dropped,rfl,hDrop,_⟩ := hOld pending rfl
    simp only [advanceMode]
    split
    · have he : T.noncore = (dropped++[a])++as := by
        simpa [List.append_assoc] using hDrop
      rw [he]
      exact T.noncoreInvariant_append (T.nextNoncore_invariant _ _)
    · rename_i hPos
      intro pending he
      have hp : pending = a::as := (FixedPrefixMode.noncoreCleanup.inj he).symm
      exact ⟨a,as,dropped,hp,by rwa [hp],lt_of_not_ge hPos⟩
  | done accepted =>
    exact T.noncoreInvariant_of_not_noncore (by simp [advanceMode])

universe u

variable {R Y : Type u} [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace A]
  (gain : A → H → Y → ℝ) (hg : ∀ a j, Measurable (gain a j))

/-- The replayed controller always clears a non-core coordinate before
leaving it and requests samples only for the positive head of a suffix. -/
theorem controller_noncoreInvariant :
    ∀ n (h : CausalHistory R Y n),
      T.noncoreInvariant T.noncore ((T.controller gain hg).replay n h).1
        ((T.controller gain hg).replay n h).2.2.1 := by
  classical
  intro n
  induction n with
  | zero =>
    intro h
    change T.noncoreInvariant T.noncore T.initialMode (fun _ => 0)
    unfold initialMode
    split
    · exact T.afterProbe_noncoreInvariant _
    · exact T.noncoreInvariant_of_not_noncore (by simp)
  | succ n ih =>
    intro h
    let old := (T.controller gain hg).replay n h.1
    let score := T.stepScore gain (old,h.2)
    change T.noncoreInvariant T.noncore (T.advanceMode old.1 old.2.2.2 score) score
    exact T.advanceMode_noncoreInvariant old.1 old.2.2.2 old.2.2.1 score (ih h.1)

end FixedPrefixPlan

namespace FixedChernoffBasis

universe u

variable {H A Y : Type u} [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
  [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y]
  {M : MacroscopicExperiment H A Y} {i : H} (B : FixedChernoffBasis M i)
  (start : B.support) (st : FixedPrefixDeploymentStages A) (q : ℝ≥0∞) (L : ℝ)

local notation "T" => B.fixedPrefixLaunch start st q L
local notation "p" => B.fixedPrefixLaunchController (R := LaunchSeed) start st q L
local notation "tr" => launchTrace (Y := Y)

def launchReplay (n : ℕ) (ω : LaunchOutcomes Y) : FixedPrefixPlan.State (Rival i) A :=
  (p).replay n ((tr).atTime n ω)

local notation "s" => B.launchReplay start st q L

theorem launchReplay_succ (n : ℕ) (ω : LaunchOutcomes Y) :
    (s) (n+1) ω = (T).update B.deploymentGain ((s) n ω, ((tr).atTime (n+1) ω).2) := by
  change (T).update B.deploymentGain
    ((p).replay n (((tr).atTime (n+1) ω).1),((tr).atTime (n+1) ω).2) = _
  rw [(tr).coherent]
  rfl

theorem launchMode_succ (n : ℕ) (ω : LaunchOutcomes Y) :
    ((s) (n+1) ω).1 =
      (T).advanceMode ((s) n ω).1 ((s) n ω).2.2.2 ((s) (n+1) ω).2.2.1 := by
  rw [B.launchReplay_succ start st q L]
  rfl

theorem launchNoncore_action (a : B.support) (as : List A) (n : ℕ) (ω : LaunchOutcomes Y)
    (h : ((s) n ω).1 = .noncoreCleanup (a.val::as)) :
    B.launchAction start st q L n ω = a.val := by
  change (T).phaseAction ((s) n ω).1 = _
  rw [h]
  rfl

theorem launchNoncore_own_positive (a : B.support) (as : List A) (n : ℕ) (ω : LaunchOutcomes Y)
    (h : ((s) n ω).1 = .noncoreCleanup (a.val::as)) :
    0 < B.launchCoordinate start st q L a n ω := by
  have hp : (T).noncoreInvariant st.noncore ((s) n ω).1 ((s) n ω).2.2.1 :=
    (T).controller_noncoreInvariant B.deploymentGain B.deploymentGain_measurable n ((tr).atTime n ω)
  obtain ⟨b,bs,_,he,_,hPos⟩ := hp _ h
  have hb := (List.cons.inj he).1
  change 0 < (T).coordinate ((s) n ω).2.2.1 b at hPos
  rw [← hb] at hPos
  rw [B.launchCoordinate_eq_controller start st q L]
  exact hPos

/-- The actual controller holds a non-core action through its first
clearing observation. A later distinct mode locates such a crossing. -/
theorem launchNoncore_first_exit (a : B.support) (as : List A) (ω : LaunchOutcomes Y)
    (n m : ℕ) (hn : n < m) (hStart : ((s) n ω).1 = .noncoreCleanup (a.val::as))
    (hEnd : ((s) m ω).1 ≠ .noncoreCleanup (a.val::as)) :
    ∃ k, n+k+1 ≤ m ∧ ((s) (n+k) ω).1 = .noncoreCleanup (a.val::as) ∧
      (∀ j ≤ k, B.launchAction start st q L (n+j) ω = a.val) ∧
      0 < B.launchCoordinate start st q L a (n+k) ω ∧
      B.launchCoordinate start st q L a (n+k+1) ω ≤ 0 := by
  classical
  have he : ∃ j, ((s) (n+j) ω).1 ≠ .noncoreCleanup (a.val::as) := by
    refine ⟨m-n,?_⟩
    simpa only [Nat.add_sub_of_le hn.le] using hEnd
  let t := Nat.find he
  have ht : t ≤ m-n := Nat.find_min' he (by simpa only [Nat.add_sub_of_le hn.le] using hEnd)
  have ht₀ : 0 < t := by
    by_contra! h
    have htZero : t = 0 := by omega
    have hDiff := Nat.find_spec he
    change ((s) (n+t) ω).1 ≠ .noncoreCleanup (a.val::as) at hDiff
    exact hDiff (by simpa [htZero] using hStart)
  let k := t-1
  have hk : k+1=t := by dsimp only [k]; omega
  have hHold (j : ℕ) (hj : j ≤ k) : ((s) (n+j) ω).1 = .noncoreCleanup (a.val::as) :=
    not_not.mp (Nat.find_min he (by change j < t; omega))
  refine ⟨k,by omega,hHold k le_rfl,fun j hj => B.launchNoncore_action start st q L a as _ ω (hHold j hj),
    B.launchNoncore_own_positive start st q L a as _ ω (hHold k le_rfl),?_⟩
  by_contra! hPos
  have hClear : ¬ (T).coordinate ((s) (n+k+1) ω).2.2.1 a.val ≤ 0 := by
    rw [B.launchCoordinate_eq_controller start st q L] at hPos
    exact not_le.mpr hPos
  have hMode := B.launchMode_succ start st q L (n+k) ω
  rw [hHold k le_rfl] at hMode
  have heq : ((s) (n+k+1) ω).1 = .noncoreCleanup (a.val::as) := by
    simpa [FixedPrefixPlan.advanceMode,hClear] using hMode
  have hDiff := Nat.find_spec he
  change ((s) (n+t) ω).1 ≠ .noncoreCleanup (a.val::as) at hDiff
  rw [← hk,← Nat.add_assoc] at hDiff
  exact hDiff heq

end FixedChernoffBasis

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

run_cmd do
  let results := #[
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan.controller_noncoreInvariant,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchReplay_succ,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchMode_succ,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchNoncore_action,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchNoncore_own_positive,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchNoncore_first_exit]
  for result in results do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
