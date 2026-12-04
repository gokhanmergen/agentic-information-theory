module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentNoncoreRetention

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

namespace FixedPrefixPlan

variable {H A : Type*} [DecidableEq A] (T : FixedPrefixPlan H A)

/-- A coordinate remains pending until cleanup visits it or skips it
after a nonpositive coordinate check. -/
def noncorePending (a : A) : FixedPrefixMode A → Prop
  | .noncoreCleanup as => a ∈ as
  | .done true => False
  | _ => True

theorem nextNoncore_pending (a : A) (xs : List A) (score : FixedPrefixScore H) (hMem : a ∈ xs)
    (hPos : 0 < T.coordinate score a) : noncorePending a (T.nextNoncore xs score) := by
  classical
  induction xs with
  | nil => simp at hMem
  | cons b bs ih =>
    simp only [nextNoncore]
    split
    · rename_i hc
      apply ih
      rcases List.mem_cons.mp hMem with he | hm
      · rw [he] at hPos
        exact (not_lt_of_ge hc hPos).elim
      · exact hm
    · exact hMem

theorem enterCleanup_pending (a : A) (score : FixedPrefixScore H) (hMem : a ∈ T.noncore)
    (hPos : 0 < T.coordinate score a) : noncorePending a (T.enterCleanup score) := by
  classical
  unfold enterCleanup
  split
  · exact T.nextNoncore_pending _ _ _ hMem hPos
  · trivial

theorem afterProbe_pending (a : A) (score : FixedPrefixScore H) (hMem : a ∈ T.noncore)
    (hPos : 0 < T.coordinate score a) : noncorePending a (T.afterProbe score) := by
  classical
  unfold afterProbe
  split
  · split
    · exact T.enterCleanup_pending _ _ hMem hPos
    · split <;> trivial
  · trivial

theorem stageAbort_pending (a : A) (k : ℕ) (score : FixedPrefixScore H)
    (hMem : a ∈ T.noncore) (hPos : 0 < T.coordinate score a) :
    noncorePending a (T.stageAbort k score) := by
  classical
  unfold stageAbort
  split
  · trivial
  · exact T.enterCleanup_pending _ _ hMem hPos

/-- The controller cannot skip a positive non-core coordinate unless
it already held that coordinate's action. -/
theorem advanceMode_noncorePending (a : A) (old : FixedPrefixMode A) (entry : A → ℝ)
    (score : FixedPrefixScore H) (hMem : a ∈ T.noncore) (hPos : 0 < T.coordinate score a)
    (hOld : noncorePending a old) (hNoHead : ∀ as : List A, old ≠ .noncoreCleanup (a::as)) :
    noncorePending a (T.advanceMode old entry score) := by
  classical
  cases old with
  | probe n =>
    simp only [advanceMode]
    split
    · trivial
    · exact T.afterProbe_pending _ _ hMem hPos
  | stage k j n =>
    simp only [advanceMode]
    split
    · exact T.stageAbort_pending _ _ _ hMem hPos
    · split
      · split
        · trivial
        · split
          · trivial
          · exact T.enterCleanup_pending _ _ hMem hPos
      · split
        · exact T.stageAbort_pending _ _ _ hMem hPos
        · trivial
  | coreCleanup n =>
    simp only [advanceMode]
    split
    · exact T.nextNoncore_pending _ _ _ hMem hPos
    · trivial
  | noncoreCleanup as =>
    cases as with
    | nil => exact False.elim (List.not_mem_nil hOld)
    | cons b bs =>
      simp only [advanceMode]
      split
      · apply T.nextNoncore_pending _ _ _ _ hPos
        rcases List.mem_cons.mp hOld with he | hh
        · exact False.elim (hNoHead bs (by rw [he]))
        · exact hh
      · exact hOld
  | done b =>
    exact hOld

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
local notation "d" => FiniteController.stopped (p) (tr)
local notation "s" => B.launchReplay start st q L

/-- Acceptance with no visit to a listed non-core action forces at least
one nonpositive value of its unvisited coordinate. -/
theorem launchNoncore_nonpositive_of_accept_unvisited (a : B.support) (ω : LaunchOutcomes Y)
    (hMem : a.val ∈ st.noncore) (hAccept : (d).report ω = 0)
    (hVisit : ω ∉ B.launchNoncoreEntered start st q L a) :
    ∃ k ≤ (d).time ω, B.launchCoordinate start st q L a k ω ≤ 0 := by
  classical
  by_contra! hPos
  let m := (d).time ω
  obtain ⟨hCap,hDone⟩ := B.launchAccept_mode start st q L ω hAccept
  change m < B.launchCap L at hCap
  change ((s) m ω).1 = .done true at hDone
  have hPos' (n : ℕ) (hn : n ≤ m) : 0 < (T).coordinate (((s) n ω).2.2.1) a.val := by
    have h := hPos n hn
    rw [B.launchCoordinate_eq_controller start st q L] at h
    exact h
  have hPending : ∀ n ≤ m, FixedPrefixPlan.noncorePending a.val (((s) n ω).1) := by
    intro n
    induction n with
    | zero =>
      intro _
      change FixedPrefixPlan.noncorePending a.val (T).initialMode
      unfold FixedPrefixPlan.initialMode
      split
      · exact (T).afterProbe_pending _ _ hMem (hPos' 0 (Nat.zero_le m))
      · trivial
    | succ n ih =>
      intro hn
      rw [B.launchMode_succ start st q L]
      apply (T).advanceMode_noncorePending _ _ _ _ hMem (hPos' (n+1) hn)
        (ih ((Nat.le_succ _).trans hn))
      intro as ha
      apply hVisit
      exact ⟨n,((Nat.le_succ _).trans hn).trans_lt hCap,as,ha⟩
  have hh := hPending m le_rfl
  rw [hDone] at hh
  exact hh

end FixedChernoffBasis

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

run_cmd do
  let results := #[
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan.advanceMode_noncorePending,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchNoncore_nonpositive_of_accept_unvisited]
  for result in results do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
