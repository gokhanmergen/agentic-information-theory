module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentNoncoreControl

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

namespace FixedPrefixPlan

variable {H A : Type*} [DecidableEq A] (T : FixedPrefixPlan H A)

/-- Within the non-core cleanup, the remaining list can only become a
shorter suffix, or the test can finish. -/
def noncoreWithin (xs : List A) (m : FixedPrefixMode A) : Prop :=
  (∃ ys front : List A, m = .noncoreCleanup ys ∧ xs = front++ys) ∨
    ∃ accepted : Bool, m = .done accepted

theorem noncoreWithin_append {xs pre : List A} {m : FixedPrefixMode A}
    (h : noncoreWithin xs m) : noncoreWithin (pre++xs) m := by
  rcases h with ⟨ys,front,hm,hx⟩ | hd
  · exact Or.inl ⟨ys,pre++front,hm,by rw [List.append_assoc,← hx]⟩
  · exact Or.inr hd

theorem nextNoncore_within (xs : List A) (score : FixedPrefixScore H) :
    noncoreWithin xs (T.nextNoncore xs score) := by
  classical
  induction xs with
  | nil =>
    exact Or.inr ⟨decide (T.terminalPasses score),rfl⟩
  | cons a as ih =>
    simp only [nextNoncore]
    split
    · exact noncoreWithin_append (pre := [a]) ih
    · exact Or.inl ⟨a::as,[],rfl,rfl⟩

theorem advanceMode_noncoreWithin {xs : List A} {old : FixedPrefixMode A}
    (entry : A → ℝ) (score : FixedPrefixScore H) (hh : noncoreWithin xs old) :
    noncoreWithin xs (T.advanceMode old entry score) := by
  classical
  rcases hh with ⟨ys,front,rfl,rfl⟩ | ⟨accepted,rfl⟩
  · cases ys with
    | nil => exact Or.inr ⟨decide (T.terminalPasses score),rfl⟩
    | cons a as =>
      simp only [advanceMode]
      split
      · have he : front++a::as = (front++[a])++as := by simp [List.append_assoc]
        rw [he]
        exact noncoreWithin_append (T.nextNoncore_within _ _)
      · exact Or.inl ⟨a::as,front,rfl,rfl⟩
  · exact Or.inr ⟨accepted,rfl⟩

end FixedPrefixPlan

namespace FixedChernoffBasis

universe u

variable {H A Y : Type u} [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
  [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y]
  {M : MacroscopicExperiment H A Y} {i : H} (B : FixedChernoffBasis M i)

section Launch

variable (start : B.support) (st : FixedPrefixDeploymentStages A) (q : ℝ≥0∞) (L : ℝ)

local notation "T" => B.fixedPrefixLaunch start st q L
local notation "p" => B.fixedPrefixLaunchController (R := LaunchSeed) start st q L
local notation "tr" => launchTrace (Y := Y)
local notation "d" => FiniteController.stopped (p) (tr)
local notation "s" => B.launchReplay start st q L

theorem launchMode_done_absorbs (ω : LaunchOutcomes Y) {n m : ℕ} (hn : n ≤ m) (b : Bool)
    (h : ((s) n ω).1 = .done b) :
    ((s) m ω).1 = .done b := by
  induction m, hn using Nat.le_induction with
  | base => exact h
  | succ m _ ih =>
    rw [B.launchMode_succ start st q L,ih]
    rfl

theorem launchAccept_mode (ω : LaunchOutcomes Y) (hAccept : (d).report ω = 0) :
    ((d).time ω < B.launchCap L) ∧ (((s) ((d).time ω) ω).1 = .done true) := by
  let n := (d).time ω
  have hAnn := (p).announcement_at_stop (tr) ω
  change (T).announcement ((s) n ω) = (d).report ω+1 at hAnn
  rw [hAccept,zero_add] at hAnn
  have hN : ((s) n ω).2.1 = n :=
    (T).controller_replay_count B.deploymentGain B.deploymentGain_measurable n ((tr).atTime n ω)
  have hCap : n < (T).globalCap := by
    by_contra! hh
    rw [← hN] at hh
    simp [FixedPrefixPlan.announcement,hh] at hAnn
  refine ⟨hCap,?_⟩
  have hh := not_le.mpr hCap
  rw [← hN] at hh
  cases h : ((s) n ω).1 with
  | done b => cases b <;> simp [FixedPrefixPlan.announcement,hh,h] at hAnn ⊢
  | probe t => simp [FixedPrefixPlan.announcement,hh,h] at hAnn
  | stage k j t => simp [FixedPrefixPlan.announcement,hh,h] at hAnn
  | coreCleanup t => simp [FixedPrefixPlan.announcement,hh,h] at hAnn
  | noncoreCleanup as => simp [FixedPrefixPlan.announcement,hh,h] at hAnn

theorem launchNoncore_only_later_actions (a : B.support) (as : List A) (ω : LaunchOutcomes Y)
    (n k : ℕ) (hnk : n+1 ≤ k) (hk : k < (d).time ω)
    (hStart : ((s) n ω).1 = .noncoreCleanup (a.val::as))
    (hCross : B.launchCoordinate start st q L a (n+1) ω ≤ 0) :
    B.launchAction start st q L k ω ∈ as := by
  have hAfter : FixedPrefixPlan.noncoreWithin as (((s) (n+1) ω).1) := by
    have hc := hCross
    rw [B.launchCoordinate_eq_controller start st q L] at hc
    have hc' : (T).coordinate (((s) (n+1) ω).2.2.1) a.val ≤ 0 := hc
    rw [B.launchMode_succ start st q L,hStart]
    simpa only [FixedPrefixPlan.advanceMode,if_pos hc'] using
      (T).nextNoncore_within as (((s) (n+1) ω).2.2.1)
  have hK : FixedPrefixPlan.noncoreWithin as (((s) k ω).1) := by
    induction k, hnk using Nat.le_induction with
    | base => exact hAfter
    | succ k _ ih =>
      rw [B.launchMode_succ start st q L]
      exact (T).advanceMode_noncoreWithin _ _ (ih (Nat.lt_of_succ_lt hk))
  rcases hK with ⟨ys,front,hMode,hSuffix⟩ | ⟨b,hMode⟩
  · have h := (T).controller_noncoreInvariant B.deploymentGain B.deploymentGain_measurable k
      ((tr).atTime k ω)
    change (T).noncoreInvariant st.noncore (((s) k ω).1) (((s) k ω).2.2.1) at h
    obtain ⟨c,cs,_,rfl,_,_⟩ := h ys hMode
    change (T).phaseAction (((s) k ω).1) ∈ as
    rw [hMode,hSuffix]
    exact List.mem_append_right front List.mem_cons_self
  · have hAnn := (p).announcement_before_stop (tr) ω k hk
    change (T).announcement ((s) k ω) = 0 at hAnn
    by_cases hc : (T).globalCap ≤ ((s) k ω).2.1 <;>
      cases b <;> simp [FixedPrefixPlan.announcement,hc,hMode] at hAnn

/-- When a non-core coordinate enters on an accepting trajectory, its
actual crossing is retained at the terminal time provided later
non-core actions have no edges back to the cleared coordinate. -/
theorem launchNoncore_ae_accepted_crossing (a : B.support)
    (hAvoid : ∀ front as, st.noncore = front++a.val::as →
      ∀ b ∈ as, ∃ bb : B.support, bb.val = b ∧ bb ≠ a ∧ ¬B.transverseEdge bb a) :
    ∀ᵐ ω ∂B.launchPrefixLaw start st q L i,
      ω ∈ B.launchNoncoreEntered start st q L a → (d).report ω = 0 →
      let n := B.launchNoncoreEntryTime start st q L a ω
      ∃ k < B.launchCap L, (∀ j ≤ k, B.launchAction start st q L (n+j) ω = a.val) ∧
        0 < B.launchCoordinate start st q L a (n+k) ω ∧
        B.launchCoordinate start st q L a (n+k+1) ω ≤ 0 ∧
        B.launchTerminalCoordinate start st q L a ω =
          B.launchCoordinate start st q L a (n+k+1) ω := by
  filter_upwards [B.launchCoordinate_ae_preserved_block start st q L] with ω hPreserve hEntry hAccept
  let n := B.launchNoncoreEntryTime start st q L a ω
  let m := (d).time ω
  obtain ⟨hCap,hDone⟩ := B.launchAccept_mode start st q L ω hAccept
  change m < B.launchCap L at hCap
  change ((s) m ω).1 = .done true at hDone
  have hVisit := B.launchNoncoreEntry_at_time start st q L a hEntry
  change n < B.launchCap L ∧ ∃ as, ((s) n ω).1 = .noncoreCleanup (a.val::as) at hVisit
  obtain ⟨_,as,hMode⟩ := hVisit
  have hn : n < m := by
    by_contra! hnm
    have h := B.launchMode_done_absorbs start st q L ω hnm true hDone
    rw [hMode] at h
    contradiction
  have hEnd : ((s) m ω).1 ≠ .noncoreCleanup (a.val::as) := by rw [hDone]; simp
  obtain ⟨k,hk,hBefore,hActions,hPos,hCross⟩ :=
    B.launchNoncore_first_exit start st q L a as ω n m hn hMode hEnd
  have hInv := (T).controller_noncoreInvariant B.deploymentGain B.deploymentGain_measurable n
    ((tr).atTime n ω)
  change (T).noncoreInvariant st.noncore (((s) n ω).1) (((s) n ω).2.2.1) at hInv
  obtain ⟨_,_,front,_,hSuffix,_⟩ := hInv _ hMode
  have hLast := hPreserve a (n+k+1) m hk (fun l hl hlm => by
    have hMem := B.launchNoncore_only_later_actions start st q L a as ω (n+k) l hl hlm hBefore hCross
    obtain ⟨b,hValue,hDiff,hEdge⟩ := hAvoid front as hSuffix _ hMem
    exact ⟨b,hDiff,hEdge,hValue.symm⟩)
  refine ⟨k,by omega,hActions,hPos,hCross,?_⟩
  rw [← hLast,B.launchTerminalCoordinate_eq_controller start st q L,
    B.launchCoordinate_eq_controller start st q L]

end Launch

/-- The descending peeling order supplies the no-edge condition for the
actual list of actions passed to the controller. -/
theorem launchNoncore_order_avoids_earlier (order : List B.support) (hNoDup : order.Nodup)
    (hOrder : order.Pairwise (fun a b => ¬ B.transverseEdge b a))
    (st : FixedPrefixDeploymentStages A) (hConfig : st.noncore = order.map Subtype.val)
    (a : B.support) :
    ∀ front as, st.noncore = front++a.val::as → ∀ b ∈ as,
      ∃ bb : B.support, bb.val = b ∧ bb ≠ a ∧ ¬ B.transverseEdge bb a := by
  intro front as hSplit b hb
  have he : order.map Subtype.val = front++a.val::as := hConfig.symm.trans hSplit
  obtain ⟨pre,tail,hFull,_,hTail⟩ := List.map_eq_append_iff.mp he
  obtain ⟨a',rest,hTail',ha',hRest⟩ := List.map_eq_cons_iff.mp hTail
  have hh : a' = a := Subtype.ext ha'
  subst a'
  rw [hFull,hTail'] at hNoDup hOrder
  have hnd := (List.nodup_cons.mp (List.nodup_append.mp hNoDup).2.1).1
  have hep := (List.pairwise_cons.mp (List.pairwise_append.mp hOrder).2.1).1
  rw [← hRest] at hb
  obtain ⟨bb,hm,hbVal⟩ := List.mem_map.mp hb
  exact ⟨bb,hbVal,fun h => hnd (h ▸ hm),hep bb hm⟩

/-- On every measurable part of the accepting event in which a given
non-core coordinate is visited, its absolute terminal value has a
uniform expected bound. The policy and the entry time are the actual
launch controller and its first predictable visit. -/
theorem exists_launchNoncore_overshoot_of_order (a : B.support)
    (hExp : ∀ j : B.active, 0 ∈ interior (integrableExpSet (B.ratio a.val j) (M.law i a.val))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (start : B.support) (st : FixedPrefixDeploymentStages A) (q : ℝ≥0∞) (L : ℝ),
      (∀ front as, st.noncore = front++a.val::as → ∀ b ∈ as,
        ∃ bb : B.support, bb.val = b ∧ bb ≠ a ∧ ¬ B.transverseEdge bb a) →
      ∀ F : Set (LaunchOutcomes Y), MeasurableSet F → 1 ≤ L →
      F ⊆ B.launchNoncoreEntered start st q L a ∩
        {ω | ((B.fixedPrefixLaunchController (R := LaunchSeed) start st q L).stopped
          (launchTrace (Y := Y))).report ω = 0} →
      (∫ ω in F, |B.launchTerminalCoordinate start st q L a ω| ∂B.launchPrefixLaw start st q L i) ≤ C := by
  obtain ⟨C,hC,hBounds⟩ := B.exists_launchCleanup_expected_overshoot a hExp
  refine ⟨C,hC,?_⟩
  intro start st q L hAvoid F hF hL hSub
  let E := B.launchNoncoreEntered start st q L a
  let σ := B.launchNoncoreEntryTime start st q L a
  let ν := B.launchPrefixLaw start st q L i
  have hPath := B.launchNoncore_ae_accepted_crossing start st q L a hAvoid
  have hFPath := hPath.mono fun ω h hω => h (hSub hω).1 (hSub hω).2
  have hBound := hBounds start st q L σ E F (B.launchNoncoreEntry_slice start st q L a) hF
    (fun ω hw => (hSub hw).1) hL hFPath
  exact hBound.trans (mul_le_of_le_one_right hC (measureReal_le_one (μ := ν)))

end FixedChernoffBasis

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

run_cmd do
  let results := #[
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan.nextNoncore_within,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan.advanceMode_noncoreWithin,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchMode_done_absorbs,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchAccept_mode,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchNoncore_only_later_actions,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchNoncore_ae_accepted_crossing,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchNoncore_order_avoids_earlier,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.exists_launchNoncore_overshoot_of_order]
  for result in results do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
