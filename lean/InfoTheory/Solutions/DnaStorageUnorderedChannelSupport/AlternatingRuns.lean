import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.TaggedSplit

/-!
# Recovering alternating run lengths with vanishing-run tags

The tag for an erased run or a neighbor of an erased run retains its length.
For an untagged run, its visible monochromatic prefix gives its length.
-/

namespace InfoTheory.Solutions.DnaStorageUnorderedChannel

/-- Concatenate visible runs in their original alternating order. -/
def alternatingTrace (b : Bool) : List ℕ → List Bool
  | [] => []
  | l :: ls => List.replicate l b ++ alternatingTrace (!b) ls

/-- Length tags are sound when every untagged run is nonempty and, if a
following run exists, that following run is nonempty. -/
def SoundRunTags : List ℕ → List (Option ℕ) → Prop
  | [], [] => True
  | l :: ls, e :: es =>
    (match e with
      | some k => l = k
      | none => 0 < l ∧ ∀ k, ls.head? = some k → 0 < k) ∧ SoundRunTags ls es
  | _, _ => False

/-- Reconstruct from left to right. A tagged run consumes the stated length. -/
def restoreRuns (b : Bool) (y : List Bool) : List (Option ℕ) → List ℕ
  | [] => []
  | e :: es =>
    let l := e.getD ((y.takeWhile fun a => a == b).length)
    l :: restoreRuns (!b) (y.drop l) es

private theorem alternatingTrace_first_length (b : Bool) (l : ℕ) (ls : List ℕ)
    (hnext : ∀ k, ls.head? = some k → 0 < k) :
    ((alternatingTrace b (l :: ls)).takeWhile fun a => a == b).length = l := by
  unfold alternatingTrace
  rw [List.takeWhile_append_of_pos (by simp)]
  have ht : ((alternatingTrace (!b) ls).takeWhile fun a => a == b) = [] := by
    cases ls with
    | nil => rfl
    | cons k ks =>
      have hk := hnext k rfl
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      rw [alternatingTrace, List.replicate_succ, List.cons_append, List.takeWhile_cons_of_neg]
      cases b <;> decide
  rw [ht, List.append_nil, List.length_replicate]

/-- The tagged output determines all the original surviving run lengths. -/
theorem restoreRuns_alternatingTrace (b : Bool) (ls : List ℕ) (es : List (Option ℕ))
    (h : SoundRunTags ls es) : restoreRuns b (alternatingTrace b ls) es = ls := by
  induction ls generalizing b es with
  | nil =>
    cases es with
    | nil => rfl
    | cons e es => exact False.elim h
  | cons l ls ih =>
    cases es with
    | nil => exact False.elim h
    | cons e es =>
      obtain ⟨he, hs⟩ := h
      have hl : e.getD (((alternatingTrace b (l :: ls)).takeWhile fun a => a == b).length) = l := by
        cases e with
        | some k => exact he.symm
        | none => exact alternatingTrace_first_length b l ls he.2
      rw [restoreRuns, hl, alternatingTrace]
      have hdrop : (List.replicate l b ++ alternatingTrace (!b) ls).drop l =
          alternatingTrace (!b) ls := by simp
      rw [hdrop]
      exact congrArg (List.cons l) (ih (!b) es hs)

/-- The rule that tags a run iff it or an adjacent run has vanished. -/
def vanishingRunTags (leftVanished : Bool) : List ℕ → List (Option ℕ)
  | [] => []
  | l :: ls =>
    (if leftVanished || l == 0 || ls.head? == some 0 then some l else none) ::
      vanishingRunTags (l == 0) ls

theorem sound_vanishingRunTags (leftVanished : Bool) (ls : List ℕ) :
    SoundRunTags ls (vanishingRunTags leftVanished ls) := by
  induction ls generalizing leftVanished with
  | nil => trivial
  | cons l ls ih =>
    by_cases h : (leftVanished || l == 0 || ls.head? == some 0) = true
    · simpa only [vanishingRunTags, ite_eq_left h, SoundRunTags, true_and] using ih (l == 0)
    · simp only [vanishingRunTags, ite_eq_right h, SoundRunTags]
      simp only [Bool.or_eq_true, beq_iff_eq] at h
      refine ⟨⟨Nat.pos_of_ne_zero fun hzero => h (Or.inl (Or.inr hzero)), ?_⟩, ih (l == 0)⟩
      intro k hk
      exact Nat.pos_of_ne_zero fun hzero => h (Or.inr (hk.trans (by rw [hzero])))

/-- The audit's vanishing-neighbor tags suffice to recover the run lengths. -/
theorem restoreRuns_vanishingRunTags (b : Bool) (ls : List ℕ) :
    restoreRuns b (alternatingTrace b ls) (vanishingRunTags false ls) = ls :=
  restoreRuns_alternatingTrace b ls _ (sound_vanishingRunTags false ls)

run_cmd do
  for decl in [``restoreRuns_alternatingTrace, ``sound_vanishingRunTags,
      ``restoreRuns_vanishingRunTags] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.DnaStorageUnorderedChannel
