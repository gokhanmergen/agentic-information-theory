import InfoTheory.PaperProofs.BscFeedbackSingletonSupport.Rewards
import Mathlib.Tactic.FinCases

namespace InfoTheory.PaperProofs.BscFeedbackSingleton

open Finset

set_option linter.unusedSectionVars false

variable {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]

private def reflect (t : ℝ) (d : α → ℝ) : α → ℝ := fun i => t - d i

noncomputable def maximum (d : α → ℝ) : ℝ := univ.sup' univ_nonempty d

private theorem minimum_reflect (t : ℝ) (d : α → ℝ) :
    minimum (reflect t d) = t - maximum d := by
  obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' univ_nonempty d
  change maximum d = d i at hi
  rw [hi]
  refine minimum_eq fun j => ?_
  apply sub_le_sub_left
  rw [← hi]
  exact le_sup' d (mem_univ j)

private theorem update_reflect (t : ℝ) (d : α → ℝ) (a : Option α) (y : Bool) :
    update (reflect t d) a (!y) = reflect (t+1) (update d a y) := by
  funext i
  by_cases h : a = some i <;> cases y <;> simp [h, update, mismatch, reflect] <;> ring

/-- Reverse both output branches at every question. -/
def SingletonTree.mirror : {n : ℕ} → SingletonTree α n → SingletonTree α n
  | _, .leaf => .leaf
  | _, .ask a next => .ask a (fun y => (next (!y)).mirror)

/-- At each node isolate a label with greatest mismatch score, hence smallest posterior. -/
def SingletonTree.greedyMax : {n : ℕ} → SingletonTree α n → (α → ℝ) → Prop
  | _, .leaf, _ => True
  | _, .ask a next, d =>
    (∃ i, a = some i ∧ d i = maximum d) ∧ ∀ y, (next y).greedyMax (update d a y)

noncomputable def SingletonTree.valueMax (reward : ℝ → ℝ) :
    {n : ℕ} → SingletonTree α n → (α → ℝ) → ℝ
  | _, .leaf, d => reward (maximum d)
  | _, .ask a next, d =>
    (next false).valueMax reward (update d a false) +
      (next true).valueMax reward (update d a true)

private theorem SingletonTree.greedy_mirror {n : ℕ} (T : SingletonTree α n)
    (t : ℝ) (d : α → ℝ) (hT : T.greedyMax d) : T.mirror.greedy (reflect t d) := by
  induction T generalizing t d with
  | leaf => trivial
  | ask a next ih =>
    obtain ⟨⟨i, rfl, hi⟩, hnext⟩ := hT
    refine ⟨⟨i,rfl,by rw [minimum_reflect, reflect, hi]⟩, fun y => ?_⟩
    cases y
    · rw [show false = !true by rfl, update_reflect]
      exact ih true (t+1) _ (hnext true)
    · rw [show true = !false by rfl, update_reflect]
      exact ih false (t+1) _ (hnext false)

private theorem SingletonTree.value_mirror {n : ℕ} (T : SingletonTree α n)
    (t : ℝ) (d : α → ℝ) (f : ℝ → ℝ) :
    T.mirror.value f (reflect t d) = T.valueMax (fun x => f (t + n - x)) d := by
  induction T generalizing t d with
  | leaf => simp [mirror, value, valueMax, minimum_reflect]
  | @ask n a next ih =>
    simp only [mirror, value, Bool.not_false, Bool.not_true, valueMax]
    rw [show update (reflect t d) a false = reflect (t+1) (update d a true) from
      update_reflect t d a true, show update (reflect t d) a true = reflect (t+1) (update d a false)
      from update_reflect t d a false, ih, ih]
    simp only [Nat.cast_add, Nat.cast_one]
    rw [show t+1+(n : ℝ) = t+(n+1) by ring, add_comm]

private theorem SingletonTree.valueMax_neg {n : ℕ} (T : SingletonTree α n)
    (d : α → ℝ) (f : ℝ → ℝ) :
    T.valueMax (fun x => -(f x)) d = -(T.valueMax f d) := by
  induction T generalizing d with
  | leaf => rfl
  | ask a next ih => simp [SingletonTree.valueMax, ih, add_comm]

/-- With a full-support prior, the Bayes loss of deleting a single label is
minimized by isolating a least-probable label and deleting a least-probable label
at the leaf. The common factor `(1-p)^n` is omitted. -/
theorem singleton_all_but_one_optimal {n : ℕ} {z : ℝ} (hz : 0 < z) (hz' : z ≤ 1)
    (G T : SingletonTree α n) (d : α → ℝ) (hG : G.greedyMax d) :
    G.valueMax (fun s => z^s) d ≤ T.valueMax (fun s => z^s) d := by
  let f (x : ℝ) := -(z^((n : ℝ)-x))
  have hf : Antitone f := fun x y h =>
    neg_le_neg (Real.rpow_le_rpow_of_exponent_ge hz hz' (sub_le_sub_left h _))
  have h := singleton_reward_optimal G.mirror T.mirror (G.greedy_mirror 0 d hG) f hf
  rw [G.value_mirror, T.value_mirror] at h
  have hreward (x : ℝ) : f (0 + n - x) = -(z^x) := by simp [f]
  simp only [hreward] at h
  rw [SingletonTree.valueMax_neg, SingletonTree.valueMax_neg] at h
  exact neg_le_neg_iff.mp h

/-- On three messages, every binary question is a canonically oriented singleton
or constant question, up to reversal of the two output branches. -/
theorem three_messages_singleton (q : Fin 3 → Bool) :
    ∃ (a : Option (Fin 3)) (flip : Bool),
      ∀ i, q i = (if flip then !decide (a = some i) else decide (a = some i)) := by
  cases h0 : q 0 <;> cases h1 : q 1 <;> cases h2 : q 2
  · exact ⟨none, false, fun i => by fin_cases i <;> simp [h0,h1,h2]⟩
  · exact ⟨some 2, false, fun i => by fin_cases i <;> simp [h0,h1,h2]⟩
  · exact ⟨some 1, false, fun i => by fin_cases i <;> simp [h0,h1,h2]⟩
  · exact ⟨some 0, true, fun i => by fin_cases i <;> simp [h0,h1,h2]⟩
  · exact ⟨some 0, false, fun i => by fin_cases i <;> simp [h0,h1,h2]⟩
  · exact ⟨some 1, true, fun i => by fin_cases i <;> simp [h0,h1,h2]⟩
  · exact ⟨some 2, true, fun i => by fin_cases i <;> simp [h0,h1,h2]⟩
  · exact ⟨none, true, fun i => by fin_cases i <;> simp [h0,h1,h2]⟩

end InfoTheory.PaperProofs.BscFeedbackSingleton
