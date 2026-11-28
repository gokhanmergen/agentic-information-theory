import IVSK.Basic

/-!
# IVSK.Rectangle — public-discussion transcripts are rectangles

For every round count `t` and every transcript value `f`, the event
`publicDiscussionTranscript … x y r_A r_B t = f` is `A x r_A ∧ B y r_B`: the new symbol is
computed by one party from its own input and the previous transcript.
Also: a family of columns of product form `a(k) b(k')` has
`Σ_{k'} colEnt (a · b k') = colEnt (a · Σ b)`, i.e. `H(K_A | K_B, C) = H(K_A | C)`.
-/

open scoped BigOperators

namespace InfoTheory.Attempts.IVSK

open InfoTheory InfoTheory.Bridge

theorem ivsk_transcript_rect {α β : Type*} {kRA kRB kM : ℕ}
    (aliceMsg : (t : ℕ) → α → Fin kRA → (Fin t → Fin kM) → Fin kM)
    (bobMsg : (t : ℕ) → β → Fin kRB → (Fin t → Fin kM) → Fin kM) :
    ∀ (t : ℕ) (f : Fin t → Fin kM), ∃ (A : α → Fin kRA → Prop) (B : β → Fin kRB → Prop),
      ∀ x y ra rb, publicDiscussionTranscript aliceMsg bobMsg x y ra rb t = f ↔
        A x ra ∧ B y rb := by
  intro t
  induction t with
  | zero =>
    intro f
    exact ⟨fun _ _ => True, fun _ _ => True, fun x y ra rb =>
      ⟨fun _ => ⟨trivial, trivial⟩, fun _ => funext fun i => Fin.elim0 i⟩⟩
  | succ t ih =>
    intro f
    let f' : Fin t → Fin kM := fun i => f (Fin.castSucc i)
    obtain ⟨A, B, hAB⟩ := ih f'
    refine ⟨fun x ra => A x ra ∧ (t % 2 = 0 → aliceMsg t x ra f' = f (Fin.last t)),
      fun y rb => B y rb ∧ (¬ t % 2 = 0 → bobMsg t y rb f' = f (Fin.last t)), ?_⟩
    intro x y ra rb
    set prev := publicDiscussionTranscript aliceMsg bobMsg x y ra rb t with hprev_def
    have hunfold : publicDiscussionTranscript aliceMsg bobMsg x y ra rb (t + 1) =
        fun i => if h : i.1 < t then prev ⟨i.1, h⟩ else
          (if t % 2 = 0 then aliceMsg t x ra prev else bobMsg t y rb prev) := rfl
    have hstep : publicDiscussionTranscript aliceMsg bobMsg x y ra rb (t + 1) = f ↔
        prev = f' ∧
          (if t % 2 = 0 then aliceMsg t x ra f' else bobMsg t y rb f') = f (Fin.last t) := by
      rw [hunfold]
      constructor
      · intro h
        have hp : prev = f' := by
          funext i
          have := congrFun h (Fin.castSucc i)
          show prev i = f (Fin.castSucc i)
          simpa using this
        refine ⟨hp, ?_⟩
        have := congrFun h (Fin.last t)
        simp only [Fin.val_last, lt_irrefl, dite_false] at this
        rw [← hp]
        exact this
      · rintro ⟨hp, hnext⟩
        funext i
        by_cases hi : i.1 < t
        · rw [dif_pos hi, hp]
          exact congrArg f (Fin.ext rfl)
        · rw [dif_neg hi, hp, hnext]
          congr 1
          exact Fin.ext (by simp only [Fin.val_last]; have := i.isLt; omega)
    rw [hstep, hAB]
    by_cases ht : t % 2 = 0
    · simp only [ht, if_true, not_true_eq_false, false_implies, and_true, true_implies]
      tauto
    · simp only [ht, if_false, false_implies, and_true, not_false_eq_true, true_implies]
      tauto

/-- Product-form columns: `Σ_{k'} colEnt (a · b k') = colEnt (a · Σ_{k'} b k')`. -/
theorem ivsk_colEnt_product {K K' : Type*} [Fintype K] [Fintype K'] (a : K → ℝ) (b : K' → ℝ)
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k', 0 ≤ b k') :
    ∑ k', colEnt (fun k => a k * b k') = colEnt (fun k => ∑ k', a k * b k') := by
  have h1 : ∀ k', colEnt (fun k => a k * b k') = b k' * colEnt a := fun k' => by
    rw [← colEnt_smul (hb k') a ha]
    exact colEnt_congr fun k => mul_comm _ _
  simp only [h1]
  rw [← Finset.sum_mul, ← colEnt_smul (Finset.sum_nonneg fun k' _ => hb k') a ha]
  exact colEnt_congr fun k => by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end InfoTheory.Attempts.IVSK
