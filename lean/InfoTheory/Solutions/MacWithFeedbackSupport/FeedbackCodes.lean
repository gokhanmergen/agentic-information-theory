import InfoTheory.Solutions.MacWithFeedbackSupport.StrategyChannel

open scoped BigOperators

namespace InfoTheory.Solutions.MacWithFeedbackSupport

open InfoTheory.Problems.MacWithFeedback (MACFeedbackStrat)

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]

/-- A finite code in the exact operational feedback model of the frozen statement. -/
structure FeedbackCode (n M₁ M₂ : ℕ) (X₁ X₂ Y : Type*) where
  enc₁ : ∀ i : Fin n, Fin M₁ → (Fin i.val → Y) → X₁
  enc₂ : ∀ i : Fin n, Fin M₂ → (Fin i.val → Y) → X₂
  dec : (Fin n → Y) → Fin M₁ × Fin M₂

namespace FeedbackCode

variable {n M₁ M₂ K₁ K₂ : ℕ}

def likelihood (c : FeedbackCode n M₁ M₂ X₁ X₂ Y) (W : MACChannel X₁ X₂ Y)
    (m₁ : Fin M₁) (m₂ : Fin M₂) (y : Fin n → Y) : ℝ :=
  strategyLikelihood W ((fun i => c.enc₁ i m₁), (fun i => c.enc₂ i m₂)) y

open Classical in
noncomputable def errorAt (c : FeedbackCode n M₁ M₂ X₁ X₂ Y) (W : MACChannel X₁ X₂ Y)
    (m₁ : Fin M₁) (m₂ : Fin M₂) : ℝ :=
  ∑ y : Fin n → Y, if c.dec y ≠ (m₁, m₂) then c.likelihood W m₁ m₂ y else 0

noncomputable def avgError (c : FeedbackCode n M₁ M₂ X₁ X₂ Y)
    (W : MACChannel X₁ X₂ Y) : ℝ :=
  (1 / ((M₁ * M₂ : ℕ) : ℝ)) * ∑ m₁, ∑ m₂, c.errorAt W m₁ m₂

/-- Operational message count, including the zero-rate case. -/
noncomputable def messageCount (n : ℕ) (R : ℝ) : ℕ :=
  max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)))

theorem messageCount_pos (n : ℕ) (R : ℝ) : 0 < messageCount n R :=
  (Nat.zero_lt_succ 0).trans_le (le_max_left 1 _)

theorem achievable_iff (W : MACChannel X₁ X₂ Y) (R₁ R₂ : ℝ) :
    IsMACFeedbackAchievable W R₁ R₂ ↔ 0 ≤ R₁ ∧ 0 ≤ R₂ ∧
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
        ∃ c : FeedbackCode n (messageCount n R₁) (messageCount n R₂) X₁ X₂ Y,
          c.avgError W ≤ ε := by
  constructor
  · rintro ⟨h₁, h₂, h⟩
    refine ⟨h₁, h₂, fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨e₁, e₂, d, he⟩ := hN n hn
    exact ⟨⟨e₁, e₂, d⟩, he⟩
  · rintro ⟨h₁, h₂, h⟩
    refine ⟨h₁, h₂, fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨c, hc⟩ := hN n hn
    exact ⟨c.enc₁, c.enc₂, c.dec, hc⟩

/-- A Cartesian restriction preserves every formerly correct decoding on the retained
message pairs. -/
noncomputable def restrict [NeZero M₁] [NeZero M₂] (c : FeedbackCode n K₁ K₂ X₁ X₂ Y)
    (e₁ : Fin M₁ ↪ Fin K₁) (e₂ : Fin M₂ ↪ Fin K₂) : FeedbackCode n M₁ M₂ X₁ X₂ Y where
  enc₁ i m := c.enc₁ i (e₁ m)
  enc₂ i m := c.enc₂ i (e₂ m)
  dec y := (Function.invFun e₁ (c.dec y).1, Function.invFun e₂ (c.dec y).2)

theorem restrict_errorAt_le [NeZero M₁] [NeZero M₂] (c : FeedbackCode n K₁ K₂ X₁ X₂ Y)
    (W : MACChannel X₁ X₂ Y) (e₁ : Fin M₁ ↪ Fin K₁) (e₂ : Fin M₂ ↪ Fin K₂)
    (m₁ : Fin M₁) (m₂ : Fin M₂) :
    (c.restrict e₁ e₂).errorAt W m₁ m₂ ≤ c.errorAt W (e₁ m₁) (e₂ m₂) := by
  classical
  unfold errorAt
  apply Finset.sum_le_sum
  intro y _
  by_cases h : c.dec y = (e₁ m₁, e₂ m₂)
  · have h' : (c.restrict e₁ e₂).dec y = (m₁, m₂) := by
      change (Function.invFun e₁ (c.dec y).1, Function.invFun e₂ (c.dec y).2) = _
      rw [h]
      exact Prod.ext (Function.leftInverse_invFun e₁.injective m₁)
        (Function.leftInverse_invFun e₂.injective m₂)
    simp [h, h']
  · rw [ite_eq_left h]
    split_ifs
    · exact le_rfl
    · unfold likelihood strategyLikelihood
      exact Finset.prod_nonneg fun _ _ => W.nonneg _ _

/-- Add one unused physical slot and discard its output when decoding. -/
noncomputable def padOne [Nonempty X₁] [Nonempty X₂] (c : FeedbackCode n M₁ M₂ X₁ X₂ Y) :
    FeedbackCode (n + 1) M₁ M₂ X₁ X₂ Y where
  enc₁ := Fin.lastCases (fun _ _ => Classical.choice ‹Nonempty X₁›) c.enc₁
  enc₂ := Fin.lastCases (fun _ _ => Classical.choice ‹Nonempty X₂›) c.enc₂
  dec y := c.dec (Fin.init y)

private theorem padOne_likelihood [Nonempty X₁] [Nonempty X₂]
    (c : FeedbackCode n M₁ M₂ X₁ X₂ Y) (W : MACChannel X₁ X₂ Y)
    (m₁ : Fin M₁) (m₂ : Fin M₂) (y : Fin n → Y) (z : Y) :
    c.padOne.likelihood W m₁ m₂ (Fin.snoc y z) =
      c.likelihood W m₁ m₂ y *
        W.trans (Classical.choice ‹Nonempty X₁›, Classical.choice ‹Nonempty X₂›) z := by
  unfold likelihood strategyLikelihood
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    have hp (j : Fin i.val) :
        Fin.snoc (α := fun _ => Y) y z ⟨j.val, j.isLt.trans i.castSucc.isLt⟩ =
          y ⟨j.val, j.isLt.trans i.isLt⟩ :=
      Fin.snoc_castSucc (α := fun _ => Y) z y ⟨j.val, j.isLt.trans i.isLt⟩
    simp only [padOne, Fin.lastCases_castSucc, Fin.snoc_castSucc, hp]
    rfl
  · simp [padOne]

theorem padOne_errorAt [Nonempty X₁] [Nonempty X₂]
    (c : FeedbackCode n M₁ M₂ X₁ X₂ Y) (W : MACChannel X₁ X₂ Y)
    (m₁ : Fin M₁) (m₂ : Fin M₂) :
    c.padOne.errorAt W m₁ m₂ = c.errorAt W m₁ m₂ := by
  classical
  unfold errorAt
  rw [← (Fin.snocEquiv (fun _ => Y)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  change (∑ z : Y, if c.dec (Fin.init (α := fun _ => Y) (Fin.snoc y z)) ≠ (m₁, m₂) then
    c.padOne.likelihood W m₁ m₂ (Fin.snoc y z) else 0) =
      if c.dec y ≠ (m₁, m₂) then c.likelihood W m₁ m₂ y else 0
  simp only [Fin.init_snoc, padOne_likelihood]
  split_ifs
  · rw [← Finset.mul_sum, W.sum_one, mul_one]
  · simp

theorem padOne_avgError [Nonempty X₁] [Nonempty X₂]
    (c : FeedbackCode n M₁ M₂ X₁ X₂ Y) (W : MACChannel X₁ X₂ Y) :
    c.padOne.avgError W = c.avgError W := by simp only [avgError, padOne_errorAt]

open Classical in
/-- Flatten a feedback code on strategy super-symbols, with no loss in error. -/
noncomputable def flatten {k : ℕ}
    (c : FeedbackCode n M₁ M₂ (MACFeedbackStrat k X₁ Y) (MACFeedbackStrat k X₂ Y) (Fin k → Y)) :
    FeedbackCode (n * k) M₁ M₂ X₁ X₂ Y where
  enc₁ := flattenEncoder c.enc₁
  enc₂ := flattenEncoder c.enc₂
  dec := c.dec ∘ blockOutputEquiv n k

open Classical in
theorem flatten_avgError [DecidableEq Y] {k : ℕ} (W : MACChannel X₁ X₂ Y)
    (c : FeedbackCode n M₁ M₂ (MACFeedbackStrat k X₁ Y) (MACFeedbackStrat k X₂ Y) (Fin k → Y)) :
    c.flatten.avgError W = c.avgError (strategyChannel W k) := by
  unfold avgError
  congr 1
  exact Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ =>
    flatten_error W c.enc₁ c.enc₂ c.dec m₁ m₂

end FeedbackCode
end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  for decl in [``InfoTheory.Solutions.MacWithFeedbackSupport.FeedbackCode.achievable_iff,
      ``InfoTheory.Solutions.MacWithFeedbackSupport.FeedbackCode.restrict_errorAt_le,
      ``InfoTheory.Solutions.MacWithFeedbackSupport.FeedbackCode.padOne_avgError,
      ``InfoTheory.Solutions.MacWithFeedbackSupport.FeedbackCode.flatten_avgError] do
    for ax in ← collectAxioms decl do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError m!"{decl} depends on non-standard axiom {ax}"
