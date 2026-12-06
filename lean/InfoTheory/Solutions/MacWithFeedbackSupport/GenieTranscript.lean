import InfoTheory.Solutions.MacWithFeedbackSupport.StrategyChannel

open scoped BigOperators

namespace InfoTheory.Solutions.MacWithFeedbackSupport

open InfoTheory.Problems.MacWithFeedback (MACFeedbackStrat)

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]

/-- The path of a user's input symbols along an observed sequence of outputs. -/
def strategyInputPath {k : ℕ} (s : MACFeedbackStrat k X₁ Y) (y : Fin k → Y) : Fin k → X₁ :=
  fun i => s i (fun j => y ⟨j.val, j.isLt.trans i.isLt⟩)

/-- Restrict a causal strategy to the prefix of its decisions. -/
def strategyPrefix {m k : ℕ} (hm : m ≤ k) (s : MACFeedbackStrat k X₁ Y) :
    MACFeedbackStrat m X₁ Y :=
  fun i h => s (i.castLE hm) h

open Classical in
/-- For a fixed output prefix and first-user input path, the factor from the
first strategy is only its consistency with that path. -/
theorem genie_transcript_factor {k : ℕ} (W : MACChannel X₁ X₂ Y)
    (s : MACFeedbackStrat k X₁ Y) (t : MACFeedbackStrat k X₂ Y)
    (x : Fin k → X₁) (y : Fin k → Y) :
    (if strategyInputPath s y = x then strategyLikelihood W (s, t) y else 0) =
      (if strategyInputPath s y = x then 1 else 0) *
        ∏ i, W.trans (x i, strategyInputPath t y i) (y i) := by
  split_ifs with h
  · rw [one_mul, ← h]
    rfl
  · simp

private noncomputable def normalize {A : Type*} [Fintype A] (p : A → ℝ)
    (hnn : ∀ a, 0 ≤ p a) (hp : 0 < ∑ a, p a) : ProbDist A where
  pmf a := p a / ∑ b, p b
  nonneg a := div_nonneg (hnn a) hp.le
  sum_one := by rw [← Finset.sum_div, div_self hp.ne']

private theorem sum_product_factors {A B : Type*} [Fintype A] [Fintype B]
    (a : A → ℝ) (b : B → ℝ) :
    (∑ ab : A × B, a ab.1 * b ab.2) = (∑ i, a i) * ∑ j, b j := by
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

open Classical in
private noncomputable def firstFactor [DecidableEq Y] {m k : ℕ} (hm : m ≤ k)
    (P : ProbDist (MACFeedbackStrat k X₁ Y)) (x : Fin m → X₁) (y : Fin m → Y)
    (s : MACFeedbackStrat k X₁ Y) : ℝ :=
  if strategyInputPath (strategyPrefix hm s) y = x then P.pmf s else 0

private noncomputable def secondFactor [DecidableEq Y] {m k : ℕ} (W : MACChannel X₁ X₂ Y) (hm : m ≤ k)
    (P : ProbDist (MACFeedbackStrat k X₂ Y)) (x : Fin m → X₁) (y : Fin m → Y)
    (t : MACFeedbackStrat k X₂ Y) : ℝ :=
  P.pmf t * ∏ i, W.trans (x i, strategyInputPath (strategyPrefix hm t) y i) (y i)

open Classical in
/-- Given an auxiliary value, a positive-probability genie transcript preserves
independence of the two strategy priors after separately reweighting each prior. -/
theorem genie_conditional_product [DecidableEq Y] {m k : ℕ} (W : MACChannel X₁ X₂ Y)
    (hm : m ≤ k) (P₁ : ProbDist (MACFeedbackStrat k X₁ Y)) (P₂ : ProbDist (MACFeedbackStrat k X₂ Y))
    (x : Fin m → X₁) (y : Fin m → Y) :
    let weight := fun st : MACFeedbackStrat k X₁ Y × MACFeedbackStrat k X₂ Y =>
      if strategyInputPath (strategyPrefix hm st.1) y = x then
        P₁.pmf st.1 * P₂.pmf st.2 *
          strategyLikelihood W (strategyPrefix hm st.1, strategyPrefix hm st.2) y
      else 0
    (0 < ∑ st, weight st) →
      ∃ (Q₁ : ProbDist (MACFeedbackStrat k X₁ Y)) (Q₂ : ProbDist (MACFeedbackStrat k X₂ Y)),
        ∀ s t, weight (s, t) / (∑ st, weight st) = Q₁.pmf s * Q₂.pmf t := by
  dsimp only
  intro h
  let A := firstFactor hm P₁ x y
  let B := secondFactor W hm P₂ x y
  have hA (s) : 0 ≤ A s := by
    unfold A firstFactor
    split_ifs
    · exact P₁.nonneg _
    · exact le_rfl
  have hB (t) : 0 ≤ B t :=
    mul_nonneg (P₂.nonneg _) (Finset.prod_nonneg fun _ _ => W.nonneg _ _)
  have hfactor (s t) :
      (if strategyInputPath (strategyPrefix hm s) y = x then
        P₁.pmf s * P₂.pmf t *
          strategyLikelihood W (strategyPrefix hm s, strategyPrefix hm t) y else 0) =
        A s * B t := by
    have f := genie_transcript_factor W (strategyPrefix hm s) (strategyPrefix hm t) x y
    by_cases hs : strategyInputPath (strategyPrefix hm s) y = x
    · simp only [hs, ite_true, one_mul] at f
      simp only [A, B, firstFactor, secondFactor, hs, ite_true, f, mul_assoc]
    · simp [A, firstFactor, hs]
  simp_rw [hfactor] at h ⊢
  rw [sum_product_factors] at h ⊢
  have hp : (0 : ℝ) ≤ ∑ s, A s := Finset.sum_nonneg fun s _ => hA s
  have hq : (0 : ℝ) ≤ ∑ t, B t := Finset.sum_nonneg fun t _ => hB t
  have hp' : 0 < ∑ s, A s := by
    by_contra! hn
    simp [le_antisymm hn hp] at h
  have hq' : 0 < ∑ t, B t := by
    by_contra! hn
    simp [le_antisymm hn hq] at h
  refine ⟨normalize A hA hp', normalize B hB hq', fun s t => ?_⟩
  change A s * B t / ((∑ s, A s) * ∑ t, B t) = A s / (∑ s, A s) * (B t / ∑ t, B t)
  exact (div_mul_div_comm ..).symm

end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  let decl := ``InfoTheory.Solutions.MacWithFeedbackSupport.genie_conditional_product
  for ax in ← collectAxioms decl do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError m!"{decl} depends on non-standard axiom {ax}"
