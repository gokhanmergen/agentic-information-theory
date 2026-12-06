import InfoTheory.Solutions.MacWithFeedbackSupport.GenieTranscript

open scoped BigOperators

namespace InfoTheory.Solutions.MacWithFeedbackSupport

open InfoTheory.Problems.MacWithFeedback (MACFeedbackStrat)

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]

/-- Restricting a strategy law to a prefix leaves the next row as a single
fresh memoryless channel use. -/
theorem strategyLikelihood_snoc {k : ℕ} (W : MACChannel X₁ X₂ Y)
    (s : MACFeedbackStrat (k + 1) X₁ Y) (t : MACFeedbackStrat (k + 1) X₂ Y)
    (y : Fin k → Y) (z : Y) :
    strategyLikelihood W (s, t) (Fin.snoc y z) =
      strategyLikelihood W (strategyPrefix (Nat.le_succ k) s, strategyPrefix (Nat.le_succ k) t) y *
        W.trans (s (Fin.last k) y, t (Fin.last k) y) z := by
  unfold strategyLikelihood
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    have hprefix (j : Fin i.val) :
        Fin.snoc (α := fun _ => Y) y z ⟨j.val, j.isLt.trans i.castSucc.isLt⟩ =
          y ⟨j.val, j.isLt.trans i.isLt⟩ :=
      Fin.snoc_castSucc (α := fun _ => Y) z y ⟨j.val, j.isLt.trans i.isLt⟩
    simp only [Fin.snoc_castSucc, strategyPrefix, hprefix]
    rfl
  · have hp : (fun j : Fin k => Fin.snoc (α := fun _ => Y) y z j.castSucc) = y := by
      funext i
      exact Fin.snoc_castSucc (α := fun _ => Y) z y i
    change W.trans (s (Fin.last k) _, t (Fin.last k) _) _ = _
    rw [Fin.snoc_last]
    exact congrArg (fun h => W.trans (s (Fin.last k) h, t (Fin.last k) h) z) hp

open Classical in
/-- The output marginal on the first (m) uses is the causal product of the
prefix strategies. It holds for each fixed pair before taking any auxiliary mixtures. -/
theorem strategyLikelihood_prefix_marginal [DecidableEq Y] {m k : ℕ} (hm : m ≤ k)
    (W : MACChannel X₁ X₂ Y) (s : MACFeedbackStrat k X₁ Y) (t : MACFeedbackStrat k X₂ Y)
    (y : Fin m → Y) :
    (∑ z : Fin k → Y, if (fun i : Fin m => z (i.castLE hm)) = y then strategyLikelihood W (s, t) z else 0) =
      strategyLikelihood W (strategyPrefix hm s, strategyPrefix hm t) y := by
  induction hm with
  | refl =>
    simp only [Fin.castLE_refl]
    simp
    rfl
  | @step k h ih =>
    let e := Fin.snocEquiv (fun _ : Fin (k + 1) => Y)
    rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    trans ∑ a : Fin k → Y, if (fun i : Fin m => a (i.castLE h)) = y then
      strategyLikelihood W (strategyPrefix (Nat.le_succ k) s, strategyPrefix (Nat.le_succ k) t) a else 0
    · refine Finset.sum_congr rfl fun a _ => ?_
      have hword (z : Y) : (fun i : Fin m => e (z, a) (i.castLE (Nat.le.step h))) =
          fun i => a (i.castLE h) := by
        funext i
        exact Fin.snoc_castSucc (α := fun _ => Y) z a (i.castLE h)
      simp_rw [hword]
      by_cases ha : (fun i : Fin m => a (i.castLE h)) = y
      · simp only [ha, ite_true]
        change (∑ z : Y, strategyLikelihood W (s, t) (Fin.snoc a z)) = _
        simp_rw [strategyLikelihood_snoc, ← Finset.mul_sum, W.sum_one, mul_one]
      · simp [ha]
    · rw [ih]
      rfl

end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  for decl in [``InfoTheory.Solutions.MacWithFeedbackSupport.strategyLikelihood_snoc,
      ``InfoTheory.Solutions.MacWithFeedbackSupport.strategyLikelihood_prefix_marginal] do
    for ax in ← collectAxioms decl do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError m!"{decl} depends on non-standard axiom {ax}"
