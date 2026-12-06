import InfoTheory.Solutions.MacWithFeedbackSupport.LargeWeights
import InfoTheory.Solutions.MacWithFeedbackSupport.MacSymbolMaps
import InfoTheory.Solutions.MacWithFeedbackSupport.SelectorOneStep
import InfoTheory.Solutions.MacWithFeedbackSupport.SelectorSeparationCertificate

open scoped BigOperators

namespace InfoTheory.Solutions.MacWithFeedbackSupport

open Set
open InfoTheory.Problems.MacWithFeedback (MACFeedbackStrat)

set_option maxRecDepth 2048

variable {U : Type*} [Fintype U]

/-- Private-sum and joint-information coordinates, normalized by the strategy horizon. -/
noncomputable def selectorStrategyPair (k : ℕ) (P : ProbDist U)
    (P₁ P₂ : U → ProbDist (MACFeedbackStrat k (Fin 2) (Fin 2))) : ℝ × ℝ :=
  let W := strategyChannel randomSelector k
  ((firstPrivate W P P₁ P₂ + secondPrivate W P P₁ P₂) / k,
    mutualInfo (W.joint (macInputMixture P P₁ P₂)) / k)

private def firstDecision (s : MACFeedbackStrat 1 (Fin 2) (Fin 2)) : Fin 2 :=
  s 0 Fin.elim0

private def oneStepOutput : (Fin 1 → Fin 2) ≃ Fin 2 where
  toFun y := y 0
  invFun z := fun _ => z
  left_inv y := by funext i; exact congrArg y (Subsingleton.elim 0 i)
  right_inv _ := rfl

private theorem strategyChannel_oneStep (s t : MACFeedbackStrat 1 (Fin 2) (Fin 2))
    (y : Fin 1 → Fin 2) :
    (strategyChannel randomSelector 1).trans (s, t) y =
      randomSelector.trans (firstDecision s, firstDecision t) (oneStepOutput y) := by
  change strategyLikelihood randomSelector (s, t) y = _
  unfold strategyLikelihood
  rw [Fin.prod_univ_one]
  let H : Fin 0 → Fin 2 := fun j => y ⟨j.val, j.isLt.trans (show 0 < 1 by decide)⟩
  change randomSelector.trans (s 0 H, t 0 H) (y 0) =
    randomSelector.trans (s 0 Fin.elim0, t 0 Fin.elim0) (y 0)
  rw [Subsingleton.elim H Fin.elim0]

/-- The certified pointwise product-law upper bound holds for every one-use
strategy witness, with arbitrary finite auxiliary alphabet. -/
theorem selector_oneStep_strategy_score_le {w C : ℝ} (hw : w ∈ Icc 0 1)
    (hC : ∀ a b, a ∈ Icc 0 1 → b ∈ Icc 0 1 →
      selectorObjective w 0 (1 - w) (1 - w) a b ≤ C)
    (P : ProbDist U) (P₁ P₂ : U → ProbDist (MACFeedbackStrat 1 (Fin 2) (Fin 2))) :
    weightedInformation w (selectorStrategyPair 1 P P₁ P₂) ≤ C := by
  simp only [selectorStrategyPair]
  rw [firstPrivate_symbolMaps _ _ _ _ _ strategyChannel_oneStep,
    secondPrivate_symbolMaps _ _ _ _ _ strategyChannel_oneStep,
    jointInformation_symbolMaps _ _ _ _ _ strategyChannel_oneStep]
  simpa using selector_oneStep_score_le hw hC P
    (fun u => (P₁ u).map firstDecision) (fun u => (P₂ u).map firstDecision)

private theorem twoStepScore_eq (q : SelectorWitness) (hq : q.Valid) :
    q.scorePair hq = selectorStrategyPair 2 (q.auxiliaryLaw hq)
      (fun u => (q.firstLaw hq u).map twoStepStrategy)
      (fun u => (q.secondLaw hq u).map twoStepStrategy) := by
  have ht (a b : Fin 8) (z : Fin 2 × Fin 2) :
      twoStepSelector.trans (a, b) z =
        (strategyChannel randomSelector 2).trans (twoStepStrategy a, twoStepStrategy b)
          (twoStepOutputs z) := rfl
  unfold SelectorWitness.scorePair selectorStrategyPair
  rw [firstPrivate_symbolMaps _ _ _ _ _ ht, secondPrivate_symbolMaps _ _ _ _ _ ht,
    jointInformation_symbolMaps _ _ _ _ _ ht]
  rfl

/-- Uniform strict separation of all one-use laws by actual two-use strategy laws,
expressed using the same causal channel as the frozen definition. -/
theorem selector_strategy_score_separation {w : ℝ} (hw : w ∈ Icc 0 (3 / 5)) :
    ∃ (P : ProbDist (Fin 4))
      (P₁ P₂ : Fin 4 → ProbDist (MACFeedbackStrat 2 (Fin 2) (Fin 2))),
      ∀ {U : Type} [Fintype U] (Q : ProbDist U)
        (Q₁ Q₂ : U → ProbDist (MACFeedbackStrat 1 (Fin 2) (Fin 2))),
        weightedInformation w (selectorStrategyPair 1 Q Q₁ Q₂) + 1 / 2000 ≤
          weightedInformation w (selectorStrategyPair 2 P P₁ P₂) := by
  obtain ⟨q, hq, h⟩ := uniform_selector_separation hw
  refine ⟨q.auxiliaryLaw hq, (fun u => (q.firstLaw hq u).map twoStepStrategy),
    (fun u => (q.secondLaw hq u).map twoStepStrategy), ?_⟩
  intro U _ Q Q₁ Q₂
  have hw' : w ∈ Icc 0 1 := ⟨hw.1, hw.2.trans (by norm_num)⟩
  have hC (a b : ℝ) (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
      selectorObjective w 0 (1 - w) (1 - w) a b ≤ weightedInformation w (q.scorePair hq) - 1 / 2000 :=
    le_sub_iff_add_le.mpr (h a b ha hb).le
  have hbound := selector_oneStep_strategy_score_le hw' hC Q Q₁ Q₂
  rw [← twoStepScore_eq q hq]
  exact le_sub_iff_add_le.mp hbound

private theorem zero_ne_one_fin2 : (0 : Fin 2) ≠ 1 := by decide
private theorem one_ne_zero_fin2 : (1 : Fin 2) ≠ 0 := by decide

private noncomputable def testPrior : ProbDist (Fin 2) := ProbDist.uniform

private noncomputable def testConditional (u : Fin 2) : ProbDist (Fin 2) where
  pmf x := if x = u then 23 / 25 else 2 / 25
  nonneg x := by split_ifs <;> norm_num
  sum_one := by
    rw [Fin.sum_univ_two]
    fin_cases u
    · change (if (0 : Fin 2) = 0 then _ else _) + (if (1 : Fin 2) = 0 then _ else _) = 1
      norm_num [one_ne_zero_fin2]
    · change (if (0 : Fin 2) = 1 then _ else _) + (if (1 : Fin 2) = 1 then _ else _) = 1
      norm_num [zero_ne_one_fin2]

private theorem test_private_sum :
    firstPrivate randomSelector testPrior testConditional testConditional +
      secondPrivate randomSelector testPrior testConditional testConditional = testPrivateSum := by
  rw [selector_firstPrivate_formula, selector_secondPrivate_formula]
  simp only [Fin.sum_univ_two, testPrior, ProbDist.uniform, Fintype.card_fin, testConditional]
  norm_num [privateTerm, testPrivateSum, zero_ne_one_fin2, one_ne_zero_fin2] <;> ring

private theorem test_joint_information :
    mutualInfo (randomSelector.joint (macInputMixture testPrior testConditional testConditional)) =
      533 / 625 := by
  rw [mutualInfo_eq_output_sub_rows, finTwo_entropy]
  have h : (randomSelector.joint (macInputMixture testPrior testConditional testConditional)).snd.pmf 1 =
      1 / 2 := by
    simp only [ProbDist.snd, DMC.joint, macInputMixture, Fintype.sum_prod_type]
    norm_num [testPrior, ProbDist.uniform, testConditional, Fin.sum_univ_two, zero_ne_one_fin2, one_ne_zero_fin2,
      randomSelector_trans, selectorCount]
  rw [h, Known.binaryEntropy_half, Fintype.sum_prod_type]
  simp_rw [selector_row_entropy, Fin.sum_univ_two]
  norm_num [macInputMixture, testPrior, ProbDist.uniform, testConditional, Fin.sum_univ_two, zero_ne_one_fin2, one_ne_zero_fin2]

private def constantOneStep (x : Fin 2) : MACFeedbackStrat 1 (Fin 2) (Fin 2) := fun _ _ => x

private theorem map_testConditional_firstDecision (u : Fin 2) :
    ((testConditional u).map constantOneStep).map firstDecision = testConditional u := by
  rw [Bridge.map_comp_eq, show firstDecision ∘ constantOneStep = id from rfl]
  unfold ProbDist.map
  congr 1
  funext x
  simp only [id_eq]
  rw [Finset.sum_eq_single x]
  · simp [testConditional]
  · intro a _ ha
    simp [ha]
  · simp

/-- At every weight at least (3/5), an explicit one-use strategy law has support
above (635/1000), which exceeds the genie sum bound. -/
theorem selector_large_weight_strategy_line {w : ℝ} (hw : 3 / 5 ≤ w) :
    ∃ (P : ProbDist (Fin 2))
      (P₁ P₂ : Fin 2 → ProbDist (MACFeedbackStrat 1 (Fin 2) (Fin 2))),
      635 / 1000 < weightedInformation w (selectorStrategyPair 1 P P₁ P₂) := by
  let P (u : Fin 2) := (testConditional u).map constantOneStep
  refine ⟨testPrior, P, P, ?_⟩
  simp only [selectorStrategyPair]
  rw [firstPrivate_symbolMaps _ _ _ _ _ strategyChannel_oneStep,
    secondPrivate_symbolMaps _ _ _ _ _ strategyChannel_oneStep,
    jointInformation_symbolMaps _ _ _ _ _ strategyChannel_oneStep]
  dsimp only [P]
  simp_rw [map_testConditional_firstDecision]
  simpa only [Nat.cast_one, div_one, test_private_sum, test_joint_information, weightedInformation]
    using testLine_gt hw

end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  for decl in [``InfoTheory.Solutions.MacWithFeedbackSupport.selector_strategy_score_separation,
      ``InfoTheory.Solutions.MacWithFeedbackSupport.selector_large_weight_strategy_line] do
    for ax in ← collectAxioms decl do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError m!"{decl} depends on non-standard axiom {ax}"
