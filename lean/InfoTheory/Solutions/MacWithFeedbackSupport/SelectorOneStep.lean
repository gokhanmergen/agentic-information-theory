import InfoTheory.Solutions.MacWithFeedbackSupport.MacPrivateInformation
import InfoTheory.Solutions.MacWithFeedbackSupport.SelectorTwoStep
import InfoTheory.Solutions.MacWithFeedbackSupport.SelectorBounds
import InfoTheory.Solutions.MacWithFeedbackSupport.SupportingWeight

open scoped BigOperators

namespace InfoTheory.Solutions.MacWithFeedbackSupport

open Set
open InfoTheory.Bridge (dmcPrecomp dmcRow pmf_le_one)

variable {U : Type*} [Fintype U]

theorem finTwo_pmf_zero (P : ProbDist (Fin 2)) : P.pmf 0 = 1 - P.pmf 1 := by
  have h := P.sum_one
  rw [Fin.sum_univ_two] at h
  linarith

theorem finTwo_entropy (P : ProbDist (Fin 2)) : shannonEntropy P = binaryEntropy (P.pmf 1) := by
  rw [shannonEntropy, Fin.sum_univ_two, finTwo_pmf_zero, binaryEntropy, add_comm]

private theorem selector_output_relabel (a b y : Fin 2) :
    randomSelector.trans (a, b) y = randomSelector.trans (b, a) y := by
  simp only [randomSelector_trans, selectorCount, Nat.add_comm]

private theorem selector_slice_output_pmf (P : ProbDist (Fin 2)) (b : Fin 2) :
    ((dmcPrecomp randomSelector (fun a => (a, b))).joint P).snd.pmf 1 =
      if b = 0 then P.pmf 1 / 2 else (1 + P.pmf 1) / 2 := by
  simp only [ProbDist.snd, DMC.joint, dmcPrecomp, Fin.sum_univ_two, finTwo_pmf_zero,
    randomSelector_trans]
  fin_cases b <;> norm_num [selectorCount] <;> ring

theorem selector_row_entropy (a b : Fin 2) :
    shannonEntropy (dmcRow randomSelector (a, b)) = if a = b then 0 else 1 := by
  rw [finTwo_entropy]
  simp only [dmcRow, randomSelector_trans]
  have h₀ : binaryEntropy 0 = 0 := by norm_num [binaryEntropy, negPLogP, log2]
  have h₁ : binaryEntropy 1 = 0 := by norm_num [binaryEntropy, negPLogP, log2]
  fin_cases a <;> fin_cases b <;>
    norm_num [selectorCount, Known.binaryEntropy_half, h₀, h₁]

/-- Selector information with the other input fixed, for an arbitrary first-input law. -/
theorem selector_slice_information (P : ProbDist (Fin 2)) (b : Fin 2) :
    mutualInfo ((dmcPrecomp randomSelector (fun a => (a, b))).joint P) =
      if b = 0 then binaryEntropy (P.pmf 1 / 2) - P.pmf 1
      else binaryEntropy ((1 - P.pmf 1) / 2) - (1 - P.pmf 1) := by
  rw [mutualInfo_eq_output_sub_rows, finTwo_entropy, selector_slice_output_pmf, Fin.sum_univ_two]
  change binaryEntropy _ - (P.pmf 0 * shannonEntropy (dmcRow randomSelector (0, b)) +
    P.pmf 1 * shannonEntropy (dmcRow randomSelector (1, b))) = _
  rw [selector_row_entropy, selector_row_entropy, finTwo_pmf_zero]
  fin_cases b
  · simp
  · change binaryEntropy ((1 + P.pmf 1) / 2) -
      ((1 - P.pmf 1) * 1 + P.pmf 1 * 0) = _
    simp only [mul_one, mul_zero, add_zero]
    rw [Known.binaryEntropy_symm ((1 + P.pmf 1) / 2),
      show 1 - (1 + P.pmf 1) / 2 = (1 - P.pmf 1) / 2 by ring]
    exact (ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)).symm

private theorem swap_selector_slice (b : Fin 2) :
    dmcPrecomp randomSelector (fun a => (b, a)) =
      dmcPrecomp randomSelector (fun a => (a, b)) := by
  unfold dmcPrecomp
  congr 1
  funext a y
  exact selector_output_relabel b a y

theorem selector_firstPrivate_formula (P : ProbDist U) (P₁ P₂ : U → ProbDist (Fin 2)) :
    firstPrivate randomSelector P P₁ P₂ =
      ∑ u, P.pmf u * privateTerm ((P₁ u).pmf 1) ((P₂ u).pmf 1) := by
  unfold firstPrivate privateTerm
  simp_rw [selector_slice_information, Fin.sum_univ_two]
  simp only [Fin.zero_eta, Fin.isValue, ite_true]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [finTwo_pmf_zero (P₂ u)]
  simp

theorem selector_secondPrivate_formula (P : ProbDist U) (P₁ P₂ : U → ProbDist (Fin 2)) :
    secondPrivate randomSelector P P₁ P₂ =
      ∑ u, P.pmf u * privateTerm ((P₂ u).pmf 1) ((P₁ u).pmf 1) := by
  unfold secondPrivate
  simp_rw [swap_selector_slice]
  exact selector_firstPrivate_formula P P₂ P₁

private theorem selector_mixture_row_entropy (P : ProbDist U) (P₁ P₂ : U → ProbDist (Fin 2)) :
    (∑ x, (macInputMixture P P₁ P₂).pmf x * shannonEntropy (dmcRow randomSelector x)) =
      ∑ u, P.pmf u * (((P₁ u).pmf 1) * (1 - (P₂ u).pmf 1) +
        (1 - (P₁ u).pmf 1) * (P₂ u).pmf 1) := by
  simp only [macInputMixture, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Fintype.sum_prod_type]
  simp_rw [selector_row_entropy, Fin.sum_univ_two]
  rw [finTwo_pmf_zero (P₁ u), finTwo_pmf_zero (P₂ u)]
  simp
  ring

theorem selector_jointInformation_le (P : ProbDist U) (P₁ P₂ : U → ProbDist (Fin 2)) :
    mutualInfo (randomSelector.joint (macInputMixture P P₁ P₂)) ≤
      ∑ u, P.pmf u * (1 - (P₁ u).pmf 1 - (P₂ u).pmf 1 +
        2 * (P₁ u).pmf 1 * (P₂ u).pmf 1) := by
  rw [mutualInfo_eq_output_sub_rows, selector_mixture_row_entropy, finTwo_entropy]
  have h := Known.binaryEntropy_le_one ((randomSelector.joint (macInputMixture P P₁ P₂)).snd.nonneg 1)
    (pmf_le_one _ 1)
  refine (sub_le_sub_right h _).trans_eq ?_
  have heq : (1 : ℝ) = ∑ u, P.pmf u := P.sum_one.symm
  conv_lhs => arg 1; rw [heq]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Uniform pointwise support bounds for product input laws also bound arbitrary auxiliary
mixtures. The output-entropy term is capped by one bit before the average. -/
theorem selector_oneStep_score_le {w C : ℝ} (hw : w ∈ Icc 0 1)
    (hC : ∀ a b, a ∈ Icc 0 1 → b ∈ Icc 0 1 →
      selectorObjective w 0 (1 - w) (1 - w) a b ≤ C)
    (P : ProbDist U) (P₁ P₂ : U → ProbDist (Fin 2)) :
    weightedInformation w (firstPrivate randomSelector P P₁ P₂ + secondPrivate randomSelector P P₁ P₂,
      mutualInfo (randomSelector.joint (macInputMixture P P₁ P₂))) ≤ C := by
  unfold weightedInformation
  simp only [Prod.fst, Prod.snd, selector_firstPrivate_formula, selector_secondPrivate_formula]
  refine (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (selector_jointInformation_le P P₁ P₂) hw.1)).trans ?_
  simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hsum : ∑ u, P.pmf u * C = C := by rw [← Finset.sum_mul, P.sum_one, one_mul]
  rw [← hsum]
  apply Finset.sum_le_sum
  intro u _
  have h := mul_le_mul_of_nonneg_left
    (hC ((P₁ u).pmf 1) ((P₂ u).pmf 1)
      ⟨(P₁ u).nonneg _, pmf_le_one _ _⟩ ⟨(P₂ u).nonneg _, pmf_le_one _ _⟩)
    (P.nonneg u)
  convert h using 1
  unfold selectorObjective
  ring

end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  for decl in [``InfoTheory.Solutions.MacWithFeedbackSupport.selector_slice_information,
      ``InfoTheory.Solutions.MacWithFeedbackSupport.selector_oneStep_score_le] do
    for ax in ← collectAxioms decl do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError m!"{decl} depends on non-standard axiom {ax}"
