import InfoTheory.Known.Certificates.MinimaxKlLargeAlphabet
import Lean.Util.CollectAxioms

/-!
# Normalized count rules for the frozen minimax KL problem

These lemmas connect scalar loss in nats to the frozen loss in bits.
They isolate the one-symbol expected-risk bound needed for a minimax upper bound.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport

open InfoTheory.Problems.MinimaxKlLargeAlphabet
open InfoTheory.Known.Certificates.MinimaxKlLargeAlphabet (minimaxSet_bddBelow)

/-- Forward Poisson loss in nats, with the action as its value at zero intensity. -/
noncomputable def scalarLoss (intensity action : ℝ) : ℝ :=
  intensity * Real.log (intensity / action) + action - intensity

theorem scalarLoss_nonneg {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    0 ≤ scalarLoss x a := by
  rcases eq_or_lt_of_le hx with hzero | hpos
  · simp [← hzero, scalarLoss, ha.le]
  have hlog := Real.log_le_sub_one_of_pos (div_pos ha hpos)
  have hm := mul_le_mul_of_nonneg_left hlog hpos.le
  rw [Real.log_div ha.ne' hpos.ne'] at hm
  unfold scalarLoss
  rw [Real.log_div hpos.ne' ha.ne']
  have hs : x * (a / x - 1) = a - x := by field_simp
  rw [hs] at hm
  linarith

/-- Form a full-support distribution by normalizing positive weights. -/
noncomputable def normalizedWeights {α : Type*} [Fintype α] [Nonempty α]
    (w : α → ℝ) (hw : ∀ a, 0 < w a) : ProbDist α where
  pmf := fun a => w a / ∑ b, w b
  nonneg := fun a => div_nonneg (hw a).le (Finset.sum_nonneg fun b _ => (hw b).le)
  sum_one := by
    rw [← Finset.sum_div, div_self]
    exact (Finset.sum_pos (fun b _ => hw b) Finset.univ_nonempty).ne'

theorem normalizedWeights_pos {α : Type*} [Fintype α] [Nonempty α]
    (w : α → ℝ) (hw : ∀ a, 0 < w a) (a : α) :
    0 < (normalizedWeights w hw).pmf a :=
  div_pos (hw a) (Finset.sum_pos (fun b _ => hw b) Finset.univ_nonempty)

private theorem logTwo_mul_kl_eq {α : Type*} [Fintype α] (P Q : ProbDist α) :
    Real.log 2 * klDivergence P Q = ∑ a, P.pmf a * Real.log (P.pmf a / Q.pmf a) := by
  rw [klDivergence, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  by_cases hp : P.pmf a ≤ 0
  · simp [le_antisymm hp (P.nonneg a)]
  · rw [ite_eq_right hp, log2]
    field_simp [(Real.log_pos one_lt_two).ne']

/-- Separating the normalization gives the full scalar-loss identity for the frozen KL. -/
theorem logTwo_mul_kl_normalizedWeights {α : Type*} [Fintype α] [Nonempty α]
    (P : ProbDist α) (w : α → ℝ) (hw : ∀ a, 0 < w a) {t : ℝ} (ht : 0 < t) :
    Real.log 2 * klDivergence P (normalizedWeights w hw) =
      (∑ a, scalarLoss (t * P.pmf a) (w a)) / t +
        (Real.log ((∑ a, w a) / t) - ((∑ a, w a) / t - 1)) := by
  have hsum : 0 < ∑ a, w a := Finset.sum_pos (fun a _ => hw a) Finset.univ_nonempty
  have hrsum : ∑ a, t * P.pmf a = t := by rw [← Finset.mul_sum, P.sum_one, mul_one]
  have hscalar :
      (∑ a, scalarLoss (t * P.pmf a) (w a)) / t =
        (∑ a, P.pmf a * Real.log ((t * P.pmf a) / w a)) + (∑ a, w a) / t - 1 := by
    unfold scalarLoss
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hrsum, sub_div, add_div, div_self ht.ne']
    congr 2
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    field_simp
  rw [hscalar, logTwo_mul_kl_eq]
  have hlogsum :
      (∑ a, P.pmf a * Real.log (P.pmf a / (normalizedWeights w hw).pmf a)) =
        (∑ a, P.pmf a * Real.log ((t * P.pmf a) / w a)) + Real.log ((∑ a, w a) / t) := by
    rw [← one_mul (Real.log ((∑ a, w a) / t)), ← P.sum_one, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rcases eq_or_lt_of_le (P.nonneg a) with hzero | hpos
    · simp [← hzero]
    · have harg : P.pmf a / (normalizedWeights w hw).pmf a =
          (t * P.pmf a / w a) * ((∑ b, w b) / t) := by
        change P.pmf a / (w a / (∑ b, w b)) = _
        field_simp
      rw [harg, Real.log_mul (div_pos (mul_pos ht hpos) (hw a)).ne'
        (div_pos hsum ht).ne', mul_add]
  rw [hlogsum]
  ring

/-- The normalized KL risk is bounded by a sum of one-symbol scalar losses. -/
theorem logTwo_mul_kl_normalizedWeights_le {α : Type*} [Fintype α] [Nonempty α]
    (P : ProbDist α) (w : α → ℝ) (hw : ∀ a, 0 < w a) {t : ℝ} (ht : 0 < t) :
    Real.log 2 * klDivergence P (normalizedWeights w hw) ≤
      (∑ a, scalarLoss (t * P.pmf a) (w a)) / t := by
  rw [logTwo_mul_kl_normalizedWeights P w hw ht]
  exact add_le_of_nonpos_right (sub_nonpos.mpr (Real.log_le_sub_one_of_pos
    (div_pos (Finset.sum_pos (fun a _ => hw a) Finset.univ_nonempty) ht)))

/-- A fixed count rule with affine expected scalar risk gives a frozen minimax bound.
The hypothesis uses only the one-symbol marginal risks. -/
theorem minimaxKLRisk_le_of_affine_count_risk {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (f : ℕ → ℝ) (hf : ∀ j, 0 < f j) (intercept slope : ℝ)
    (hscalar : ∀ (P : ProbDist (Fin k)) (a : Fin k),
      (∑ x : Fin n → Fin k, (∏ i : Fin n, P.pmf (x i)) *
        scalarLoss ((n : ℝ) * P.pmf a) (f (countOcc x a))) ≤
          intercept + slope * ((n : ℝ) * P.pmf a)) :
    minimaxKLRisk k n ≤
      ((k : ℝ) * intercept + (n : ℝ) * slope) / ((n : ℝ) * Real.log 2) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  let est (x : Fin n → Fin k) : ProbDist (Fin k) :=
    normalizedWeights (fun a => f (countOcc x a)) (fun a => hf (countOcc x a))
  apply csInf_le (minimaxSet_bddBelow k n hk)
  refine ⟨est, fun x a => normalizedWeights_pos _ _ a, ?_⟩
  intro P
  let weight (x : Fin n → Fin k) := ∏ i : Fin n, P.pmf (x i)
  have hw (x : Fin n → Fin k) : 0 ≤ weight x := Finset.prod_nonneg fun i _ => P.nonneg _
  change (∑ x, weight x * klDivergence P (est x)) ≤ _
  apply (le_div_iff₀ (mul_pos hnr (Real.log_pos one_lt_two))).2
  calc
    (∑ x, weight x * klDivergence P (est x)) * ((n : ℝ) * Real.log 2) =
        ∑ x, weight x * (Real.log 2 * klDivergence P (est x) * (n : ℝ)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by ring
    _ ≤ ∑ x, weight x * (∑ a, scalarLoss ((n : ℝ) * P.pmf a) (f (countOcc x a))) := by
      refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hw x)
      exact (le_div_iff₀ hnr).mp
        (logTwo_mul_kl_normalizedWeights_le P (fun a => f (countOcc x a)) (fun _ => hf _) hnr)
    _ = ∑ a, ∑ x, weight x * scalarLoss ((n : ℝ) * P.pmf a) (f (countOcc x a)) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ ∑ a, (intercept + slope * ((n : ℝ) * P.pmf a)) :=
      Finset.sum_le_sum fun a _ => hscalar P a
    _ = (k : ℝ) * intercept + (n : ℝ) * slope := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, P.sum_one, mul_one]
      simp [nsmul_eq_mul, mul_comm]


end InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport

run_cmd do
  for result in [
      ``InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport.scalarLoss_nonneg,
      ``InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport.normalizedWeights_pos,
      ``InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport.logTwo_mul_kl_normalizedWeights,
      ``InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport.logTwo_mul_kl_normalizedWeights_le,
      ``InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport.minimaxKLRisk_le_of_affine_count_risk] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
