import InfoTheory.Bridge
import InfoTheory.Known

/-!
# IVSK.Basic — the homogeneous column functional

`colEnt v = Σₐ negPLogP (v a) − negPLogP (Σₐ v a)` is the unnormalized conditional entropy of
one column. It is positively homogeneous, and `condEntropy P = Σ_b colEnt (P(·, b))`. All
entropy manipulations of the proof (conditioning, reindexing, factorization) reduce to
finite-sum algebra on `colEnt`.
-/

open scoped BigOperators

namespace InfoTheory.Attempts.IVSK

open InfoTheory InfoTheory.Bridge

section ColEnt

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- Unnormalized conditional entropy of a column `v` (homogeneous of degree one). -/
noncomputable def colEnt (v : α → ℝ) : ℝ :=
  ∑ a, negPLogP (v a) - negPLogP (∑ a, v a)

lemma ivsk_negPLogP_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    negPLogP (a * b) = a * negPLogP b + b * negPLogP a := by
  rcases ha.eq_or_lt with rfl | ha'
  · simp [negPLogP]
  rcases hb.eq_or_lt with rfl | hb'
  · simp [negPLogP]
  have hab : 0 < a * b := mul_pos ha' hb'
  simp only [negPLogP, not_le.mpr hab, not_le.mpr ha', not_le.mpr hb', ite_false]
  unfold log2
  rw [Real.log_mul ha'.ne' hb'.ne']
  ring

lemma colEnt_smul {t : ℝ} (ht : 0 ≤ t) (v : α → ℝ) (hv : ∀ a, 0 ≤ v a) :
    colEnt (fun a => t * v a) = t * colEnt v := by
  unfold colEnt
  rw [← Finset.mul_sum, ivsk_negPLogP_mul ht (Finset.sum_nonneg fun a _ => hv a)]
  simp_rw [ivsk_negPLogP_mul ht (hv _)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

lemma colEnt_zero : colEnt (fun _ : α => (0 : ℝ)) = 0 := by
  simp [colEnt, negPLogP]

lemma colEnt_congr {v w : α → ℝ} (h : ∀ a, v a = w a) : colEnt v = colEnt w := by
  rw [show v = w from funext h]

/-- `H(A | B) = Σ_b colEnt (P(·, b))`. -/
theorem ivsk_condEntropy_eq (P : ProbDist (α × β)) :
    condEntropy P = ∑ b, colEnt (fun a => P.pmf (a, b)) := by
  unfold condEntropy shannonEntropy colEnt
  rw [Fintype.sum_prod_type_right, ← Finset.sum_sub_distrib]
  rfl

theorem ivsk_condEntropy_congr {P Q : ProbDist (α × β)} (h : ∀ x, P.pmf x = Q.pmf x) :
    condEntropy P = condEntropy Q := by
  simp only [ivsk_condEntropy_eq, h]

open Classical in
lemma ivsk_map_pmf (f : α → β) (P : ProbDist α) (b : β) :
    (P.map f).pmf b = ∑ a, if f a = b then P.pmf a else 0 := by
  unfold ProbDist.map
  rfl

/-- Pushforwards agree when the underlying laws and maps correspond along an equivalence. -/
lemma ivsk_map_pmf_equiv (e : α ≃ β) (P : ProbDist α) (Q : ProbDist β)
    (hPQ : ∀ a, P.pmf a = Q.pmf (e a)) (f : α → γ) (g : β → γ) (hfg : ∀ a, f a = g (e a))
    (c : γ) : (P.map f).pmf c = (Q.map g).pmf c := by
  classical
  rw [ivsk_map_pmf, ivsk_map_pmf, ← (Equiv.sum_comp e _)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hfg a, hPQ a]

/-- Summing a product of channel transitions over all output words gives `1`. -/
lemma ivsk_sum_prod_trans {S O : Type*} [Fintype S] [Fintype O] {n : ℕ}
    (W : Fin n → DMC S O) (s : Fin n → S) :
    ∑ o : Fin n → O, ∏ i, (W i).trans (s i) (o i) = 1 := by
  classical
  rw [← Fintype.prod_sum]
  simp [DMC.sum_one]

lemma ivsk_sum_ite_eq_mul {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (f : ι → ℝ) (c : ℝ) :
    (∑ i, if p i then f i * c else 0) = (∑ i, if p i then f i else 0) * c := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

end ColEnt

end InfoTheory.Attempts.IVSK
