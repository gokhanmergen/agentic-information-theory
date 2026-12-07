import InfoTheory.PaperProofs.EssentialMIFixedReductionSupport.Laplace
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Finset.Max

/-! # Restricting the averaging bound to distinct draws -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.EssentialMIFixedReduction

/-- Probability of an injective ordered sample for the product weights. -/
noncomputable def iidInjectiveMass {ι : Type*} [Fintype ι] (k : ℕ) (w : ι → ℝ) : ℝ := by
  classical
  exact ∑ s ∈ (Finset.univ : Finset (Fin k → ι)).filter Function.Injective, iidWeight w s

/-- Under uniform weights the probability of no collision is the ratio of the
descending factorial to the number of all ordered samples. -/
theorem iidInjectiveMass_uniform {ι : Type*} [Fintype ι] (k : ℕ) :
    iidInjectiveMass k (fun _ : ι => (Fintype.card ι : ℝ)⁻¹) =
      ((Fintype.card ι).descFactorial k : ℝ) / (Fintype.card ι : ℝ) ^ k := by
  classical
  let T := (Finset.univ : Finset (Fin k → ι)).filter Function.Injective
  let e : T ≃ (Fin k ↪ ι) := {
    toFun := fun s => ⟨s.1, (Finset.mem_filter.mp s.2).2⟩
    invFun := fun s => ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.injective⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have hc : T.card = (Fintype.card ι).descFactorial k := by
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_fin]
  change (∑ s ∈ T, iidWeight (fun _ : ι => (Fintype.card ι : ℝ)⁻¹) s) = _
  simp [iidWeight, hc, div_eq_mul_inv, inv_pow, nsmul_eq_mul]

/-- Conditioning on distinctness costs at most the reciprocal of its probability
for any nonnegative loss. -/
theorem exists_injective_le_of_iid_average {ι : Type*} [Fintype ι]
    {k : ℕ} (w : ι → ℝ) (G : (Fin k → ι) → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hG : ∀ s, 0 ≤ G s) (hP : 0 < iidInjectiveMass k w) :
    ∃ s : Fin k → ι, Function.Injective s ∧
      G s ≤ (∑ q, iidWeight w q * G q) / iidInjectiveMass k w := by
  classical
  let T := (Finset.univ : Finset (Fin k → ι)).filter Function.Injective
  have hp : 0 < ∑ t ∈ T, iidWeight w t := hP
  have hT : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hp
    exact (lt_irrefl _ hp)
  obtain ⟨s, hs, hmin⟩ := T.exists_min_image G hT
  refine ⟨s, (Finset.mem_filter.mp hs).2, (le_div_iff₀ hP).mpr ?_⟩
  have hnn (t : Fin k → ι) : 0 ≤ iidWeight w t := Finset.prod_nonneg fun i _ => hw (t i)
  change G s * (∑ t ∈ T, iidWeight w t) ≤ _
  rw [Finset.mul_sum]
  calc
    (∑ t ∈ T, G s * iidWeight w t) ≤ ∑ t ∈ T, iidWeight w t * G t := by
      refine Finset.sum_le_sum fun t ht => ?_
      rw [mul_comm (G s)]
      exact mul_le_mul_of_nonneg_left (hmin t ht) (hnn t)
    _ ≤ ∑ t, iidWeight w t * G t :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun t _ _ => mul_nonneg (hnn t) (hG t))

end InfoTheory.PaperProofs.EssentialMIFixedReduction
