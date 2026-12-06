import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.PoissonTilt
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! The ordered coding law obtained by conditioning independent geometric counts. -/

namespace InfoTheory.PaperProofs.RenewalCtwRedundancy

open scoped BigOperators ENNReal

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The histogram of a word of length `n`, with the count of each symbol bounded by `n`. -/
def histogram {n : ℕ} (z : Fin n → α) (a : α) : Fin (n + 1) :=
  ⟨(Finset.univ.filter fun i => z i = a).card,
    Nat.lt_succ_of_le (by simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _)⟩

theorem histogram_sum {n : ℕ} (z : Fin n → α) :
    ∑ a : α, (histogram z a : ℕ) = n := by
  simp only [histogram]
  rw [← Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
    (f := z) (fun _ _ => Finset.mem_univ _)]
  simp

theorem histogram_prod {R : Type*} [CommMonoid R] {n : ℕ} (z : Fin n → α) (q : α → R) :
    (∏ a : α, q a ^ (histogram z a : ℕ)) = ∏ i, q (z i) := by
  simp only [histogram, ← Finset.prod_const]
  exact Finset.prod_fiberwise' _ z q

private noncomputable def histogramFinsupp {n : ℕ} (k : α → Fin (n + 1)) : α →₀ ℕ :=
  Finsupp.indicator Finset.univ (fun a _ => (k a : ℕ))

@[simp] private theorem histogramFinsupp_apply {n : ℕ} (k : α → Fin (n + 1)) (a : α) :
    histogramFinsupp k a = (k a : ℕ) := by simp [histogramFinsupp]

/-- The fiber size is the exact multinomial coefficient. -/
theorem histogram_fiber_card {n : ℕ} (k : α → Fin (n + 1))
    (hk : ∑ a : α, (k a : ℕ) = n) :
    (Finset.univ.filter fun z : Fin n → α => histogram z = k).card =
      Nat.multinomial Finset.univ (fun a => (k a : ℕ)) := by
  classical
  let X := (MvPolynomial.X : α → MvPolynomial α ℕ)
  let d := histogramFinsupp k
  have hs : d.sum (fun _ m => m) = n := by
    rw [Finsupp.sum_of_support_subset d (Finset.subset_univ _) _ (by simp)]
    simpa only [d, histogramFinsupp_apply] using hk
  have hmulti : d.multinomial = Nat.multinomial Finset.univ (fun a => (k a : ℕ)) := by
    rw [← Finsupp.multinomial_of_support_subset (Finset.subset_univ d.support)]
    exact Nat.multinomial_congr fun a _ => histogramFinsupp_apply k a
  have he := MvPolynomial.coeff_sum_X_pow_of_fintype (R := ℕ) d n
  change ((∑ a, X a) ^ n).coeff d = _ at he
  simp only [if_pos hs, hmulti, Nat.cast_id] at he
  rw [← he, Finset.sum_pow', MvPolynomial.coeff_sum]
  have hf (z : Fin n → α) :
      (∏ i, X (z i)).coeff d = if histogram z = k then 1 else 0 := by
    rw [← histogram_prod z X]
    change (∏ a, (MvPolynomial.X a : MvPolynomial α ℕ) ^ (histogram z a : ℕ)).coeff d = _
    rw [MvPolynomial.coeff_prod_X_pow]
    congr 1
    apply propext

    change histogramFinsupp k = histogramFinsupp (histogram z) ↔ histogram z = k
    constructor
    · intro h
      funext a
      exact Fin.ext (by simpa using (DFunLike.congr_fun h a).symm)
    · intro h
      rw [h]
  simp [hf]

/-- Geometric count mass divided by the multiplicity of its count class. -/
noncomputable def orderedCountWeight {n : ℕ} (tilt : α → ℝ) (z : Fin n → α) : ℝ :=
  (∏ a, geometricMass (tilt a) (histogram z a)) /
    (Nat.multinomial Finset.univ (fun a => (histogram z a : ℕ)) : ℝ)

private theorem geometricMass_pos {tilt : ℝ} (ht : 1 < tilt) (k : ℕ) :
    0 < geometricMass tilt k :=
  mul_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ ht))
    (pow_pos (inv_pos.mpr (zero_lt_one.trans ht)) _)

theorem orderedCountWeight_pos {n : ℕ} {tilt : α → ℝ} (ht : ∀ a, 1 < tilt a)
    (z : Fin n → α) : 0 < orderedCountWeight tilt z := by
  unfold orderedCountWeight
  exact div_pos (Finset.prod_pos fun a _ => geometricMass_pos (ht a) _)
    (by exact_mod_cast Nat.multinomial_pos _ _)

private theorem geometricMass_partial_sum {t : ℝ} (ht : 1 < t) (n : ℕ) :
    ∑ k : Fin (n + 1), geometricMass t k ≤ 1 := by
  have ht0 : 0 < t⁻¹ := inv_pos.mpr (zero_lt_one.trans ht)
  have ht1 : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht
  rw [Fin.sum_univ_eq_sum_range]
  unfold geometricMass
  rw [← Finset.mul_sum, geom_sum_eq (ne_of_lt ht1)]
  have he : (1 - t⁻¹) * ((t⁻¹ ^ (n + 1) - 1) / (t⁻¹ - 1)) = 1 - t⁻¹ ^ (n + 1) := by
    rw [show 1 - t⁻¹ = -(t⁻¹ - 1) by ring, neg_mul, mul_comm (t⁻¹ - 1),
      div_mul_cancel₀ _ (ne_of_lt (sub_neg.mpr ht1))]
    ring
  rw [he]
  exact sub_le_self _ (pow_nonneg ht0.le _)

/-- The count construction is a subprobability before conditioning on the total. -/
theorem orderedCountWeight_sum_le_one {n : ℕ} {tilt : α → ℝ} (ht : ∀ a, 1 < tilt a) :
    ∑ z : Fin n → α, orderedCountWeight tilt z ≤ 1 := by
  classical
  let g (k : α → Fin (n + 1)) := ∏ a, geometricMass (tilt a) (k a)
  have hf (k : α → Fin (n + 1)) :
      (∑ z : Fin n → α with histogram z = k, orderedCountWeight tilt z) ≤ g k := by
    by_cases hk : ∑ a : α, (k a : ℕ) = n
    · have hh : (∑ z : Fin n → α with histogram z = k, orderedCountWeight tilt z) =
          ∑ _z : Fin n → α with histogram _z = k,
            g k / (Nat.multinomial Finset.univ (fun a => (k a : ℕ)) : ℝ) := by
        apply Finset.sum_congr rfl
        intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        simp [orderedCountWeight, hz, g]
      rw [hh, Finset.sum_const, nsmul_eq_mul, histogram_fiber_card k hk]
      have hm : (Nat.multinomial Finset.univ (fun a => (k a : ℕ)) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.multinomial_pos _ _).ne'
      exact (mul_div_cancel₀ _ hm).le
    · have he : (Finset.univ.filter fun z : Fin n → α => histogram z = k) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro z _ hz
        exact hk (hz ▸ histogram_sum z)
      rw [he, Finset.sum_empty]
      exact Finset.prod_nonneg fun a _ => (geometricMass_pos (ht a) _).le
  calc
    _ = ∑ k : α → Fin (n + 1), ∑ z : Fin n → α with histogram z = k,
        orderedCountWeight tilt z := (Finset.sum_fiberwise _ histogram _).symm
    _ ≤ ∑ k : α → Fin (n + 1), g k := Finset.sum_le_sum (fun k _ => hf k)
    _ = ∏ a : α, ∑ k : Fin (n + 1), geometricMass (tilt a) k := by
      exact (Fintype.prod_sum (fun a (k : Fin (n + 1)) => geometricMass (tilt a) k)).symm
    _ ≤ 1 := Finset.prod_le_one₀ (fun a _ => Finset.sum_nonneg fun k _ =>
      (geometricMass_pos (ht a) _).le) (fun a _ => geometricMass_partial_sum (ht a) n)

/-- Normalize the ordered geometric count weights, equivalently conditioning on total `n`. -/
noncomputable def orderedCountLaw [Nonempty α] (n : ℕ) (tilt : α → ℝ)
    (ht : ∀ a, 1 < tilt a) : PMF (Fin n → α) :=
  PMF.normalize (fun z => ENNReal.ofReal (orderedCountWeight tilt z)) (by
    let z : Fin n → α := fun _ => Classical.choice inferInstance
    have hz := ENNReal.ofReal_pos.mpr (orderedCountWeight_pos ht z)
    exact ne_of_gt (hz.trans_le (le_tsum
      (fun y : Fin n → α => ENNReal.ofReal (orderedCountWeight tilt y)) z))) (by
    rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg
      (fun z _ => (orderedCountWeight_pos ht z).le)]
    exact ENNReal.ofReal_ne_top)

theorem orderedCountWeight_le_law [Nonempty α] {n : ℕ} {tilt : α → ℝ}
    (ht : ∀ a, 1 < tilt a) (z : Fin n → α) :
    ENNReal.ofReal (orderedCountWeight tilt z) ≤ orderedCountLaw n tilt ht z := by
  rw [orderedCountLaw, PMF.normalize_apply]
  apply le_mul_of_one_le_right'
  apply ENNReal.one_le_inv.mpr
  rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg
    (fun y _ => (orderedCountWeight_pos ht y).le), ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (orderedCountWeight_sum_le_one (n := n) ht)

end InfoTheory.PaperProofs.RenewalCtwRedundancy
