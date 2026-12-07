import InfoTheory.PaperProofs.ShannonUnionProductAntiflagSupport.Capacity
import Mathlib.Topology.Order.IntermediateValue

/-! Existence and optimality of the scalar water-filling cutoff. -/

namespace InfoTheory.PaperProofs.ShannonUnionProductAntiflag

variable {I : Type*} [Fintype I] [Nonempty I]

/-- Raising each floor to the same cutoff gives precisely the target product. -/
theorem exists_water_level (a : I → ℝ) (ha : ∀ i, 1 ≤ a i) {p : ℝ}
    (hp : (∏ i, a i) ≤ p) :
    ∃ t : ℝ, 1 ≤ t ∧ (∏ i, max (a i) t) = p := by
  classical
  let f (t : ℝ) := ∏ i, max (a i) t
  have h₁ : 1 ≤ p := (Finset.one_le_prod₀ fun i _ => ha i).trans hp
  have hc : Continuous f := continuous_finsetProd _ fun _ _ => continuous_const.max continuous_id
  have hleft : f 1 ≤ p := by
    simpa [f, max_eq_left (ha _)] using hp
  let i₀ : I := Classical.choice ‹Nonempty I›
  have hright : p ≤ f p := by
    dsimp [f]
    rw [← Finset.mul_prod_erase _ (fun i => max (a i) p) (Finset.mem_univ i₀)]
    exact (le_max_right (a i₀) p).trans (le_mul_of_one_le_right (by positivity)
      (Finset.one_le_prod₀ fun i _ => (ha i).trans (le_max_left _ _)))
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc h₁ hc.continuousOn ⟨hleft, hright⟩
  exact ⟨t, ht.1, hft⟩

/-- Among vectors above the coordinate floors and with product at least `p`,
a common cutoff minimizes the sum. -/
theorem water_level_minimizes_sum (a x : I → ℝ) (ha : ∀ i, 1 ≤ a i)
    (hx : ∀ i, a i ≤ x i) {p t : ℝ} (ht : 1 ≤ t)
    (htp : (∏ i, max (a i) t) = p) (hp : p ≤ ∏ i, x i) :
    (∑ i, max (a i) t) ≤ ∑ i, x i := by
  classical
  let b (i : I) := max (a i) t
  have hb (i : I) : 0 < b i := zero_lt_one.trans_le ((ha i).trans (le_max_left _ _))
  have hxt (i : I) : 0 < x i := zero_lt_one.trans_le ((ha i).trans (hx i))
  have ht₀ : 0 ≤ t := zero_le_one.trans ht
  have hdiv (i : I) :
      b i * Real.log (x i / b i) ≤ x i - b i := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos (hxt i) (hb i))
    calc
      _ ≤ b i * (x i / b i - 1) := mul_le_mul_of_nonneg_left hlog (hb i).le
      _ = _ := by
        rw [mul_sub, mul_one, mul_div_cancel₀ _ (hb i).ne']
  have htangent (i : I) :
      t * Real.log (x i / b i) ≤ x i - b i := by
    by_cases h : a i ≤ t
    · have he : b i = t := max_eq_right h
      exact he ▸ hdiv i
    · have he : b i = a i := max_eq_left (le_of_not_ge h)
      have hratio : 1 ≤ x i / b i := (one_le_div (hb i)).2 (he ▸ hx i)
      exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.log_nonneg hratio)).trans (hdiv i)
  have hbprod : 0 < ∏ i, b i := Finset.prod_pos fun i _ => hb i
  have hratio : 1 ≤ ∏ i, x i / b i := by
    rw [Finset.prod_div_distrib, one_le_div hbprod]
    exact htp ▸ hp
  have hlogsum : 0 ≤ ∑ i, Real.log (x i / b i) := by
    rw [← Real.log_prod (fun i _ => (div_pos (hxt i) (hb i)).ne')]
    exact Real.log_nonneg hratio
  change (∑ i, b i) ≤ ∑ i, x i
  apply sub_nonneg.mp
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ t * ∑ i, Real.log (x i / b i) := mul_nonneg ht₀ hlogsum
    _ = ∑ i, t * Real.log (x i / b i) := Finset.mul_sum ..
    _ ≤ _ := Finset.sum_le_sum (fun i _ => htangent i)

end InfoTheory.PaperProofs.ShannonUnionProductAntiflag
