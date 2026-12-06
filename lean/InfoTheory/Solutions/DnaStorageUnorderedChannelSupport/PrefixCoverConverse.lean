import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.PrefixRestriction

/-!
# A common prefix comparison law from an output cover

The reference is the uniform mixture of product laws indexed by the cover.
The same reference applies to every input tuple.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.DnaStorageUnorderedChannel

/-- The product-law mixture indexed by the covering family. -/
noncomputable def uniformProductMixture {I Y : Type*} [Fintype I] [Nonempty I] [Fintype Y]
    (V : I → ProbDist Y) (M : ℕ) : ProbDist (Fin M → Y) where
  pmf y := (∑ i, ∏ j, (V i).pmf (y j)) / (Fintype.card I : ℝ)
  nonneg y := div_nonneg (Finset.sum_nonneg fun i _ =>
    Finset.prod_nonneg fun j _ => (V i).nonneg (y j)) (Nat.cast_nonneg _)
  sum_one := by
    classical
    rw [← Finset.sum_div, Finset.sum_comm]
    have hone (i : I) : (∑ y : Fin M → Y, ∏ j, (V i).pmf (y j)) = 1 := by
      rw [← Fintype.prod_sum (fun (_j : Fin M) y => (V i).pmf y)]
      simp [(V i).sum_one]
    have hI : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [hone, hI]

/-- Each component product law costs at most the size of the cover. -/
theorem product_le_uniformProductMixture {I Y : Type*} [Fintype I] [Nonempty I] [Fintype Y]
    (V : I → ProbDist Y) {M : ℕ} (i : I) (y : Fin M → Y) :
    (∏ j, (V i).pmf (y j)) ≤ (Fintype.card I : ℝ) * (uniformProductMixture V M).pmf y := by
  classical
  have hI : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  change _ ≤ (Fintype.card I : ℝ) * (_ / (Fintype.card I : ℝ))
  rw [mul_comm, div_mul_cancel₀ _ hI]
  exact Finset.single_le_sum (fun i _ => Finset.prod_nonneg fun j _ => (V i).nonneg (y j))
    (Finset.mem_univ i)

/-- Prefix tail bound from a uniform resampling comparison and one covering
component with bounded likelihood ratio and small (ell^1) error. -/
theorem shuffledPrefix_restriction {I Y : Type*} [Fintype I] [Nonempty I] [Fintype Y]
    {M : ℕ} (hM : 0 < M) (W : Fin M → ProbDist Y) (P : ProbDist Y)
    (hP : ∀ y, P.pmf y = (M : ℝ)⁻¹ * ∑ j, (W j).pmf y)
    (V : I → ProbDist Y) (i : I) {T B s ε : ℝ}
    (hT : 0 < T) (hB : 1 ≤ B) (hs : 0 < s) (hV : ∀ y, 0 < (V i).pmf y)
    (hbound : ∀ y, P.pmf y / (V i).pmf y ≤ B)
    (herr : (∑ y, |P.pmf y - (V i).pmf y|) ≤ ε) :
    let Λ (y : Fin M → Y) := (M.factorial : ℝ)⁻¹ *
      ∑ σ : Equiv.Perm (Fin M), ∏ j, (W (σ j)).pmf (y j)
    ∃ G : (Fin M → Y) → ℝ, (∀ y, 0 ≤ G y ∧ G y ≤ Λ y) ∧
      (∀ y, G y ≤ T * (uniformProductMixture V M).pmf y) ∧
      (∑ y, (Λ y - G y)) ≤
        Real.exp M * (Real.exp M * (Fintype.card I : ℝ) / T) ^ s *
          (1 + ((1 + s) * B ^ s) * ε) ^ M := by
  dsimp only
  have hΛ (y : Fin M → Y) :
      0 ≤ (M.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin M), ∏ j, (W (σ j)).pmf (y j) := by
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun σ _ => Finset.prod_nonneg fun j _ => (W (σ j)).nonneg (y j))
  have hdom (y : Fin M → Y) :
      (M.factorial : ℝ)⁻¹ * (∑ σ : Equiv.Perm (Fin M), ∏ j, (W (σ j)).pmf (y j)) ≤
        Real.exp M * ∏ j, P.pmf (y j) := by
    simp_rw [hP]
    exact (permutation_average_le_resampling hM (fun j l => (W l).pmf (y j))
      (fun j l => (W l).nonneg (y j))).trans
      (mul_le_mul_of_nonneg_right (label_resampling_factor_le_exp M)
        (Finset.prod_nonneg fun j _ => mul_nonneg (by positivity)
          (Finset.sum_nonneg fun l _ => (W l).nonneg (y j))))
  have hmoment : (∑ y, P.pmf y * (P.pmf y / (V i).pmf y) ^ s) ≤
      1 + ((1 + s) * B ^ s) * ε := by
    have ht (y : Y) :
        P.pmf y * (P.pmf y / (V i).pmf y) ^ s =
          (V i).pmf y * (P.pmf y / (V i).pmf y) ^ (1 + s) := by
      rw [Real.rpow_add' (div_nonneg (P.nonneg y) (hV y).le) (by linarith : (1 + s : ℝ) ≠ 0),
        Real.rpow_one, ← mul_assoc]
      congr 1
      field_simp [(hV y).ne']
    simp_rw [ht]
    exact renyiMoment_le_of_l1 P (V i) hs hB hV hbound herr
  exact prefix_restriction_of_moment P (V i) (uniformProductMixture V M) _
    (Real.exp_pos _) (by exact_mod_cast Fintype.card_pos) hT hs.le hV
    (fun y => ⟨hΛ y, hdom y⟩) (product_le_uniformProductMixture V i) hmoment

run_cmd do
  for decl in [``uniformProductMixture, ``product_le_uniformProductMixture,
      ``shuffledPrefix_restriction] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.DnaStorageUnorderedChannel
