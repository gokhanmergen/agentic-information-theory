import InfoTheory.Core
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Fintype.Perm

/-!
# Finite likelihood estimates for the shuffled prefix

A pointwise lower bound on the reference mass turns a small absolute error
into a bound on the Rényi moment. The distinct-label comparison uses the
factorial term from the exponential series.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.DnaStorageUnorderedChannel

/-- Uniform Rényi moment bound from a positive reference and an absolute-error bound. -/
theorem renyiMoment_le_of_l1 {Y : Type*} [Fintype Y] (P V : ProbDist Y)
    {s T e : ℝ} (hs : 0 < s) (hT : 1 ≤ T)
    (hV : ∀ y, 0 < V.pmf y) (hratio : ∀ y, P.pmf y / V.pmf y ≤ T)
    (hl1 : (∑ y, |P.pmf y - V.pmf y|) ≤ e) :
    (∑ y, V.pmf y * (P.pmf y / V.pmf y) ^ (1 + s)) ≤
      1 + ((1 + s) * T ^ s) * e := by
  let F : ℝ → ℝ := fun x => x ^ (1 + s)
  let D : ℝ := (1 + s) * T ^ s
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hlip {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) T) :
      |F x - F 1| ≤ D * |x - 1| := by
    have hdiff : ∀ z ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ F z :=
      fun z _ => (Real.hasDerivAt_rpow_const (x := z) (p := 1 + s) (Or.inr (by linarith))).differentiableAt
    have hbound : ∀ z ∈ Set.Icc (0 : ℝ) T, ‖deriv F z‖ ≤ D := by
      intro z hz
      rw [show deriv F z = (1 + s) * z ^ s by
        dsimp [F]
        rw [Real.deriv_rpow_const, show 1 + s - 1 = s by ring]]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hz.1 _))]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hz.1 hz.2 hs.le) (by linarith)
    simpa only [Real.norm_eq_abs] using
      (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_deriv_le hdiff hbound
        (show (1 : ℝ) ∈ Set.Icc 0 T from ⟨zero_le_one, hT⟩) hx
  have hterm (y : Y) :
      V.pmf y * (P.pmf y / V.pmf y) ^ (1 + s) ≤
        V.pmf y + D * |P.pmf y - V.pmf y| := by
    have hz : P.pmf y / V.pmf y ∈ Set.Icc 0 T :=
      ⟨div_nonneg (P.nonneg y) (hV y).le, hratio y⟩
    have h := (le_abs_self _).trans (hlip hz)
    simp only [F, Real.one_rpow] at h
    have h' := mul_le_mul_of_nonneg_left h (V.nonneg y)
    have hsub : P.pmf y / V.pmf y - 1 = (P.pmf y - V.pmf y) / V.pmf y := by
      rw [sub_div, div_self (ne_of_gt (hV y))]
    rw [hsub, abs_div, abs_of_pos (hV y)] at h'
    have hcancel : V.pmf y * (D * (|P.pmf y - V.pmf y| / V.pmf y)) =
        D * |P.pmf y - V.pmf y| := by
      field_simp [ne_of_gt (hV y)]
    rw [hcancel, mul_sub, mul_one] at h'
    linarith
  calc
    _ ≤ ∑ y, (V.pmf y + D * |P.pmf y - V.pmf y|) :=
      Finset.sum_le_sum fun y _ => hterm y
    _ = 1 + D * ∑ y, |P.pmf y - V.pmf y| := by
      rw [Finset.sum_add_distrib, V.sum_one, Finset.mul_sum]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hl1 hD) 1

/-- The penalty for conditioning independent uniform position labels to be distinct. -/
theorem label_resampling_factor_le_exp (M : ℕ) :
    (M : ℝ) ^ M / (M.factorial : ℝ) ≤ Real.exp M := by
  refine (Finset.single_le_sum (s := Finset.range (M + 1))
    (f := fun j => (M : ℝ) ^ j / (j.factorial : ℝ)) (fun _ _ => by positivity)
    (Finset.mem_range.mpr (Nat.lt_succ_self M))).trans ?_
  exact Real.sum_le_exp_of_nonneg (Nat.cast_nonneg M) (M + 1)

/-- Averaging over permutations is dominated by independent resampling of
the position labels, even when the input words or traces repeat. -/
theorem permutation_average_le_resampling {M : ℕ} (hM : 0 < M)
    (w : Fin M → Fin M → ℝ) (hw : ∀ i j, 0 ≤ w i j) :
    ((M.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin M), ∏ j, w j (σ j)) ≤
      ((M : ℝ) ^ M / (M.factorial : ℝ)) *
        ∏ j : Fin M, ((M : ℝ)⁻¹ * ∑ i : Fin M, w j i) := by
  classical
  let e : Equiv.Perm (Fin M) ↪ (Fin M → Fin M) :=
    ⟨fun σ j => σ j, fun _ _ h => Equiv.ext (congrFun h)⟩
  have hsum : (∑ σ : Equiv.Perm (Fin M), ∏ j, w j (σ j)) ≤
      ∑ a : Fin M → Fin M, ∏ j, w j (a j) := by
    calc
      _ = ∑ a ∈ (Finset.univ : Finset (Equiv.Perm (Fin M))).map e, ∏ j, w j (a j) := by
        rw [Finset.sum_map]
        rfl
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ =>
        Finset.prod_nonneg fun j _ => hw j (a j)
  have hfac : 0 < (M.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos M
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  calc
    _ ≤ (M.factorial : ℝ)⁻¹ * ∑ a : Fin M → Fin M, ∏ j, w j (a j) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hfac.le)
    _ = _ := by
      rw [← Fintype.prod_sum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        inv_pow]
      field_simp

run_cmd do
  for decl in [``renyiMoment_le_of_l1, ``label_resampling_factor_le_exp,
      ``permutation_average_le_resampling] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.DnaStorageUnorderedChannel
