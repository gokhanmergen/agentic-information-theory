import InfoTheory.Core
import Mathlib.Analysis.Real.Sqrt

/-!
# Finite empirical covering for dominated rows

Independent input samples approximate any input mixture of truncated rows in
finite (ell^1). The error bound depends on the common domination factor
rather than the size of the output alphabet.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.DnaStorageUnorderedChannel

private def sampleWeight {X : Type*} [Fintype X] {J : ℕ}
    (P : ProbDist X) (x : Fin J → X) : ℝ :=
  ∏ j, P.pmf (x j)

private theorem sum_sampleWeight {X : Type*} [Fintype X] (P : ProbDist X) (J : ℕ) :
    (∑ x : Fin J → X, sampleWeight P x) = 1 := by
  classical
  unfold sampleWeight
  rw [← Fintype.prod_sum (fun (_ : Fin J) x => P.pmf x)]
  simp [P.sum_one]

private theorem sampleWeight_nonneg {X : Type*} [Fintype X] {J : ℕ}
    (P : ProbDist X) (x : Fin J → X) : 0 ≤ sampleWeight P x :=
  Finset.prod_nonneg fun j _ => P.nonneg (x j)

private theorem sampleWeight_cons {X : Type*} [Fintype X] {J : ℕ}
    (P : ProbDist X) (a : X) (x : Fin J → X) :
    sampleWeight P (Fin.cons (α := fun _ => X) a x) = P.pmf a * sampleWeight P x := by
  simp [sampleWeight, Fin.prod_univ_succ]

private theorem sum_sample_centered {X : Type*} [Fintype X]
    (P : ProbDist X) (f : X → ℝ) (hf : (∑ x, P.pmf x * f x) = 0) (J : ℕ) :
    (∑ x : Fin J → X, sampleWeight P x * (∑ j, f (x j))) = 0 := by
  classical
  induction J with
  | zero => simp
  | succ J ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (J + 1) => X)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, sampleWeight_cons, Fin.sum_univ_succ,
      Fin.cons_zero, Fin.cons_succ, mul_add]
    have hfirst (a : X) :
        (∑ x : Fin J → X, P.pmf a * sampleWeight P x * f a) = P.pmf a * f a := by
      simp_rw [mul_right_comm (P.pmf a) _ (f a)]
      rw [← Finset.mul_sum, sum_sampleWeight, mul_one]
    have hrest (a : X) :
        (∑ x : Fin J → X, P.pmf a * sampleWeight P x * ∑ j, f (x j)) = 0 := by
      simp_rw [mul_assoc (P.pmf a)]
      rw [← Finset.mul_sum, ih, mul_zero]
    have hrow (a : X) : (∑ x : Fin J → X,
        (P.pmf a * sampleWeight P x * f a + P.pmf a * sampleWeight P x * ∑ j, f (x j))) =
        P.pmf a * f a := by
      rw [Finset.sum_add_distrib, hfirst, hrest, add_zero]
    simp only [hrow]
    exact hf

private theorem sum_sample_centered_sq {X : Type*} [Fintype X]
    (P : ProbDist X) (f : X → ℝ) (hf : (∑ x, P.pmf x * f x) = 0) (J : ℕ) :
    (∑ x : Fin J → X, sampleWeight P x * (∑ j, f (x j)) ^ 2) =
      (J : ℝ) * ∑ a, P.pmf a * f a ^ 2 := by
  classical
  induction J with
  | zero => simp
  | succ J ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (J + 1) => X)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, sampleWeight_cons, Fin.sum_univ_succ,
      Fin.cons_zero, Fin.cons_succ]
    have hsplit (a : X) (x : Fin J → X) :
        P.pmf a * sampleWeight P x * (f a + ∑ j, f (x j)) ^ 2 =
          (P.pmf a * f a ^ 2) * sampleWeight P x +
          (2 * P.pmf a * f a) * (sampleWeight P x * ∑ j, f (x j)) +
          P.pmf a * (sampleWeight P x * (∑ j, f (x j)) ^ 2) := by ring
    have hrow (a : X) : (∑ x : Fin J → X,
        P.pmf a * sampleWeight P x * (f a + ∑ j, f (x j)) ^ 2) =
        P.pmf a * f a ^ 2 + P.pmf a * ((J : ℝ) * ∑ z, P.pmf z * f z ^ 2) := by
      simp only [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, sum_sampleWeight,
        sum_sample_centered P f hf J, ih, mul_one, mul_zero, add_zero]
    simp only [hrow, Finset.sum_add_distrib, ← Finset.sum_mul (f := P.pmf), P.sum_one,
      one_mul, Nat.cast_succ]
    ring

private theorem abs_mean_le_sqrt_sq_mean {X : Type*} [Fintype X] (P : ProbDist X)
    (f : X → ℝ) : (∑ x, P.pmf x * |f x|) ≤ Real.sqrt (∑ x, P.pmf x * f x ^ 2) := by
  let w (x : X) := Real.sqrt (P.pmf x)
  have hw (x) : w x ^ 2 = P.pmf x := Real.sq_sqrt (P.nonneg x)
  have ht (x) : w x * (w x * |f x|) = P.pmf x * |f x| := by
    rw [← hw x]
    ring
  have hs (x) : (w x * |f x|) ^ 2 = P.pmf x * f x ^ 2 := by
    rw [mul_pow, hw, sq_abs]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w (fun x => w x * |f x|)
  simp_rw [ht, hw, hs, P.sum_one, one_mul] at h
  exact (Real.le_sqrt (Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg x) (abs_nonneg _))
    (Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg x) (sq_nonneg _))).mpr h

/-- There is an empirical mixture with at most the square-root domination
error. The truncated channel rows need only have mass at most one. -/
theorem exists_empirical_approximation {X Y : Type*} [Fintype X] [Fintype Y]
    (P : ProbDist X) (Q : ProbDist Y) (W : X → Y → ℝ)
    {T : ℝ} (hT : 0 ≤ T) (hW : ∀ x y, 0 ≤ W x y ∧ W x y ≤ T * Q.pmf y)
    (hnorm : ∀ x, (∑ y, W x y) ≤ 1) {J : ℕ} (hJ : 0 < J) :
    ∃ x : Fin J → X,
      (∑ y, |(∑ j, W (x j) y) / (J : ℝ) - ∑ a, P.pmf a * W a y|) ≤
        Real.sqrt (T / J) := by
  classical
  have hJ' : 0 < (J : ℝ) := by exact_mod_cast hJ
  let μ (y : Y) := ∑ a, P.pmf a * W a y
  let f (y : Y) (a : X) := W a y - μ y
  let err (x : Fin J → X) (y : Y) := (∑ j, W (x j) y) / (J : ℝ) - μ y
  let S : ProbDist (Fin J → X) := ⟨sampleWeight P, sampleWeight_nonneg P, sum_sampleWeight P J⟩
  have hf (y) : (∑ a, P.pmf a * f y a) = 0 := by
    simp only [f, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, P.sum_one, one_mul]
    exact sub_self _
  have hμ (y) : 0 ≤ μ y := Finset.sum_nonneg fun a _ => mul_nonneg (P.nonneg a) (hW a y).1
  have hvar (y) : (∑ a, P.pmf a * f y a ^ 2) ≤ T * Q.pmf y * μ y := by
    have hpoint (a : X) :
        P.pmf a * f y a ^ 2 =
          P.pmf a * W a y ^ 2 - 2 * μ y * (P.pmf a * W a y) + P.pmf a * μ y ^ 2 := by
      unfold f
      ring
    simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul (f := P.pmf), P.sum_one, one_mul]
    have hsq : (∑ a, P.pmf a * W a y ^ 2) ≤ T * Q.pmf y * μ y := by
      change _ ≤ T * Q.pmf y * ∑ a, P.pmf a * W a y
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum fun a _ => ?_
      have h := mul_le_mul_of_nonneg_right (hW a y).2
        (mul_nonneg (P.nonneg a) (hW a y).1)
      convert h using 1
      ring
    change _ - 2 * μ y * μ y + μ y ^ 2 ≤ _
    nlinarith [sq_nonneg (μ y)]
  have herr (x : Fin J → X) (y : Y) : err x y = (∑ j, f y (x j)) / (J : ℝ) := by
    simp only [err, f, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hsqerr (y) : (∑ x, S.pmf x * err x y ^ 2) ≤ T * Q.pmf y * μ y / J := by
    simp_rw [herr, div_pow, ← mul_div_assoc]
    rw [← Finset.sum_div]
    change (∑ x : Fin J → X, sampleWeight P x * (∑ j, f y (x j)) ^ 2) / (J : ℝ) ^ 2 ≤ _
    rw [sum_sample_centered_sq P (f y) (hf y)]
    calc
      _ ≤ ((J : ℝ) * (T * Q.pmf y * μ y)) / (J : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hvar y) hJ'.le) (by positivity)
      _ = _ := by field_simp
  have hpoint (y) : (∑ x, S.pmf x * |err x y|) ≤
      Real.sqrt (T / J) * Real.sqrt (Q.pmf y) * Real.sqrt (μ y) := by
    apply (abs_mean_le_sqrt_sq_mean S (fun x => err x y)).trans
    apply (Real.sqrt_le_sqrt (hsqerr y)).trans_eq
    rw [show T * Q.pmf y * μ y / J = (T / J) * Q.pmf y * μ y by ring,
      Real.sqrt_mul (mul_nonneg (div_nonneg hT hJ'.le) (Q.nonneg y)),
      Real.sqrt_mul (div_nonneg hT hJ'.le)]
  have hμsum : (∑ y, μ y) ≤ 1 := by
    unfold μ
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    exact (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hnorm a) (P.nonneg a)).trans_eq
      (by simp [P.sum_one])
  have hcs : (∑ y, Real.sqrt (Q.pmf y) * Real.sqrt (μ y)) ≤ 1 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun y => Real.sqrt (Q.pmf y)) (fun y => Real.sqrt (μ y))
    simp_rw [Real.sq_sqrt (Q.nonneg _), Real.sq_sqrt (hμ _), Q.sum_one, one_mul] at h
    have hnon : 0 ≤ ∑ y, Real.sqrt (Q.pmf y) * Real.sqrt (μ y) :=
      Finset.sum_nonneg fun y _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith [h.trans hμsum]
  have havg : (∑ x, S.pmf x * ∑ y, |err x y|) ≤ Real.sqrt (T / J) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun y _ => hpoint y).trans ?_
    simp_rw [mul_assoc (Real.sqrt (T / J)), ← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg _)).trans_eq (mul_one _)
  by_contra hex
  push Not at hex
  have hp : ∃ x, 0 < S.pmf x := by
    by_contra h
    push Not at h
    have hz : ∀ x, S.pmf x = 0 := fun x => le_antisymm (h x) (S.nonneg x)
    simpa [hz] using S.sum_one
  obtain ⟨x₀, hx₀⟩ := hp
  have hlt : (∑ x, S.pmf x * Real.sqrt (T / J)) < ∑ x, S.pmf x * ∑ y, |err x y| := by
    refine Finset.sum_lt_sum (fun x _ => ?_) ⟨x₀, Finset.mem_univ x₀, ?_⟩
    · exact mul_le_mul_of_nonneg_left (le_of_lt (hex x)) (S.nonneg x)
    · exact mul_lt_mul_of_pos_left (hex x₀) hx₀
  rw [← Finset.sum_mul, S.sum_one, one_mul] at hlt
  exact (not_lt_of_ge havg) hlt

/-- Average deletion rows indexed by an ordered list of samples. -/
noncomputable def empiricalOutput {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {J : ℕ} (hJ : 0 < J) (x : Fin J → X) : ProbDist Y where
  pmf y := (∑ j, W.trans (x j) y) / (J : ℝ)
  nonneg y := div_nonneg (Finset.sum_nonneg fun j _ => W.nonneg (x j) y) (Nat.cast_nonneg _)
  sum_one := by
    rw [← Finset.sum_div, Finset.sum_comm]
    simp_rw [W.sum_one]
    have : (J : ℝ) ≠ 0 := by exact_mod_cast hJ.ne'
    simp [this]

/-- Thickening every member of the empirical family with a fixed full-support
law gives a uniform positive lower bound. -/
def thickenedOutput {Y : Type*} [Fintype Y] (P U : ProbDist Y) {u : ℝ} (hu₀ : 0 ≤ u)
    (hu₁ : u ≤ 1) : ProbDist Y where
  pmf y := (1 - u) * P.pmf y + u * U.pmf y
  nonneg y := add_nonneg (mul_nonneg (sub_nonneg.mpr hu₁) (P.nonneg y))
    (mul_nonneg hu₀ (U.nonneg y))
  sum_one := by simp [Finset.sum_add_distrib, ← Finset.mul_sum, P.sum_one, U.sum_one]

/-- Restoration of the full rows and thickening cost at most (2δ+2u)
in the empirical covering bound. -/
theorem exists_thickened_empirical_cover {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (P : ProbDist X) (Q U : ProbDist Y) (G : X → Y → ℝ)
    {T δ u : ℝ} (hT : 0 ≤ T) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
    (hG : ∀ x y, 0 ≤ G x y ∧ G x y ≤ W.trans x y ∧ G x y ≤ T * Q.pmf y)
    (hδ : ∀ x, (∑ y, (W.trans x y - G x y)) ≤ δ) {J : ℕ} (hJ : 0 < J) :
    ∃ x : Fin J → X,
      (∀ y, u * U.pmf y ≤ (thickenedOutput (empiricalOutput W hJ x) U hu₀ hu₁).pmf y) ∧
      (∑ y, |((W.joint P).snd).pmf y -
        (thickenedOutput (empiricalOutput W hJ x) U hu₀ hu₁).pmf y|) ≤ Real.sqrt (T / J) + 2 * δ + 2 * u := by
  have hmass (x) : (∑ y, G x y) ≤ 1 :=
    (Finset.sum_le_sum fun y _ => (hG x y).2.1).trans_eq (W.sum_one x)
  obtain ⟨x, hx⟩ := exists_empirical_approximation P Q G hT
    (fun x y => ⟨(hG x y).1, (hG x y).2.2⟩) hmass hJ
  let E := empiricalOutput W hJ x
  let V := thickenedOutput E U hu₀ hu₁
  let p := (W.joint P).snd
  let g₁ (y) := ∑ a, P.pmf a * G a y
  let g₂ (y) := (∑ j, G (x j) y) / (J : ℝ)
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have h1 (y) : g₁ y ≤ p.pmf y :=
    Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hG a y).2.1 (P.nonneg a)
  have h2 (y) : g₂ y ≤ E.pmf y := div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun j _ => (hG (x j) y).2.1) hJ'.le
  have hfirst : (∑ y, (p.pmf y - g₁ y)) ≤ δ := by
    change (∑ y, ((∑ a, P.pmf a * W.trans a y) - ∑ a, P.pmf a * G a y)) ≤ δ
    simp only [← Finset.sum_sub_distrib, ← mul_sub]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    exact (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hδ a) (P.nonneg a)).trans_eq
      (by rw [← Finset.sum_mul, P.sum_one, one_mul])
  have hsecond : (∑ y, (E.pmf y - g₂ y)) ≤ δ := by
    change (∑ y, ((∑ j, W.trans (x j) y) / (J : ℝ) - (∑ j, G (x j) y) / (J : ℝ))) ≤ δ
    simp only [← sub_div, ← Finset.sum_sub_distrib]
    rw [← Finset.sum_div, Finset.sum_comm]
    apply (div_le_iff₀ hJ').mpr
    simpa [mul_comm δ] using
      (Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hδ (x j)) :
        (∑ j : Fin J, ∑ y, (W.trans (x j) y - G (x j) y)) ≤ ∑ _j : Fin J, δ)
  have hthird : (∑ y, |E.pmf y - V.pmf y|) ≤ 2 * u := by
    have ht (y : Y) : |E.pmf y - V.pmf y| = u * |E.pmf y - U.pmf y| := by
      have he : E.pmf y - V.pmf y = u * (E.pmf y - U.pmf y) := by
        dsimp [V, thickenedOutput]
        ring
      rw [he, abs_mul, abs_of_nonneg hu₀]
    simp_rw [ht, ← Finset.mul_sum]
    apply (mul_le_mul_of_nonneg_left _ hu₀).trans_eq (mul_comm _ _)
    refine (Finset.sum_le_sum fun y _ => abs_sub_le (E.pmf y) 0 (U.pmf y)).trans_eq ?_
    norm_num [Finset.sum_add_distrib, abs_of_nonneg, E.nonneg, U.nonneg, E.sum_one, U.sum_one]
  have heach (y : Y) : |p.pmf y - V.pmf y| ≤
      (p.pmf y - g₁ y) + |g₂ y - g₁ y| + (E.pmf y - g₂ y) + |E.pmf y - V.pmf y| := by
    have ha := abs_sub_le (p.pmf y) (g₁ y) (V.pmf y)
    have hb := abs_sub_le (g₁ y) (g₂ y) (V.pmf y)
    have hc := abs_sub_le (g₂ y) (E.pmf y) (V.pmf y)
    rw [abs_of_nonneg (sub_nonneg.mpr (h1 y))] at ha
    rw [abs_sub_comm (g₁ y) (g₂ y)] at hb
    rw [abs_sub_comm (g₂ y) (E.pmf y), abs_of_nonneg (sub_nonneg.mpr (h2 y))] at hc
    linarith
  refine ⟨x, fun y => ?_, ?_⟩
  · change _ ≤ (1 - u) * E.pmf y + _
    linarith [mul_nonneg (sub_nonneg.mpr hu₁) (E.nonneg y)]
  · apply (Finset.sum_le_sum fun y _ => heach y).trans
    simp only [Finset.sum_add_distrib]
    change _ + (∑ y, |g₂ y - g₁ y|) + _ + _ ≤ _
    linarith [show (∑ y, |g₂ y - g₁ y|) ≤ _ from hx]

run_cmd do
  for decl in [``exists_empirical_approximation, ``empiricalOutput, ``thickenedOutput,
      ``exists_thickened_empirical_cover] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.DnaStorageUnorderedChannel
