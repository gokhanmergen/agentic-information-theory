import InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport.UniformTest

open scoped BigOperators

namespace InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport

/-- Per-observation normalizer for a two-offset rule with alphabet size 2n.
The argument is the observed proportion of occupied symbols. -/
def offsetNormalizer (u v t : ℝ) : ℝ :=
  1 + 2 * ((1-t)*u + t*v)

private theorem offsetNormalizer_pos {u v t : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 < offsetNormalizer u v t := by
  unfold offsetNormalizer
  have h := mul_nonneg (sub_nonneg.mpr ht') hu
  have h' := mul_nonneg ht hv
  linarith

/-- This comparison controls a random normalizer uniformly over both offsets. -/
theorem log_offsetNormalizer_ge {u v w t s : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hs : 0 < s) (hs' : s ≤ 1)
    (ht : s*w ≤ t) (ht' : s*(1-w) ≤ 1-t) :
    Real.log (offsetNormalizer u v w) + Real.log s ≤
      Real.log (offsetNormalizer u v t) := by
  have hwpos := offsetNormalizer_pos hu hv hw hw'
  have h₁ := mul_le_mul_of_nonneg_right ht hv
  have h₂ := mul_le_mul_of_nonneg_right ht' hu
  have hnorm : s * offsetNormalizer u v w ≤ offsetNormalizer u v t := by
    unfold offsetNormalizer
    nlinarith only [h₁, h₂, hs']
  have hlog := Real.log_le_log (mul_pos hs hwpos) hnorm
  rw [Real.log_mul hs.ne' hwpos.ne', add_comm] at hlog
  exact hlog

/-- On the uniform-support test, the logarithmic error from replacing the
normalizer by its value at a deterministic reference is independent of the
offsets. The argument applies to any finite probability law on occupied fractions. -/
theorem expected_log_offsetNormalizer_ge {Ω : Type*} [Fintype Ω]
    (p t : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (hprob : ∑ x, p x = 1)
    {n : ℕ} (hn : 0 < n) {u v w δ : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 1/4 ≤ w) (hw' : w ≤ 1/2)
    (hδ : 0 ≤ δ) (hδ' : δ < 1/4)
    (ht : ∀ x, 1/(2*(n : ℝ)) ≤ t x) (ht' : ∀ x, t x ≤ 1/2) :
    Real.log (offsetNormalizer u v w) + Real.log (1-4*δ) +
      Real.log (1/(2*(n : ℝ))) * (∑ x, if |t x-w| ≤ δ then 0 else p x) ≤
        ∑ x, p x * Real.log (offsetNormalizer u v (t x)) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsmall : 0 < 1/(2*(n : ℝ)) := by positivity
  have hsmall' : 1/(2*(n : ℝ)) ≤ 1/2 := by
    rw [one_div, one_div]
    exact inv_anti₀ (by norm_num) (by linarith)
  have hlog : Real.log (1-4*δ) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  let z := Real.log (offsetNormalizer u v w) + Real.log (1-4*δ)
  have hpoint (x : Ω) : z + (if |t x-w| ≤ δ then 0 else Real.log (1/(2*(n : ℝ)))) ≤
      Real.log (offsetNormalizer u v (t x)) := by
    by_cases hh : |t x-w| ≤ δ
    · rw [ite_eq_left hh, add_zero]
      obtain ⟨h₁, h₂⟩ := abs_le.mp hh
      apply log_offsetNormalizer_ge hu hv (by linarith) (by linarith) (by linarith)
        (by linarith)
      · nlinarith only [h₁, mul_nonneg hδ (show 0 ≤ 4*w-1 by linarith)]
      · nlinarith only [h₂, mul_nonneg hδ (show 0 ≤ 4*(1-w)-1 by linarith)]
    · rw [ite_eq_right hh]
      have hs₁ : (1/(2*(n : ℝ))) * w ≤ t x :=
        (mul_le_of_le_one_right hsmall.le (by linarith)).trans (ht x)
      have hs₂ : (1/(2*(n : ℝ))) * (1-w) ≤ 1-t x :=
        (mul_le_of_le_one_right hsmall.le (by linarith)).trans (by linarith [ht' x])
      have hh := log_offsetNormalizer_ge hu hv (by linarith) (by linarith)
        hsmall (by linarith) hs₁ hs₂
      dsimp [z]
      linarith
  calc
    _ = ∑ x, p x * (z + (if |t x-w| ≤ δ then 0 else Real.log (1/(2*(n : ℝ))))) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.mul_sum, hprob, one_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      split_ifs <;> ring
    _ ≤ _ := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpoint x) (hp x)

/-- Turn a point-mass constraint with a finite-length slack in the count
coefficient into an exact constraint. Inflating the count coefficient and
renormalizing costs only the logarithm of the new normalization. -/
theorem normalize_with_pointMass_slack {U D V w b e : ℝ}
    (hU : 0 ≤ U) (hD : 0 ≤ D) (hV : 0 ≤ V) (he : 0 ≤ e)
    (hnorm : D + 2*((1-w)*U+w*V) = 1) (hpoint : U ≤ b*(D+e*V)) :
    let Z := 1+e*V
    let U' := U/Z
    let D' := (D+e*V)/Z
    let V' := V/Z
    D'+2*((1-w)*U'+w*V') = 1 ∧ U' ≤ b*D' ∧
      (∀ j : ℕ, (j : ℝ)*D+V ≤ Z*((j : ℝ)*D'+V')) ∧ 0 ≤ U' ∧ 0 ≤ D' ∧ 0 ≤ V' := by
  have hZ : 0 < 1+e*V := by positivity
  dsimp only
  refine ⟨?_, ?_, ?_, by positivity, by positivity, by positivity⟩
  · field_simp [hZ.ne']
    linarith only [hnorm]
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hpoint hZ.le
  · intro j
    have hh : 0 ≤ (j : ℝ)*e*V := by positivity
    have h : (1+e*V)*((j : ℝ)*((D+e*V)/(1+e*V)) + V/(1+e*V)) =
        (j : ℝ)*(D+e*V)+V := by field_simp
    rw [h]
    linarith only [hh]

end InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport
