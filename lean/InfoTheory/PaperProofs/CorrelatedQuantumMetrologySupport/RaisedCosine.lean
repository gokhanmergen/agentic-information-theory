import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.Real.Sqrt

/-! Exact finite normalization, overlap, and variance of the raised-cosine
state. Writing j = m+L identifies these weights with the spin weights in
the paper. The added j=0 term vanishes. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

/-- The angle of the raised-cosine Dicke state with width L. -/
def raisedCosineAngle (L : ℕ) : ℝ := Real.pi / (2*L)

/-- The unnormalized coefficients, re-indexed onto j = m+L. -/
def raisedCosineCoefficient (L j : ℕ) : ℝ :=
  Real.sin (raisedCosineAngle L * j)

private theorem raisedCosineAngle_pos (L : ℕ) (hL : 0 < L) : 0 < raisedCosineAngle L := by
  unfold raisedCosineAngle
  positivity

private theorem raisedCosineAngle_mul (L : ℕ) (hL : 0 < L) :
    (2 * (L : ℝ)) * raisedCosineAngle L = Real.pi := by
  unfold raisedCosineAngle
  field_simp

private theorem raisedCosine_doubleAngle_sum (L : ℕ) (hL : 0 < L) (b : ℝ) :
    ∑ j ∈ Finset.range (2*L), Real.cos (2*raisedCosineAngle L*j + b) = 0 := by
  let θ := raisedCosineAngle L
  have hi : 0 < θ := raisedCosineAngle_pos L hL
  have hfull := raisedCosineAngle_mul L hL
  change (2 * (L : ℝ)) * θ = Real.pi at hfull
  have hlt : θ < Real.pi := by
    have hLr : (1:ℝ) ≤ L := by exact_mod_cast hL
    nlinarith [mul_le_mul_of_nonneg_left hLr hi.le]
  have hs := Real.sin_mul_sum_cos (2*L) (2*θ) b
  rw [show 2*θ/2 = θ by ring] at hs
  have hf : ((2*L : ℕ) : ℝ) * (2*θ) / 2 = Real.pi := by
    push_cast
    linarith
  rw [hf, Real.sin_pi, zero_mul] at hs
  exact (mul_eq_zero.mp hs).resolve_left (Real.sin_pos_of_pos_of_lt_pi hi hlt).ne'

/-- The exact sum of squared coefficients is L. Thus normalization of the
amplitudes is division by sqrt L. -/
theorem raisedCosine_sum_sq (L : ℕ) (hL : 0 < L) :
    ∑ j ∈ Finset.range (2*L), (raisedCosineCoefficient L j)^2 = L := by
  have hc := raisedCosine_doubleAngle_sum L hL 0
  simp only [add_zero] at hc
  have hterm (j : ℕ) : (raisedCosineCoefficient L j)^2 =
      (1:ℝ)/2 - Real.cos (2*raisedCosineAngle L*j)/2 := by
    rw [raisedCosineCoefficient, Real.sin_sq_eq_half_sub]
    ring_nf
  simp_rw [hterm, div_eq_mul_inv]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul (s := Finset.range (2*L))
    (f := fun j : ℕ => Real.cos (2*raisedCosineAngle L*j)), hc, zero_mul, sub_zero]
  simp <;> ring

/-- The overlap of neighboring normalized raised-cosine coefficients is
cos π/(2L). The consecutive sum includes a vanishing endpoint term. -/
theorem raisedCosine_neighbor_sum (L : ℕ) (hL : 0 < L) :
    ∑ j ∈ Finset.range (2*L), raisedCosineCoefficient L j * raisedCosineCoefficient L (j+1) =
      (L : ℝ) * Real.cos (raisedCosineAngle L) := by
  let θ := raisedCosineAngle L
  have hterm (j : ℕ) :
      raisedCosineCoefficient L j * raisedCosineCoefficient L (j+1) =
        (Real.cos θ - Real.cos (2*θ*j+θ))/2 := by
    have h₁ : θ * (j : ℝ) - θ * ((j+1 : ℕ) : ℝ) = -θ := by push_cast; ring
    have h₂ : θ * (j : ℝ) + θ * ((j+1 : ℕ) : ℝ) = 2*θ*j+θ := by push_cast; ring
    have h₃ := Real.cos_sub (θ*j) (θ*((j+1 : ℕ) : ℝ))
    have h₄ := Real.cos_add (θ*j) (θ*((j+1 : ℕ) : ℝ))
    rw [h₁, Real.cos_neg] at h₃
    rw [h₂] at h₄
    change Real.sin (θ*j) * Real.sin (θ*((j+1 : ℕ) : ℝ)) = _
    linarith
  simp_rw [hterm, div_eq_mul_inv, sub_mul]
  have hc : ∑ j ∈ Finset.range (2*L), Real.cos (2*θ*j+θ) = 0 :=
    raisedCosine_doubleAngle_sum L hL θ
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul (s := Finset.range (2*L))
    (f := fun j : ℕ => Real.cos (2*θ*j+θ)), hc, zero_mul, sub_zero]
  simp <;> ring

/-- The logical Dicke-index variance of the paper. -/
def raisedCosineVariance (L : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (2*L), ((j : ℝ)-(L : ℝ))^2*(raisedCosineCoefficient L j)^2) / L

/-- The stated strict variance bound for every positive width. -/
theorem raisedCosineVariance_lt (L : ℕ) (hL : 0 < L) :
    raisedCosineVariance L < (L : ℝ)^2 := by
  have hLr : 0 < (L:ℝ) := by exact_mod_cast hL
  unfold raisedCosineVariance
  apply (div_lt_iff₀ hLr).2
  have he : (L:ℝ)^2*(L:ℝ) =
      ∑ j ∈ Finset.range (2*L), (L:ℝ)^2*(raisedCosineCoefficient L j)^2 := by
    rw [← Finset.mul_sum, raisedCosine_sum_sq L hL]
  rw [he]
  apply Finset.sum_lt_sum
  · intro j hj
    have hj' : (j : ℝ) < 2 * (L : ℝ) := by
      exact_mod_cast (Finset.mem_range.1 hj)
    have hn : 0 ≤ (j : ℝ) := by positivity
    have habs : |(j : ℝ)-(L : ℝ)| ≤ L := abs_le.2 ⟨by linarith,by linarith⟩
    rw [← sq_abs ((j:ℝ)-(L:ℝ))]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) habs 2) (sq_nonneg _)
  · refine ⟨L, Finset.mem_range.2 (by omega), ?_⟩
    have hangle : raisedCosineAngle L * L = Real.pi / 2 := by
      linarith [raisedCosineAngle_mul L hL]
    norm_num [raisedCosineCoefficient, hangle]
    positivity

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
