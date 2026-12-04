import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SqueezedSpinMoments
import Mathlib.Topology.Algebra.Monoid

/-! Scalar limits of the normalized Dicke transitions. These are the
coefficients obtained after dividing the collective X mean by K/2. -/

open Filter
open scoped Topology BigOperators

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

/-- The neighboring Dicke transition after division by half the number
of memory qubits. -/
def normalizedDickeTransition (K : ℕ) (z : ℝ) : ℝ :=
  Real.sqrt ((1-2*z/K)*(1+2*(z+1)/K))

/-- Rescaling the exact squared spin ladder yields the normalized
transition, including at the edges of the ladder. -/
theorem normalizedDickeTransition_eq (K : ℕ) (hK : 0 < K) (z : ℝ) :
    (K:ℝ)/2 * normalizedDickeTransition K z = Real.sqrt (((K:ℝ)/2-z)*((K:ℝ)/2+z+1)) := by
  have hp : (0:ℝ) < K := by exact_mod_cast hK
  have he : ((K:ℝ)/2-z)*((K:ℝ)/2+z+1) =
      ((K:ℝ)/2)^2*((1-2*z/K)*(1+2*(z+1)/K)) := by
    field_simp
    ring
  rw [he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity),normalizedDickeTransition]

/-- At each fixed Dicke displacement the normalized transition tends to
one as the number of memory slots grows. -/
theorem normalizedDickeTransition_tendsto (z : ℝ) :
    Tendsto (fun K : ℕ => normalizedDickeTransition K z) atTop (𝓝 1) := by
  have hi : Tendsto (fun K : ℕ => (K:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hc : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hleft : Tendsto (fun K : ℕ => 1-2*z/K) atTop (𝓝 1) := by
    simpa only [mul_zero,sub_zero,div_eq_mul_inv] using hc.sub (hi.const_mul (2*z))
  have hright : Tendsto (fun K : ℕ => 1+2*(z+1)/K) atTop (𝓝 1) := by
    simpa only [mul_zero,add_zero,div_eq_mul_inv] using hc.add (hi.const_mul (2*(z+1)))
  have hh := (hleft.mul hright : Tendsto _ atTop (𝓝 ((1:ℝ)*1)))
  simpa only [normalizedDickeTransition, Function.comp_def, mul_one,Real.sqrt_one] using
    (Real.continuous_sqrt.continuousAt.tendsto.comp hh)

/-- The exact finite weighted neighboring transition in the Dicke
lower-bound argument. -/
def raisedCosineDickeMean (K L : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (2*L), raisedCosineCoefficient L j * raisedCosineCoefficient L (j+1) *
    normalizedDickeTransition K ((j:ℝ)-(L:ℝ))) / L

/-- Weighted neighboring transitions have the exact raised-cosine
limit for each fixed positive width. -/
theorem raisedCosineDickeMean_tendsto (L : ℕ) (hL : 0 < L) :
    Tendsto (fun K : ℕ => raisedCosineDickeMean K L) atTop (𝓝 (Real.cos (raisedCosineAngle L))) := by
  have hterm (j : ℕ) :
      Tendsto (fun K => raisedCosineCoefficient L j * raisedCosineCoefficient L (j+1) *
        normalizedDickeTransition K ((j:ℝ)-(L:ℝ))) atTop
        (𝓝 (raisedCosineCoefficient L j * raisedCosineCoefficient L (j+1))) := by
    simpa only [mul_one] using (normalizedDickeTransition_tendsto ((j:ℝ)-(L:ℝ))).const_mul
      (raisedCosineCoefficient L j * raisedCosineCoefficient L (j+1))
  have h := (tendsto_finsetSum (Finset.range (2*L)) (fun j _ => hterm j)).div_const (L:ℝ)
  rw [raisedCosine_neighbor_sum L hL] at h
  have hL' : (L:ℝ) ≠ 0 := by positivity
  simpa only [raisedCosineDickeMean,mul_div_cancel_left₀ _ hL'] using h

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
