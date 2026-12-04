import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.ForwardGaussianDisplacement
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Continuous tests along small squared transport displacements

For a uniformly continuous bounded test, the square of its increment
is bounded by an arbitrary small constant plus a multiple of the
quadratic displacement. This permits an L² approximation of the
source score under the forward transport map.
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

variable {d : ℕ}

private abbrev Coordinates (d : ℕ) := Fin d → ℝ

private theorem distance_sq_le_quadratic (x y : Coordinates d) :
    dist x y ^ 2 ≤ squaredError x y := by
  have h₀ : 0 ≤ squaredError x y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [dist_eq_norm]
  have h : ‖x-y‖ ≤ Real.sqrt (squaredError x y) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
    have h' : (x i - y i)^2 ≤ squaredError x y :=
      Finset.single_le_sum (f := fun j => (x j - y j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rw [← Real.sq_sqrt h₀] at h'
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    simpa only [Pi.sub_apply, Real.norm_eq_abs, sq_abs, Real.sq_sqrt h₀] using h'
  simpa only [Real.sq_sqrt h₀] using pow_le_pow_left₀ (norm_nonneg _) h 2

/-- Tests with bounded range and uniform continuity have vanishing
mean-square increments along maps with vanishing quadratic displacement. -/
theorem bounded_uniform_test_transport_tendsto
    (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    (f : Coordinates d → ℝ) (hf : UniformContinuous f) {M : ℝ}
    (hM : 0 ≤ M) (hbound : ∀ x, ‖f x‖ ≤ M)
    (S : ℝ → Coordinates d → Coordinates d)
    (hm : ∀ᶠ t in 𝓝[>] (0 : ℝ), Measurable (S t))
    (hi : ∀ᶠ t in 𝓝[>] (0 : ℝ), Integrable (fun x => squaredError (S t x) x) ξ)
    (hlim : Tendsto (fun t => ∫ x, squaredError (S t x) x ∂ξ) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun t => ∫ x, (f (S t x) - f x)^2 ∂ξ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    exact Eventually.of_forall fun t => hb.trans_le (integral_nonneg fun _ => sq_nonneg _)
  · intro b hb
    obtain ⟨δ, hδ, hδf⟩ := Metric.uniformContinuous_iff.mp hf (Real.sqrt (b/2))
      (Real.sqrt_pos.2 (by positivity))
    let C := (2*M)^2 / δ^2
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have htest (x y : Coordinates d) : (f y - f x)^2 ≤ b/2 + C * squaredError y x := by
      have hq : 0 ≤ squaredError y x := Finset.sum_nonneg fun _ _ => sq_nonneg _
      by_cases h : dist y x < δ
      · have he := pow_le_pow_left₀ (dist_nonneg (x := f y) (y := f x)) (hδf h).le 2
        rw [Real.sq_sqrt (by positivity : 0 ≤ b/2), Real.dist_eq, sq_abs] at he
        exact he.trans (le_add_of_nonneg_right (mul_nonneg hC hq))
      · have haux := add_le_add (hbound y) (hbound x)
        have htwo : M + M = 2*M := by ring
        have hu := pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (haux.trans_eq htwo)) 2
        simp only [Real.norm_eq_abs, sq_abs] at hu
        have hcost : δ^2 ≤ squaredError y x :=
          (pow_le_pow_left₀ hδ.le (le_of_not_gt h) 2).trans (distance_sq_le_quadratic y x)
        have hCB : C * (δ^2) = (2*M)^2 := div_mul_cancel₀ _ (sq_pos_of_pos hδ).ne'
        have hcc := mul_le_mul_of_nonneg_left hcost hC
        rw [hCB] at hcc
        exact hu.trans (hcc.trans (le_add_of_nonneg_left (by positivity)))
    have ht : Tendsto (fun t => C * (∫ x, squaredError (S t x) x ∂ξ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using hlim.const_mul C
    have hlt := (tendsto_order.1 ht).2 (b/2) (by positivity)
    filter_upwards [hm, hi, hlt] with t htm hti hlt
    have ha : MemLp (fun x => f (S t x)) 2 ξ := MemLp.of_bound
      (hf.continuous.measurable.comp htm).aestronglyMeasurable M (ae_of_all _ fun x => hbound (S t x))
    have hb' : MemLp f 2 ξ := MemLp.of_bound hf.continuous.aestronglyMeasurable M (ae_of_all _ hbound)
    have hs : Integrable (fun x => (f (S t x) - f x)^2) ξ := (ha.sub hb').integrable_sq
    have h := integral_mono hs ((integrable_const (b/2)).add (hti.const_mul C)) (fun x => htest x (S t x))
    change _ ≤ ∫ x, b/2 + C * squaredError (S t x) x ∂ξ at h
    rw [integral_add (integrable_const _) (hti.const_mul C), integral_const_mul] at h
    simp only [integral_const, show ξ.real Set.univ = 1 by simp, one_smul] at h
    linarith only [h, hlt]

end
end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
