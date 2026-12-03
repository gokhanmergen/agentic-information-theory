import InfoTheory.PaperProofs.SdpiHypercontractivitySeparationSupport.Taylor

open Asymptotics Filter Set
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.SdpiHypercontractivitySeparation

noncomputable section

/-- Scalar size of the two-term perturbation in one coordinate. -/
def quadraticTilt (u w t : ℝ) : ℝ := t*u + t^2*w

private theorem poly_mul_isBigO {g : ℝ → ℝ} (hg : ContinuousAt g 0) (m : ℕ) :
    (fun x => g x * x^m) =O[𝓝 0] (fun x => x^m) := by
  have h₁ : g =O[𝓝 0] (fun _ => (1 : ℝ)) := isBigO_const_of_tendsto hg (by norm_num)
  simpa only [one_mul] using h₁.mul (isBigO_refl (fun x : ℝ => x^m) _)

private theorem quadraticTilt_cont (a b : ℝ) : ContinuousAt (quadraticTilt a b) 0 := by
  unfold quadraticTilt
  fun_prop

/-- Composition with the two-term perturbation, retaining every Taylor coefficient
through order four. -/
theorem compose_quartic_with_tilt {f : ℝ → ℝ} (c₀ c₁ c₂ c₃ c₄ u w : ℝ)
    (hf : (fun x => f x - quarticPolynomial c₀ c₁ c₂ c₃ c₄ x) =O[𝓝 (0 : ℝ)]
      (fun x => x^5)) :
    (fun t => f (quadraticTilt u w t) - quarticPolynomial c₀ (c₁*u)
      (c₁*w+c₂*u^2) (2*c₂*u*w+c₃*u^3) (c₂*w^2+3*c₃*u^2*w+c₄*u^4) t)
      =O[𝓝 (0 : ℝ)] (fun t => t^5) := by
  have hzero : Tendsto (quadraticTilt u w) (𝓝 0) (𝓝 0) := by
    simpa [quadraticTilt] using (quadraticTilt_cont u w).tendsto
  have ht : quadraticTilt u w =O[𝓝 (0 : ℝ)] (fun t => t) := by
    have h := poly_mul_isBigO (g := fun t => u + t*w) (by fun_prop) 1
    convert h using 1
    · funext t
      simp [quadraticTilt]
      ring
    · simp
  have hcomp := (hf.comp_tendsto hzero).trans (ht.pow 5)
  let q : ℝ → ℝ := fun t =>
    c₃*(3*u*w^2+t*w^3) +
      c₄*(4*u^3*w+6*t*u^2*w^2+4*t^2*u*w^3+t^3*w^4)
  have hpoly := poly_mul_isBigO (g := q) (by dsimp [q]; fun_prop) 5
  convert hcomp.add hpoly using 1
  funext t
  simp only [Function.comp_apply, Pi.add_apply, quarticPolynomial, quadraticTilt, q]
  ring

private theorem log_second_expansion :
    (fun z => Real.log (1+z) - (z-z^2/2)) =O[𝓝 (0 : ℝ)] (fun z => z^3) := by
  have h := poly_mul_isBigO (g := fun z => 1/3 - z/4) (by fun_prop) 3
  have h' := log_fourth_expansion.trans (isLittleO_pow_pow (m := 3) (n := 5) (by decide)).isBigO
  convert h'.add h using 1
  funext z
  simp only [Pi.add_apply, quarticPolynomial]
  ring

/-- Taking the logarithm of a mass-one moment curve with zero linear term.
The subtraction of the square of the second-order term supplies the
normalization term in the hypercontractive coefficient. -/
theorem log_moment_fourth_expansion {g : ℝ → ℝ} (a b c : ℝ)
    (hg : (fun t => g t - quarticPolynomial 1 0 a b c t) =O[𝓝 (0 : ℝ)]
      (fun t => t^5)) :
    (fun t => Real.log (g t) - quarticPolynomial 0 0 a b (c-a^2/2) t)
      =O[𝓝 (0 : ℝ)] (fun t => t^5) := by
  let z : ℝ → ℝ := fun t => g t - 1
  have ha₂ := poly_mul_isBigO (g := fun t => a + t*b + t^2*c) (by fun_prop) 2
  have ha₃ := poly_mul_isBigO (g := fun t => b + t*c) (by fun_prop) 3
  have h₅₂ := hg.trans (isLittleO_pow_pow (m := 2) (n := 5) (by decide)).isBigO
  have h₅₃ := hg.trans (isLittleO_pow_pow (m := 3) (n := 5) (by decide)).isBigO
  have hz₂ : z =O[𝓝 (0 : ℝ)] (fun t => t^2) := by
    convert h₅₂.add ha₂ using 1
    funext t
    simp only [Pi.add_apply, z, quarticPolynomial]
    ring
  have hz₃ : (fun t => z t - a*t^2) =O[𝓝 (0 : ℝ)] (fun t => t^3) := by
    convert h₅₃.add ha₃ using 1
    funext t
    simp only [Pi.add_apply, z, quarticPolynomial]
    ring
  have hconst : (fun t : ℝ => a*t^2) =O[𝓝 0] (fun t => t^2) :=
    (isBigO_refl (fun t : ℝ => t^2) _).const_mul_left a
  have hsquare : (fun t => z t^2 - a^2*t^4) =O[𝓝 (0 : ℝ)] (fun t => t^5) := by
    convert hz₃.mul (hz₂.add hconst) using 1
    · funext t
      ring
    · funext t
      ring
  have hpow : ContinuousAt (fun t : ℝ => t^2) 0 := by fun_prop
  have hpow₀ : Tendsto (fun t : ℝ => t^2) (𝓝 0) (𝓝 0) := by
    change Tendsto (fun t : ℝ => t^2) (𝓝 0) (𝓝 ((0 : ℝ)^2)) at hpow
    norm_num at hpow
    exact hpow
  have ht : Tendsto z (𝓝 (0 : ℝ)) (𝓝 0) := hz₂.trans_tendsto hpow₀
  have hcomp : (fun t => Real.log (1+z t) - (z t-(z t)^2/2)) =O[𝓝 (0 : ℝ)]
      (fun t => t^6) := by
    convert (log_second_expansion.comp_tendsto ht).trans (hz₂.pow 3) using 1
    · funext t
      rfl
    · funext t
      change t^6 = (t^2)^3
      ring
  have hcomp' := hcomp.trans (isLittleO_pow_pow (m := 5) (n := 6) (by decide)).isBigO
  convert (hcomp'.add hg).sub (hsquare.const_mul_left (1/2)) using 1
  funext t
  simp only [Pi.add_apply, Pi.sub_apply, quarticPolynomial, z]
  rw [show 1 + (g t - 1) = g t from by ring]
  ring

/-- A strictly positive fourth coefficient gives strict positivity for
all sufficiently small positive perturbations. -/
theorem eventually_pos_of_fourth_expansion {g : ℝ → ℝ} {C : ℝ} (hC : 0 < C)
    (h : (fun t => g t - C*t^4) =O[𝓝 (0 : ℝ)] (fun t => t^5)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < g t := by
  obtain ⟨M, hM⟩ := isBigO_iff.mp h
  have he : ∀ᶠ t : ℝ in 𝓝 0, M*t < C :=
    ((continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const)
      (by simpa using hC)
  filter_upwards [hM.filter_mono nhdsWithin_le_nhds, he.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t ht hc ht₀
  have ht₀ : 0 < t := ht₀
  simp only [Real.norm_eq_abs, abs_of_pos (pow_pos ht₀ 5)] at ht
  have hgap := mul_lt_mul_of_pos_right hc (pow_pos ht₀ 4)
  have hM' : M*t^5 < C*t^4 := by
    convert hgap using 1 <;> ring
  linarith [neg_le_of_abs_le ht]

end

end InfoTheory.PaperProofs.SdpiHypercontractivitySeparation
