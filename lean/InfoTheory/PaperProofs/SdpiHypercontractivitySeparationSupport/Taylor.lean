import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Asymptotics.Ring
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Ring

/-! Local Taylor estimates used for both fourth-order perturbations. The
remainders hold on an ordinary two-sided neighbourhood of zero for fixed
coefficients. -/

open Asymptotics Filter Set
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.SdpiHypercontractivitySeparation

noncomputable section

/-- A fourth-order polynomial written with its coefficients in ascending order. -/
def quarticPolynomial (c₀ c₁ c₂ c₃ c₄ x : ℝ) : ℝ :=
  c₀ + c₁ * x + c₂ * x^2 + c₃ * x^3 + c₄ * x^4

private theorem falling_deriv (r : ℝ) (n : ℕ) :
    ∀ x ∈ Ioi (-1 : ℝ), iteratedDeriv n (fun z : ℝ => (1 + z) ^ r) x =
      (∏ k ∈ Finset.range n, (r - (k : ℝ))) * (1 + x) ^ (r - n) := by
  induction n with
  | zero =>
    intro x hx
    simp
  | succ n ih =>
    intro x hx
    have hnear : ∀ᶠ y : ℝ in 𝓝 x, y ∈ Ioi (-1 : ℝ) := isOpen_Ioi.mem_nhds hx
    have he : iteratedDeriv n (fun z : ℝ => (1 + z) ^ r) =ᶠ[𝓝 x]
        fun z => (∏ k ∈ Finset.range n, (r - (k : ℝ))) * (1 + z) ^ (r - n) :=
      hnear.mono ih
    have hx' : 1 + x ≠ 0 := by
      have : -1 < x := hx
      linarith
    have hlin : HasDerivAt (fun z : ℝ => 1 + z) 1 x := (hasDerivAt_id x).const_add 1
    have hd := (hlin.rpow_const (p := r - n) (Or.inl hx')).const_mul
      (∏ k ∈ Finset.range n, (r - (k : ℝ)))
    rw [iteratedDeriv_succ, he.deriv_eq, hd.deriv, Finset.prod_range_succ]
    simp only [Nat.cast_succ, one_mul, mul_assoc]
    rw [show r - (n + 1 : ℝ) = r - n - 1 by ring]

/-- A fifth-order Taylor remainder from local smoothness, using the
fifth-order little-o plus the fifth monomial. -/
private theorem taylor4_bigO {f : ℝ → ℝ} (hf : ContDiffOn ℝ 5 f (Ioi (-1))) :
    (fun x => f x - taylorWithinEval f 4 (Ioi (-1)) 0 x) =O[𝓝 (0 : ℝ)]
      (fun x => x^5) := by
  have h0 : (0 : ℝ) ∈ Ioi (-1) := by norm_num
  have h₅ := taylor_isLittleO (n := 5) (convex_Ioi (-1 : ℝ)) h0 hf
  rw [nhdsWithin_eq_nhds.2 (isOpen_Ioi.mem_nhds h0)] at h₅
  have h₅' : (fun x => f x - taylorWithinEval f 5 (Ioi (-1)) 0 x) =O[𝓝 (0 : ℝ)]
      (fun x => x^5) := by simpa using h₅.isBigO
  let c : ℝ := iteratedDerivWithin 5 f (Ioi (-1)) 0 / 120
  have hmono : (fun x : ℝ => c * x^5) =O[𝓝 (0 : ℝ)] (fun x => x^5) :=
    (isBigO_refl (fun x : ℝ => x^5) _).const_mul_left c
  convert h₅'.add hmono using 1
  ext x
  rw [show (5 : ℕ) = 4+1 from rfl, taylorWithinEval_succ]
  norm_num [c, smul_eq_mul]
  ring

/-- The four real binomial coefficients, including the two signs relevant
to the neighbourhood of the constant likelihood. -/
theorem rpow_fourth_expansion (r : ℝ) :
    (fun x => (1 + x) ^ r - quarticPolynomial 1 r (r*(r-1)/2)
      (r*(r-1)*(r-2)/6) (r*(r-1)*(r-2)*(r-3)/24) x) =O[𝓝 (0 : ℝ)]
      (fun x => x^5) := by
  let f : ℝ → ℝ := fun x => (1 + x) ^ r
  have hf : ContDiffOn ℝ 5 f (Ioi (-1)) := by
    apply ContDiffOn.rpow_const_of_ne
    · fun_prop
    · intro x hx
      have : -1 < x := hx
      linarith
  have hd (n : ℕ) : iteratedDerivWithin n f (Ioi (-1)) 0 =
      ∏ k ∈ Finset.range n, (r - (k : ℝ)) := by
    rw [iteratedDerivWithin_of_isOpen isOpen_Ioi (by norm_num : (0 : ℝ) ∈ Ioi (-1))]
    simpa [f] using falling_deriv r n 0 (by norm_num : (0 : ℝ) ∈ Ioi (-1))
  have ht (x : ℝ) : taylorWithinEval f 4 (Ioi (-1)) 0 x =
      quarticPolynomial 1 r (r*(r-1)/2) (r*(r-1)*(r-2)/6)
        (r*(r-1)*(r-2)*(r-3)/24) x := by
    norm_num [taylorWithinEval_succ, hd, f, quarticPolynomial, Finset.prod_range_succ,
      smul_eq_mul]
    ring
  simpa only [f, ht] using taylor4_bigO hf

/-- The logarithm expansion at unit mass with a two-sided fifth-order error. -/
theorem log_fourth_expansion :
    (fun x => Real.log (1+x) - quarticPolynomial 0 1 (-(1/2)) (1/3) (-(1/4)) x)
      =O[𝓝 (0 : ℝ)] (fun x => x^5) := by
  refine isBigO_iff.mpr ⟨2, ?_⟩
  have hnear : ∀ᶠ x : ℝ in 𝓝 0, |x| < 1/2 := by
    have hb : ∀ᶠ x : ℝ in 𝓝 0, x ∈ Metric.ball (0 : ℝ) (1/2) :=
      Metric.ball_mem_nhds (0 : ℝ) (show 0 < (1/2 : ℝ) by norm_num)
    exact hb.mono fun x hx => by simpa [Metric.mem_ball, Real.dist_eq] using hx
  filter_upwards [hnear] with x hx
  have h := Real.abs_log_sub_add_sum_range_le (x := -x)
    (by rw [abs_neg]; linarith) 4
  have he : (∑ i ∈ Finset.range 4, (-x) ^ (i + 1) / (i + 1)) + Real.log (1 - -x) =
      Real.log (1+x) - quarticPolynomial 0 1 (-(1/2)) (1/3) (-(1/4)) x := by
    norm_num [Finset.sum_range_succ, quarticPolynomial]
    ring
  rw [he, abs_neg] at h
  norm_num only [Nat.reduceAdd] at h
  simp only [Real.norm_eq_abs, abs_pow]
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg (show 0 ≤ |x|^5 by positivity) (show 0 ≤ 1 - 2*|x| by linarith)]

end

end InfoTheory.PaperProofs.SdpiHypercontractivitySeparation
