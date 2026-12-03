import InfoTheory.PaperProofs.SdpiHypercontractivitySeparationSupport.Perturbation
import InfoTheory.PaperProofs.SdpiHypercontractivitySeparationSupport.Orthogonality

open InfoTheory Asymptotics Filter Set
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.SdpiHypercontractivitySeparation

noncomputable section

variable {I : Type*} [Fintype I]

/-- Expectation of a finite real function under a source law. -/
def mean (Q : ProbDist I) (f : I → ℝ) : ℝ := ∑ i, Q.pmf i * f i

def innerQ (Q : ProbDist I) (f g : I → ℝ) : ℝ := mean Q (fun i => f i * g i)

def moment (Q : ProbDist I) (u : I → ℝ) (n : ℕ) : ℝ := mean Q (fun i => u i ^ n)

def mixedMoment (Q : ProbDist I) (u w : I → ℝ) : ℝ := mean Q (fun i => u i^2 * w i)

def likelihoodTilt (u w : I → ℝ) (t : ℝ) (i : I) : ℝ := 1 + quadraticTilt (u i) (w i) t

def centeredKL (Q : ProbDist I) (u w : I → ℝ) (t : ℝ) : ℝ :=
  mean Q (fun i => let z := quadraticTilt (u i) (w i) t; (1+z)*Real.log (1+z)-z)

/-- Logarithm of the weighted real Lp norm, in exactly the positive-exponent
regime of the manuscript. -/
def weightedLogNorm (Q : ProbDist I) (r : ℝ) (f : I → ℝ) : ℝ :=
  Real.log (mean Q (fun i => |f i| ^ r)) / r

theorem mean_add (Q : ProbDist I) (f g : I → ℝ) :
    mean Q (fun i => f i + g i) = mean Q f + mean Q g := by
  simp [mean, mul_add, Finset.sum_add_distrib]

theorem mean_sub (Q : ProbDist I) (f g : I → ℝ) :
    mean Q (fun i => f i - g i) = mean Q f - mean Q g := by
  simp [mean, mul_sub, Finset.sum_sub_distrib]

theorem mean_const_mul (Q : ProbDist I) (a : ℝ) (f : I → ℝ) :
    mean Q (fun i => a * f i) = a * mean Q f := by
  unfold mean
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem mean_mul_const (Q : ProbDist I) (a : ℝ) (f : I → ℝ) :
    mean Q (fun i => f i * a) = mean Q f * a := by
  simp only [mul_comm _ a, mean_const_mul]

theorem mean_const (Q : ProbDist I) (a : ℝ) : mean Q (fun _ => a) = a := by
  rw [mean, ← Finset.sum_mul, Q.sum_one, one_mul]

theorem mean_sum {J : Type*} [Fintype J] (Q : ProbDist I) (f : J → I → ℝ) :
    mean Q (fun i => ∑ j, f j i) = ∑ j, mean Q (f j) := by
  simp only [mean, Finset.mul_sum]
  exact Finset.sum_comm

/-- Small perturbations are positive in every coordinate. -/
theorem likelihoodTilt_eventually_pos (u w : I → ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 < likelihoodTilt u w t i := by
  apply Filter.eventually_all.mpr
  intro i
  have hc : ContinuousAt (fun t => likelihoodTilt u w t i) 0 := by
    unfold likelihoodTilt quadraticTilt
    fun_prop
  exact hc.eventually_const_lt (by norm_num [likelihoodTilt, quadraticTilt])

private theorem mean_quartic (Q : ProbDist I) (a b c d e : I → ℝ) (t : ℝ) :
    mean Q (fun i => quarticPolynomial (a i) (b i) (c i) (d i) (e i) t) =
      quarticPolynomial (mean Q a) (mean Q b) (mean Q c) (mean Q d) (mean Q e) t := by
  simp only [quarticPolynomial, mean_add, mean_mul_const]

private theorem mean_fourth_expansion (Q : ProbDist I) (f : I → ℝ → ℝ)
    (a b c d e : I → ℝ)
    (h : ∀ i, (fun t => f i t - quarticPolynomial (a i) (b i) (c i) (d i) (e i) t)
      =O[𝓝 (0 : ℝ)] (fun t => t^5)) :
    (fun t => mean Q (fun i => f i t) -
      quarticPolynomial (mean Q a) (mean Q b) (mean Q c) (mean Q d) (mean Q e) t)
      =O[𝓝 (0 : ℝ)] (fun t => t^5) := by
  have hs := IsBigO.sum (s := Finset.univ)
    (fun i _ => (h i).const_mul_left (Q.pmf i))
  convert hs using 1
  funext t
  rw [← mean_quartic, ← mean_sub]
  simp only [mean, Finset.sum_apply]

private theorem scalarKL_fourth :
    (fun z => (1+z)*Real.log (1+z)-z - quarticPolynomial 0 0 (1/2) (-(1/6)) (1/12) z)
      =O[𝓝 (0 : ℝ)] (fun z => z^5) := by
  have hcont : ContinuousAt (fun z : ℝ => 1+z) 0 := by fun_prop
  have h₀ : (fun z : ℝ => 1+z) =O[𝓝 0] (fun _ => (1 : ℝ)) :=
    isBigO_const_of_tendsto hcont (by norm_num)
  have h : (fun z => (1+z)*(Real.log (1+z) -
      quarticPolynomial 0 1 (-(1/2)) (1/3) (-(1/4)) z)) =O[𝓝 0] (fun z => z^5) := by
    simpa only [one_mul] using h₀.mul log_fourth_expansion
  have hp := (isBigO_refl (fun z : ℝ => z^5) (𝓝 0)).const_mul_left (-(1/4) : ℝ)
  convert h.add hp using 1
  funext t
  simp only [Pi.add_apply, quarticPolynomial]
  ring

/-- The centered KL divergence along a quadratic perturbation, with its entire
fourth-order expansion before cancellations between input and output. -/
theorem centeredKL_fourth_expansion (Q : ProbDist I) (u w : I → ℝ) :
    (fun t => centeredKL Q u w t -
      quarticPolynomial 0 0 (moment Q u 2/2) (innerQ Q u w-moment Q u 3/6)
        (moment Q w 2/2-mixedMoment Q u w/2+moment Q u 4/12) t)
      =O[𝓝 (0 : ℝ)] (fun t => t^5) := by
  have h := mean_fourth_expansion Q (fun i t => let z := quadraticTilt (u i) (w i) t
      ; (1+z)*Real.log (1+z)-z) (fun _ => 0) (fun _ => 0)
      (fun i => 0*w i+(1/2)*u i^2)
      (fun i => 2*(1/2)*u i*w i+(-(1/6))*u i^3)
      (fun i => (1/2)*w i^2+3*(-(1/6))*u i^2*w i+(1/12)*u i^4)
      (fun i => by
        simpa only [zero_mul] using compose_quartic_with_tilt 0 0 (1/2) (-(1/6)) (1/12)
          (u i) (w i) scalarKL_fourth)
  convert h using 1
  funext t
  have hmA : mean Q (fun i => 0*w i+(1/2)*u i^2) = moment Q u 2/2 := by
    simp only [zero_mul, zero_add, mean_const_mul, moment]
    ring
  have hmB : mean Q (fun i => 2*(1/2)*u i*w i+(-(1/6))*u i^3) =
      innerQ Q u w-moment Q u 3/6 := by
    have he : (fun i => 2*(1/2)*u i*w i+(-(1/6))*u i^3) =
        (fun i => u i*w i+(-(1/6))*(u i^3)) := by
      funext i
      ring
    rw [he, mean_add, mean_const_mul]
    unfold innerQ moment
    ring
  have hmC : mean Q (fun i => (1/2)*w i^2+3*(-(1/6))*u i^2*w i+(1/12)*u i^4) =
      moment Q w 2/2-mixedMoment Q u w/2+moment Q u 4/12 := by
    have he : (fun i => 3*(-(1/6))*u i^2*w i) = (fun i => (-(1/2)) * (u i^2*w i)) := by
      funext i
      ring
    simp only [mean_add, he, mean_const_mul, moment, mixedMoment]
    ring
  simp only [centeredKL, mean_const, hmA, hmB, hmC]

private theorem shifted_power_mean_fourth (Q : ProbDist I) (u w : I → ℝ) (r : ℝ)
    (hu : mean Q u = 0) (hw : mean Q w = 0) :
    let a := r*(r-1)/2
    let b := r*(r-1)*(r-2)/6
    let c := r*(r-1)*(r-2)*(r-3)/24
    (fun t => mean Q (fun i => (likelihoodTilt u w t i)^r) -
      quarticPolynomial 1 0 (a*moment Q u 2)
        (2*a*innerQ Q u w+b*moment Q u 3)
        (a*moment Q w 2+3*b*mixedMoment Q u w+c*moment Q u 4) t)
      =O[𝓝 (0 : ℝ)] (fun t => t^5) := by
  dsimp only
  let a := r*(r-1)/2
  let b := r*(r-1)*(r-2)/6
  let c := r*(r-1)*(r-2)*(r-3)/24
  have h := mean_fourth_expansion Q (fun i t => (likelihoodTilt u w t i)^r)
    (fun _ => 1) (fun i => r*u i) (fun i => r*w i+a*u i^2)
    (fun i => 2*a*u i*w i+b*u i^3) (fun i => a*w i^2+3*b*u i^2*w i+c*u i^4)
    (fun i => by exact compose_quartic_with_tilt 1 r a b c (u i) (w i) (rpow_fourth_expansion r))
  convert h using 1
  funext t
  have hb : mean Q (fun i => 2*a*u i*w i + b*u i^3) =
      2*a*innerQ Q u w+b*moment Q u 3 := by
    rw [mean_add, show (fun i => 2*a*u i*w i) = (fun i => (2*a)*(u i*w i)) from by
      funext i; ring, mean_const_mul, mean_const_mul]
    rfl
  have hc : mean Q (fun i => a*w i^2+3*b*u i^2*w i+c*u i^4) =
      a*moment Q w 2+3*b*mixedMoment Q u w+c*moment Q u 4 := by
    rw [mean_add, mean_add, show (fun i => 3*b*u i^2*w i) = (fun i => (3*b)*(u i^2*w i)) from by
      funext i; ring, mean_const_mul, mean_const_mul, mean_const_mul]
    rfl
  simp only [mean_const, mean_add, mean_const_mul, hu, hw, mul_zero, zero_add, moment, hb, hc, a, b, c]

/-- The low-order Lp coefficients expressed in moments for a quadratic tilt. -/
def lpSecond (Q : ProbDist I) (r : ℝ) (u : I → ℝ) : ℝ := (r-1)/2 * moment Q u 2

def lpThird (Q : ProbDist I) (r : ℝ) (u w : I → ℝ) : ℝ :=
  (r-1)*innerQ Q u w+(r-1)*(r-2)/6*moment Q u 3

def lpFourth (Q : ProbDist I) (r : ℝ) (u w : I → ℝ) : ℝ :=
  (r-1)/2*moment Q w 2+(r-1)*(r-2)/2*mixedMoment Q u w+
    (r-1)*(r-2)*(r-3)/24*moment Q u 4-r*(r-1)^2/8*(moment Q u 2)^2

/-- Weighted log-norm expansion through the fourth order, with a fifth-order
error, for arbitrary fixed centered directions. -/
theorem weightedLogNorm_fourth_expansion (Q : ProbDist I) (r : ℝ) (hr : 0 < r)
    (u w : I → ℝ) (hu : mean Q u = 0) (hw : mean Q w = 0) :
    (fun t => weightedLogNorm Q r (likelihoodTilt u w t) -
      quarticPolynomial 0 0 (lpSecond Q r u) (lpThird Q r u w) (lpFourth Q r u w) t)
      =O[𝓝 (0 : ℝ)] (fun t => t^5) := by
  have h := shifted_power_mean_fourth Q u w r hu hw
  let a := r*(r-1)/2
  let b := r*(r-1)*(r-2)/6
  let c := r*(r-1)*(r-2)*(r-3)/24
  have hm := (log_moment_fourth_expansion (a*moment Q u 2)
      (2*a*innerQ Q u w+b*moment Q u 3)
      (a*moment Q w 2+3*b*mixedMoment Q u w+c*moment Q u 4) h).const_mul_left r⁻¹
  refine hm.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [likelihoodTilt_eventually_pos u w] with t ht
  have he : mean Q (fun i => |likelihoodTilt u w t i| ^ r) =
      mean Q (fun i => (likelihoodTilt u w t i)^r) := by
    simp_rw [abs_of_pos (ht _)]
  rw [weightedLogNorm, he]
  dsimp [a, b, c, quarticPolynomial, lpSecond, lpThird, lpFourth]
  field_simp [hr.ne']
  <;> ring

end

end InfoTheory.PaperProofs.SdpiHypercontractivitySeparation
