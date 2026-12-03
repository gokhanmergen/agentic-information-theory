import InfoTheory.PaperProofs.CantorMmseMidpointSupport.Posterior
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set
open scoped BigOperators

namespace InfoTheory.PaperProofs.CantorMmseMidpoint

private theorem integral_le_of_convex_midpoint {f : ℝ → ℝ} {c h : ℝ} (hh : 0 < h)
    (hcont : Continuous f) (hconv : ConvexOn ℝ (Icc (c - h / 2) (c + h / 2)) f) :
    h * f c ≤ ∫ x in c - h / 2..c + h / 2, f x := by
  have hreflect : (∫ x in c - h / 2..c + h / 2, f (2 * c - x)) =
      ∫ x in c - h / 2..c + h / 2, f x := by
    rw [intervalIntegral.integral_comp_sub_left]
    congr 1 <;> ring
  have hcont' : Continuous (fun x => f (2 * c - x)) :=
    hcont.comp (continuous_const.sub continuous_id)
  have hconst : Continuous (fun _ : ℝ => 2 * f c) := continuous_const
  have hsum := intervalIntegral.integral_mono_on (μ := volume)
    (by linarith : c - h / 2 ≤ c + h / 2)
    (hconst.intervalIntegrable (c - h / 2) (c + h / 2))
    ((hcont.add hcont').intervalIntegrable (c - h / 2) (c + h / 2))
    (fun x (hx : x ∈ Icc (c - h / 2) (c + h / 2)) => by
      have hx' : 2 * c - x ∈ Icc (c - h / 2) (c + h / 2) :=
        ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have h := hconv.2 hx hx' (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul, show 1 / 2 * x + 1 / 2 * (2 * c - x) = c by ring] at h
      change 2 * f c ≤ f x + f (2 * c - x)
      linarith only [h])
  change (∫ x in c - h / 2..c + h / 2, 2 * f c) ≤
    ∫ x in c - h / 2..c + h / 2, f x + f (2 * c - x) at hsum
  rw [intervalIntegral.integral_const,
    intervalIntegral.integral_add (hcont.intervalIntegrable (c - h / 2) (c + h / 2))
      (hcont'.intervalIntegrable (c - h / 2) (c + h / 2)), hreflect] at hsum
  simp only [smul_eq_mul, show c + h / 2 - (c - h / 2) = h by ring] at hsum
  linarith

/-- Midpoint quadrature lower enclosure with the exact second-derivative
coefficient `h^3/24` for a cell of width `h`. -/
theorem midpoint_cell_lower {f : ℝ → ℝ} {c h lo : ℝ} (hh : 0 < h)
    (h₁ : Differentiable ℝ f) (h₂ : Differentiable ℝ (deriv f))
    (hlo : ∀ x ∈ Icc (c - h / 2) (c + h / 2), lo ≤ deriv (deriv f) x) :
    h * f c + h ^ 3 / 24 * lo ≤ ∫ x in c - h / 2..c + h / 2, f x := by
  let q (x : ℝ) := (lo / 2) * (x - c) ^ 2
  let g (x : ℝ) := f x - q x
  have hq (x : ℝ) : HasDerivAt q (lo * (x - c)) x := by
    convert (((hasDerivAt_id x).sub_const c).pow 2).const_mul (lo / 2) using 1
    · rfl
    · simp only [id_eq]
      ring
  have hg : ∀ x, HasDerivAt g (deriv f x - lo * (x - c)) x :=
    fun x => (h₁ x).hasDerivAt.sub (hq x)
  have hg' : deriv g = fun x => deriv f x - lo * (x - c) :=
    funext fun x => (hg x).deriv
  have hg₂ (x : ℝ) : HasDerivAt (deriv g) (deriv (deriv f) x - lo) x := by
    rw [hg']
    convert (h₂ x).hasDerivAt.sub (((hasDerivAt_id x).sub_const c).const_mul lo) using 1
    · rfl
    · rw [mul_one]
  have hgdiff : Differentiable ℝ g := fun x => (hg x).differentiableAt
  have hconv := convexOn_of_deriv2_nonneg' (convex_Icc (c - h / 2) (c + h / 2))
    hgdiff.differentiableOn (fun x _ => (hg₂ x).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      change 0 ≤ deriv (deriv g) x
      rw [(hg₂ x).deriv]
      exact sub_nonneg.mpr (hlo x hx))
  have hqcont : Continuous q := continuous_const.mul ((continuous_id.sub continuous_const).pow 2)
  have hqi : (∫ x in c - h / 2..c + h / 2, q x) = h ^ 3 / 24 * lo := by
    change (∫ x in c - h / 2..c + h / 2, (lo / 2) * (x - c) ^ 2) = _
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun x : ℝ => x ^ 2), integral_pow]
    norm_num <;> ring
  have hmid := integral_le_of_convex_midpoint hh hgdiff.continuous hconv
  change h * (f c - q c) ≤ ∫ x in c - h / 2..c + h / 2, f x - q x at hmid
  rw [intervalIntegral.integral_sub (h₁.continuous.intervalIntegrable (c - h / 2) (c + h / 2))
    (hqcont.intervalIntegrable (c - h / 2) (c + h / 2)), hqi] at hmid
  simp only [q, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at hmid
  linarith

/-- Midpoint quadrature upper enclosure with the same exact coefficient
as `midpoint_cell_lower`. -/
theorem midpoint_cell_upper {f : ℝ → ℝ} {c h hi : ℝ} (hh : 0 < h)
    (h₁ : Differentiable ℝ f) (h₂ : Differentiable ℝ (deriv f))
    (hhi : ∀ x ∈ Icc (c - h / 2) (c + h / 2), deriv (deriv f) x ≤ hi) :
    (∫ x in c - h / 2..c + h / 2, f x) ≤ h * f c + h ^ 3 / 24 * hi := by
  let g (x : ℝ) := -f x
  have hg' : deriv g = fun x => -deriv f x := funext fun x => (h₁ x).hasDerivAt.neg.deriv
  have hg₂ : Differentiable ℝ (deriv g) := by rw [hg']; exact h₂.neg
  have hlo (x : ℝ) (hx : x ∈ Icc (c - h / 2) (c + h / 2)) :
      -hi ≤ deriv (deriv g) x := by
    rw [hg']
    change -hi ≤ deriv (-deriv f) x
    rw [(h₂ x).hasDerivAt.neg.deriv]
    exact neg_le_neg (hhi x hx)
  have hbound := midpoint_cell_lower hh (f := g) h₁.neg hg₂ hlo
  change h * (-f c) + h ^ 3 / 24 * (-hi) ≤ ∫ x in c - h / 2..c + h / 2, -f x at hbound
  rw [intervalIntegral.integral_neg] at hbound
  linarith

/-- Composite midpoint bounds on the paper's left-hand grid. Nonnegativity
permits the maximum with zero in each lower contribution. -/
theorem midpoint_composite_enclosure {f : ℝ → ℝ} {c h : ℝ} (hh : 0 < h)
    (h₁ : Differentiable ℝ f) (h₂ : Differentiable ℝ (deriv f))
    (hpos : ∀ x, 0 ≤ f x) (K : ℕ) (lo hi : ℕ → ℝ)
    (hlo : ∀ k < K, ∀ x ∈ Icc (c - (k + 1 : ℝ) * h) (c - (k : ℝ) * h),
      lo k ≤ deriv (deriv f) x)
    (hhi : ∀ k < K, ∀ x ∈ Icc (c - (k + 1 : ℝ) * h) (c - (k : ℝ) * h),
      deriv (deriv f) x ≤ hi k) :
    (∑ k ∈ Finset.range K, max 0 (h * f (c - (k + 1 / 2 : ℝ) * h) + h ^ 3 / 24 * lo k)) ≤
        (∫ x in c - (K : ℝ) * h..c, f x) ∧
    (∫ x in c - (K : ℝ) * h..c, f x) ≤
      ∑ k ∈ Finset.range K, (h * f (c - (k + 1 / 2 : ℝ) * h) + h ^ 3 / 24 * hi k) := by
  let e (k : ℕ) := c - (k : ℝ) * h
  let m (k : ℕ) := c - (k + 1 / 2 : ℝ) * h
  have hleft (k : ℕ) : m k - h / 2 = e (k + 1) := by
    dsimp only [m, e]
    push_cast
    ring
  have hright (k : ℕ) : m k + h / 2 = e k := by dsimp [m, e]; ring
  have hsum : (∑ k ∈ Finset.range K, ∫ x in e (k + 1)..e k, f x) =
      ∫ x in e K..c, f x := by
    calc
      _ = -(∑ k ∈ Finset.range K, ∫ x in e k..e (k + 1), f x) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro k _
        exact intervalIntegral.integral_symm (f := f) (e k) (e (k + 1))
      _ = _ := by
        rw [intervalIntegral.sum_integral_adjacent_intervals
          (fun k _ => h₁.continuous.intervalIntegrable (e k) (e (k + 1))),
          ← intervalIntegral.integral_symm, show e 0 = c by simp [e]]
  change (∑ k ∈ Finset.range K, max 0 (h * f (m k) + h ^ 3 / 24 * lo k)) ≤
      (∫ x in e K..c, f x) ∧ _ ≤ ∑ k ∈ Finset.range K, (h * f (m k) + h ^ 3 / 24 * hi k)
  rw [← hsum]
  constructor
  · apply Finset.sum_le_sum
    intro k hk
    have hcell := midpoint_cell_lower (c := m k) hh h₁ h₂ (lo := lo k)
    rw [hleft, hright] at hcell
    exact max_le
      (intervalIntegral.integral_nonneg_of_forall (by dsimp [e]; push_cast; linarith) hpos)
      (hcell (by
        simpa only [e, Nat.cast_add, Nat.cast_one] using (hlo k (Finset.mem_range.mp hk))))
  · apply Finset.sum_le_sum
    intro k hk
    have hcell := midpoint_cell_upper (c := m k) hh h₁ h₂ (hi := hi k)
    rw [hleft, hright] at hcell
    exact hcell (by
      simpa only [e, Nat.cast_add, Nat.cast_one] using (hhi k (Finset.mem_range.mp hk)))

/-- The lower and upper coefficients in the composite enclosure can be taken
to be the exact infimum and supremum of the second derivative on each cell. -/
theorem midpoint_composite_extrema {f : ℝ → ℝ} {c h : ℝ} (hh : 0 < h)
    (h₁ : Differentiable ℝ f) (h₂ : Differentiable ℝ (deriv f))
    (h₃ : Continuous (deriv (deriv f))) (hpos : ∀ x, 0 ≤ f x) (K : ℕ) :
    let image (k : ℕ) := (deriv (deriv f)) '' Icc (c - (k + 1 : ℝ) * h) (c - (k : ℝ) * h)
    (∑ k ∈ Finset.range K,
        max 0 (h * f (c - (k + 1 / 2 : ℝ) * h) + h ^ 3 / 24 * sInf (image k))) ≤
          (∫ x in c - (K : ℝ) * h..c, f x) ∧
    (∫ x in c - (K : ℝ) * h..c, f x) ≤
      ∑ k ∈ Finset.range K, (h * f (c - (k + 1 / 2 : ℝ) * h) + h ^ 3 / 24 * sSup (image k)) := by
  let image (k : ℕ) := (deriv (deriv f)) '' Icc (c - (k + 1 : ℝ) * h) (c - (k : ℝ) * h)
  have hcompact (k : ℕ) : IsCompact (image k) := isCompact_Icc.image h₃
  exact midpoint_composite_enclosure hh h₁ h₂ hpos K (fun k => sInf (image k))
    (fun k => sSup (image k))
    (fun k _ x hx => csInf_le (hcompact k).bddBelow ⟨x, hx, rfl⟩)
    (fun k _ x hx => le_csSup (hcompact k).bddAbove ⟨x, hx, rfl⟩)

section FiniteGaussian

variable {I : Type*} [Fintype I] [Nonempty I]

/-- The Gaussian MMSE integrand is nonnegative. Its unnormalized variance
is a sum of nonnegative weighted squared residuals about the posterior mean. -/
theorem finiteMMSEIntegrand_nonneg (a w : I → ℝ) (hw : ∀ i, 0 < w i) (s y : ℝ) :
    0 ≤ finiteMMSEIntegrand a w s y := by
  let k (i : I) := w i * Real.exp (-(y - s * a i) ^ 2 / 2)
  let μ := gaussianPosteriorMoment a w s 1 y
  have hsum : (∑ i, k i * (a i - μ) ^ 2) =
      gaussianRawMoment a w s 2 y - 2 * μ * gaussianRawMoment a w s 1 y +
        μ ^ 2 * gaussianRawMoment a w s 0 y := by
    have hterm (i : I) : k i * (a i - μ) ^ 2 =
        k i * a i ^ 2 - (2 * μ) * (k i * a i) + μ ^ 2 * k i := by ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    simp only [k, gaussianRawMoment, pow_one, pow_zero, mul_one]
  have heq : finiteMMSEIntegrand a w s y = ∑ i, k i * (a i - μ) ^ 2 := by
    rw [hsum]
    unfold finiteMMSEIntegrand posteriorVariance
    dsimp only [μ, gaussianPosteriorMoment]
    field_simp [(gaussianRawMoment_zero_pos a w hw s y).ne']
    ring
  rw [heq]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hw i).le (Real.exp_pos _).le) (sq_nonneg _)

/-- The midpoint enclosures for the precise finite Gaussian observation
integrand, over the finite cells prior to adding a Gaussian tail bound. -/
theorem finiteMMSEIntegrand_composite_extrema (a w : I → ℝ) (hw : ∀ i, 0 < w i)
    (s c : ℝ) {h : ℝ} (hh : 0 < h) (K : ℕ) :
    let f := finiteMMSEIntegrand a w s
    let image (k : ℕ) := (deriv (deriv f)) '' Icc (c - (k + 1 : ℝ) * h) (c - (k : ℝ) * h)
    (∑ k ∈ Finset.range K,
        max 0 (h * f (c - (k + 1 / 2 : ℝ) * h) + h ^ 3 / 24 * sInf (image k))) ≤
          (∫ x in c - (K : ℝ) * h..c, f x) ∧
    (∫ x in c - (K : ℝ) * h..c, f x) ≤
      ∑ k ∈ Finset.range K, (h * f (c - (k + 1 / 2 : ℝ) * h) + h ^ 3 / 24 * sSup (image k)) := by
  have hfirst := contDiff_infty_iff_deriv.mp (finiteMMSEIntegrand_smooth a w hw s)
  have hsecond := contDiff_infty_iff_deriv.mp hfirst.2
  exact midpoint_composite_extrema hh hfirst.1 hsecond.1 hsecond.2.continuous
    (finiteMMSEIntegrand_nonneg a w hw s) K

end FiniteGaussian

end InfoTheory.PaperProofs.CantorMmseMidpoint
