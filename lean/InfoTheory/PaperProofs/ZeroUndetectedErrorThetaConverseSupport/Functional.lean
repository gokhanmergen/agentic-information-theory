import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.FiniteBlock
import Mathlib.Analysis.Convex.Combination

/-! Primal and geometric-mean dual objectives of the channel theta bound. -/

open scoped BigOperators Matrix
open InfoTheory.Problems.ZeroUndetectedErrorCapacity

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Extend a support weight by one at unused incidences. Zero transitions multiply
the resulting log-likelihood contribution by zero. -/
noncomputable def supportWeight (W : DMC X Y) (w : Supp W → ℝ) (x : X) (y : Y) : ℝ :=
  if h : 0 < W.trans x y then w ⟨(x, y), h⟩ else 1

@[simp] theorem supportWeight_of_pos {W : DMC X Y} (w : Supp W → ℝ) {x : X} {y : Y}
    (h : 0 < W.trans x y) : supportWeight W w x y = w ⟨(x, y), h⟩ := by
  simp [supportWeight, h]

theorem supportWeight_pos {W : DMC X Y} {w : Supp W → ℝ} (hw : ∀ p, 0 < w p)
    (x : X) (y : Y) : 0 < supportWeight W w x y := by
  unfold supportWeight
  split
  · exact hw _
  · exact zero_lt_one

/-- The single-use log-likelihood ratio, in bits. -/
noncomputable def logLikelihood (W : DMC X Y) (w : Supp W → ℝ) (x : X) (y : Y) : ℝ :=
  log2 (W.trans x y / supportWeight W w x y)

/-- Expected log-likelihood ratio on one row. -/
noncomputable def rowCost (W : DMC X Y) (w : Supp W → ℝ) (x : X) : ℝ :=
  ∑ y, W.trans x y * logLikelihood W w x y

/-- The largest row cost for a given witness. -/
noncomputable def witnessCost (W : DMC X Y) (w : Supp W → ℝ) : ℝ :=
  sSup (Set.range (rowCost W w))

/-- Primal objective for the compatibility-graph theta converse. -/
noncomputable def thetaCirc (W : DMC X Y) : ℝ :=
  sInf {t | ∃ w : Supp W → ℝ, InThetaBody (compatGraph W)ᶜ w ∧
    (∀ p, 0 < w p) ∧ witnessCost W w = t}

/-- The geometric mean of the dual weights in each channel row. -/
noncomputable def rowGeom (W : DMC X Y) (u : Supp W → ℝ) (x : X) : ℝ :=
  ∏ y, (supportWeight W u x y) ^ (W.trans x y)

/-- The geometric-mean dual objective, in bits. -/
noncomputable def thetaCircDual (W : DMC X Y) : ℝ :=
  log2 (sSup {t | ∃ u : Supp W → ℝ, InThetaBody (compatGraph W) u ∧
    ∑ x, rowGeom W u x = t})

theorem rowCost_le_witnessCost (W : DMC X Y) (w : Supp W → ℝ) (x : X) :
    rowCost W w x ≤ witnessCost W w :=
  le_csSup (Set.finite_range _).bddAbove ⟨x, rfl⟩

/-- Summing a supported weight row by row recovers its sum over the support. -/
theorem sum_support_rows (W : DMC X Y) (w : Supp W → ℝ) :
    (∑ x, ∑ y, if 0 < W.trans x y then supportWeight W w x y else 0) = ∑ p, w p := by
  classical
  rw [← Fintype.sum_fiberwise (fun p : Supp W => p.val.1) w]
  refine Finset.sum_congr rfl fun x _ => ?_
  let R := { y : Y // 0 < W.trans x y }
  letI : Fintype R := Fintype.ofFinite _
  let e : R ≃ {p : Supp W // p.val.1 = x} :=
    { toFun := fun y => ⟨⟨(x, y.val), y.property⟩, rfl⟩
      invFun := fun p => ⟨p.val.val.2, by simpa [← p.property] using p.val.property⟩
      left_inv := fun y => rfl
      right_inv := fun p => Subtype.ext (Subtype.ext (Prod.ext p.property.symm rfl)) }
  rw [← Finset.sum_filter, Finset.sum_subtype (p := fun y => 0 < W.trans x y) _ (by simp)]
  refine Eq.trans ?_ (Equiv.sum_comp e (fun p : {p : Supp W // p.val.1 = x} => w p.val))
  exact Finset.sum_congr rfl fun y _ => supportWeight_of_pos _ y.property

/-- Each row of a feasible primal witness has mass at most one. -/
theorem rowWeight_sum_le (W : DMC X Y) {w : Supp W → ℝ}
    (hw : InThetaBody (compatGraph W)ᶜ w) (x : X) :
    (∑ y, if 0 < W.trans x y then supportWeight W w x y else 0) ≤ 1 := by
  classical
  let u (p : Supp W) : ℝ := if p.val.1 = x then 1 else 0
  have hu : InThetaBody (compatGraph W) u := thetaBody_indicator _ (by
    intro p q hp hp' hq
    exact hp.1 (hp'.trans hq.symm))
  have hb := thetaBody_dot_le_one hu hw
  rw [← sum_support_rows W] at hb
  refine le_trans ?_ hb
  have hs (z : X) : 0 ≤ ∑ y, if 0 < W.trans z y
      then supportWeight W (fun p => u p * w p) z y else 0 := by
    refine Finset.sum_nonneg fun y _ => ?_
    split_ifs with h
    · rw [supportWeight_of_pos _ h]
      exact mul_nonneg (thetaBody_nonneg hu _) (thetaBody_nonneg hw _)
    · exact le_rfl
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun z _ => hs z) (Finset.mem_univ x))
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs with hy
  · simp [supportWeight_of_pos _ hy, u]
  · rfl

theorem rowCost_nonneg (W : DMC X Y) {w : Supp W → ℝ}
    (hw : InThetaBody (compatGraph W)ᶜ w) (hp : ∀ p, 0 < w p) (x : X) :
    0 ≤ rowCost W w x := by
  have h (y : Y) : (W.trans x y - if 0 < W.trans x y then supportWeight W w x y else 0) ≤
      W.trans x y * Real.log (W.trans x y / supportWeight W w x y) := by
    by_cases hy : 0 < W.trans x y
    · have hy' := supportWeight_pos hp x y
      have he := Real.log_le_sub_one_of_pos (div_pos hy' hy)
      rw [Real.log_div hy'.ne' hy.ne'] at he
      rw [if_pos hy, Real.log_div hy.ne' hy'.ne']
      have hm := mul_le_mul_of_nonneg_left he hy.le
      rw [mul_sub, mul_sub, mul_one, mul_div_cancel₀ _ hy.ne'] at hm
      linarith
    · have hz := le_antisymm (le_of_not_gt hy) (W.nonneg x y)
      simp [hz]
  have hs := Finset.sum_le_sum (fun y (_ : y ∈ Finset.univ) => h y)
  rw [Finset.sum_sub_distrib, W.sum_one] at hs
  have ht := rowWeight_sum_le W hw x
  unfold rowCost logLikelihood log2
  simp_rw [← mul_div_assoc, ← Finset.sum_div]
  exact div_nonneg (by linarith) (Real.log_nonneg (by norm_num))

/-- Every output law gives a primal witness by assigning its mass to each
incidence of the corresponding output. -/
theorem outputLaw_thetaBody (W : DMC X Y) (Q : ProbDist Y) :
    InThetaBody (compatGraph W)ᶜ (fun p => Q.pmf p.val.2) := by
  classical
  let u (y : Y) (p : Supp W) : ℝ := if p.val.2 = y then 1 else 0
  have hu (y : Y) : InThetaBody (compatGraph W)ᶜ (u y) := by
    apply thetaBody_indicator
    intro p q hp hp' hq
    have hy := hp'.trans hq.symm
    refine hp.2 ⟨?_, by rw [← hy]; exact p.property, by rw [hy]; exact q.property⟩
    intro hx
    exact hp.1 (Subtype.ext (Prod.ext hx hy))
  have h := (thetaBody_convex (compatGraph W)ᶜ).sum_mem
    (fun y _ => Q.nonneg y) Q.sum_one (fun y _ => hu y)
  have he : (∑ y, Q.pmf y • u y) = (fun p : Supp W => Q.pmf p.val.2) := by
    funext p
    simp [u, Finset.sum_apply, mul_ite]
  rwa [he] at h

theorem exists_positive_witness (W : DMC X Y) [Nonempty X] :
    ∃ w : Supp W → ℝ, InThetaBody (compatGraph W)ᶜ w ∧ ∀ p, 0 < w p := by
  have hy : Nonempty Y := by
    by_contra! he
    letI : IsEmpty Y := he
    have h := W.sum_one (Classical.arbitrary X)
    simpa using h
  have hcard : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  let Q : ProbDist Y :=
    { pmf := fun _ => (Fintype.card Y : ℝ)⁻¹
      nonneg := fun _ => (inv_pos.mpr hcard).le
      sum_one := by simp [nsmul_eq_mul, hcard.ne'] }
  exact ⟨_, outputLaw_thetaBody W Q, fun _ => inv_pos.mpr hcard⟩

theorem witnessCost_nonneg (W : DMC X Y) [Nonempty X] {w : Supp W → ℝ}
    (hw : InThetaBody (compatGraph W)ᶜ w) (hp : ∀ p, 0 < w p) :
    0 ≤ witnessCost W w :=
  (rowCost_nonneg W hw hp (Classical.arbitrary X)).trans (rowCost_le_witnessCost W w _)

theorem thetaCirc_le_witnessCost (W : DMC X Y) [Nonempty X] {w : Supp W → ℝ}
    (hw : InThetaBody (compatGraph W)ᶜ w) (hp : ∀ p, 0 < w p) :
    thetaCirc W ≤ witnessCost W w :=
  csInf_le ⟨0, fun _ ⟨_, hu, hpos, he⟩ => he ▸ witnessCost_nonneg W hu hpos⟩
    ⟨w, hw, hp, rfl⟩

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse
