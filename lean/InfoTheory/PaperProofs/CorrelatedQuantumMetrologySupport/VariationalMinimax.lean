import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Normed.Lp.ProdLp

/-! Attained support duality for the two dephasing gauge objectives. The
dual minimizers come from norm-preserving Hahn–Banach extension. -/

open ContinuousLinearMap Metric

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A norm-preserving Hahn–Banach extension on a split linear constraint
gives an attained dual optimum of the norm of an affine functional. -/
theorem constraintDual_attained (B : F →L[ℝ] E) (R : E →L[ℝ] F)
    (hBR : ∀ x, B (R x) = x) (g : F →L[ℝ] ℝ) :
    let U := LinearMap.ker B.toLinearMap
    let restricted := g ∘L U.subtypeL
    ∃ f : E →L[ℝ] ℝ, ‖g + f ∘L B‖ = ‖restricted‖ ∧ ∀ f' : E →L[ℝ] ℝ,
      ‖restricted‖ ≤ ‖g + f' ∘L B‖ := by
  dsimp only
  let U := LinearMap.ker B.toLinearMap
  let q := g ∘L U.subtypeL
  obtain ⟨p, hp, hnorm⟩ := exists_extension_norm_eq U q
  let f := (p - g) ∘L R
  have hpeq : g + f ∘L B = p := by
    apply ContinuousLinearMap.ext
    intro x
    have hx : x - R (B x) ∈ U := by
      change B (x - R (B x)) = 0
      rw [map_sub, hBR, sub_self]
    have hy := hp ⟨x - R (B x), hx⟩
    change p (x - R (B x)) = g (x - R (B x)) at hy
    rw [map_sub, map_sub] at hy
    change g x + (p (R (B x)) - g (R (B x))) = p x
    linarith
  refine ⟨f, by rw [hpeq, hnorm], ?_⟩
  intro f'
  apply opNorm_le_bound _ (norm_nonneg _)
  intro x
  have hx : B x = 0 := x.property
  have h := (g + f' ∘L B).le_opNorm (x : F)
  change ‖g (x : F)‖ ≤ ‖g + f' ∘L B‖ * ‖(x : F)‖
  simpa only [add_apply, comp_apply, hx, map_zero, add_zero] using h

private theorem realDual_norm_eq_sup (q : F →L[ℝ] ℝ) :
    ‖q‖ = sSup (q '' Metric.closedBall 0 1) := by
  have hball : (Metric.closedBall (0:F) 1).Nonempty := Metric.nonempty_closedBall.mpr zero_le_one
  have hbound : ∀ r ∈ q '' Metric.closedBall 0 1, r ≤ ‖q‖ := by
    rintro _ ⟨x,hx,rfl⟩
    calc
      q x ≤ |q x| := le_abs_self _
      _ = ‖q x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖q‖ := q.unit_le_opNorm x (mem_closedBall_zero_iff.1 hx)
  apply le_antisymm
  · rw [← q.sSup_unitClosedBall_eq_norm]
    apply csSup_le (hball.image _)
    rintro _ ⟨x,hx,rfl⟩
    apply le_csSup ⟨‖q‖, hbound⟩
    by_cases h : 0 ≤ q x
    · exact ⟨x,hx,by simp only [Real.norm_eq_abs, abs_of_nonneg h]⟩
    · exact ⟨-x,by simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero, norm_neg] using hx,
        by simp only [map_neg, Real.norm_eq_abs, abs_of_nonpos (le_of_not_ge h)]⟩
  · apply csSup_le (hball.image _)
    exact hbound

/-- Attained constrained support duality, with the primal written as a
supremum over the ambient unit ball intersected with the linear kernel. -/
theorem constraintDual_attained_support (B : F →L[ℝ] E) (R : E →L[ℝ] F)
    (hBR : ∀ x, B (R x) = x) (g : F →L[ℝ] ℝ) :
    let value := sSup {r | ∃ x : F, ‖x‖ ≤ 1 ∧ B x = 0 ∧ r = g x}
    ∃ f : E →L[ℝ] ℝ, ‖g + f ∘L B‖ = value ∧ ∀ f' : E →L[ℝ] ℝ,
      value ≤ ‖g + f' ∘L B‖ := by
  let U := LinearMap.ker B.toLinearMap
  let q := g ∘L U.subtypeL
  have hq : ‖q‖ = sSup {r | ∃ x : F, ‖x‖ ≤ 1 ∧ B x = 0 ∧ r = g x} := by
    rw [realDual_norm_eq_sup]
    apply congrArg sSup
    ext r
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨x, ?_, x.property, rfl⟩
      exact mem_closedBall_zero_iff.mp hx
    · rintro ⟨x,hx,hB,rfl⟩
      exact ⟨⟨x,hB⟩, mem_closedBall_zero_iff.2 hx, rfl⟩
  dsimp only
  rw [← hq]
  exact constraintDual_attained B R hBR g

section ProductNorms

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [ProperSpace Y]

open Metric

private theorem realDual_attains_unitBall
    (F : X →L[ℝ] ℝ) : ∃ x : X, ‖x‖ ≤ 1 ∧ F x = ‖F‖ := by
  obtain ⟨x,hx,hmax⟩ := (isCompact_closedBall (0 : X) 1).exists_isMaxOn
    (nonempty_closedBall.mpr zero_le_one) (F.continuous.norm.continuousOn)
  have hsup : sSup ((fun y => ‖F y‖) '' closedBall 0 1) = ‖F x‖ := by
    apply IsGreatest.csSup_eq
    exact ⟨⟨x,hx,rfl⟩, by rintro _ ⟨y,hy,rfl⟩; exact hmax hy⟩
  have hn : ‖F x‖ = ‖F‖ := hsup.symm.trans F.sSup_unitClosedBall_eq_norm
  have hxn : ‖x‖ ≤ (1 : ℝ) := mem_closedBall_zero_iff.1 hx
  by_cases h : 0 ≤ F x
  · exact ⟨x,hxn,by simpa only [Real.norm_eq_abs, abs_of_nonneg h] using hn⟩
  · exact ⟨-x,by simpa only [norm_neg] using hxn,
      by simpa only [map_neg, Real.norm_eq_abs, abs_of_nonpos (le_of_not_ge h)] using hn⟩

/-- The dual norm of the max-product norm on finite-dimensional real
spaces is the sum of the two operator norms. -/
theorem realDual_maxProduct_norm (F : X →L[ℝ] ℝ) (G : Y →L[ℝ] ℝ) :
    ‖F ∘L ContinuousLinearMap.fst ℝ X Y + G ∘L ContinuousLinearMap.snd ℝ X Y‖ =
      ‖F‖ + ‖G‖ := by
  let H := F ∘L ContinuousLinearMap.fst ℝ X Y + G ∘L ContinuousLinearMap.snd ℝ X Y
  apply le_antisymm
  · apply opNorm_le_bound H (by positivity)
    intro z
    calc
      ‖H z‖ ≤ ‖F z.1‖ + ‖G z.2‖ := norm_add_le _ _
      _ ≤ ‖F‖ * ‖z.1‖ + ‖G‖ * ‖z.2‖ := add_le_add (F.le_opNorm _) (G.le_opNorm _)
      _ ≤ ‖F‖ * ‖z‖ + ‖G‖ * ‖z‖ := add_le_add
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _))
      _ = _ := (add_mul _ _ _).symm
  · obtain ⟨x,hx,hFx⟩ := realDual_attains_unitBall F
    obtain ⟨y,hy,hGy⟩ := realDual_attains_unitBall G
    have h : H (x,y) = ‖F‖+‖G‖ := by change F x + G y = _; rw [hFx,hGy]
    have hnorm := H.unit_le_opNorm (x,y) (max_le hx hy)
    rw [h, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hnorm
    exact hnorm

private theorem twoCoordinate_cauchy (a b x y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    a*x + b*y ≤ Real.sqrt (a^2+b^2) * Real.sqrt (x^2+y^2) := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  nlinarith [sq_nonneg (a*y-b*x)]

/-- The dual of the two-coordinate ℓ² product has the square root of the
sum of the squared dual norms. -/
theorem realDual_euclideanProduct_norm (F : X →L[ℝ] ℝ) (G : Y →L[ℝ] ℝ) :
    ‖F ∘L WithLp.fstL 2 ℝ X Y + G ∘L WithLp.sndL 2 ℝ X Y‖ =
      Real.sqrt (‖F‖^2 + ‖G‖^2) := by
  let H := F ∘L WithLp.fstL 2 ℝ X Y + G ∘L WithLp.sndL 2 ℝ X Y
  let r := Real.sqrt (‖F‖^2 + ‖G‖^2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = ‖F‖^2+‖G‖^2 := Real.sq_sqrt (by positivity)
  apply le_antisymm
  · apply opNorm_le_bound H hr
    intro z
    calc
      ‖H z‖ ≤ ‖F z.fst‖ + ‖G z.snd‖ := norm_add_le _ _
      _ ≤ ‖F‖ * ‖z.fst‖ + ‖G‖ * ‖z.snd‖ := add_le_add (F.le_opNorm _) (G.le_opNorm _)
      _ ≤ r * ‖z‖ := by
        rw [WithLp.prod_norm_eq_of_L2]
        exact twoCoordinate_cauchy _ _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
  · change r ≤ ‖H‖
    by_cases h0 : r = 0
    · rw [h0]
      exact norm_nonneg _
    obtain ⟨x,hx,hFx⟩ := realDual_attains_unitBall F
    obtain ⟨y,hy,hGy⟩ := realDual_attains_unitBall G
    let a := ‖F‖/r
    let b := ‖G‖/r
    have hr' : 0 < r := lt_of_le_of_ne hr (Ne.symm h0)
    have ha : 0 ≤ a := by positivity
    have hb : 0 ≤ b := by positivity
    let z := WithLp.toLp 2 (a • x,b • y)
    have hz : ‖z‖ ≤ 1 := by
      apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [one_pow, WithLp.prod_norm_sq_eq_of_L2]
      change ‖a • x‖^2+‖b • y‖^2 ≤ _
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
      calc
        _ ≤ a^2+b^2 := by
          apply add_le_add
          · apply pow_le_pow_left₀ (by positivity)
            simpa only [mul_one] using mul_le_mul_of_nonneg_left hx ha
          · apply pow_le_pow_left₀ (by positivity)
            simpa only [mul_one] using mul_le_mul_of_nonneg_left hy hb
        _ = 1 := by
          dsimp [a,b]
          rw [div_pow, div_pow, ← add_div, ← hr2, div_self (pow_ne_zero 2 h0)]
    have hHz : H z = r := by
      change F (a • x) + G (b • y) = r
      rw [map_smul, map_smul, hFx, hGy, smul_eq_mul, smul_eq_mul]
      dsimp [a,b]
      calc
        _ = (‖F‖^2+‖G‖^2) / r := by ring
        _ = r := by rw [← hr2]; field_simp
    have hnorm := H.unit_le_opNorm z hz
    rw [hHz, Real.norm_eq_abs, abs_of_nonneg hr] at hnorm
    exact hnorm

/-- The max-product primal support at fixed graph T. The minimum over the
entire continuous dual of the second register is attained. -/
theorem maxProduct_graphDual_attained (T : X →L[ℝ] Y) (g : X →L[ℝ] ℝ) :
    let P := sSup {r | ∃ x : X, ‖x‖ ≤ 1 ∧ ‖T x‖ ≤ 1 ∧ r = g x}
    ∃ f : Y →L[ℝ] ℝ, ‖g - f ∘L T‖ + ‖f‖ = P ∧ ∀ f' : Y →L[ℝ] ℝ,
      P ≤ ‖g - f' ∘L T‖ + ‖f'‖ := by
  let A := ContinuousLinearMap.fst ℝ X Y
  let C := ContinuousLinearMap.snd ℝ X Y
  let B := C - T ∘L A
  let R := ContinuousLinearMap.inr ℝ X Y
  have hR (y : Y) : B (R y) = y := by simp [B,R,A,C]
  have hset : {r | ∃ x : X × Y, ‖x‖ ≤ 1 ∧ B x = 0 ∧ r = (g ∘L A) x} =
      {r | ∃ x : X, ‖x‖ ≤ 1 ∧ ‖T x‖ ≤ 1 ∧ r = g x} := by
    ext r
    constructor
    · rintro ⟨⟨x,y⟩,hn,h,rfl⟩
      change max ‖x‖ ‖y‖ ≤ 1 at hn
      change y - T x = 0 at h
      refine ⟨x,(max_le_iff.1 hn).1,?_,rfl⟩
      rw [← sub_eq_zero.mp h]
      exact (max_le_iff.1 hn).2
    · rintro ⟨x,hx,hy,rfl⟩
      exact ⟨(x,T x), max_le hx hy, sub_self _,rfl⟩
  have hnorm (f : Y →L[ℝ] ℝ) :
      ‖g ∘L A + f ∘L B‖ = ‖g - f ∘L T‖ + ‖f‖ := by
    have he : g ∘L A + f ∘L B = (g - f ∘L T) ∘L A + f ∘L C := by
      apply ContinuousLinearMap.ext
      intro x
      change g x.1 + f (x.2 - T x.1) = g x.1 - f (T x.1) + f x.2
      rw [map_sub]
      ring
    rw [he]
    exact realDual_maxProduct_norm _ _
  obtain ⟨f,hf,hmin⟩ := constraintDual_attained_support B R hR (g ∘L A)
  rw [hset,hnorm] at hf
  exact ⟨f,hf,fun f' => by simpa only [hset,hnorm] using hmin f'⟩

/-- The ℓ²-product primal support at the same graph. This is the support
pairing that gives the two squared terms in the parallel gauge objective. -/
theorem euclideanProduct_graphDual_attained (T : X →L[ℝ] Y) (g : X →L[ℝ] ℝ) :
    let P := sSup {r | ∃ x : X, ‖x‖^2 + ‖T x‖^2 ≤ 1 ∧ r = g x}
    ∃ f : Y →L[ℝ] ℝ, Real.sqrt (‖g - f ∘L T‖^2 + ‖f‖^2) = P ∧ ∀ f' : Y →L[ℝ] ℝ,
      P ≤ Real.sqrt (‖g - f' ∘L T‖^2 + ‖f'‖^2) := by
  let A := WithLp.fstL 2 ℝ X Y
  let C := WithLp.sndL 2 ℝ X Y
  let B := C - T ∘L A
  let R := (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inr ℝ X Y
  have hR (y : Y) : B (R y) = y := by change y - T 0 = y; simp
  have hset : {r | ∃ x : WithLp 2 (X × Y), ‖x‖ ≤ 1 ∧ B x = 0 ∧ r = (g ∘L A) x} =
      {r | ∃ x : X, ‖x‖^2 + ‖T x‖^2 ≤ 1 ∧ r = g x} := by
    ext r
    constructor
    · rintro ⟨x,hn,h,rfl⟩
      change x.snd - T x.fst = 0 at h
      refine ⟨x.fst, ?_,rfl⟩
      rw [← sub_eq_zero.mp h, ← WithLp.prod_norm_sq_eq_of_L2]
      simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hn 2
    · rintro ⟨x,hn,rfl⟩
      let p := WithLp.toLp 2 (x,T x)
      have hp : ‖p‖ ≤ 1 := by
        apply (sq_le_sq₀ (norm_nonneg _) (zero_le_one : (0:ℝ) ≤ 1)).mp
        rw [WithLp.prod_norm_sq_eq_of_L2, one_pow]
        exact hn
      exact ⟨p,hp,sub_self _,rfl⟩
  have hnorm (f : Y →L[ℝ] ℝ) :
      ‖g ∘L A + f ∘L B‖ = Real.sqrt (‖g - f ∘L T‖^2 + ‖f‖^2) := by
    have he : g ∘L A + f ∘L B = (g - f ∘L T) ∘L A + f ∘L C := by
      ext x
      change g x.fst + f (x.snd - T x.fst) = g x.fst - f (T x.fst) + f x.snd
      rw [map_sub]
      ring
    rw [he]
    exact realDual_euclideanProduct_norm _ _
  obtain ⟨f,hf,hmin⟩ := constraintDual_attained_support B R hR (g ∘L A)
  rw [hset,hnorm] at hf
  exact ⟨f,hf,fun f' => by simpa only [hset,hnorm] using hmin f'⟩

end ProductNorms

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
