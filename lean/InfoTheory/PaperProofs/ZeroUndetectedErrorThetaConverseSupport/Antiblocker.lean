import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.Geometry
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! Lovász antiblocking by positive extension on the subspace of theta matrices. -/

open scoped BigOperators Matrix MatrixOrder

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

variable {I : Type*} [Fintype I]

private def symmetricMatrices (I : Type*) : Submodule ℝ (Matrix I I ℝ) where
  carrier := {A | ∀ i j, A i j = A j i}
  zero_mem' := by simp
  add_mem' := by
    intro A B hA hB i j
    change A i j + B i j = A j i + B j i
    rw [hA i j, hB i j]
  smul_mem' := by
    intro r A hA i j
    change r * A i j = r * A j i
    rw [hA i j]

private def psdCone : PointedCone ℝ (symmetricMatrices I) where
  carrier := {A | A.val.PosSemidef}
  zero_mem' := Matrix.PosSemidef.zero
  add_mem' := fun hA hB => Matrix.PosSemidef.add hA hB
  smul_mem' := fun c _ hA => Matrix.PosSemidef.smul hA c.property

variable {V : Type*} [Fintype V]

private def thetaSubspace (G : SimpleGraph V) : Submodule ℝ (symmetricMatrices (Option V)) where
  carrier := {A | (∀ v, A.val none (some v) = A.val (some v) (some v)) ∧
    ∀ v w, G.Adj v w → A.val (some v) (some w) = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro A B ⟨hA, heA⟩ ⟨hB, heB⟩
    exact ⟨fun v => by simp [Matrix.add_apply, hA, hB],
      fun v w h => by simp [Matrix.add_apply, heA _ _ h, heB _ _ h]⟩
  smul_mem' := by
    rintro r A ⟨hA, heA⟩
    exact ⟨fun v => by simp [Matrix.smul_apply, hA],
      fun v w h => by simp [Matrix.smul_apply, heA _ _ h]⟩

private theorem exists_posDef_thetaSubspace (G : SimpleGraph V) :
    ∃ A : thetaSubspace G, A.val.val.PosDef := by
  classical
  let L : Matrix (Option V) (Option V) ℝ := Matrix.of fun i j =>
    i.elim 1 (fun v => if j = some v then 1 else 0)
  have hnone (x : Option V → ℝ) : (x ᵥ* L) none = x none := by
    simp [Matrix.vecMul, dotProduct, L, Fintype.sum_option]
  have hsome (x : Option V → ℝ) (v : V) : (x ᵥ* L) (some v) = x none + x (some v) := by
    simp [Matrix.vecMul, dotProduct, L, Fintype.sum_option, mul_ite, eq_comm]
  have hL : Function.Injective L.vecMul := by
    intro x y he
    have h0 := congrFun he none
    change (x ᵥ* L) none = (y ᵥ* L) none at h0
    simp only [hnone] at h0
    funext i
    cases i with
    | none => exact h0
    | some v =>
      have hv := congrFun he (some v)
      change (x ᵥ* L) (some v) = (y ᵥ* L) (some v) at hv
      simpa [hsome, h0] using hv
  let A := L * Lᴴ
  have hA : A.PosDef := Matrix.PosDef.mul_conjTranspose_self L hL
  refine ⟨⟨⟨A, psd_comm hA.posSemidef⟩, ?_⟩, hA⟩
  constructor
  · intro v
    simp [A, L, Matrix.mul_apply, Function.swap, Fintype.sum_option]
  · intro v w hvw
    have hv := G.ne_of_adj hvw
    simp [A, L, Matrix.mul_apply, Function.swap, Fintype.sum_option, mul_ite, hv.symm]

private theorem thetaSubspace_dominates (G : SimpleGraph V)
    (Y : symmetricMatrices (Option V)) :
    ∃ A : thetaSubspace G, (A.val + Y).val.PosSemidef := by
  classical
  obtain ⟨A₀, hA₀⟩ := exists_posDef_thetaSubspace G
  have hpos := hA₀.isStrictlyPositive
  obtain ⟨r, hr, hrA⟩ := (CFC.exists_pos_algebraMap_le_iff A₀.val.val).mpr (fun _ hx => hpos.spectrum_pos hx)
  have hY : IsSelfAdjoint Y.val := by
    change Y.valᴴ = Y.val
    ext i j
    simpa [Matrix.conjTranspose_apply] using Y.property j i
  have hSym : Y.val.IsHermitian := hY
  let k : ℝ := ∑ i, |hSym.eigenvalues i|
  have hk : 0 ≤ k := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hbound : -algebraMap ℝ (Matrix (Option V) (Option V) ℝ) k ≤ Y.val := by
    rw [← map_neg]
    apply (algebraMap_le_iff_le_spectrum hY).mpr
    intro x hx
    rw [hSym.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    have hle : |hSym.eigenvalues i| ≤ k :=
      Finset.single_le_sum (fun j _ => abs_nonneg (hSym.eigenvalues j)) (Finset.mem_univ i)
    linarith [(neg_abs_le (hSym.eigenvalues i))]
  let t := k / r
  have ht : 0 ≤ t := div_nonneg hk hr.le
  refine ⟨t • A₀, ?_⟩
  change (t • A₀.val.val + Y.val).PosSemidef
  apply Matrix.nonneg_iff_posSemidef.mp
  have hscale := (Matrix.nonneg_iff_posSemidef.mpr
    ((Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hrA)).smul ht))
  rw [smul_sub, sub_nonneg] at hscale
  have he : t • algebraMap ℝ (Matrix (Option V) (Option V) ℝ) r =
      algebraMap ℝ (Matrix (Option V) (Option V) ℝ) k := by
    rw [Algebra.smul_def, ← map_mul, div_mul_cancel₀ _ hr.ne']
  rw [he] at hscale
  rw [← sub_neg_eq_add]
  exact sub_nonneg.mpr ((neg_le.mp hbound).trans hscale)

private noncomputable def symUnit [DecidableEq I] (i j : I) : symmetricMatrices I :=
  ⟨(1 / 2 : ℝ) • (Matrix.single i j 1 + Matrix.single j i 1), by
    intro k l
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.single_apply]
    rw [add_comm]
    simp [and_comm]⟩

private theorem positiveFunctional_matrix [DecidableEq I] (g : symmetricMatrices I →ₗ[ℝ] ℝ)
    (hg : ∀ A : symmetricMatrices I, A.val.PosSemidef → 0 ≤ g A) :
    ∃ B : Matrix I I ℝ, B.PosSemidef ∧ ∀ i j, B i j = g (symUnit i j) := by
  let e := symUnit (I := I)
  let B : Matrix I I ℝ := Matrix.of fun i j => g (e i j)
  have he (i j : I) : e i j = e j i := by
    apply Subtype.ext
    simp [e, symUnit, add_comm]
  refine ⟨B, Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_, fun _ _ => rfl⟩
  · ext i j
    simpa [B, Matrix.conjTranspose_apply] using congrArg g (he j i)
  · intro x
    let xx : symmetricMatrices I := ⟨Matrix.vecMulVec x x, by
      intro i j
      simp [Matrix.vecMulVec_apply, mul_comm]⟩
    have hxx : (∑ i, ∑ j, (x i * x j) • e i j) = xx := by
      apply Subtype.ext
      ext k l
      simp only [Submodule.coe_sum, Submodule.coe_smul, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.add_apply, smul_eq_mul, e, symUnit, xx, Matrix.vecMulVec_apply, Matrix.single_apply]
      simp_rw [mul_assoc, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp [mul_ite, ite_and, Finset.sum_ite_irrel, eq_comm]
      ring
    have h := hg xx (by simpa [xx] using Matrix.posSemidef_vecMulVec_self_star x)
    rw [← hxx] at h
    simpa [dotProduct, Matrix.mulVec, B, Finset.mul_sum, mul_left_comm, mul_comm, mul_assoc] using h

private theorem row_zero_of_diag_zero {A : Matrix I I ℝ} (hA : A.PosSemidef) {i : I}
    (hi : A i i = 0) (j : I) : A i j = 0 := by
  obtain ⟨b, hb⟩ := exists_gram hA
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (b i) (b j)
  simp only [sq, ← hb, hi, zero_mul] at h
  exact mul_self_eq_zero.mp (le_antisymm h (mul_self_nonneg _))

private noncomputable def thetaCost (u : V → ℝ) : symmetricMatrices (Option V) →ₗ[ℝ] ℝ where
  toFun A := A.val none none - ∑ v, u v * A.val (some v) (some v)
  map_add' A B := by
    change A.val none none + B.val none none - ∑ v, u v *
        (A.val (some v) (some v) + B.val (some v) (some v)) = _
    simp only [mul_add, Finset.sum_add_distrib]
    ring
  map_smul' t A := by
    change t * A.val none none - ∑ v, u v * (t * A.val (some v) (some v)) =
      t * (A.val none none - ∑ v, u v * A.val (some v) (some v))
    rw [mul_sub, Finset.mul_sum]
    simp_rw [mul_left_comm t]

private theorem thetaCost_nonneg {G : SimpleGraph V} {u : V → ℝ}
    (hu : ∀ w, InThetaBody G w → ∑ v, u v * w v ≤ 1)
    (A : thetaSubspace G) (hA : A.val.val.PosSemidef) : 0 ≤ thetaCost u A.val := by
  let a := A.val.val none none
  change 0 ≤ a - ∑ v, u v * A.val.val (some v) (some v)
  rcases (hA.diag_nonneg (i := none)).eq_or_lt' with ha | ha
  · have hd (v : V) : A.val.val (some v) (some v) = 0 :=
      (A.property.1 v).symm.trans (row_zero_of_diag_zero hA ha (some v))
    simp [hd, a, ha]
  · let D : Matrix (Option V) (Option V) ℝ := a⁻¹ • A.val.val
    have hD : ThetaMatrix G D :=
      ⟨hA.smul (inv_nonneg.mpr ha.le), by simpa [D, Matrix.smul_apply, a] using inv_mul_cancel₀ ha.ne',
        fun v => by simp [D, Matrix.smul_apply, A.property.1 v],
        fun v w h => by simp [D, Matrix.smul_apply, A.property.2 _ _ h]⟩
    have h := hu _ ⟨D, hD, fun _ => rfl⟩
    simp only [D, Matrix.smul_apply, smul_eq_mul, mul_left_comm _ a⁻¹, ← Finset.mul_sum] at h
    rw [← div_eq_inv_mul, div_le_iff₀ ha, one_mul] at h
    exact sub_nonneg.mpr h

/-- Lovász antiblocking for the exact bordered PSD definition of the theta body. -/
theorem thetaBody_antiblocker {G : SimpleGraph V} {u : V → ℝ} :
    InThetaBody G u ↔ (∀ v, 0 ≤ u v) ∧
      ∀ w, InThetaBody Gᶜ w → ∑ v, u v * w v ≤ 1 := by
  classical
  refine ⟨fun h => ⟨thetaBody_nonneg h, fun _ => thetaBody_dot_le_one h⟩, ?_⟩
  rintro ⟨hpos, hanti⟩
  obtain ⟨g, hg, hgpos⟩ := riesz_extension (psdCone (I := Option V))
    ((thetaCost u).toPMap (thetaSubspace Gᶜ))
    (fun A hA => thetaCost_nonneg hanti A hA) (thetaSubspace_dominates Gᶜ)
  obtain ⟨B, hB, hb⟩ := positiveFunctional_matrix g hgpos
  have h00mem : symUnit (I := Option V) none none ∈ thetaSubspace Gᶜ := by
    constructor
    · intro v; simp [symUnit, Matrix.smul_apply, Matrix.single_apply]
    · intro v w _; simp [symUnit, Matrix.smul_apply, Matrix.single_apply]
  have h00 : B none none = 1 := by
    rw [hb, hg ⟨_, h00mem⟩]
    change thetaCost u (symUnit none none) = 1
    norm_num [thetaCost, symUnit, Matrix.smul_apply, Matrix.single_apply]
  have hborder (v : V) : 2 * B none (some v) + B (some v) (some v) = -u v := by
    let E := (2 : ℝ) • symUnit none (some v) + symUnit (some v) (some v)
    have hmem : E ∈ thetaSubspace Gᶜ := by
      constructor
      · intro w
        by_cases h : v = w <;> norm_num [E, symUnit, Matrix.smul_apply, Matrix.single_apply, h]
      · intro i j hij
        have hne := (Gᶜ).ne_of_adj hij
        by_cases hi : v = i
        · have hj : v ≠ j := hi.trans_ne hne
          simp [E, symUnit, Matrix.smul_apply, Matrix.single_apply, hi, hne]
        · simp [E, symUnit, Matrix.smul_apply, Matrix.single_apply, hi, eq_comm]
    have h := hg ⟨E, hmem⟩
    have hD (j : V) : E.val (some j) (some j) = if j = v then 1 else 0 := by
      by_cases h : v = j
      · subst j
        norm_num [E, symUnit, Matrix.smul_apply, Matrix.single_apply]
      · norm_num [E, symUnit, Matrix.smul_apply, Matrix.single_apply, h, Ne.symm h]
    change g E = thetaCost u E at h
    rw [show g E = 2 * B none (some v) + B (some v) (some v) by
      simp [E, hb, smul_eq_mul]] at h
    change _ = E.val none none - ∑ j, u j * E.val (some j) (some j) at h
    rw [show E.val none none = 0 by simp [E, symUnit, Matrix.single_apply]] at h
    simpa [hD, mul_ite] using h
  have hz (i j : V) (hij : G.Adj i j) : B (some i) (some j) = 0 := by
    let E := symUnit (some i) (some j)
    have hdiag (v : V) : E.val (some v) (some v) = 0 := by
      have hn := G.ne_of_adj hij
      by_cases hv : i = v
      · have hv' : j ≠ v := by intro hh; exact hn (hv.trans hh.symm)
        simp [E, symUnit, Matrix.smul_apply, Matrix.single_apply, hv, hv']
      · simp [E, symUnit, Matrix.smul_apply, Matrix.single_apply, hv]
    have hmem : E ∈ thetaSubspace Gᶜ := by
      constructor
      · intro v; rw [hdiag]; simp [E, symUnit, Matrix.smul_apply, Matrix.single_apply]
      · intro v w hvw
        have ht : ¬ (i = v ∧ j = w) := by rintro ⟨rfl, rfl⟩; exact hvw.2 hij
        have ht' : ¬ (j = v ∧ i = w) := by rintro ⟨rfl, rfl⟩; exact hvw.2 (G.adj_symm hij)
        simp [E, symUnit, Matrix.smul_apply, Matrix.single_apply, ht, ht']
    rw [hb, hg ⟨E, hmem⟩]
    change E.val none none - (∑ v, u v * E.val (some v) (some v)) = 0
    simp only [hdiag, mul_zero, Finset.sum_const_zero, sub_zero]
    simp [E, symUnit, Matrix.single_apply]
  let s : Option V → ℝ := fun i => i.elim 1 (fun v => B none (some v) / B (some v) (some v))
  let D := Matrix.diagonal s
  let A := Dᴴ * B * D
  have hA : A.PosSemidef := hB.conjTranspose_mul_mul_same D
  have hAij (i j) : A i j = s i * B i j * s j := by
    have hD' : Dᴴ = D := by
      ext i j
      by_cases h : i = j
      · subst j
        simp [D]
      · simp [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne, h, Ne.symm h]
    simp [A, D, hD', Matrix.diagonal_mul, Matrix.mul_diagonal]
  have h0 (v : V) : A none (some v) = A (some v) (some v) := by
    rw [hAij, hAij]
    by_cases h : B (some v) (some v) = 0
    · simp [s, h]
    · change 1 * B none (some v) * (B none (some v) / B (some v) (some v)) = _
      dsimp [s]
      field_simp
  have hD : InThetaBody G (fun v => A (some v) (some v)) :=
    ⟨A, ⟨hA, by simp [hAij, s, h00], h0, fun i j hij => by simp [hAij, hz i j hij]⟩, fun _ => rfl⟩
  apply thetaBody_downward hD hpos
  intro v
  rcases (hB.diag_nonneg (i := some v)).eq_or_lt' with hd | hd
  · have he := row_zero_of_diag_zero hB hd none
    rw [psd_comm hB] at he
    have hv := hborder v
    rw [he, hd] at hv
    simp [hAij, s, hd]
    linarith
  · rw [hAij]
    change u v ≤ (B none (some v) / B (some v) (some v)) * B (some v) (some v) *
      (B none (some v) / B (some v) (some v))
    rw [div_mul_cancel₀ _ hd.ne', ← mul_div_assoc, le_div_iff₀ hd]
    have h := hborder v
    have he : B none (some v) = -(u v + B (some v) (some v)) / 2 := by linarith
    rw [he]
    nlinarith [sq_nonneg (B (some v) (some v) - u v)]


/-- The maximum sum of theta-body coordinates equals the frozen Lovász theta
number, and a PSD witness attains the maximum. -/
theorem lovaszTheta_attained [Nonempty V] (G : SimpleGraph V) :
    ∃ u : V → ℝ, InThetaBody G u ∧ ∑ v, u v = lovaszTheta G ∧
      ∀ z, InThetaBody G z → ∑ v, z v ≤ lovaszTheta G := by
  classical
  obtain ⟨s, hs, hconst, he, hmax⟩ := lovaszTheta_constant G
  have hbound (z : V → ℝ) (hz : InThetaBody G z) : ∑ v, z v ≤ lovaszTheta G := by
    have h := thetaBody_dot_le_one hz hconst
    simp only [← Finset.sum_mul] at h
    rw [he, inv_eq_one_div, le_div_iff₀ hs]
    exact h
  have hne : ({v | InThetaBody G v} : Set (V → ℝ)).Nonempty :=
    ⟨_, thetaBody_indicator (fun _ => False) (by simp)⟩
  obtain ⟨u, hu, hm⟩ := (thetaBody_isCompact G).exists_isMaxOn hne
    (continuous_finsetSum _ (fun v _ => continuous_apply v)).continuousOn
  let t : ℝ := ∑ v, u v
  have ht : 0 < t := by
    let v₀ : V := Classical.arbitrary V
    have hv₀ := thetaBody_indicator (G := G) (fun v => v = v₀)
      (by rintro a b hab rfl rfl; exact G.loopless.irrefl _ hab)
    have hh : (∑ v, if v = v₀ then (1 : ℝ) else 0) ≤ t := hm hv₀
    simpa using (zero_lt_one.trans_le (by simpa using hh : (1 : ℝ) ≤ t))
  have htc : InThetaBody Gᶜ (fun _ => t⁻¹) := by
    apply thetaBody_antiblocker.mpr
    refine ⟨fun _ => inv_nonneg.mpr ht.le, ?_⟩
    intro z hz
    have h : ∑ v, z v ≤ t := hm (by simpa using hz : z ∈ {v | InThetaBody G v})
    simp_rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr ht.le)).trans_eq (inv_mul_cancel₀ ht.ne')
  refine ⟨u, hu, le_antisymm (hbound u hu) ?_, hbound⟩
  rw [he]
  exact inv_le_of_inv_le₀ ht (hmax _ htc)

/-- The bordered spectrahedron has a strictly feasible point. -/
theorem exists_posDef_thetaMatrix (G : SimpleGraph V) :
    ∃ A : Matrix (Option V) (Option V) ℝ, ThetaMatrix G A ∧ A.PosDef := by
  obtain ⟨B, hB⟩ := exists_posDef_thetaSubspace G
  let t := B.val.val none none
  have ht : 0 < t := hB.diag_pos
  let A := t⁻¹ • B.val.val
  have hA : A.PosDef := hB.smul (inv_pos.mpr ht)
  refine ⟨A, ⟨hA.posSemidef, ?_, ?_, ?_⟩, hA⟩
  · change t⁻¹ * t = 1
    exact inv_mul_cancel₀ ht.ne'
  · intro v
    simp [A, Matrix.smul_apply, B.property.1 v]
  · intro v w h
    simp [A, Matrix.smul_apply, B.property.2 _ _ h]

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse
