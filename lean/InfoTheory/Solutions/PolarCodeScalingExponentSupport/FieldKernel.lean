import InfoTheory.Solutions.PolarCodeScalingExponentSupport.Translation
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The scalar-multiplication kernel ensemble

Multiplication by a nonzero field element is invertible over the binary
base field. The actions on nonzero rows and nonzero columns are both
transitive in every binary basis.
-/

open scoped BigOperators Matrix

namespace InfoTheory.Solutions.PolarCodeScalingExponent
open Problems.PolarCodeScalingExponent

variable {F : Type*} [Field F] [Algebra (ZMod 2) F] {ℓ : ℕ}

/-- Matrix whose rows are coordinates of the images of the standard basis
vectors under multiplication by `a`. -/
noncomputable def multiplicationKernel (E : (Fin ℓ → ZMod 2) ≃ₗ[ZMod 2] F) (a : F) :
    Matrix (Fin ℓ) (Fin ℓ) (ZMod 2) :=
  fun i j => E.symm (a * E (Pi.single i 1)) j

theorem multiplicationKernel_row
    (E : (Fin ℓ → ZMod 2) ≃ₗ[ZMod 2] F) (a : F) (x : Fin ℓ → ZMod 2) :
    x ᵥ* multiplicationKernel E a = E.symm (a * E x) := by
  classical
  let L : (Fin ℓ → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2) :=
    E.symm.toLinearMap.comp ((LinearMap.mulLeft (ZMod 2) a).comp E.toLinearMap)
  have hsingle : (∑ i : Fin ℓ, x i • Pi.single i (1 : ZMod 2)) = x := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Pi.single_apply, hi, Ne.symm hi]
    · simp
  have h := congrArg L hsingle
  rw [map_sum] at h
  simp_rw [map_smul] at h
  funext j
  have hj := congrFun h j
  change dotProduct x (fun i => multiplicationKernel E a i j) = L x j
  simpa only [Finset.sum_apply, Finset.sum_apply', Pi.smul_apply, smul_eq_mul, dotProduct, L,
    multiplicationKernel, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.mulLeft_apply] using hj

/-- The identity field multiplier has identity matrix. -/
theorem multiplicationKernel_one (E : (Fin ℓ → ZMod 2) ≃ₗ[ZMod 2] F) :
    multiplicationKernel E 1 = 1 := by
  ext i j
  simp [multiplicationKernel, Matrix.one_apply, Pi.single_apply, eq_comm]

/-- Multiplication of field elements composes the corresponding binary matrices. -/
theorem multiplicationKernel_mul (E : (Fin ℓ → ZMod 2) ≃ₗ[ZMod 2] F) (a b : F) :
    multiplicationKernel E a * multiplicationKernel E b = multiplicationKernel E (a * b) := by
  ext i j
  let x : Fin ℓ → ZMod 2 := Pi.single i 1
  have h : x ᵥ* (multiplicationKernel E a * multiplicationKernel E b) =
      x ᵥ* multiplicationKernel E (a * b) := by
    rw [← Matrix.vecMul_vecMul, multiplicationKernel_row, multiplicationKernel_row, multiplicationKernel_row]
    simp [mul_assoc, mul_left_comm]
  have h' := congrFun h j
  simpa [x, Matrix.vecMul, dotProduct, Pi.single_apply] using h'

private theorem multiplicationKernel_sub (E : (Fin ℓ → ZMod 2) ≃ₗ[ZMod 2] F) (a b : F) :
    multiplicationKernel E a - multiplicationKernel E b = multiplicationKernel E (a - b) := by
  ext i j
  simp [multiplicationKernel, sub_mul]

/-- The field multiplier's inverse is a right inverse in the frozen convention. -/
theorem multiplicationKernel_invertible
    (E : (Fin ℓ → ZMod 2) ≃ₗ[ZMod 2] F) {a : F} (ha : a ≠ 0) :
    IsInvertibleKernel ℓ (multiplicationKernel E a) := by
  refine ⟨multiplicationKernel E a⁻¹, fun i j => ?_⟩
  have h : multiplicationKernel E a * multiplicationKernel E a⁻¹ =
      (1 : Matrix (Fin ℓ) (Fin ℓ) (ZMod 2)) := by
    rw [multiplicationKernel_mul, mul_inv_cancel₀ ha, multiplicationKernel_one]
  simpa only [Matrix.mul_apply, Matrix.one_apply] using congrFun₂ h i j

/-- Multiplying any fixed nonzero row by the field multiplier runs through
every nonzero row exactly once. -/
noncomputable def multiplicationKernel_rowOrbit
    (E : (Fin ℓ → ZMod 2) ≃ₗ[ZMod 2] F) (x : Fin ℓ → ZMod 2) (hx : x ≠ 0) :
    {a : F // a ≠ 0} ≃ {v : Fin ℓ → ZMod 2 // v ≠ 0} where
  toFun a := ⟨x ᵥ* multiplicationKernel E a.val, by
    rw [multiplicationKernel_row]
    intro h
    have hh : E x ≠ 0 := fun e => hx (E.injective (e.trans (map_zero E).symm))
    apply mul_ne_zero a.property hh
    simpa using congrArg E h⟩
  invFun v := ⟨E v.val / E x, by
    have hv : E v.val ≠ 0 := fun h => v.property (E.injective (h.trans (map_zero E).symm))
    have hh : E x ≠ 0 := fun e => hx (E.injective (e.trans (map_zero E).symm))
    exact div_ne_zero hv hh⟩
  left_inv a := by
    apply Subtype.ext
    simp [multiplicationKernel_row, show E x ≠ 0 from fun h =>
      hx (E.injective (h.trans (map_zero E).symm))]
  right_inv v := by
    apply Subtype.ext
    simp [multiplicationKernel_row, show E x ≠ 0 from fun h =>
      hx (E.injective (h.trans (map_zero E).symm))]

private theorem multiplicationKernel_column_ne_zero
    (E : (Fin ℓ → ZMod 2) ≃ₗ[ZMod 2] F) {a : F} (ha : a ≠ 0)
    {v : Fin ℓ → ZMod 2} (hv : v ≠ 0) :
    multiplicationKernel E a *ᵥ v ≠ 0 := by
  intro h
  have hh := congrArg (fun x => multiplicationKernel E a⁻¹ *ᵥ x) h
  rw [Matrix.mulVec_mulVec, multiplicationKernel_mul, inv_mul_cancel₀ ha,
    multiplicationKernel_one, Matrix.one_mulVec, Matrix.mulVec_zero] at hh
  exact hv hh

/-- Multiplying any fixed nonzero column by the field multiplier also runs
through every nonzero column exactly once. -/
noncomputable def multiplicationKernel_columnOrbit [Finite F]
    (E : (Fin ℓ → ZMod 2) ≃ₗ[ZMod 2] F) (v : Fin ℓ → ZMod 2) (hv : v ≠ 0) :
    {a : F // a ≠ 0} ≃ {x : Fin ℓ → ZMod 2 // x ≠ 0} := by
  let f : {a : F // a ≠ 0} → {x : Fin ℓ → ZMod 2 // x ≠ 0} :=
    fun a => ⟨multiplicationKernel E a.val *ᵥ v, multiplicationKernel_column_ne_zero E a.property hv⟩
  letI : Fintype F := Fintype.ofFinite F
  classical
  apply Equiv.ofBijective f (Fintype.bijective_iff_injective_and_card f |>.mpr ⟨?_, ?_⟩)
  · intro a b h
    have hh := congrArg Subtype.val h
    change multiplicationKernel E a.val *ᵥ v = multiplicationKernel E b.val *ᵥ v at hh
    apply Subtype.ext
    by_contra! hab
    have hn := multiplicationKernel_column_ne_zero E (sub_ne_zero.mpr hab) hv
    rw [← multiplicationKernel_sub, Matrix.sub_mulVec, hh, sub_self] at hn
    exact hn rfl
  · exact Fintype.card_congr (multiplicationKernel_rowOrbit E v hv)

/-- Binary coordinates for the field of size `2^ℓ`. -/
noncomputable def binaryFieldCoordinates (ℓ : ℕ) (hℓ : 0 < ℓ) :
    (Fin ℓ → ZMod 2) ≃ₗ[ZMod 2] GaloisField 2 ℓ :=
  (Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 ℓ) (GaloisField.finrank 2 hℓ.ne')).equivFun.symm

run_cmd do
  for decl in [``multiplicationKernel_invertible, ``multiplicationKernel_rowOrbit,
      ``multiplicationKernel_columnOrbit, ``binaryFieldCoordinates] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
