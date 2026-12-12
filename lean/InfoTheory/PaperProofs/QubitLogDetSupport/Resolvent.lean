import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# The resolvent comparison for the fourth-order log determinant remainder
-/

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix

namespace InfoTheory.PaperProofs.QubitLogDet

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem coe_units_inv (A : (Matrix ι ι ℂ)ˣ) :
    (↑(A⁻¹) : Matrix ι ι ℂ) = (↑A : Matrix ι ι ℂ)⁻¹ :=
  (Matrix.inv_eq_right_inv (Units.mul_inv A)).symm

/-- The fourth-power weighted trace of the resolvent decreases when the
positive definite denominator increases in Loewner order. -/
theorem trace_fourth_mul_inv_antitone {X A B : Matrix ι ι ℂ}
    (hX : X.IsHermitian) (hA : A.PosDef) (hAB : (B - A).PosSemidef) :
    (X ^ 4 * B⁻¹).trace.re ≤ (X ^ 4 * A⁻¹).trace.re := by
  have hB : B.PosDef := by
    rw [← sub_add_cancel B A]
    exact PosDef.posSemidef_add hAB hA
  obtain ⟨a, rfl⟩ := hA.posSemidef.posDef_iff_isUnit.mp hA
  obtain ⟨b, rfl⟩ := hB.posSemidef.posDef_iff_isUnit.mp hB
  have hinv := CStarAlgebra.inv_le_inv (a := a) (b := b) hA.posSemidef.nonneg (Matrix.le_iff.mpr hAB)
  simp only [coe_units_inv] at hinv
  have hdiff := Matrix.le_iff.mp hinv
  have htrace := (hdiff.conjTranspose_mul_mul_same (X ^ 2)).trace_nonneg
  have hX2 : (X ^ 2)ᴴ = X ^ 2 := by rw [pow_two, conjTranspose_mul, hX.eq]
  have hnonneg := (Complex.nonneg_iff.mp htrace).1
  rw [hX2, Matrix.trace_mul_cycle, ← pow_add, show 2 + 2 = 4 by decide,
    mul_sub, Matrix.trace_sub, Complex.sub_re] at hnonneg
  exact sub_nonneg.mp hnonneg

end InfoTheory.PaperProofs.QubitLogDet

run_cmd do
  let result := ``InfoTheory.PaperProofs.QubitLogDet.trace_fourth_mul_inv_antitone
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"
