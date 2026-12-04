import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.LindbladOperational
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Tensoring a probe matrix with a finite noiseless identity is a
contractive unital ⋆-algebra homomorphism. -/

open scoped BigOperators Matrix Matrix.Norms.L2Operator Kronecker

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {P A : Type*} [Fintype P] [DecidableEq P] [Fintype A] [DecidableEq A]

private theorem withNoiselessAncilla_eq_kronecker (X : Matrix P P ℂ) :
    withNoiselessAncilla (A := A) X = X ⊗ₖ (1 : Matrix A A ℂ) := by
  ext p q
  by_cases h : p.2 = q.2 <;> simp [withNoiselessAncilla,Matrix.kronecker_apply,Matrix.one_apply,h]

/-- The probe-to-retained-system embedding is precisely tensoring
with the identity, presented as a unital ⋆-algebra homomorphism. -/
def withNoiselessAncillaHom : Matrix P P ℂ →⋆ₐ[ℂ] Matrix (P × A) (P × A) ℂ where
  toFun := withNoiselessAncilla
  map_zero' := by ext p q; simp [withNoiselessAncilla]
  map_one' := by rw [withNoiselessAncilla_eq_kronecker,Matrix.one_kronecker_one]
  map_add' X Y := by ext p q; by_cases h : p.2=q.2 <;> simp [withNoiselessAncilla,h]
  map_mul' X Y := by
    simp only [withNoiselessAncilla_eq_kronecker,← Matrix.mul_kronecker_mul,Matrix.one_mul]
  commutes' c := by
    ext p q
    simp [withNoiselessAncilla,Algebra.algebraMap_eq_smul_one,Matrix.one_apply,Prod.ext_iff]
    split <;> split <;> simp_all
  map_star' X := by
    change withNoiselessAncilla (A := A) Xᴴ = (withNoiselessAncilla (A := A) X)ᴴ
    simp only [withNoiselessAncilla_eq_kronecker,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]

@[simp] theorem withNoiselessAncillaHom_apply (X : Matrix P P ℂ) :
    withNoiselessAncillaHom (A := A) X = withNoiselessAncilla X := rfl

/-- Retaining a noiseless finite ancilla does not loosen the
operator-norm coefficient of the adaptive upper bound. -/
theorem norm_withNoiselessAncilla_le (X : Matrix P P ℂ) :
    ‖withNoiselessAncilla (A := A) X‖ ≤ ‖X‖ :=
  NonUnitalStarAlgHom.norm_apply_le (withNoiselessAncillaHom (P := P) (A := A)) X

/-- A change of numbering by a finite basis equivalence preserves the
matrix operator norm. -/
theorem norm_matrix_reindex_eq {T : Type*} [Fintype T] [DecidableEq T] (e : P ≃ T)
    (X : Matrix P P ℂ) : ‖Matrix.reindex e e X‖ = ‖X‖ :=
  StarAlgEquiv.norm_map (Matrix.reindexStarAlgEquiv ℂ ℂ e) X

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
