import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.GraphProducts
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank

open InfoTheory InfoTheory.Problems.GraphEntropySubadditivity
open scoped Kronecker

namespace InfoTheory.PaperProofs.WitsenhausenForestSubadditivity

variable {V : Type*} [Fintype V]

/-- A fitting matrix has nonzero diagonal and vanishes on distinct nonadjacent
vertices. The matrix need not be symmetric. -/
def MatrixFits {F : Type*} [Field F] (G : SimpleGraph V) (A : Matrix V V F) : Prop :=
  (∀ v, A v v ≠ 0) ∧ (∀ v w, v ≠ w → ¬ G.Adj v w → A v w = 0)

/-- Haemers's minrank over an arbitrary field. -/
noncomputable def haemersMinrank (F : Type*) [Field F] (G : SimpleGraph V) : ℕ :=
  sInf {r | ∃ A : Matrix V V F, MatrixFits G A ∧ A.rank = r}

private theorem minrank_exists (F : Type*) [Field F] (G : SimpleGraph V) :
    ∃ A : Matrix V V F, MatrixFits G A ∧ A.rank = haemersMinrank F G := by
  classical
  unfold haemersMinrank
  have hn : {r | ∃ A : Matrix V V F, MatrixFits G A ∧ A.rank = r}.Nonempty :=
    ⟨_, 1, ⟨fun v => by simp, fun v w hne _ => by simp [hne]⟩, rfl⟩
  exact Nat.sInf_mem hn

private theorem matrix_rank_factor {F : Type*} [Field F] (A : Matrix V V F) :
    ∃ (L : Matrix V (Fin A.rank) F) (R : Matrix (Fin A.rank) V F), L * R = A := by
  classical
  let f := A.mulVecLin
  let e : LinearMap.range f ≃ₗ[F] (Fin A.rank → F) :=
    (Module.finBasis F (LinearMap.range f)).equivFun
  let left := (LinearMap.range f).subtype.comp e.symm.toLinearMap
  let right := e.toLinearMap.comp f.rangeRestrict
  have hcomp : left.comp right = f := by
    ext x
    simp [left, right]
  refine ⟨LinearMap.toMatrix' left, LinearMap.toMatrix' right, ?_⟩
  rw [← LinearMap.toMatrix'_comp, hcomp]
  exact LinearMap.toMatrix'_toLin' A

private theorem matrix_rank_kronecker_le {F : Type*} [Field F] (A B : Matrix V V F) :
    (A ⊗ₖ B).rank ≤ A.rank * B.rank := by
  classical
  obtain ⟨L, R, hA⟩ := matrix_rank_factor A
  obtain ⟨M, N, hB⟩ := matrix_rank_factor B
  calc
    (A ⊗ₖ B).rank = ((L ⊗ₖ M) * (R ⊗ₖ N)).rank := by
      rw [← Matrix.mul_kronecker_mul, hA, hB]
    _ ≤ (R ⊗ₖ N).rank := Matrix.rank_mul_le_right _ _
    _ ≤ Fintype.card (Fin A.rank × Fin B.rank) := Matrix.rank_le_card_height _
    _ = _ := by simp

/-- The minrank inequality in Proposition 1. The entrywise product is
the restriction of the Kronecker product to diagonal vertices. -/
theorem haemersMinrank_compl_union_le (F : Type*) [Field F] (G H : SimpleGraph V) :
    haemersMinrank F (graphUnion G H)ᶜ ≤
      haemersMinrank F Gᶜ * haemersMinrank F Hᶜ := by
  classical
  obtain ⟨A, hA, rflA⟩ := minrank_exists F Gᶜ
  obtain ⟨B, hB, rflB⟩ := minrank_exists F Hᶜ
  let C := (A ⊗ₖ B).submatrix (fun v => (v,v)) (fun v => (v,v))
  have hC : MatrixFits (graphUnion G H)ᶜ C := by
    refine ⟨fun v => mul_ne_zero (hA.1 v) (hB.1 v), ?_⟩
    intro v w hne h
    have hUnion : G.Adj v w ∨ H.Adj v w := by
      by_contra hn
      exact h ⟨hne, hn⟩
    change A v w * B v w = 0
    rcases hUnion with he | he
    · rw [hA.2 v w hne (fun hCompl => hCompl.2 he), zero_mul]
    · rw [hB.2 v w hne (fun hCompl => hCompl.2 he), mul_zero]
  rw [← rflA, ← rflB]
  have hmin : haemersMinrank F (graphUnion G H)ᶜ ≤ C.rank := by
    unfold haemersMinrank
    exact Nat.sInf_le (show C.rank ∈ {r | ∃ A : Matrix V V F,
      MatrixFits (graphUnion G H)ᶜ A ∧ A.rank = r} from ⟨C, hC, rfl⟩)
  exact hmin.trans
    ((Matrix.rank_submatrix_le (A ⊗ₖ B) _ _).trans (matrix_rank_kronecker_le A B))

end InfoTheory.PaperProofs.WitsenhausenForestSubadditivity
