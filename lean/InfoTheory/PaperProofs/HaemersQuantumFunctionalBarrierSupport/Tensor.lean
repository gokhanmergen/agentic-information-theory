import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.Minrank

/-! Finite coefficient tensors, fitting, and partition and slice decompositions. -/

namespace InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrier

open WitsenhausenForestSubadditivity (MatrixFits haemersMinrank)
open scoped BigOperators

abbrev Tensor (d : ℕ) (V F : Type*) := (Fin d → V) → F

/-- Every pair of entries in a nonzero coefficient must be equal or adjacent. -/
def CliqueFits {d : ℕ} {V F : Type*} [Field F] (G : SimpleGraph V)
    (T : Tensor d V F) : Prop :=
  (∀ v, T (fun _ => v) ≠ 0) ∧
  ∀ x, T x ≠ 0 → ∀ i j, x i = x j ∨ G.Adj (x i) (x j)

def DependsOn {d : ℕ} {V F : Type*} (s : Finset (Fin d)) (f : Tensor d V F) : Prop :=
  ∀ ⦃x y⦄, (∀ i ∈ s, x i = y i) → f x = f y

/-- A partition-rank-one summand. Orient the cut by keeping leg zero on its left. -/
structure CutTerm (d : ℕ) (V F : Type*) where
  cut : Finset (Fin (d + 1))
  first_mem : 0 ∈ cut
  other : ∃ i, i ∉ cut
  left : Tensor (d + 1) V F
  right : Tensor (d + 1) V F
  left_dep : DependsOn cut left
  right_dep : DependsOn cutᶜ right

def CutTerm.eval {d : ℕ} {V F : Type*} [Mul F] (t : CutTerm d V F) :
    Tensor (d + 1) V F := fun x => t.left x * t.right x

def CutTerm.IsSlice {d : ℕ} {V F : Type*} (t : CutTerm d V F) : Prop :=
  t.cut.card = 1 ∨ t.cutᶜ.card = 1

def Decomposes {d : ℕ} {V F : Type*} [Field F] (T : Tensor (d + 1) V F)
    {I : Type*} [Fintype I] (terms : I → CutTerm d V F) : Prop :=
  ∀ x, T x = ∑ i, (terms i).eval x

def HasPartitionDecomp {d : ℕ} {V F : Type*} [Field F]
    (T : Tensor (d + 1) V F) (r : ℕ) : Prop :=
  ∃ terms : Fin r → CutTerm d V F, Decomposes T terms

def HasSliceDecomp {d : ℕ} {V F : Type*} [Field F]
    (T : Tensor (d + 1) V F) (r : ℕ) : Prop :=
  ∃ terms : Fin r → CutTerm d V F, Decomposes T terms ∧ ∀ i, (terms i).IsSlice

noncomputable def partitionRank {d : ℕ} {V F : Type*} [Field F]
    (T : Tensor (d + 2) V F) : ℕ := sInf {r | HasPartitionDecomp T r}

noncomputable def sliceRank {d : ℕ} {V F : Type*} [Field F]
    (T : Tensor (d + 2) V F) : ℕ := sInf {r | HasSliceDecomp T r}

private def firstSlice {d : ℕ} {V F : Type*} (a : V → F) (b : Tensor (d + 1) V F) :
    CutTerm (d + 1) V F where
  cut := {0}
  first_mem := by simp
  other := ⟨Fin.succ 0, by simp⟩
  left := fun x => a (x 0)
  right := fun x => b (fun i => x i.succ)
  left_dep := by
    intro x y h
    exact congrArg a (h 0 (by simp))
  right_dep := by
    intro x y h
    exact congrArg b (funext fun i => h i.succ (by simp))

private theorem hasSliceDecomp_card {d : ℕ} {V F : Type*} [Fintype V] [Field F]
    (T : Tensor (d + 2) V F) : HasSliceDecomp T (Fintype.card V) := by
  classical
  let e := Fintype.equivFin V
  refine ⟨fun i => firstSlice (fun v => if v = e.symm i then 1 else 0)
    (fun x => T (Fin.cons (e.symm i) x)), ?_, fun _ => Or.inl (by simp [firstSlice])⟩
  intro x
  rw [Finset.sum_eq_single (e (x 0))]
  · have he : Fin.cons (x 0) (fun i => x i.succ) = x := Fin.cons_self_tail x
    simp [CutTerm.eval, firstSlice, he]
  · intro i _ hi
    have h : x 0 ≠ e.symm i := fun he => hi ((e.symm_apply_eq).mp he.symm)
    simp [CutTerm.eval, firstSlice, h]
  · simp

theorem hasSliceDecomp_sliceRank {d : ℕ} {V F : Type*} [Fintype V] [Field F]
    (T : Tensor (d + 2) V F) : HasSliceDecomp T (sliceRank T) :=
  Nat.sInf_mem (s := {r | HasSliceDecomp T r}) ⟨_, hasSliceDecomp_card T⟩

theorem sliceRank_le_card {d : ℕ} {V F : Type*} [Fintype V] [Field F]
    (T : Tensor (d + 2) V F) : sliceRank T ≤ Fintype.card V :=
  Nat.sInf_le (s := {r | HasSliceDecomp T r}) (hasSliceDecomp_card T)

theorem hasPartitionDecomp_partitionRank {d : ℕ} {V F : Type*} [Fintype V] [Field F]
    (T : Tensor (d + 2) V F) : HasPartitionDecomp T (partitionRank T) := by
  obtain ⟨terms, h, _⟩ := hasSliceDecomp_sliceRank T
  exact Nat.sInf_mem (s := {r | HasPartitionDecomp T r}) ⟨_, terms, h⟩

theorem partitionRank_le_sliceRank {d : ℕ} {V F : Type*} [Fintype V] [Field F]
    (T : Tensor (d + 2) V F) : partitionRank T ≤ sliceRank T := by
  obtain ⟨terms, h, _⟩ := hasSliceDecomp_sliceRank T
  exact Nat.sInf_le (show HasPartitionDecomp T (sliceRank T) from ⟨terms, h⟩)

theorem matrixFits_minrank {V F : Type*} [Fintype V] [Field F] (G : SimpleGraph V) :
    ∃ A : Matrix V V F, MatrixFits G A ∧ A.rank = haemersMinrank F G := by
  classical
  unfold haemersMinrank
  exact Nat.sInf_mem (s := {r | ∃ A : Matrix V V F, MatrixFits G A ∧ A.rank = r}) ⟨_, 1, ⟨fun v => by simp, fun v w hne _ => by simp [hne]⟩, rfl⟩

theorem minrank_le_matrixRank {V F : Type*} [Fintype V] [Field F]
    {G : SimpleGraph V} {A : Matrix V V F} (hA : MatrixFits G A) :
    haemersMinrank F G ≤ A.rank :=
  Nat.sInf_le (show A.rank ∈ {r | ∃ A : Matrix V V F, MatrixFits G A ∧ A.rank = r}
    from ⟨A, hA, rfl⟩)

theorem matrix_rank_factor {V W F : Type*} [Fintype V] [Fintype W] [Field F]
    (A : Matrix V W F) :
    ∃ (L : Matrix V (Fin A.rank) F) (R : Matrix (Fin A.rank) W F), L * R = A := by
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

open scoped Classical in
/-- Lift a matrix, repeating its column index on the last `d + 1` legs. -/
noncomputable def matrixLift {V F : Type*} [Field F] (d : ℕ) (A : Matrix V V F) :
    Tensor (d + 2) V F :=
  fun x => if ∀ i : Fin (d + 1), x i.succ = x (Fin.succ 0)
    then A (x 0) (x (Fin.succ 0)) else 0

theorem cliqueFits_matrixLift {V F : Type*} [Field F] {G : SimpleGraph V}
    {A : Matrix V V F} (hA : MatrixFits G A) (d : ℕ) :
    CliqueFits G (matrixLift d A) := by
  classical
  refine ⟨fun v => by simpa [matrixLift] using hA.1 v, ?_⟩
  intro x h i j
  unfold matrixLift at h
  split at h <;> rename_i he
  · have hc : x 0 = x (Fin.succ 0) ∨ G.Adj (x 0) (x (Fin.succ 0)) := by
      by_contra! hn
      exact h (hA.2 _ _ hn.1 hn.2)
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact Or.inl rfl
    · simpa only [he] using hc
    · simpa only [he, eq_comm, G.adj_comm] using hc
    · exact Or.inl ((he _).trans (he _).symm)
  · contradiction

/-- The matrix that separates the first leg from the remaining legs. -/
def firstFlattening {V F : Type*} (d : ℕ) (T : Tensor (d + 2) V F) :
    Matrix V (Fin (d + 1) → V) F := fun v x => T (Fin.cons v x)

theorem matrixLift_flattening_rank {V F : Type*} [Fintype V] [Field F]
    (A : Matrix V V F) (d : ℕ) : (firstFlattening d (matrixLift d A)).rank = A.rank := by
  classical
  let M := firstFlattening d (matrixLift d A)
  have hcol : M.submatrix id (fun v : V => fun _ => v) = A := by
    ext v w
    simp [M, firstFlattening, matrixLift]
  obtain ⟨L, R, hLR⟩ := matrix_rank_factor A
  let P : Matrix (Fin A.rank) (Fin (d + 1) → V) F :=
    fun i x => if ∀ j, x j = x 0 then R i (x 0) else 0
  have he : L * P = M := by
    ext v x
    rw [Matrix.mul_apply]
    simp only [P, M, firstFlattening, matrixLift, Fin.cons_succ, Fin.cons_zero]
    split_ifs
    · exact congrArg (fun N : Matrix V V F => N v (x 0)) hLR
    · simp
  change M.rank = A.rank
  refine le_antisymm ?_ ?_
  · rw [← he]
    exact (Matrix.rank_mul_le_left L P).trans (by simpa using Matrix.rank_le_card_width L)
  · exact (congrArg Matrix.rank hcol).symm.trans_le (M.rank_submatrix_le _ _)

theorem sliceRank_matrixLift_le {V F : Type*} [Fintype V] [Field F]
    (A : Matrix V V F) (d : ℕ) : sliceRank (matrixLift d A) ≤ A.rank := by
  classical
  obtain ⟨L, R, hLR⟩ := matrix_rank_factor A
  apply Nat.sInf_le (s := {r | HasSliceDecomp (matrixLift d A) r})
  refine ⟨fun i => firstSlice (fun v => L v i)
    (fun y => if ∀ j, y j = y 0 then R i (y 0) else 0), ?_, ?_⟩
  · intro x
    simp only [matrixLift, CutTerm.eval, firstSlice]
    split_ifs
    · exact (congrArg (fun M : Matrix V V F => M (x 0) (x (Fin.succ 0))) hLR).symm
    · simp
  · exact fun i => Or.inl (by simp [firstSlice])

end InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrier
