import InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrierSupport.Powers
import Mathlib.Algebra.Order.Floor.Semiring

/-! Fractional Haemers representations and the scalar diagonal-block recurrence. -/

namespace InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrier

open WitsenhausenForestSubadditivity (MatrixFits haemersMinrank)
open InfoTheory
open scoped BigOperators

def matrixBlock {V W U F : Type*} (M : Matrix (V × W) (V × U) F) (v w : V) :
    Matrix W U F := fun i j => M (v, i) (w, j)

def FractionalFits {V F : Type*} [Field F] (G : SimpleGraph V) {b : ℕ}
    (M : Matrix (V × Fin b) (V × Fin b) F) : Prop :=
  (∀ v, matrixBlock M v v = 1) ∧
  ∀ v w, v ≠ w → ¬ G.Adj v w → matrixBlock M v w = 0

noncomputable def fractionalMinrank {V : Type*} [Fintype V] (F : Type*) [Field F]
    (G : SimpleGraph V) : ℝ :=
  sInf {r | ∃ (b : ℕ) (M : Matrix (V × Fin b) (V × Fin b) F),
    0 < b ∧ FractionalFits G M ∧ r = (M.rank : ℝ) / (b : ℝ)}

theorem fractionalMinrank_le {V F : Type*} [Fintype V] [Field F] {G : SimpleGraph V}
    {b : ℕ} {M : Matrix (V × Fin b) (V × Fin b) F} (hb : 0 < b) (hM : FractionalFits G M) :
    fractionalMinrank F G ≤ (M.rank : ℝ) / (b : ℝ) := by
  unfold fractionalMinrank
  apply csInf_le _ (show (M.rank : ℝ) / (b : ℝ) ∈ {r | ∃ (b : ℕ)
    (M : Matrix (_ × Fin b) (_ × Fin b) F),
    0 < b ∧ FractionalFits G M ∧ r = (M.rank : ℝ) / (b : ℝ)} from ⟨b, M, hb, hM, rfl⟩)
  exact ⟨0, by rintro _ ⟨b, M, hb, _, rfl⟩; positivity⟩

private theorem compress_diagonal {W F : Type*} [Fintype W] [Field F]
    (A : Matrix W W F) {b : ℕ} (hb : b ≤ A.rank) :
    ∃ (L : Matrix (Fin b) W F) (R : Matrix W (Fin b) F), L * A * R = 1 := by
  classical
  obtain ⟨X, Y, e, _, _, he⟩ := Matrix.exists_rank_normal_form A
  let f : Fin b → W := fun i => e.symm (Sum.inl (Fin.castLE hb i))
  refine ⟨X.submatrix f id, Y.submatrix id f, ?_⟩
  have h₁ : X.submatrix f id * A = (X * A).submatrix f id :=
    Matrix.submatrix_mul_equiv X A f (Equiv.refl W) id
  rw [h₁]
  change (X * A).submatrix f (Equiv.refl W) * Y.submatrix (Equiv.refl W) f = 1
  rw [Matrix.submatrix_mul_equiv]
  -- Substitute the normal form pointwise, keeping the dependent rank index fixed.
  ext i j
  change (X * A * Y) (f i) (f j) = _
  rw [congrArg (fun M : Matrix W W F => M (f i) (f j)) he]
  simp [f, Matrix.submatrix_apply, Matrix.one_apply]

private theorem matrixBlock_compress {V W U S F : Type*} [Fintype V] [Fintype W] [Fintype U]
    [Field F] [DecidableEq V] (L : V → Matrix S W F) (R : V → Matrix U S F)
    (M : Matrix (V × W) (V × U) F) (v w : V) :
    matrixBlock
        ((Matrix.of fun (i : V × S) (j : V × W) => if i.1 = j.1 then L i.1 i.2 j.2 else 0) *
          M * (Matrix.of fun (i : V × U) (j : V × S) =>
            if i.1 = j.1 then R j.1 i.2 j.2 else 0)) v w =
        L v * matrixBlock M v w * R w := by
  ext i j
  unfold matrixBlock
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single w]
  · apply Finset.sum_congr rfl
    intro u _
    simp only [Matrix.of_apply, ↓reduceIte]
    congr 1
    rw [Matrix.mul_apply (M := Matrix.of _) (N := M), Fintype.sum_prod_type, Finset.sum_eq_single v]
    · simp only [Matrix.of_apply, ↓reduceIte]
      rfl
    · intro v' _ hv
      simp [Ne.symm hv]
    · simp
  · intro w' _ hw
    simp [hw]
  · simp

theorem fractional_diagonal_compression {V W F : Type*} [Fintype V] [Fintype W] [Field F]
    {G : SimpleGraph V} {b : ℕ} (M : Matrix (V × W) (V × W) F)
    (hb : ∀ v, b ≤ (matrixBlock M v v).rank)
    (hzero : ∀ v w, v ≠ w → ¬ G.Adj v w → matrixBlock M v w = 0) :
    ∃ C : Matrix (V × Fin b) (V × Fin b) F, FractionalFits G C ∧ C.rank ≤ M.rank := by
  classical
  choose L R hLR using fun v => compress_diagonal (matrixBlock M v v) (hb v)
  let P : Matrix (V × Fin b) (V × W) F :=
    Matrix.of fun i j => if i.1 = j.1 then L i.1 i.2 j.2 else 0
  let Q : Matrix (V × W) (V × Fin b) F :=
    Matrix.of fun i j => if i.1 = j.1 then R j.1 i.2 j.2 else 0
  refine ⟨P * M * Q, ⟨?_, ?_⟩,
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)⟩
  · intro v
    rw [matrixBlock_compress L R M v v, hLR]
  · intro v w hne hbad
    rw [matrixBlock_compress L R M v w, hzero v w hne hbad, Matrix.mul_zero, Matrix.zero_mul]

theorem minrank_strongProd_ge_fractional {V W F : Type*} [Fintype V] [Fintype W] [Nonempty W]
    [Field F] (G : SimpleGraph V) (H : SimpleGraph W) :
    fractionalMinrank F G * (haemersMinrank F H : ℝ) ≤
      (haemersMinrank F (strongProd G H) : ℝ) := by
  obtain ⟨M, hM, hr⟩ := matrixFits_minrank (F := F) (strongProd G H)
  have hf (v : V) : MatrixFits H (matrixBlock M v v) := by
    refine ⟨fun w => hM.1 (v, w), fun x y hne hn => ?_⟩
    exact hM.2 (v, x) (v, y) (fun he => hne (congrArg Prod.snd he))
      (fun h => h.2.2.elim hne hn)
  obtain ⟨C, hC, hcr⟩ := fractional_diagonal_compression M
    (fun v => minrank_le_matrixRank (hf v)) (G := G) (fun v w hne hn => by
      ext x y
      exact hM.2 (v, x) (w, y) (fun he => hne (congrArg Prod.fst he))
        (fun h => h.2.1.elim hne hn))
  have hpos := minrank_pos (F := F) H
  have h := (le_div_iff₀ (show 0 < (haemersMinrank F H : ℝ) by exact_mod_cast hpos)).mp
    (fractionalMinrank_le hpos hC)
  exact h.trans (by exact_mod_cast hcr.trans_eq hr)

theorem ceil_fractional_mul_le_minrank_strongProd {V W F : Type*} [Fintype V] [Fintype W]
    [Nonempty W] [Field F] (G : SimpleGraph V) (H : SimpleGraph W) :
    ⌈fractionalMinrank F G * (haemersMinrank F H : ℝ)⌉₊ ≤
      haemersMinrank F (strongProd G H) :=
  Nat.ceil_le.mpr (minrank_strongProd_ge_fractional G H)

end InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrier
