import InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrierSupport.Tensor
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Strong-product submultiplicativity and the Fekete limit of scalar minrank. -/

namespace InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrier

open WitsenhausenForestSubadditivity (MatrixFits haemersMinrank)
open InfoTheory Filter
open scoped BigOperators Kronecker Topology

theorem minrank_le_of_reindex {V W F : Type*} [Fintype V] [Fintype W] [Field F]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : V → W) (he : Function.Injective e)
    (hAdj : ∀ v w, H.Adj (e v) (e w) → G.Adj v w) :
    haemersMinrank F G ≤ haemersMinrank F H := by
  obtain ⟨A, hA, hr⟩ := matrixFits_minrank (F := F) H
  rw [← hr]
  let B := A.submatrix e e
  have hB : MatrixFits G B :=
    ⟨fun v => hA.1 (e v), fun v w hvw hn =>
      hA.2 _ _ (fun h => hvw (he h)) (fun h => hn (hAdj v w h))⟩
  exact (minrank_le_matrixRank hB).trans (A.rank_submatrix_le e e)

theorem minrank_reindex_eq {V W F : Type*} [Fintype V] [Fintype W] [Field F]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : V ≃ W)
    (hAdj : ∀ v w, H.Adj (e v) (e w) ↔ G.Adj v w) :
    haemersMinrank F G = haemersMinrank F H := by
  refine le_antisymm (minrank_le_of_reindex e e.injective (fun v w => (hAdj v w).mp)) ?_
  apply minrank_le_of_reindex e.symm e.symm.injective
  intro v w h
  simpa using (hAdj (e.symm v) (e.symm w)).mpr h

theorem minrank_pos {V F : Type*} [Fintype V] [Nonempty V] [Field F] (G : SimpleGraph V) :
    0 < haemersMinrank F G := by
  classical
  obtain ⟨A, hA, hr⟩ := matrixFits_minrank (F := F) G
  rw [← hr]
  let v : V := Classical.arbitrary V
  have h : (0 : ℕ) < (A.submatrix (fun _ : Unit => v) (fun _ : Unit => v)).rank := by
    have he : (A.submatrix (fun _ : Unit => v) (fun _ : Unit => v)) =
        Matrix.diagonal (fun _ => A v v) := by ext i j; cases i; cases j; simp
    rw [he, Matrix.rank_diagonal]
    exact Fintype.card_pos_iff.mpr ⟨⟨(), hA.1 v⟩⟩
  exact h.trans_le (A.rank_submatrix_le _ _)

theorem minrank_strongProd_le {V W F : Type*} [Fintype V] [Fintype W] [Field F]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    haemersMinrank F (strongProd G H) ≤ haemersMinrank F G * haemersMinrank F H := by
  obtain ⟨A, hA, hrA⟩ := matrixFits_minrank (F := F) G
  obtain ⟨B, hB, hrB⟩ := matrixFits_minrank (F := F) H
  have hfit : MatrixFits (strongProd G H) (A ⊗ₖ B) := by
    refine ⟨fun x => mul_ne_zero (hA.1 x.1) (hB.1 x.2), ?_⟩
    intro x y hne hnadj
    change A x.1 y.1 * B x.2 y.2 = 0
    by_contra hn
    have ha := left_ne_zero_of_mul hn
    have hb := right_ne_zero_of_mul hn
    refine hnadj ⟨hne, ?_, ?_⟩
    · by_contra! h; exact ha (hA.2 _ _ h.1 h.2)
    · by_contra! h; exact hb (hB.2 _ _ h.1 h.2)
  obtain ⟨L, R, hLR⟩ := matrix_rank_factor A
  obtain ⟨M, N, hMN⟩ := matrix_rank_factor B
  apply (minrank_le_matrixRank hfit).trans
  calc
    (A ⊗ₖ B).rank = ((L ⊗ₖ M) * (R ⊗ₖ N)).rank := by
      rw [← Matrix.mul_kronecker_mul, hLR, hMN]
    _ ≤ (R ⊗ₖ N).rank := Matrix.rank_mul_le_right _ _
    _ ≤ Fintype.card (Fin A.rank × Fin B.rank) := Matrix.rank_le_card_height _
    _ = _ := by simp [hrA, hrB]

theorem minrank_strongPower_add_le {V F : Type*} [Fintype V] [Field F]
    (G : SimpleGraph V) (m k : ℕ) :
    haemersMinrank F (strongPower G (m + k)) ≤
      haemersMinrank F (strongPower G m) * haemersMinrank F (strongPower G k) := by
  let e : (Fin m → V) × (Fin k → V) ≃ (Fin (m + k) → V) := Fin.appendEquiv m k
  apply (minrank_le_of_reindex e.symm e.symm.injective ?_).trans
    (minrank_strongProd_le (strongPower G m) (strongPower G k))
  intro x y h
  have he (z : Fin (m + k) → V) : Fin.append (e.symm z).1 (e.symm z).2 = z :=
    e.apply_symm_apply z
  refine ⟨fun hv => h.1 (congrArg e.symm hv), ?_⟩
  intro i
  rw [← he x, ← he y]
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simpa only [Fin.append_left] using h.2.1.elim (fun hv => Or.inl (congrFun hv a))
      (fun ha => ha.2 a)
  · simpa only [Fin.append_right] using h.2.2.elim (fun hv => Or.inl (congrFun hv b))
      (fun hb => hb.2 b)

theorem minrank_submultiplicative {V F : Type*} [Fintype V] [Field F] (G : SimpleGraph V) :
    Submultiplicative (fun k => (haemersMinrank F (strongPower G k) : ℝ)) := by
  intro m k
  dsimp only
  exact_mod_cast minrank_strongPower_add_le (F := F) G m k

noncomputable def minrankRate {V : Type*} [Fintype V] (F : Type*) [Field F]
    (G : SimpleGraph V) : ℝ := (minrank_submultiplicative (F := F) G).lim

theorem tendsto_minrankRate {V F : Type*} [Fintype V] [Field F] (G : SimpleGraph V) :
    Tendsto (fun k : ℕ => (haemersMinrank F (strongPower G k) : ℝ) ^ (k : ℝ)⁻¹)
      atTop (𝓝 (minrankRate F G)) :=
  (minrank_submultiplicative G).tendsto_lim (fun _ => Nat.cast_nonneg _)

theorem minrankRate_le_root {V F : Type*} [Fintype V] [Field F] (G : SimpleGraph V)
    {k : ℕ} (hk : k ≠ 0) :
    minrankRate F G ≤ (haemersMinrank F (strongPower G k) : ℝ) ^ (k : ℝ)⁻¹ :=
  (minrank_submultiplicative G).lim_le_rpow (fun _ => Nat.cast_nonneg _) hk

theorem minrankRate_nonneg {V F : Type*} [Fintype V] [Field F] (G : SimpleGraph V) :
    0 ≤ minrankRate F G :=
  ge_of_tendsto' (tendsto_minrankRate G) (fun _ => by positivity)

theorem minrank_strongPower_mul {V F : Type*} [Fintype V] [Field F]
    (G : SimpleGraph V) (m k : ℕ) :
    haemersMinrank F (strongPower (strongPower G k) m) =
      haemersMinrank F (strongPower G (m * k)) := by
  let e : (Fin m → Fin k → V) ≃ (Fin (m * k) → V) :=
    (Equiv.curry (Fin m) (Fin k) V).symm.trans
      (Equiv.arrowCongr finProdFinEquiv (Equiv.refl V))
  apply minrank_reindex_eq e
  intro x y
  constructor
  · intro h
    refine ⟨fun he => h.1 (congrArg e he), fun i => ?_⟩
    by_cases hi : x i = y i
    · exact Or.inl hi
    · exact Or.inr ⟨hi, fun j => by simpa [e] using h.2 (finProdFinEquiv (i, j))⟩
  · intro h
    refine ⟨fun he => h.1 (e.injective he), fun a => ?_⟩
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective a
    have hj : x i j = y i j ∨ G.Adj (x i j) (y i j) :=
      (h.2 i).elim (fun he => Or.inl (congrFun he j)) (fun ha => ha.2 j)
    simpa [e] using hj

theorem minrankRate_strongPower {V F : Type*} [Fintype V] [Field F]
    (G : SimpleGraph V) {k : ℕ} (hk : 0 < k) :
    minrankRate F (strongPower G k) = (minrankRate F G) ^ k := by
  have ht : Tendsto (fun m : ℕ => m * k) atTop atTop :=
    tendsto_atTop_atTop.mpr (fun n => ⟨n, fun m hm =>
      hm.trans (Nat.le_mul_of_pos_right m hk)⟩)
  apply tendsto_nhds_unique (tendsto_minrankRate (strongPower G k))
  refine (((tendsto_minrankRate G).comp ht).pow k).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  simp only [Function.comp_apply, minrank_strongPower_mul, Nat.cast_mul]
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  congr 1
  have hmR : (m : ℝ) ≠ 0 := by positivity
  have hkR : (k : ℝ) ≠ 0 := by positivity
  field_simp

end InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrier
