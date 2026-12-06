import InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrierSupport.Asymptotic

/-! Optimizing tensor-power regularizations after taking graph powers. -/

namespace InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrier

open WitsenhausenForestSubadditivity (haemersMinrank)
open InfoTheory Filter
open scoped BigOperators Topology

private def matrixPower {V F : Type*} [Field F] (A : Matrix V V F) (k : ℕ) :
    Matrix (Fin k → V) (Fin k → V) F := fun x y => ∏ j, A (x j) (y j)

private theorem matrixPower_rank_le {V F : Type*} [Fintype V] [Field F]
    (A : Matrix V V F) (k : ℕ) : (matrixPower A k).rank ≤ A.rank ^ k := by
  classical
  obtain ⟨L, R, hLR⟩ := matrix_rank_factor A
  let P : Matrix (Fin k → V) (Fin k → Fin A.rank) F := fun x i => ∏ j, L (x j) (i j)
  let Q : Matrix (Fin k → Fin A.rank) (Fin k → V) F := fun i y => ∏ j, R (i j) (y j)
  have he : matrixPower A k = P * Q := by
    ext x y
    rw [Matrix.mul_apply]
    change (∏ j, A (x j) (y j)) = ∑ i, P x i * Q i y
    have h (j : Fin k) : A (x j) (y j) = ∑ i, L (x j) i * R i (y j) :=
      (congrArg (fun M : Matrix V V F => M (x j) (y j)) hLR).symm
    simp_rw [h, Finset.prod_univ_sum]
    simp [P, Q, Finset.prod_mul_distrib]
  rw [he]
  exact (Matrix.rank_mul_le_left P Q).trans ((Matrix.rank_le_card_width P).trans_eq (by simp))

private theorem tensorPower_matrixLift {V F : Type*} [Field F]
    (d : ℕ) (A : Matrix V V F) (k : ℕ) :
    tensorPower (matrixLift d A) k = matrixLift d (matrixPower A k) := by
  classical
  funext x
  by_cases hx : ∀ i : Fin (d + 1), x i.succ = x (Fin.succ 0)
  · rw [matrixLift, ite_eq_left hx]
    apply Finset.prod_congr rfl
    intro j _
    unfold matrixLift
    rw [ite_eq_left (fun i => congrFun (hx i) j)]
  · have hbad : ∃ (i : Fin (d + 1)) (j : Fin k), x i.succ j ≠ x (Fin.succ 0) j := by
      by_contra! h
      exact hx (fun i => funext (h i))
    obtain ⟨i, j, hj⟩ := hbad
    rw [matrixLift, ite_eq_right hx]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by
      unfold matrixLift
      rw [ite_eq_right (fun h => hj (h i))])

private theorem rankRoot_bounds_of_le_slice {V F : Type*} [Fintype V] [Field F] {d : ℕ}
    (r : ∀ k, Tensor (d + 2) (Fin k → V) F → ℕ) (hr : ∀ k T, r k T ≤ sliceRank T)
    (T : Tensor (d + 2) V F) :
    ∀ᶠ k in atTop, 0 ≤ rankRoot r T k ∧ rankRoot r T k ≤ (Fintype.card V : ℝ) := by
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have h := (hr k (tensorPower T k)).trans (sliceRank_le_card _)
  have hcard : (Fintype.card (Fin k → V) : ℝ) = (Fintype.card V : ℝ) ^ k := by simp
  refine ⟨by unfold rankRoot; positivity, ?_⟩
  unfold rankRoot
  have he := Real.rpow_le_rpow (by positivity) (show (r k (tensorPower T k) : ℝ) ≤
    (Fintype.card (Fin k → V) : ℝ) by exact_mod_cast h) (by positivity : 0 ≤ (k : ℝ)⁻¹)
  rwa [hcard, ← Real.rpow_natCast_mul (by positivity), mul_inv_cancel₀ (by positivity),
    Real.rpow_one] at he

theorem minrankRate_le_slice_limsup {V F : Type*} [Fintype V] [Field F] {d : ℕ}
    {G : SimpleGraph V} {T : Tensor (d + 2) V F} (hT : CliqueFits G T) :
    minrankRate F G ≤ limsup (rankRoot (fun _ => sliceRank) T) atTop := by
  have hb := rankRoot_bounds_of_le_slice (fun _ => sliceRank) (fun _ _ => le_rfl) T
  exact (minrankRate_le_slice_liminf hT).trans
    (liminf_le_limsup ⟨_, hb.mono fun _ h => h.2⟩ ⟨_, hb.mono fun _ h => h.1⟩)

/-- First optimize over fitting tensors of one graph, after regularizing
the rank of each individual tensor by taking its tensor powers. -/
noncomputable def regularizedFittingRank {V F : Type*} [Fintype V] [Field F] {d : ℕ}
    (G : SimpleGraph V) (r : ∀ j, Tensor (d + 2) (Fin j → V) F → ℕ) : ℝ :=
  sInf {v | ∃ T, CliqueFits G T ∧ limsup (rankRoot r T) atTop = v}

theorem regularizedFittingRank_bounds {V F : Type*} [Fintype V] [Field F] {d : ℕ}
    (G : SimpleGraph V) (r : ∀ j, Tensor (d + 2) (Fin j → V) F → ℕ)
    (hlo : ∀ j T, partitionRank T ≤ r j T) (hhi : ∀ j T, r j T ≤ sliceRank T) :
    minrankRate F G ≤ regularizedFittingRank G r ∧
      regularizedFittingRank G r ≤ haemersMinrank F G := by
  obtain ⟨A, hA, hr⟩ := matrixFits_minrank (F := F) G
  let S := {v | ∃ T, CliqueFits G T ∧ limsup (rankRoot r T) atTop = v}
  have hmem : limsup (rankRoot r (matrixLift d A)) atTop ∈ S :=
    ⟨_, cliqueFits_matrixLift hA d, rfl⟩
  have hl (v : ℝ) (hv : v ∈ S) : minrankRate F G ≤ v := by
    obtain ⟨T, hT, rfl⟩ := hv
    have hb := rankRoot_bounds_of_le_slice r hhi T
    have hl' := (minrankRate_le_partition_liminf hT).trans (partition_liminf_le_limsup T)
    apply hl'.trans
    refine limsup_le_limsup (f := atTop)
      (u := rankRoot (fun _ => partitionRank) T) (v := rankRoot r T) ?_ ?_ ?_
    · apply Eventually.of_forall
      intro k
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hlo k (tensorPower T k))
        (by positivity)
    · apply isCoboundedUnder_le_of_le atTop (x := (0 : ℝ))
      exact fun k => Real.rpow_nonneg (Nat.cast_nonneg _) _
    · exact ⟨(Fintype.card V : ℝ), Filter.eventually_map.mpr (hb.mono fun _ h => h.2)⟩
  refine ⟨le_csInf ⟨_, hmem⟩ hl, (csInf_le ⟨_, hl⟩ hmem).trans ?_⟩
  apply limsup_le_of_le (isCoboundedUnder_le_of_le atTop (x := (0 : ℝ)) (fun k =>
    Real.rpow_nonneg (Nat.cast_nonneg _) _))
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have h : r k (tensorPower (matrixLift d A) k) ≤ A.rank ^ k := by
    apply (hhi k (tensorPower (matrixLift d A) k)).trans
    rw [tensorPower_matrixLift]
    exact (sliceRank_matrixLift_le _ d).trans (matrixPower_rank_le A k)
  have h' := Real.rpow_le_rpow (by positivity) (show (r k (tensorPower (matrixLift d A) k) : ℝ) ≤
    (A.rank : ℝ) ^ k by exact_mod_cast h) (by positivity : 0 ≤ (k : ℝ)⁻¹)
  rw [← Real.rpow_natCast_mul (by positivity), mul_inv_cancel₀ (by positivity),
    Real.rpow_one, hr] at h'
  exact h'

theorem tendsto_regularizedFittingRank {V F : Type*} [Fintype V] [Field F] {d : ℕ}
    (G : SimpleGraph V)
    (r : ∀ k j, Tensor (d + 2) (Fin j → Fin k → V) F → ℕ)
    (hlo : ∀ k j T, partitionRank T ≤ r k j T) (hhi : ∀ k j T, r k j T ≤ sliceRank T) :
    Tendsto (fun k : ℕ => regularizedFittingRank (strongPower G k) (r k) ^ (k : ℝ)⁻¹)
      atTop (𝓝 (minrankRate F G)) := by
  have hb (k : ℕ) := regularizedFittingRank_bounds (strongPower G k) (r k) (hlo k) (hhi k)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_minrankRate G) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    have h := (hb k).1
    rw [minrankRate_strongPower G hk] at h
    have hs := Real.rpow_le_rpow (pow_nonneg (minrankRate_nonneg G) k) h
      (by positivity : 0 ≤ (k : ℝ)⁻¹)
    rwa [← Real.rpow_natCast_mul (minrankRate_nonneg G), mul_inv_cancel₀ (by positivity),
      Real.rpow_one] at hs
  · exact Eventually.of_forall fun k => Real.rpow_le_rpow
      ((minrankRate_nonneg _).trans (hb k).1) (hb k).2 (by positivity)

end InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrier
