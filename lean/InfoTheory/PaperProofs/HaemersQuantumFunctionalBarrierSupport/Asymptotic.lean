import InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrierSupport.Extension
import InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrierSupport.Powers
import Mathlib.Topology.Order.LiminfLimsup

/-! The subexponential cost of extending a finite field for tensor powers. -/

namespace InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrier

open WitsenhausenForestSubadditivity (haemersMinrank)
open InfoTheory Filter
open scoped BigOperators Topology

def tensorPower {d : ℕ} {V F : Type*} [Field F] (T : Tensor d V F) (k : ℕ) :
    Tensor d (Fin k → V) F := fun x => ∏ j, T (fun i => x i j)

theorem cliqueFits_tensorPower {d : ℕ} {V F : Type*} [Field F] {G : SimpleGraph V}
    {T : Tensor d V F} (hT : CliqueFits G T) (k : ℕ) :
    CliqueFits (strongPower G k) (tensorPower T k) := by
  refine ⟨fun v => Finset.prod_ne_zero_iff.mpr (fun j _ => hT.1 (v j)), ?_⟩
  intro x hx i j
  by_cases he : x i = x j
  · exact Or.inl he
  · exact Or.inr ⟨he, fun a => hT.2 _ (Finset.prod_ne_zero_iff.mp hx a (Finset.mem_univ a)) i j⟩

theorem minrank_strongPower_le_linear_mul_partitionRank {V F : Type*} [Fintype V] [Field F]
    (G : SimpleGraph V) (k : ℕ) {d : ℕ} {T : Tensor (d + 2) (Fin k → V) F}
    (hT : CliqueFits (strongPower G k) T) :
    haemersMinrank F (strongPower G k) ≤
      (Fintype.card V + 1) * (k + 1) * partitionRank T := by
  let n := Fintype.card V
  let b := (n + 1) * (k + 1)
  have hb : 0 < b := by positivity
  cases finite_or_infinite F with
  | inr hinf =>
    let : Infinite F := hinf
    exact (minrank_le_partitionRank (enoughScalars_infinite F _) hT).trans
      (by simpa [b] using Nat.mul_le_mul_right (partitionRank T) hb)
  | inl hfin =>
    let : Fintype F := Fintype.ofFinite F
    let Q := Fintype.card F
    have hQ : 2 ≤ Q := Fintype.one_lt_card
    have hnQ : n < Q ^ (n + 1) :=
      n.lt_two_pow_self.trans_le (by
        have h := Nat.pow_le_pow_left hQ (n + 1)
        exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ n)).trans h)
    have hQ1 : 1 < Q ^ (n + 1) :=
      one_lt_pow₀ hQ (by omega)
    have hsize : Fintype.card (Fin k → V) < Q ^ b := by
      simp only [Fintype.card_fun, Fintype.card_fin]
      change n ^ k < _
      rw [show b = (n + 1) * k + (n + 1) by simp [b, Nat.mul_add], pow_add, pow_mul]
      exact (Nat.pow_le_pow_left hnQ.le k).trans_lt
        (by nlinarith [pow_pos (zero_lt_one.trans hQ1) k])
    exact minrank_le_degree_mul_partitionRank hb hsize hT

theorem tendsto_affine_root {a : ℝ} (ha : 0 < a) :
    Tendsto (fun k : ℕ => (a * ((k : ℝ) + 1)) ^ (k : ℝ)⁻¹) atTop (𝓝 1) := by
  have hinc : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have he : Tendsto (fun k : ℕ => Real.log ((k : ℝ) + 1) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hinc
  have hinv : Tendsto (fun k : ℕ => (k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hm := he.mul (tendsto_const_nhds.add hinv : Tendsto
    (fun k : ℕ => 1 + (k : ℝ)⁻¹) atTop (𝓝 (1 + 0)))
  have hl := (hinv.const_mul (Real.log a)).add hm
  rw [mul_zero, zero_mul, zero_add] at hl
  refine ((Real.continuous_exp.continuousAt.tendsto.comp hl).congr' ?_).trans_eq
    (congrArg nhds Real.exp_zero)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have hkR : (0 : ℝ) < k := by positivity
  change Real.exp (Real.log a * (k : ℝ)⁻¹ +
    Real.log ((k : ℝ) + 1) / ((k : ℝ) + 1) * (1 + (k : ℝ)⁻¹)) = _
  rw [Real.rpow_def_of_pos (by positivity), Real.log_mul ha.ne' (by positivity)]
  congr 1
  field_simp

noncomputable def rankRoot {V F : Type*} [Fintype V] [Field F] {d : ℕ}
    (r : ∀ m : ℕ, Tensor (d + 2) (Fin m → V) F → ℕ)
    (T : Tensor (d + 2) V F) (m : ℕ) : ℝ :=
  (r m (tensorPower T m) : ℝ) ^ (m : ℝ)⁻¹

theorem rankRoot_partition_bounds {V F : Type*} [Fintype V] [Field F] {d : ℕ}
    (T : Tensor (d + 2) V F) :
    ∀ᶠ k in atTop, 0 ≤ rankRoot (fun _ => partitionRank) T k ∧
      rankRoot (fun _ => partitionRank) T k ≤ (Fintype.card V : ℝ) := by
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have h := (partitionRank_le_sliceRank (tensorPower T k)).trans (sliceRank_le_card _)
  have hcard : (Fintype.card (Fin k → V) : ℝ) = (Fintype.card V : ℝ) ^ k := by
    simp
  refine ⟨by unfold rankRoot; positivity, ?_⟩
  unfold rankRoot
  calc
    _ ≤ (Fintype.card (Fin k → V) : ℝ) ^ (k : ℝ)⁻¹ :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by positivity)
    _ = _ := by
      rw [hcard, ← Real.rpow_natCast_mul (by positivity : (0 : ℝ) ≤ Fintype.card V),
        mul_inv_cancel₀ (by positivity : (k : ℝ) ≠ 0), Real.rpow_one]

private theorem lowerRoots {V F : Type*} [Fintype V] [Field F] (G : SimpleGraph V)
    (r : ℕ → ℕ) (hr : ∀ k, haemersMinrank F (strongPower G k) ≤
      (Fintype.card V + 1) * (k + 1) * r k)
    (hrupper : ∀ k, r k ≤ Fintype.card V ^ k) :
    minrankRate F G ≤ liminf (fun k : ℕ => (r k : ℝ) ^ (k : ℝ)⁻¹) atTop := by
  let a : ℝ := (Fintype.card V + 1 : ℕ)
  let f := fun k : ℕ => (haemersMinrank F (strongPower G k) : ℝ) ^ (k : ℝ)⁻¹ /
    (a * ((k : ℝ) + 1)) ^ (k : ℝ)⁻¹
  have ht : Tendsto f atTop (𝓝 (minrankRate F G)) := by
    simpa [f, Pi.div_def] using (tendsto_minrankRate G).div
      (tendsto_affine_root (a := a) (by positivity)) one_ne_zero
  rw [← ht.liminf_eq]
  refine liminf_le_liminf (f := atTop) ?_ ht.isBoundedUnder_ge ?_
  · apply Eventually.of_forall
    intro k
    have hp : 0 < a * ((k : ℝ) + 1) := by positivity
    have hh : (haemersMinrank F (strongPower G k) : ℝ) ≤ a * ((k : ℝ) + 1) * (r k : ℝ) := by
      change _ ≤ ((Fintype.card V + 1 : ℕ) : ℝ) * ((k : ℝ) + 1) * (r k : ℝ)
      exact_mod_cast hr k
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hp _)).mpr (by
      have hh' := Real.rpow_le_rpow (by positivity) hh (by positivity : 0 ≤ (k : ℝ)⁻¹)
      rw [Real.mul_rpow hp.le (Nat.cast_nonneg _), mul_comm] at hh'
      exact hh')
  · apply isCoboundedUnder_ge_of_eventually_le atTop (x := (Fintype.card V : ℝ))
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    have hh := Real.rpow_le_rpow (by positivity : 0 ≤ (r k : ℝ))
      (show (r k : ℝ) ≤ (Fintype.card V : ℝ) ^ k by exact_mod_cast hrupper k)
      (by positivity : 0 ≤ (k : ℝ)⁻¹)
    rwa [← Real.rpow_natCast_mul (by positivity), mul_inv_cancel₀ (by positivity),
      Real.rpow_one] at hh

theorem minrankRate_le_partition_liminf {V F : Type*} [Fintype V] [Field F] {d : ℕ}
    {G : SimpleGraph V} {T : Tensor (d + 2) V F} (hT : CliqueFits G T) :
    minrankRate F G ≤ liminf (rankRoot (fun _ => partitionRank) T) atTop :=
  lowerRoots G _ (fun k => minrank_strongPower_le_linear_mul_partitionRank G k
    (cliqueFits_tensorPower hT k)) (fun k => by
      simpa using (partitionRank_le_sliceRank (tensorPower T k)).trans (sliceRank_le_card _))

theorem partition_liminf_le_limsup {V F : Type*} [Fintype V] [Field F] {d : ℕ}
    (T : Tensor (d + 2) V F) :
    liminf (rankRoot (fun _ => partitionRank) T) atTop ≤
      limsup (rankRoot (fun _ => partitionRank) T) atTop :=
  liminf_le_limsup ⟨_, (rankRoot_partition_bounds T).mono fun _ h => h.2⟩
    ⟨_, (rankRoot_partition_bounds T).mono fun _ h => h.1⟩

theorem minrankRate_le_slice_liminf {V F : Type*} [Fintype V] [Field F] {d : ℕ}
    {G : SimpleGraph V} {T : Tensor (d + 2) V F} (hT : CliqueFits G T) :
    minrankRate F G ≤ liminf (rankRoot (fun _ => sliceRank) T) atTop :=
  lowerRoots G _ (fun k => (minrank_strongPower_le_linear_mul_partitionRank G k
    (cliqueFits_tensorPower hT k)).trans
      (Nat.mul_le_mul_left _ (partitionRank_le_sliceRank _)))
    (fun k => by simpa using sliceRank_le_card (tensorPower T k))

theorem tendsto_minFittingRanks {V F : Type*} [Fintype V] [Field F] (G : SimpleGraph V) (d : ℕ) :
    (Tendsto (fun k : ℕ => (minFittingRank (strongPower G k)
      (partitionRank (d := d) (F := F)) : ℝ) ^ (k : ℝ)⁻¹) atTop (𝓝 (minrankRate F G))) ∧
    (Tendsto (fun k : ℕ => (minFittingRank (strongPower G k)
      (sliceRank (d := d) (F := F)) : ℝ) ^ (k : ℝ)⁻¹) atTop (𝓝 (minrankRate F G))) := by
  have hgen (r : ∀ k : ℕ, Tensor (d + 2) (Fin k → V) F → ℕ)
      (hlo : ∀ k T, partitionRank T ≤ r k T)
      (hhi : ∀ k T, r k T ≤ sliceRank T) :
      Tendsto (fun k : ℕ => (minFittingRank (strongPower G k) (r k) : ℝ) ^ (k : ℝ)⁻¹)
        atTop (𝓝 (minrankRate F G)) := by
    let f := fun k => minFittingRank (strongPower G k) (r k)
    have hx (k : ℕ) : ∃ (T : Tensor (d + 2) (Fin k → V) F),
        CliqueFits (strongPower G k) T ∧ r k T = f k := by
      obtain ⟨A, hA, _⟩ := matrixFits_minrank (F := F) (strongPower G k)
      exact Nat.sInf_mem (s := {v | ∃ T, CliqueFits (strongPower G k) T ∧ r k T = v})
        ⟨_, _, cliqueFits_matrixLift hA d, rfl⟩
    have hu (k : ℕ) : f k ≤ haemersMinrank F (strongPower G k) := by
      obtain ⟨A, hA, he⟩ := matrixFits_minrank (F := F) (strongPower G k)
      exact (Nat.sInf_le (s := {v | ∃ T, CliqueFits (strongPower G k) T ∧ r k T = v})
        ⟨_, cliqueFits_matrixLift hA d, rfl⟩).trans
        ((hhi k _).trans ((sliceRank_matrixLift_le A d).trans_eq he))
    have hl (k : ℕ) : haemersMinrank F (strongPower G k) ≤
        (Fintype.card V + 1) * (k + 1) * f k := by
      obtain ⟨T, hT, he⟩ := hx k
      rw [← he]
      exact (minrank_strongPower_le_linear_mul_partitionRank G k hT).trans
        (Nat.mul_le_mul_left _ (hlo k T))
    have hcard (k : ℕ) : f k ≤ Fintype.card V ^ k := by
      obtain ⟨T, hT, he⟩ := hx k
      rw [← he]
      simpa using (hhi k T).trans (sliceRank_le_card T)
    change Tendsto (fun k : ℕ => (f k : ℝ) ^ (k : ℝ)⁻¹) atTop (𝓝 (minrankRate F G))
    refine tendsto_of_le_liminf_of_limsup_le (lowerRoots G f hl hcard) ?_ ?_ ?_
    · have h := tendsto_minrankRate (F := F) G
      rw [← h.limsup_eq]
      exact limsup_le_limsup (Eventually.of_forall fun k =>
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu k) (by positivity))
        (isCoboundedUnder_le_of_le atTop (x := (0 : ℝ)) (fun _ => by positivity))
        h.isBoundedUnder_le
    · exact (tendsto_minrankRate (F := F) G).isBoundedUnder_le.mono_le
        (Eventually.of_forall fun k =>
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu k) (by positivity))
    · refine ⟨0, Filter.eventually_map.mpr ?_⟩
      exact Eventually.of_forall fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact ⟨hgen _ (fun _ _ => le_rfl) (fun _ => partitionRank_le_sliceRank),
    hgen _ (fun _ => partitionRank_le_sliceRank) (fun _ _ => le_rfl)⟩

end InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrier
