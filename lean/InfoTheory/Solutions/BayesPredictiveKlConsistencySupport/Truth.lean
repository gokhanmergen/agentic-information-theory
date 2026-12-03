import InfoTheory.Solutions.BayesPredictiveKlConsistencySupport.Components
import Mathlib.Data.Nat.Pairing

open scoped BigOperators ENNReal
open MeasureTheory

namespace InfoTheory.Solutions.BayesPredictiveKlConsistency

/-- Stage letters occupy disjoint finite sets, with 0 and 1 reserved. -/
def truthBlock (K : ℕ → ℕ) (j : ℕ) : Finset ℕ :=
  (Finset.range (K j)).image (fun a => Nat.pair j a + 2)

/-- The labels within one truth block, indexed by its prescribed size. -/
def truthAtom (K : ℕ → ℕ) (j : ℕ) : Fin (K j) ↪ ℕ where
  toFun a := Nat.pair j a.val + 2
  inj' := fun _ _ h => Fin.ext ((Nat.pair_eq_pair.mp (Nat.add_right_cancel h)).2)

theorem truthBlock_eq_map_truthAtom (K : ℕ → ℕ) (j : ℕ) :
    truthBlock K j = Finset.univ.map (truthAtom K j) := by
  ext x
  constructor
  · intro hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_map.mpr ⟨⟨a, Finset.mem_range.mp ha⟩, Finset.mem_univ _, rfl⟩
  · intro hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_image.mpr ⟨a.val, Finset.mem_range.mpr a.isLt, rfl⟩

theorem truthAtom_mem (K : ℕ → ℕ) (j : ℕ) (a : Fin (K j)) :
    truthAtom K j a ∈ truthBlock K j := by
  rw [truthBlock_eq_map_truthAtom]
  exact Finset.mem_map.mpr ⟨a, Finset.mem_univ a, rfl⟩

/-- Positive-truth letters from the anchor and the first j + 1 blocks. -/
def truthPrefix (K : ℕ → ℕ) (j : ℕ) : Finset ℕ :=
  insert 1 ((Finset.range (j + 1)).biUnion (truthBlock K))

theorem truthBlock_card (K : ℕ → ℕ) (j : ℕ) : (truthBlock K j).card = K j := by
  rw [truthBlock, Finset.card_image_of_injective, Finset.card_range]
  exact fun a b hab => (Nat.pair_eq_pair.mp (Nat.add_right_cancel hab)).2

theorem truthBlock_disjoint (K : ℕ → ℕ) {i j : ℕ} (h : i ≠ j) :
    Disjoint (truthBlock K i) (truthBlock K j) := by
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hx
  obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hy
  exact h (Nat.pair_eq_pair.mp (Nat.add_right_cancel (ha.trans hb.symm))).1

theorem truthBlock_ge_two (K : ℕ → ℕ) {j x : ℕ} (hx : x ∈ truthBlock K j) : 2 ≤ x := by
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
  omega

theorem truthBlock_subset_truthPrefix (K : ℕ → ℕ) {i j : ℕ} (h : i ≤ j) :
    truthBlock K i ⊆ truthPrefix K j :=
  fun _ hx => Finset.mem_insert_of_mem <| Finset.mem_biUnion.mpr
    ⟨i, Finset.mem_range.mpr (by omega), hx⟩

theorem truthPrefix_mono (K : ℕ → ℕ) : Monotone (truthPrefix K) := by
  intro i j hij x hx
  unfold truthPrefix at hx ⊢
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact Finset.mem_insert_self 1 _
  · obtain ⟨k, hk, hx⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_insert_of_mem <| Finset.mem_biUnion.mpr
      ⟨k, Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le (by omega)), hx⟩

theorem truthBlock_disjoint_truthPrefix (K : ℕ → ℕ) {i j : ℕ} (h : j < i) :
    Disjoint (truthBlock K i) (truthPrefix K j) := by
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  rcases Finset.mem_insert.mp hy with rfl | hy
  · have := truthBlock_ge_two K hx
    omega
  · obtain ⟨k, hk, hy⟩ := Finset.mem_biUnion.mp hy
    have hk' := Finset.mem_range.mp hk
    exact Finset.disjoint_left.mp (truthBlock_disjoint K (by omega : i ≠ k)) hx hy

theorem zero_notMem_truthPrefix (K : ℕ → ℕ) (j : ℕ) : 0 ∉ truthPrefix K j := by
  intro h
  rcases Finset.mem_insert.mp h with h | h
  · omega
  · obtain ⟨k, _, hx⟩ := Finset.mem_biUnion.mp h
    have := truthBlock_ge_two K hx
    omega

@[simp]
theorem one_mem_truthPrefix (K : ℕ → ℕ) (j : ℕ) : 1 ∈ truthPrefix K j :=
  Finset.mem_insert_self 1 _

private noncomputable def truthWeight (η : ℕ → ℝ≥0∞) : ℕ → ℝ≥0∞
  | 0 => 1 - ∑' j, η j
  | j + 1 => η j

private noncomputable def truthStageLaw (η : ℕ → ℝ≥0∞) (hη : (∑' j, η j) ≤ 1) : PMF ℕ :=
  ⟨truthWeight η, by
    have ht : HasSum (fun j => truthWeight η (j + 1)) (∑' j, η j) :=
      (CompleteLattice.summable : Summable η).hasSum
    simpa only [truthWeight, tsub_add_cancel_of_le hη] using ht.zero_add⟩

@[simp] private theorem truthStageLaw_zero (η : ℕ → ℝ≥0∞) (hη : (∑' j, η j) ≤ 1) :
    truthStageLaw η hη 0 = 1 - ∑' j, η j := rfl

@[simp] private theorem truthStageLaw_succ (η : ℕ → ℝ≥0∞) (hη : (∑' j, η j) ≤ 1) (i : ℕ) :
    truthStageLaw η hη (i + 1) = η i := rfl

private noncomputable def truthStageComponent (K : ℕ → ℕ) (hK : ∀ j, 0 < K j) : ℕ → PMF ℕ
  | 0 => PMF.pure 1
  | j + 1 => finiteUniform (truthBlock K j) (Finset.card_pos.mp (truthBlock_card K j ▸ hK j))

/-- The mass not assigned to the supplied blocks is placed on the anchor 1. -/
noncomputable def blockTruth (K : ℕ → ℕ) (hK : ∀ j, 0 < K j)
    (η : ℕ → ℝ≥0∞) (hη : (∑' j, η j) ≤ 1) : PMF ℕ :=
  (truthStageLaw η hη).bind (truthStageComponent K hK)

theorem blockTruth_apply_of_mem (K : ℕ → ℕ) (hK : ∀ j, 0 < K j)
    (η : ℕ → ℝ≥0∞) (hη : (∑' j, η j) ≤ 1) {j x : ℕ} (hx : x ∈ truthBlock K j) :
    blockTruth K hK η hη x = η j / (K j : ℝ≥0∞) := by
  rw [blockTruth, PMF.bind_apply, tsum_eq_single (j + 1)]
  · simp [truthStageComponent, finiteUniform_apply, hx,
      truthBlock_card, div_eq_mul_inv]
  · intro i hi
    cases i with
    | zero =>
      have hx1 : x ≠ 1 := by have := truthBlock_ge_two K hx; omega
      simp [truthStageComponent, PMF.pure_apply, hx1]
    | succ i =>
      have hij : j ≠ i := by omega
      have hxi : x ∉ truthBlock K i :=
        fun h => Finset.disjoint_left.mp (truthBlock_disjoint K hij) hx h
      simp [truthStageComponent, finiteUniform_apply, hxi]

theorem blockTruth_apply_one (K : ℕ → ℕ) (hK : ∀ j, 0 < K j)
    (η : ℕ → ℝ≥0∞) (hη : (∑' j, η j) ≤ 1) :
    blockTruth K hK η hη 1 = 1 - ∑' j, η j := by
  rw [blockTruth, PMF.bind_apply, tsum_eq_single 0]
  · simp [truthStageComponent]
  · intro i hi
    cases i with
    | zero => exact (hi rfl).elim
    | succ i =>
      have h : 1 ∉ truthBlock K i := fun hx => by have := truthBlock_ge_two K hx; omega
      simp [truthStageComponent, finiteUniform_apply, h]

theorem blockTruth_apply_zero (K : ℕ → ℕ) (hK : ∀ j, 0 < K j)
    (η : ℕ → ℝ≥0∞) (hη : (∑' j, η j) ≤ 1) :
    blockTruth K hK η hη 0 = 0 := by
  rw [blockTruth, PMF.bind_apply, tsum_eq_zero_iff]
  intro i
  cases i with
  | zero => simp [truthStageComponent, PMF.pure_apply]
  | succ i =>
    have h : 0 ∉ truthBlock K i := fun hx => by have := truthBlock_ge_two K hx; omega
    simp [truthStageComponent, finiteUniform_apply, h]

theorem blockTruth_ne_zero_on_prefix (K : ℕ → ℕ) (hK : ∀ j, 0 < K j)
    (η : ℕ → ℝ≥0∞) (hη : (∑' j, η j) < 1) (hpos : ∀ j, η j ≠ 0)
    {j x : ℕ} (hx : x ∈ truthPrefix K j) : blockTruth K hK η hη.le x ≠ 0 := by
  rcases Finset.mem_insert.mp hx with rfl | hx
  · rw [blockTruth_apply_one]
    exact ne_of_gt (tsub_pos_of_lt hη)
  · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    rw [blockTruth_apply_of_mem K hK η hη.le hi, div_eq_mul_inv]
    exact mul_ne_zero (hpos i) (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))

private theorem truthStageComponent_support (K : ℕ → ℕ) (hK : ∀ j, 0 < K j) (i : ℕ) :
    (truthStageComponent K hK (i + 1)).support ⊆ (truthBlock K i : Set ℕ) := by
  intro x hx
  by_contra h
  have hB : x ∉ truthBlock K i := h
  change truthStageComponent K hK (i + 1) x ≠ 0 at hx
  simp [truthStageComponent, finiteUniform_apply, hB] at hx

theorem blockTruth_tail (K : ℕ → ℕ) (hK : ∀ j, 0 < K j)
    (η : ℕ → ℝ≥0∞) (hη : (∑' j, η j) ≤ 1) (j : ℕ) :
    (blockTruth K hK η hη).toMeasure ((truthPrefix K j : Set ℕ)ᶜ) =
      ∑' k, η (k + j + 1) := by
  rw [blockTruth, PMF.toMeasure_bind_apply _ _ _ MeasurableSet.of_discrete]
  let D : Set ℕ := (truthPrefix K j : Set ℕ)
  let f : ℕ → ℝ≥0∞ := fun i => if i < j + 2 then 0 else η (i - 1)
  have heq (i : ℕ) :
      truthStageLaw η hη i * (truthStageComponent K hK i).toMeasure Dᶜ = f i := by
    cases i with
    | zero =>
      have hD : 1 ∉ Dᶜ := by simp [D]
      rw [truthStageComponent, PMF.toMeasure_pure_apply _ _ MeasurableSet.of_discrete]
      simp [f, hD]
    | succ i =>
      by_cases hi : i ≤ j
      · have hzero : (truthStageComponent K hK (i + 1)).toMeasure Dᶜ = 0 := by
          rw [PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete]
          exact Set.disjoint_left.mpr fun x hx hy => hy
            (truthBlock_subset_truthPrefix K hi (truthStageComponent_support K hK i hx))
        rw [hzero]
        simp [f, (show i + 1 < j + 2 by omega)]
      · have hone : (truthStageComponent K hK (i + 1)).toMeasure Dᶜ = 1 := by
          rw [PMF.toMeasure_apply_eq_one_iff _ MeasurableSet.of_discrete]
          exact fun x hx hy => Finset.disjoint_left.mp
            (truthBlock_disjoint_truthPrefix K (by omega)) (truthStageComponent_support K hK i hx) hy
        rw [hone]
        simp [f, (show ¬ (i + 1 < j + 2) by omega)]
  change (∑' i, truthStageLaw η hη i * (truthStageComponent K hK i).toMeasure Dᶜ) = _
  simp_rw [heq]
  have hshift : (fun k => f (k + (j + 2))) = fun k => η (k + j + 1) := by
    funext k
    simp only [f, ite_eq_right (show ¬ (k + (j + 2) < j + 2) by omega)]
    congr 1
  have htail : HasSum (fun k => f (k + (j + 2))) (∑' k, η (k + j + 1)) := by
    rw [hshift]
    exact CompleteLattice.summable.hasSum
  have hstart : (∑ i ∈ Finset.range (j + 2), f i) = 0 :=
    Finset.sum_eq_zero fun _ hi => ite_eq_left (Finset.mem_range.mp hi)
  simpa only [hstart, zero_add] using htail.sum_range_add.tsum_eq

end InfoTheory.Solutions.BayesPredictiveKlConsistency
