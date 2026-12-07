import InfoTheory.Core
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Uniform-observation witness for fixed reduction -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.EssentialMIFixedReduction

/-- Each extra row starts a different block of \(2r+1\) target symbols. -/
def extraZeroEmbedding {M r : ℕ} (hM : r * (2 * r + 1) < M) (j : Fin r) :
    Fin (2 * r + 1) ↪ Fin M :=
  ⟨fun k => ⟨j.val * (2 * r + 1) + k.val, by
      have hj := Nat.mul_le_mul_right (2 * r + 1) (Nat.succ_le_of_lt j.isLt)
      rw [Nat.succ_mul] at hj
      exact ((Nat.add_lt_add_left k.isLt _).trans_le hj).trans hM⟩,
    fun _ _ h => Fin.ext (Nat.add_left_cancel (Fin.mk.inj h))⟩

/-- The extra rows have disjoint zero sets, each of cardinality \(2r+1\). -/
def extraZeroSet {M r : ℕ} (hM : r * (2 * r + 1) < M) (j : Fin r) :
    Finset (Fin M) :=
  Finset.univ.map (extraZeroEmbedding hM j)

@[simp] theorem card_extraZeroSet {M r : ℕ} (hM : r * (2 * r + 1) < M) (j : Fin r) :
    (extraZeroSet hM j).card = 2 * r + 1 := by simp [extraZeroSet]

theorem extraZeroSet_disjoint {M r : ℕ} (hM : r * (2 * r + 1) < M) :
    Pairwise fun i j : Fin r => Disjoint (extraZeroSet hM i) (extraZeroSet hM j) := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro y hi hj
  obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hi
  obtain ⟨b, _, hb⟩ := Finset.mem_map.mp hj
  have he := congrArg Fin.val (ha.trans hb.symm)
  change i.val * (2 * r + 1) + a.val = j.val * (2 * r + 1) + b.val at he
  have hineq {i' j' : Fin r} {a' b' : Fin (2 * r + 1)}
      (hij' : i'.val < j'.val) :
      i'.val * (2 * r + 1) + a'.val < j'.val * (2 * r + 1) + b'.val := by
    have h := Nat.mul_le_mul_right (2 * r + 1) (Nat.succ_le_of_lt hij')
    rw [Nat.succ_mul] at h
    exact ((Nat.add_lt_add_left a'.isLt _).trans_le h).trans_le (Nat.le_add_right _ _)
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => hij (Fin.ext h)) with h | h
  · exact (hineq (a' := a) (b' := b) h).ne he
  · exact (hineq (a' := b) (b' := a) h).ne he.symm

private def witnessZeroSet {M r : ℕ} (hM : r * (2 * r + 1) < M) :
    Fin M ⊕ Fin r → Finset (Fin M) :=
  Sum.elim (fun i => {i}) (extraZeroSet hM)

private theorem card_witnessZeroSet_lt {M r : ℕ} (hr : 1 ≤ r)
    (hM : r * (2 * r + 1) < M) (i : Fin M ⊕ Fin r) :
    (witnessZeroSet hM i).card < M := by
  have h : 2 * r + 1 ≤ r * (2 * r + 1) := by
    simpa using Nat.mul_le_mul_right (2 * r + 1) hr
  cases i with
  | inl i => simp [witnessZeroSet]; omega
  | inr j => simpa [witnessZeroSet] using h.trans_lt hM

private noncomputable def witnessEntry {M r : ℕ} (hM : r * (2 * r + 1) < M)
    (i : Fin M ⊕ Fin r) (c : Fin M) : ℝ :=
  if c ∈ witnessZeroSet hM i then 0 else ((M + r : ℕ) : ℝ)⁻¹ /
    (M - (witnessZeroSet hM i).card : ℕ)

private theorem sum_witnessEntry {M r : ℕ} (hr : 1 ≤ r)
    (hM : r * (2 * r + 1) < M) (i : Fin M ⊕ Fin r) :
    ∑ c, witnessEntry hM i c = ((M + r : ℕ) : ℝ)⁻¹ := by
  classical
  let E := witnessZeroSet hM i
  have hEc : Eᶜ.card = M - E.card := by
    have h := Finset.card_compl_add_card E
    rw [Fintype.card_fin] at h
    omega
  have hE : 0 < M - E.card := Nat.sub_pos_of_lt (card_witnessZeroSet_lt hr hM i)
  have heq (c : Fin M) : witnessEntry hM i c =
      if c ∈ Eᶜ then ((M + r : ℕ) : ℝ)⁻¹ / ((M - E.card : ℕ) : ℝ) else 0 := by
    by_cases hc : c ∈ E <;> simp [witnessEntry, ← show E = witnessZeroSet hM i from rfl, hc]
  simp_rw [heq]
  rw [← Finset.sum_filter]
  have hfil : (Finset.univ.filter (· ∈ Eᶜ)) = Eᶜ := by ext c; simp
  rw [hfil, Finset.sum_const, hEc, nsmul_eq_mul]
  field_simp [show ((M - E.card : ℕ) : ℝ) ≠ 0 by exact_mod_cast hE.ne']

/-- Uniform-marginal law with the regular complement-of-diagonal rows
and the disjoint zero blocks of the extra rows. -/
noncomputable def fixedReductionWitness {M r : ℕ} (hr : 1 ≤ r)
    (hM : r * (2 * r + 1) < M) : ProbDist (Fin (M + r) × Fin M) where
  pmf z := witnessEntry hM (finSumFinEquiv.symm z.1) z.2
  nonneg z := by
    unfold witnessEntry
    split <;> positivity
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [sum_witnessEntry hr hM]
    have hn : (((M + r : ℕ) : ℝ)) ≠ 0 := by exact_mod_cast (show M + r ≠ 0 by omega)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hn

theorem fixedReductionWitness_uniform {M r : ℕ} (hr : 1 ≤ r)
    (hM : r * (2 * r + 1) < M) (i : Fin (M + r)) :
    (fixedReductionWitness hr hM).fst.pmf i = ((M + r : ℕ) : ℝ)⁻¹ :=
  sum_witnessEntry hr hM (finSumFinEquiv.symm i)

theorem fixedReductionWitness_regular_pmf {M r : ℕ} (hr : 1 ≤ r)
    (hM : r * (2 * r + 1) < M) (i c : Fin M) :
    (fixedReductionWitness hr hM).pmf (Fin.castAdd r i, c) =
      if c = i then 0 else ((M + r : ℕ) : ℝ)⁻¹ / ((M - 1 : ℕ) : ℝ) := by
  simp [fixedReductionWitness, witnessEntry, witnessZeroSet]

theorem fixedReductionWitness_extra_pmf {M r : ℕ} (hr : 1 ≤ r)
    (hM : r * (2 * r + 1) < M) (j : Fin r) (c : Fin M) :
    (fixedReductionWitness hr hM).pmf (Fin.natAdd M j, c) =
      if c ∈ extraZeroSet hM j then 0 else
        ((M + r : ℕ) : ℝ)⁻¹ / ((M - (2 * r + 1) : ℕ) : ℝ) := by
  simp [fixedReductionWitness, witnessEntry, witnessZeroSet]

end InfoTheory.PaperProofs.EssentialMIFixedReduction
