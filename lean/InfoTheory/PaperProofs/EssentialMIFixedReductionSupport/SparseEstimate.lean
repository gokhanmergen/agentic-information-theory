import InfoTheory.PaperProofs.EssentialMIFixedReductionSupport.CellContributions
import InfoTheory.PaperProofs.EssentialMIFixedReductionSupport.MassBins

/-! # Sparse observation bins and grouped absorption -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.EssentialMIFixedReduction

/-- Sorted sparse bins charge the loss to each heavy row at most once
and to each light row at most \(r\) times. -/
theorem sparse_subset_charge {N M r h B : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h) (hB : 1 ≤ B)
    [Nonempty (Fin N)] (P : ProbDist (Fin N × Fin M))
    (hp : ∀ i, 0 < P.fst.pmf i) (hq : ∀ c, 0 < P.snd.pmf c)
    (S : Finset (Fin N)) (d : Fin N → ℕ)
    (hcap : ∀ b, (S.filter fun i => d i = b).card ≤ B)
    {a κ η L : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hη : 0 ≤ η)
    (hbin : ∀ i, a ^ (d i + 1) < P.fst.pmf i ∧ P.fst.pmf i ≤ a ^ (d i))
    (hcut : (r : ℝ) * a ^ (h - 1) ≤ κ)
    (habsorb : ∀ U : Finset (Fin N), U.Nonempty → ∀ j : Fin N, j ∉ U →
      (∑ i ∈ U, P.fst.pmf i) ≤ κ * P.fst.pmf j →
        singleMergeLoss P (insert j U) ≤
          (1 + η) * (∑ i ∈ U, rowContribution P i) + η * rowContribution P j)
    (hL : ∀ U : Finset (Fin N), U.card = r + 1 → L ≤ singleMergeLoss P U) :
    ((S.card - (h * B + r - 1) : ℕ) : ℝ) * L ≤
      ((r : ℝ) * (1 + η) + η) * ∑ i ∈ S, rowContribution P i := by
  classical
  let n := S.card
  let m := h * B
  have hm : 0 < m := Nat.mul_pos (by omega) (by omega)
  obtain ⟨e, he⟩ := exists_sorted_label_equiv S d
  let pick (i : ℕ) : Fin N :=
    if hi : i < n then (e ⟨i, hi⟩).val else Classical.choice inferInstance
  let d' := d ∘ pick
  let J := rowContribution P ∘ pick
  have hpick (i : ℕ) (hi : i < n) : pick i = (e ⟨i, hi⟩).val := by simp [pick, hi]
  have hpickS (i : ℕ) (hi : i < n) : pick i ∈ S := by rw [hpick i hi]; exact (e _).property
  have hpick_inj {i j : ℕ} (hi : i < n) (hj : j < n) (hij : pick i = pick j) : i = j := by
    rw [hpick i hi, hpick j hj] at hij
    exact congrArg Fin.val (e.injective (Subtype.ext hij))
  have hd' (i j : ℕ) (hij : i ≤ j) (hj : j < n) : d' i ≤ d' j := by
    have hi := hij.trans_lt hj
    change d (pick i) ≤ d (pick j)
    rw [hpick i hi, hpick j hj]
    exact he hij
  have hcap' (b : ℕ) : ((Finset.range n).filter fun i => d' i = b).card ≤ B := by
    refine (Finset.card_le_card_of_injOn (f := pick) ?_ ?_).trans (hcap b)
    · intro i hi
      obtain ⟨hi, hib⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨hpickS i (Finset.mem_range.mp hi), hib⟩
    · intro i hi j hj hij
      exact hpick_inj (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) hij
  have hJsum : (∑ i ∈ Finset.range n, J i) = ∑ i ∈ S, rowContribution P i := by
    calc
      _ = ∑ i : Fin n, J i.val := (Fin.sum_univ_eq_sum_range J n).symm
      _ = ∑ s : S, rowContribution P s.val := by
        simp only [J, Function.comp_apply, hpick _ (Fin.isLt _)]
        exact e.sum_comp (fun s : S => rowContribution P s.val)
      _ = _ := Finset.sum_coe_sort S (rowContribution P)
  have hmerge : ∀ i < n - (m + r - 1), L ≤ η * J i +
      (1 + η) * ∑ j ∈ Finset.range r, J (i + (m + j)) := by
    intro i hi
    have hin : i + m < n := by omega
    let light (j : Fin r) := pick (i + (m + j.val))
    let U := Finset.univ.image light
    have hlin (j : Fin r) : i + (m + j.val) < n := by have := j.isLt; omega
    have hlinj : Function.Injective light := by
      intro j k hjk
      have heq := hpick_inj (hlin j) (hlin k) hjk
      exact Fin.ext (by omega)
    have hUc : U.card = r := by
      change (Finset.univ.image light).card = r
      rw [Finset.card_image_of_injective _ hlinj]
      simp
    have hUne : U.Nonempty := Finset.card_pos.mp (by rw [hUc]; omega)
    have hnot : pick i ∉ U := by
      intro hu
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hu
      have ht := hpick_inj (hlin j) (by omega : i < n) hj
      omega
    have hgap : d' i + h ≤ d' (i + m) := ordered_sparse_bin_gap d' hd' hcap' hin
    have hlight (j : Fin r) : P.fst.pmf (light j) ≤ P.fst.pmf (pick i) * a ^ (h - 1) := by
      have hl := hgap.trans (hd' _ _ (by omega) (hlin j))
      exact (geometric_sparse_mass_le ha.le ha₁ (by omega : 0 < h) hl
        (hbin (pick i)).1.le (hbin (light j)).2).trans_eq (mul_comm _ _)
    have hmass : (∑ j ∈ U, P.fst.pmf j) ≤ κ * P.fst.pmf (pick i) := by
      change (∑ j ∈ Finset.univ.image light, P.fst.pmf j) ≤ _
      rw [Finset.sum_image hlinj.injOn]
      calc
        _ ≤ ∑ _ : Fin r, P.fst.pmf (pick i) * a ^ (h - 1) :=
          Finset.sum_le_sum fun j _ => hlight j
        _ = (r : ℝ) * a ^ (h - 1) * P.fst.pmf (pick i) := by simp [nsmul_eq_mul]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hcut (hp _).le
    have hc : (insert (pick i) U).card = r + 1 := by rw [Finset.card_insert_of_notMem hnot, hUc]
    have hJ_U : ∑ j ∈ U, rowContribution P j = ∑ j ∈ Finset.range r, J (i + (m + j)) := by
      change ∑ j ∈ Finset.univ.image light, rowContribution P j = _
      rw [Finset.sum_image hlinj.injOn]
      exact Fin.sum_univ_eq_sum_range (fun j => J (i + (m + j))) r
    have hbound := (hL _ hc).trans (habsorb U hUne (pick i) hnot hmass)
    rw [hJ_U] at hbound
    change L ≤ (1 + η) * _ + η * J i at hbound
    linarith
  have h := sparse_list_charge hr J (fun i => rowContribution_nonneg P hp hq (pick i)) hη hmerge
  rw [hJsum] at h
  exact h

end InfoTheory.PaperProofs.EssentialMIFixedReduction
