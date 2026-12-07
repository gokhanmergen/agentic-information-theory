import InfoTheory.PaperProofs.EssentialMIFixedReductionSupport.Scalar
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat

/-! # Dense and sparse bin charge accounting -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.EssentialMIFixedReduction

/-- For fixed reduction, the sparse charge coefficient can be held at the
sharp constant while the bin width shrinks. -/
noncomputable def sparseEta (r : ℕ) : ℝ :=
  (cConst r - (r : ℝ)) / ((r : ℝ) + 1)

theorem sparseEta_pos {r : ℕ} (hr : 1 ≤ r) : 0 < sparseEta r := by
  exact div_pos (sub_pos.mpr (lt_cConst hr)) (by positivity)

theorem sparseEta_lt_one {r : ℕ} (hr : 1 ≤ r) : sparseEta r < 1 := by
  have hb := cConst_lt_add_one hr
  have h : cConst r - (r : ℝ) < (r : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) r]
  exact (div_lt_one (by positivity)).mpr h

theorem sparseEta_charge (r : ℕ) :
    (r : ℝ) * (1 + sparseEta r) + sparseEta r = cConst r := by
  unfold sparseEta
  field_simp
  ring

private theorem sum_shift_le (J : ℕ → ℝ) (hJ : ∀ i, 0 ≤ J i) {q t n : ℕ}
    (hqt : q + t ≤ n) :
    (∑ i ∈ Finset.range q, J (i + t)) ≤ ∑ i ∈ Finset.range n, J i := by
  let e : ℕ ↪ ℕ := ⟨fun i => i + t, fun _ _ h => Nat.add_right_cancel h⟩
  have hsub : (Finset.range q).map e ⊆ Finset.range n := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    rw [Finset.mem_range] at hi ⊢
    change i + t < n
    omega
  calc
    (∑ i ∈ Finset.range q, J (i + t)) = ∑ i ∈ (Finset.range q).map e, J i :=
      (Finset.sum_map (Finset.range q) e J).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hJ i)

/-- In the sparse list, each charge to an earlier heavy row is used at most
once, and each charge to a later light row is used at most `r` times. -/
theorem sparse_list_charge {n m r : ℕ} (hr : 1 ≤ r) (J : ℕ → ℝ) (hJ : ∀ i, 0 ≤ J i)
    {η L : ℝ} (hη : 0 ≤ η)
    (hmerge : ∀ i < n - (m + r - 1), L ≤ η * J i +
      (1 + η) * ∑ j ∈ Finset.range r, J (i + (m + j))) :
    ((n - (m + r - 1) : ℕ) : ℝ) * L ≤
      ((r : ℝ) * (1 + η) + η) * ∑ i ∈ Finset.range n, J i := by
  let q := n - (m + r - 1)
  by_cases hq : q = 0
  · simp only [q] at hq
    rw [hq, Nat.cast_zero, zero_mul]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hJ i)
  have hq' : 0 < q := Nat.pos_of_ne_zero hq
  have hqn : q ≤ n := Nat.sub_le _ _
  have hheavy : (∑ i ∈ Finset.range q, J i) ≤ ∑ i ∈ Finset.range n, J i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hqn) (fun i _ _ => hJ i)
  have hlight : (∑ i ∈ Finset.range q, ∑ j ∈ Finset.range r, J (i + (m + j))) ≤
      (r : ℝ) * ∑ i ∈ Finset.range n, J i := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _j ∈ Finset.range r, ∑ i ∈ Finset.range n, J i := by
        refine Finset.sum_le_sum fun j hj => sum_shift_le J hJ ?_
        rw [Finset.mem_range] at hj
        dsimp [q] at hq' ⊢
        omega
      _ = _ := by simp [nsmul_eq_mul]
  have hsum := Finset.sum_le_sum (s := Finset.range q)
    (fun i hi => hmerge i (Finset.mem_range.mp hi))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  dsimp [q] at hsum
  have hh := mul_le_mul_of_nonneg_left hheavy hη
  have hl := mul_le_mul_of_nonneg_left hlight (by positivity : 0 ≤ 1 + η)
  dsimp [q] at hh hl
  nlinarith only [hsum, hh, hl]

/-- Combining the dense and sparse losses yields the finite cutoff bound
once each bin estimate and the ordered sparse estimate have been supplied. -/
theorem dense_sparse_charge {nd ns m r : ℕ} {L Id Is A B : ℝ}
    (hL : 0 ≤ L) (hId : 0 ≤ Id) (hIs : 0 ≤ Is)
    (hd : (nd : ℝ) * L ≤ A * Id)
    (hs : ((ns - (m + r - 1) : ℕ) : ℝ) * L ≤ B * Is) :
    ((nd + ns - (m + r - 1) : ℕ) : ℝ) * L ≤ max A B * (Id + Is) := by
  have hn : nd + ns - (m + r - 1) ≤ nd + (ns - (m + r - 1)) := by omega
  have hn' : ((nd + ns - (m + r - 1) : ℕ) : ℝ) ≤
      (nd : ℝ) + ((ns - (m + r - 1) : ℕ) : ℝ) := by exact_mod_cast hn
  calc
    _ ≤ ((nd : ℝ) + ((ns - (m + r - 1) : ℕ) : ℝ)) * L :=
      mul_le_mul_of_nonneg_right hn' hL
    _ ≤ A * Id + B * Is := by rw [add_mul]; exact add_le_add hd hs
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hId)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hIs)

/-- In a sparse list sorted by its bin labels, an index gap of \(hB\)
spans at least \(h\) bins when no bin holds more than \(B\) letters. -/
theorem ordered_sparse_bin_gap {n h B i : ℕ} (d : ℕ → ℕ)
    (hd : ∀ a b, a ≤ b → b < n → d a ≤ d b)
    (hcap : ∀ b, ((Finset.range n).filter fun j => d j = b).card ≤ B)
    (hi : i + h * B < n) :
    d i + h ≤ d (i + h * B) := by
  let S := Finset.Icc i (i + h * B)
  let T := Finset.Ico (d i) (d i + h)
  by_contra hgap
  have hmap : (S : Set ℕ).MapsTo d T := by
    intro j hj
    have hJ := Finset.mem_Icc.mp hj
    exact Finset.mem_Ico.mpr ⟨hd i j hJ.1 (hJ.2.trans_lt hi),
      (hd j _ hJ.2 hi).trans_lt (lt_of_not_ge hgap)⟩
  have hsum := Finset.card_eq_sum_card_fiberwise hmap
  have hS : S.card = h * B + 1 := by dsimp [S]; rw [Nat.card_Icc]; omega
  have hT : T.card = h := by dsimp [T]; rw [Nat.card_Ico]; omega
  have hcount (b : ℕ) : (S.filter fun j => d j = b).card ≤ B := by
    apply le_trans (Finset.card_mono ?_) (hcap b)
    intro j hj
    obtain ⟨hjs, hdb⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr ((Finset.mem_Icc.mp hjs).2.trans_lt hi), hdb⟩
  have hh := Finset.sum_le_sum (s := T) (fun b _ => hcount b)
  rw [← hsum, hS, Finset.sum_const, nsmul_eq_mul, hT] at hh
  have hh' : h * B + 1 ≤ h * B := by simpa [Nat.mul_comm] using hh
  omega

end InfoTheory.PaperProofs.EssentialMIFixedReduction
