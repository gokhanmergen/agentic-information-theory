import InfoTheory.PaperProofs.EssentialMIFixedReductionSupport.DenseEstimate
import InfoTheory.PaperProofs.EssentialMIFixedReductionSupport.SparseEstimate
import Mathlib.Data.Finset.Powerset

/-! # Finite single-merge bound for positive joint laws -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.EssentialMIFixedReduction

/-- Combining the dense estimates and the ordered sparse absorption gives
the finite cutoff bound for a law with all joint masses positive. -/
theorem positive_bin_cell_bound {N M r B h : ℕ} (hr : 1 ≤ r) (hN : r + 1 ≤ N)
    (hB : r + 1 ≤ B) (hh : 1 ≤ h)
    [Nonempty (Fin N)] [Nonempty (Fin M)] (P : ProbDist (Fin N × Fin M))
    (hpos : ∀ i c, 0 < P.pmf (i, c)) {a κ : ℝ} (ha : 0 < a) (ha₁ : a < 1)
    (hΨ : 0 < 1 - ((r + 1 : ℕ) * (r : ℝ) / 2) / (B : ℝ))
    (hcut : (r : ℝ) * a ^ (h - 1) ≤ κ)
    (habsorb : ∀ U : Finset (Fin N), U.Nonempty → ∀ j : Fin N, j ∉ U →
      (∑ i ∈ U, P.fst.pmf i) ≤ κ * P.fst.pmf j →
        singleMergeLoss P (insert j U) ≤
          (1 + sparseEta r) * (∑ i ∈ U, rowContribution P i) + sparseEta r * rowContribution P j) :
    ∃ U : Finset (Fin N), U.card = r + 1 ∧
      ((N - (h * (B - 1) + r - 1) : ℕ) : ℝ) * singleMergeLoss P U ≤
        max (cConst r * a⁻¹ / (1 - ((r + 1 : ℕ) * (r : ℝ) / 2) / (B : ℝ))) (cConst r) *
          (Real.log 2 * mutualInfo P) := by
  classical
  have hp (i : Fin N) : 0 < P.fst.pmf i :=
    Finset.sum_pos (fun c _ => hpos i c) Finset.univ_nonempty
  have hq (c : Fin M) : 0 < P.snd.pmf c :=
    Finset.sum_pos (fun i _ => hpos i c) Finset.univ_nonempty
  have hp₁ (i : Fin N) : P.fst.pmf i ≤ 1 := by
    rw [← P.fst.sum_one]
    exact Finset.single_le_sum (fun j _ => P.fst.nonneg j) (Finset.mem_univ i)
  choose d hbin using fun i => exists_geometric_bin ha ha₁ (hp i) (hp₁ i)
  let F (b : ℕ) := (Finset.univ : Finset (Fin N)).filter fun i => d i = b
  let D := (Finset.univ : Finset (Fin N)).filter fun i => B ≤ (F (d i)).card
  let S := Dᶜ
  let labels := D.image d
  let J := rowContribution P
  let A := cConst r * a⁻¹ / (1 - ((r + 1 : ℕ) * (r : ℝ) / 2) / (B : ℝ))
  have hJn (i : Fin N) : 0 ≤ J i := rowContribution_nonneg P hp hq i
  have hfamily : (Finset.powersetCard (r + 1) (Finset.univ : Finset (Fin N))).Nonempty := by
    apply Finset.powersetCard_nonempty.mpr
    simpa using hN
  obtain ⟨U, hU, hmin⟩ := (Finset.powersetCard (r + 1) Finset.univ).exists_min_image
    (singleMergeLoss P) hfamily
  have hUc : U.card = r + 1 := (Finset.mem_powersetCard.mp hU).2
  let L := singleMergeLoss P U
  have hL : 0 ≤ L := singleMergeLoss_nonneg P hp U (Finset.card_pos.mp (by rw [hUc]; omega))
  have hminL (T : Finset (Fin N)) (hT : T.card = r + 1) : L ≤ singleMergeLoss P T :=
    hmin T (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT⟩)
  have hdense (b : ℕ) (hb : b ∈ labels) : B ≤ (F b).card := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
    exact (Finset.mem_filter.mp hi).2
  have hF (b : ℕ) (hb : b ∈ labels) : (D.filter fun i => d i = b) = F b := by
    ext i
    simp only [D, F, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ hdense b hb, h⟩⟩
  have hdenseLoss (b : ℕ) (hb : b ∈ labels) : ((F b).card : ℝ) * L ≤ A * ∑ i ∈ F b, J i := by
    have hh := dense_bin_charge P hpos (F b) (hdense b hb) hB hr
      (show 0 < a ^ (b + 1) by positivity)
      (pmax := a ^ b) (fun i hi => by
        have h := (Finset.mem_filter.mp hi).2
        rw [← h]
        exact ⟨(hbin i).1.le, (hbin i).2⟩)
      hΨ hL hminL
    rw [geometric_bin_ratio ha] at hh
    exact hh
  have hcount : (∑ b ∈ labels, (F b).card) = D.card := by
    rw [Finset.card_eq_sum_card_image d D]
    exact Finset.sum_congr rfl fun b hb => congrArg Finset.card (hF b hb).symm
  have hsum : (∑ b ∈ labels, ∑ i ∈ F b, J i) = ∑ i ∈ D, J i := by
    calc
      _ = ∑ b ∈ labels, ∑ i ∈ D.filter (fun i => d i = b), J i :=
        Finset.sum_congr rfl fun b hb => by rw [hF b hb]
      _ = _ := Finset.sum_fiberwise_of_maps_to (fun _ hi => Finset.mem_image_of_mem d hi) J
  have hd : (D.card : ℝ) * L ≤ A * ∑ i ∈ D, J i := by
    have h := Finset.sum_le_sum fun b hb => hdenseLoss b hb
    rw [← Finset.sum_mul, ← Nat.cast_sum, hcount, ← Finset.mul_sum, hsum] at h
    exact h
  have hcap (b : ℕ) : (S.filter (fun i => d i = b)).card ≤ B - 1 := by
    by_cases he : (S.filter (fun i => d i = b)).Nonempty
    · obtain ⟨i, hi⟩ := he
      obtain ⟨hiS, hib⟩ := Finset.mem_filter.mp hi
      have hiD : i ∉ D := Finset.mem_compl.mp hiS
      have hl : ¬ B ≤ (F b).card := by
        intro hh
        exact hiD (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hib.symm ▸ hh⟩)
      have hm : (S.filter (fun i => d i = b)).card ≤ (F b).card :=
        Finset.card_mono fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.card_empty]
      exact Nat.zero_le _
  have hs := sparse_subset_charge (B := B - 1) hr hh (by omega)
    P hp hq S d hcap ha ha₁.le (sparseEta_pos hr).le hbin hcut habsorb hminL
  rw [sparseEta_charge] at hs
  have hall := dense_sparse_charge hL
    (Finset.sum_nonneg (fun i _ => hJn i)) (Finset.sum_nonneg (fun i _ => hJn i)) hd hs
  have hcard : D.card + S.card = N := by
    have h := Finset.card_compl_add_card D
    rw [Fintype.card_fin] at h
    change D.card + Dᶜ.card = N
    omega
  rw [hcard, Finset.sum_add_sum_compl D, ← mutualInfo_eq_sum_rowContribution P] at hall
  exact ⟨U, hUc, hall⟩

end InfoTheory.PaperProofs.EssentialMIFixedReduction
