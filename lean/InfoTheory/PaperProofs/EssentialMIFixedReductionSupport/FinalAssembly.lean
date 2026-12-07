import InfoTheory.PaperProofs.EssentialMIFixedReductionSupport.PositiveBinBound
import InfoTheory.PaperProofs.EssentialMIFixedReductionSupport.Cutoff
import InfoTheory.PaperProofs.EssentialMIFixedReductionSupport.Rate
import InfoTheory.PaperProofs.EssentialMIFixedReductionSupport.Perturbation
import InfoTheory.PaperProofs.EssentialMIFixedReductionSupport.LowerConsequences
import InfoTheory.PaperProofs.EssentialMIFixedReductionSupport.Retention

/-! From the finite merge losses to the fixed-reduction limits. -/

open InfoTheory InfoTheory.Bridge Filter
open InfoTheory.Problems.EssentialAverageMutualInformation
open InfoTheory.Known.Certificates.EssentialAverageMutualInformation
open scoped Topology BigOperators

namespace InfoTheory.PaperProofs.EssentialMIFixedReduction

private theorem target_nonempty {N M : ℕ} (P : ProbDist (Fin N × Fin M)) : Nonempty (Fin M) := by
  by_cases h : 0 < M
  · exact ⟨⟨0, h⟩⟩
  · have hz : M = 0 := by omega
    subst M
    exfalso
    simpa using P.snd.sum_one

private def IsSingleMerge {N r : ℕ} (f : Fin N → Fin (N - r)) : Prop :=
  Function.Surjective f ∧ ∃ u, (quantizerCell f u).card = r + 1 ∧
    ∀ v ≠ u, ∃ i, quantizerCell f v = {i}

/-- One nonsingleton cell suffices for the sharp leading loss uniformly over the target alphabet. -/
theorem exists_single_merge_fixed_reduction_bound {r : ℕ} (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N M : ℕ}, r + 1 ≤ N → ∀ P : ProbDist (Fin N × Fin M),
      0 < mutualInfo P → ∃ f : Fin N → Fin (N - r), Function.Surjective f ∧
        (∃ u, (quantizerCell f u).card = r + 1 ∧ ∀ v ≠ u, ∃ i, quantizerCell f v = {i}) ∧
        mutualInfo P - mutualInfo (P.map (fun xy => (f xy.1, xy.2))) ≤
          ((cConst r + C * (N : ℝ) ^ (-(1 / 3 : ℝ))) / (N : ℝ)) * mutualInfo P := by
  classical
  obtain ⟨κ, hκ, hcharge⟩ := exists_sparse_merge_charge (sparseEta_pos hr)
  obtain ⟨H, hH⟩ := exists_sparse_bin_cutoff r hκ
  let B₀ : ℕ := (r + 1) * r + r + 2
  let k : ℝ := (↑(r + 1 : ℕ) * (r : ℝ)) / 2
  let discard (B : ℕ) := (H * B + 1) * (B - 1) + r - 1
  have hc : 0 ≤ cConst r := (Nat.cast_nonneg r).trans (lt_cConst hr).le
  have hdis (B : ℕ) (hB : B₀ ≤ B) : (discard B : ℝ) ≤ ((H : ℝ) + r + 1) * (B : ℝ)^2 := by
    apply sparse_bin_discard_le
    dsimp [B₀] at hB
    omega
  obtain ⟨C, hC, hrate⟩ := fixed_reduction_rate_of_bin_bound
    (N₀ := r + 1) (B₀ := B₀) (c := cConst r) (k := k) (D := (H : ℝ) + r + 1)
    (by omega) hc (by dsimp [k]; positivity) (by positivity) discard hdis
  refine ⟨C, hC, ?_⟩
  intro N M hN P hI
  let _ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  let _ : Nonempty (Fin M) := target_nonempty P
  let S : Finset (Fin N → Fin (N - r)) := Finset.univ.filter IsSingleMerge
  let F : ℝ := (cConst r + C * (N : ℝ) ^ (-(1 / 3 : ℝ))) / (N : ℝ)
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpositive (Q : ProbDist (Fin N × Fin M)) (hQ : ∀ xy, 0 < Q.pmf xy)
      (hQI : 0 < mutualInfo Q) :
      ∃ f ∈ S, mutualInfo Q - mutualInfo (Q.map (fun xy => (f xy.1, xy.2))) ≤ F * mutualInfo Q := by
    have hqrow (i : Fin N) : 0 < Q.fst.pmf i :=
      Finset.sum_pos (fun j _ => hQ (i, j)) Finset.univ_nonempty
    have hqcol (j : Fin M) : 0 < Q.snd.pmf j :=
      Finset.sum_pos (fun i _ => hQ (i, j)) Finset.univ_nonempty
    have hcandidates : (Finset.powersetCard (r + 1) (Finset.univ : Finset (Fin N))).Nonempty :=
      Finset.powersetCard_nonempty.mpr (by simpa using hN)
    obtain ⟨U, hU, hmin⟩ := (Finset.powersetCard (r + 1) Finset.univ).exists_min_image
      (singleMergeLoss Q) hcandidates
    have hUc : U.card = r + 1 := (Finset.mem_powersetCard.mp hU).2
    let I := Real.log 2 * mutualInfo Q
    have hI' : 0 < I := mul_pos hlog hQI
    let L := singleMergeLoss Q U / I
    obtain ⟨f, hsurj, ⟨j, hj, hsing⟩, hf⟩ := exists_structured_single_merge_quantizer Q U hUc
    have hL0 : 0 ≤ L := div_nonneg
      (singleMergeLoss_nonneg Q hqrow U (Finset.card_pos.mp (by rw [hUc]; omega))) hI'.le
    have hL1 : L ≤ 1 := by
      apply (div_le_one hI').2
      rw [← hf]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (mutualInfo_nonneg _)) hlog.le
    have hL : L ≤ F := hrate N hN L ⟨hL0, hL1⟩ (by
      intro B hB hD
      have hBmin : r + 1 ≤ B := by dsimp [B₀] at hB; omega
      have hB0 : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
      have hkB : k < (B : ℝ) := by
        have h : (B₀ : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
        dsimp [B₀] at h
        push_cast at h
        dsimp [k]
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) r]
      have hPsi : 0 < 1 - k / (B : ℝ) := sub_pos.mpr ((div_lt_one hB0).2 hkB)
      let a : ℝ := (1 + 1 / (B : ℝ))⁻¹
      have ha0 : 0 < a := by dsimp [a]; positivity
      have ha1 : a < 1 := by
        have hβ : (1 : ℝ) < 1 + 1 / (B : ℝ) :=
          lt_add_of_pos_right 1 (div_pos zero_lt_one hB0)
        exact inv_lt_one_of_one_lt₀ hβ
      let h := H * B + 1
      have hcut : (r : ℝ) * a ^ (h - 1) ≤ κ := by simpa [h, a] using hH B (by omega)
      obtain ⟨U', hU', hbound⟩ := positive_bin_cell_bound (r := r) (B := B) (h := h)
        hr hN hBmin (by dsimp [h]; omega) Q (fun i c => hQ (i, c)) ha0 ha1 hPsi hcut
        (hcharge Q hqrow hqcol)
      have hmin' : singleMergeLoss Q U ≤ singleMergeLoss Q U' :=
        hmin U' (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hU'⟩)
      have hD' : (h * (B - 1) + r - 1) ≤ N := hD.le
      rw [Nat.cast_sub hD'] at hbound
      change (((N : ℝ) - (discard B : ℝ)) * singleMergeLoss Q U') ≤ _ at hbound
      have hnonneg : 0 ≤ (N : ℝ) - (discard B : ℝ) :=
        sub_nonneg.mpr (by exact_mod_cast hD.le)
      have hBnd := (mul_le_mul_of_nonneg_left hmin' hnonneg).trans hbound
      have he : a⁻¹ = 1 + 1 / (B : ℝ) := inv_inv _
      rw [he] at hBnd
      change ((N : ℝ) - (discard B : ℝ)) * (singleMergeLoss Q U / I) ≤ _
      rw [← mul_div_assoc]
      exact (div_le_iff₀ hI').2 hBnd)
    refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hsurj, j, by rw [hj, hUc], hsing⟩⟩, ?_⟩
    have hscaled := (div_le_iff₀ hI').mp hL
    rw [← hf] at hscaled
    exact le_of_mul_le_mul_left (by simpa only [I, mul_left_comm F] using hscaled) hlog
  obtain ⟨f, hf, hfL⟩ := exists_quantizer_bound_of_positive_pmf S F P hI hpositive
  have hshape : IsSingleMerge f := (Finset.mem_filter.mp hf).2
  exact ⟨f, hshape.1, hshape.2, hfL⟩

/-- The fixed-reduction coefficient for the original infimum and for the uniform-marginal infimum. -/
theorem essentialAvgMI_fixed_reduction_limit {r : ℕ} (hr : 1 ≤ r) :
    Tendsto (fun N : ℕ => (N : ℝ) * (1 - essentialAvgMI N (N - r))) atTop (𝓝 (cConst r)) ∧
    Tendsto (fun N : ℕ => (N : ℝ) * (1 - uniformEssentialAvgMI N (N - r))) atTop (𝓝 (cConst r)) := by
  obtain ⟨C, _, hupper⟩ := exists_single_merge_fixed_reduction_bound hr
  refine fixed_reduction_limits_of_quantizer_bounds (cConst r * lowerCorrection r) C ?_ ?_
  · filter_upwards [eventually_gt_atTop (r + r * (2 * r + 1))] with N hN
    obtain ⟨P, hI, hu, hl⟩ := exists_uniform_witness_loss_ge hr hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    exact ⟨P, hI, hu, by simpa only [mul_comm] using (div_le_iff₀ hN0).mp hl⟩
  · filter_upwards [eventually_ge_atTop (r + 1)] with N hN P hI
    obtain ⟨f, _, _, hf⟩ := hupper hN P hI
    change mutualInfo P - quantizedInfo P f ≤ _ at hf
    have hopt : quantizedInfo P f / mutualInfo P ≤ bestQuantizerRatio P := by
      unfold bestQuantizerRatio
      exact div_le_div_of_nonneg_right (le_ciSup (bddAbove_range_quantizedInfo P) f) hI.le
    have hLoss : 1 - quantizedInfo P f / mutualInfo P ≤
        (cConst r + C * (N : ℝ) ^ (-(1 / 3 : ℝ))) / (N : ℝ) := by
      calc
        _ = (mutualInfo P - quantizedInfo P f) / mutualInfo P := by
          rw [sub_div, div_self hI.ne']
        _ ≤ _ := (div_le_iff₀ hI).2 hf
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    rw [mul_comm (N : ℝ)]
    exact (le_div_iff₀ hN0).mp ((sub_le_sub_left hopt 1).trans hLoss)

open Lean in
run_cmd
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for thm in [``exists_single_merge_fixed_reduction_bound, ``essentialAvgMI_fixed_reduction_limit] do
    let axioms ← collectAxioms thm
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {thm}"

end InfoTheory.PaperProofs.EssentialMIFixedReduction
