import InfoTheory.PaperProofs.EssentialMIFixedReductionSupport.MatchingLower
import InfoTheory.PaperProofs.EssentialMIFixedReductionSupport.Retention

/-! # Lower bound and its operational consequences -/

open Filter
open scoped Topology

namespace InfoTheory.PaperProofs.EssentialMIFixedReduction

open InfoTheory.Problems.EssentialAverageMutualInformation
open InfoTheory.Known.Certificates.EssentialAverageMutualInformation

/-- The explicit finite correction in the reciprocal lower bound. -/
noncomputable def lowerCorrection (r : ℕ) : ℝ :=
  (r : ℝ) * ((2 * (r : ℝ) + 1) ^ 2 - 1)

theorem lowerCorrection_nonneg (r : ℕ) : 0 ≤ lowerCorrection r := by
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  unfold lowerCorrection
  nlinarith only [hr, sq_nonneg (r : ℝ), mul_nonneg hr (sq_nonneg (r : ℝ))]

theorem exists_uniform_witness_finite_loss {N r : ℕ} (hr : 1 ≤ r)
    (hN : r + r * (2 * r + 1) < N) :
    ∃ P : ProbDist (Fin N × Fin (N - r)), 0 < mutualInfo P ∧
      (∀ i, P.fst.pmf i = (N : ℝ)⁻¹) ∧
      cConst r / ((N : ℝ) + lowerCorrection r) ≤ 1 - bestQuantizerRatio P := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + r :=
    ⟨N - r, (Nat.sub_add_cancel (show r ≤ N by omega)).symm⟩
  rw [Nat.add_sub_cancel]
  have hM : r * (2 * r + 1) < M := by omega
  obtain ⟨hI, hL⟩ := fixedReductionWitness_relative_loss hr hM
  exact ⟨fixedReductionWitness hr hM, hI, fixedReductionWitness_uniform hr hM, hL⟩

/-- A finite uniform-observation witness with \(O_r(1/N)\) error after scaling
the relative loss by \(N\). -/
theorem exists_uniform_witness_loss_ge {N r : ℕ} (hr : 1 ≤ r)
    (hN : r + r * (2 * r + 1) < N) :
    ∃ P : ProbDist (Fin N × Fin (N - r)), 0 < mutualInfo P ∧
      (∀ i, P.fst.pmf i = (N : ℝ)⁻¹) ∧
      (cConst r - cConst r * lowerCorrection r / (N : ℝ)) / (N : ℝ) ≤
        1 - bestQuantizerRatio P := by
  obtain ⟨P, hI, hU, hL⟩ := exists_uniform_witness_finite_loss hr hN
  refine ⟨P, hI, hU, le_trans ?_ hL⟩
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hd : 0 < (N : ℝ) + lowerCorrection r := add_pos_of_pos_of_nonneg hn (lowerCorrection_nonneg r)
  have hc : 0 ≤ cConst r := (Nat.cast_nonneg r).trans (lt_cConst hr).le
  apply (div_le_div_iff₀ hn hd).mpr
  exact (show
    (cConst r - cConst r * lowerCorrection r / (N : ℝ)) *
      ((N : ℝ) + lowerCorrection r) ≤ cConst r * (N : ℝ) from by
        have h := mul_nonneg hc (sq_nonneg (lowerCorrection r))
        have hD : 0 ≤ cConst r * lowerCorrection r ^ 2 / (N : ℝ) := div_nonneg h hn.le
        nlinarith only [hD, show
          (cConst r - cConst r * lowerCorrection r / (N : ℝ)) *
            ((N : ℝ) + lowerCorrection r) =
          cConst r * (N : ℝ) - cConst r * lowerCorrection r ^ 2 / (N : ℝ) by
            field_simp [hn.ne']
            ring])

/-- The matching lower construction alone makes the catalog extrapolation
strictly too large for every fixed positive reduction and all large alphabets. -/
theorem essentialAvgMI_eventually_lt_linear {r : ℕ} (hr : 1 ≤ r) :
    ∀ᶠ N : ℕ in atTop, essentialAvgMI N (N - r) <
      (((N - r : ℕ) : ℝ) - 1) / ((N : ℝ) - 1) := by
  have hd : 0 < cConst r - (r : ℝ) := sub_pos.mpr (lt_cConst hr)
  have hnat : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hgrowth : ∀ᶠ N : ℕ in atTop,
      cConst r + (r : ℝ) * lowerCorrection r < (cConst r - (r : ℝ)) * (N : ℝ) := by
    have h := hnat.eventually (eventually_gt_atTop ((cConst r + (r : ℝ) * lowerCorrection r) /
      (cConst r - (r : ℝ))))
    refine h.mono fun N hN => ?_
    calc
      _ < (N : ℝ) * (cConst r - (r : ℝ)) := (div_lt_iff₀ hd).mp hN
      _ = _ := mul_comm _ _
  filter_upwards [hgrowth, eventually_ge_atTop (r + r * (2 * r + 1) + 1)] with N hb hN
  obtain ⟨P, hI, _, hL⟩ := exists_uniform_witness_finite_loss hr (by omega : r + r * (2 * r + 1) < N)
  have hM : 0 < N - r := by omega
  have hn : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hden : 0 < (N : ℝ) + lowerCorrection r :=
    add_pos_of_pos_of_nonneg (zero_lt_one.trans hn) (lowerCorrection_nonneg r)
  have h := essentialAvgMI_le_bestQuantizerRatio hM P hI
  have hratio : (r : ℝ) / ((N : ℝ) - 1) < cConst r / ((N : ℝ) + lowerCorrection r) :=
    (div_lt_div_iff₀ (sub_pos.mpr hn) hden).mpr (by nlinarith only [hb])
  have hf := hratio.trans_le hL
  rw [Nat.cast_sub (show r ≤ N by omega)]
  have heq : ((N : ℝ) - r - 1) / ((N : ℝ) - 1) = 1 - (r : ℝ) / ((N : ℝ) - 1) := by
    field_simp [(sub_pos.mpr hn).ne']
    ring
  rw [heq]
  linarith only [hf, h]

end InfoTheory.PaperProofs.EssentialMIFixedReduction
