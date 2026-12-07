import InfoTheory.PaperProofs.EssentialMIFixedReductionSupport.Witness
import InfoTheory.Bridge.Mathlib

/-! # Mutual information of the uniform-observation witness -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.EssentialMIFixedReduction

open InfoTheory.Bridge

theorem naturalEntropy {ι : Type*} [Fintype ι] (P : ProbDist ι) :
    Real.log 2 * shannonEntropy P = -(∑ i, P.pmf i * Real.log (P.pmf i)) := by
  rw [shannonEntropy, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases eq_or_lt_of_le (P.nonneg i) with h | h
  · simp [← h, negPLogP]
  · simp only [negPLogP, if_neg h.not_ge, log2]
    field_simp [(Real.log_pos one_lt_two).ne']

private theorem uniform_row_mul_log {κ : Type*} [Fintype κ] [DecidableEq κ]
    (E : Finset κ) (R : κ → ℝ) {a : ℝ} (ha : 0 < a)
    (hE : 0 < Eᶜ.card)
    (hR : ∀ c, R c = if c ∈ E then 0 else a / (Eᶜ.card : ℝ)) :
    (∑ c, R c * Real.log (R c)) = a * (Real.log a - Real.log (Eᶜ.card : ℝ)) := by
  have hd : (0 : ℝ) < Eᶜ.card := by exact_mod_cast hE
  have heq (c : κ) : R c * Real.log (R c) =
      if c ∈ Eᶜ then a / (Eᶜ.card : ℝ) * Real.log (a / (Eᶜ.card : ℝ)) else 0 := by
    by_cases hc : c ∈ E <;> simp [hR, hc]
  simp_rw [heq]
  rw [← Finset.sum_filter]
  have hfil : (Finset.univ.filter (· ∈ Eᶜ)) = Eᶜ := by ext c; simp
  rw [hfil, Finset.sum_const, nsmul_eq_mul, Real.log_div ha.ne' hd.ne']
  field_simp

/-- The conditional entropy is exact because each row is uniform on its support. -/
theorem fixedReductionWitness_mutualInfo_le {M r : ℕ} (hr : 1 ≤ r)
    (hM : r * (2 * r + 1) < M) :
    Real.log 2 * mutualInfo (fixedReductionWitness hr hM) ≤
      (M : ℝ) / (M + r : ℕ) * Real.log ((M : ℝ) / ((M : ℝ) - 1)) +
      (r : ℝ) / (M + r : ℕ) * Real.log ((M : ℝ) / ((M : ℝ) - (2 * (r : ℝ) + 1))) := by
  classical
  let P := fixedReductionWitness hr hM
  let N : ℝ := (M + r : ℕ)
  let t := 2 * r + 1
  have ht : t ≤ r * t := by simpa using Nat.mul_le_mul_right t hr
  have hMt : t < M := ht.trans_lt hM
  have hM₀ : 0 < M := by omega
  have hM₁ : 1 < M := by dsimp [t] at hMt; omega
  have hN : 0 < N := by dsimp [N]; positivity
  have hA : 0 < (M - 1 : ℕ) := Nat.sub_pos_of_lt hM₁
  have hB : 0 < M - t := Nat.sub_pos_of_lt hMt
  have hleft (i : Fin M) :
      ∑ c, P.pmf (Fin.castAdd r i, c) * Real.log (P.pmf (Fin.castAdd r i, c)) =
        N⁻¹ * (Real.log N⁻¹ - Real.log ((M - 1 : ℕ) : ℝ)) := by
    have hcard : ({i}ᶜ : Finset (Fin M)).card = M - 1 := by
      have h := Finset.card_compl_add_card ({i} : Finset (Fin M))
      rw [Finset.card_singleton, Fintype.card_fin] at h
      omega
    have h := uniform_row_mul_log {i} (fun c => P.pmf (Fin.castAdd r i, c)) (inv_pos.mpr hN)
      (by rwa [hcard])
      (fun c => by rw [hcard]; simpa [P, N] using fixedReductionWitness_regular_pmf hr hM i c)
    rwa [hcard] at h
  have hright (j : Fin r) :
      ∑ c, P.pmf (Fin.natAdd M j, c) * Real.log (P.pmf (Fin.natAdd M j, c)) =
        N⁻¹ * (Real.log N⁻¹ - Real.log ((M - t : ℕ) : ℝ)) := by
    have hcard : (extraZeroSet hM j)ᶜ.card = M - t := by
      have h := Finset.card_compl_add_card (extraZeroSet hM j)
      rw [card_extraZeroSet, Fintype.card_fin] at h
      dsimp [t]
      omega
    have h := uniform_row_mul_log (extraZeroSet hM j) (fun c => P.pmf (Fin.natAdd M j, c))
      (inv_pos.mpr hN) (by rwa [hcard])
      (fun c => by rw [hcard]; simpa [P, N, t] using fixedReductionWitness_extra_pmf hr hM j c)
    rwa [hcard] at h
  have hjoin : Real.log 2 * shannonEntropy P =
      (M : ℝ) * (N⁻¹ * (Real.log N + Real.log ((M - 1 : ℕ) : ℝ))) +
      (r : ℝ) * (N⁻¹ * (Real.log N + Real.log ((M - t : ℕ) : ℝ))) := by
    rw [naturalEntropy, Fintype.sum_prod_type]
    rw [← (finSumFinEquiv : Fin M ⊕ Fin r ≃ Fin (M + r)).sum_comp, Fintype.sum_sum_type]
    simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, hleft, hright,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.log_inv]
    ring
  have hfst : Real.log 2 * shannonEntropy P.fst = Real.log N := by
    rw [naturalEntropy]
    have huni i : P.fst.pmf i = N⁻¹ := fixedReductionWitness_uniform hr hM i
    simp only [huni, Real.log_inv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← show N = ((M + r : ℕ) : ℝ) from rfl]
    field_simp [hN.ne']
  letI : Nonempty (Fin M) := ⟨⟨0, hM₀⟩⟩
  have hsnd : Real.log 2 * shannonEntropy P.snd ≤ Real.log (M : ℝ) := by
    have h := mul_le_mul_of_nonneg_left (shannonEntropy_le_log2_card P.snd)
      (Real.log_pos one_lt_two).le
    have he : Real.log 2 * log2 (M : ℝ) = Real.log (M : ℝ) := by
      unfold log2
      field_simp [(Real.log_pos one_lt_two).ne']
    simpa only [Fintype.card_fin, he] using h
  change Real.log 2 * mutualInfo P ≤ _
  unfold mutualInfo
  rw [mul_sub, mul_add, hjoin, hfst]
  have hnorm : (M : ℝ) * N⁻¹ + (r : ℝ) * N⁻¹ = 1 := by
    rw [← add_mul, show (M : ℝ) + r = N by simp [N], mul_inv_cancel₀ hN.ne']
  have hMreal : (0 : ℝ) < M := by exact_mod_cast hM₀
  have hAreal : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by exact_mod_cast hA
  have hBreal : (0 : ℝ) < ((M - t : ℕ) : ℝ) := by exact_mod_cast hB
  rw [show (M : ℝ) - 1 = ((M - 1 : ℕ) : ℝ) by simp [Nat.cast_sub hM₁.le]]
  rw [show ((M : ℝ) - (2 * (r : ℝ) + 1)) = ((M - t : ℕ) : ℝ) by
    simp [Nat.cast_sub hMt.le, t]]
  rw [Real.log_div hMreal.ne' hAreal.ne', Real.log_div hMreal.ne' hBreal.ne']
  change _ ≤ (M : ℝ) / N * _ + (r : ℝ) / N * _
  simp_rw [div_eq_mul_inv]
  nlinarith only [hsnd, congrArg (fun x => x * Real.log N) hnorm,
    congrArg (fun x => x * Real.log (M : ℝ)) hnorm]

/-- An explicit information upper bound at the scale of the relative loss. -/
theorem fixedReductionWitness_mutualInfo_le_simple {M r : ℕ} (hr : 1 ≤ r)
    (hM : r * (2 * r + 1) < M) :
    Real.log 2 * mutualInfo (fixedReductionWitness hr hM) ≤
      ((M + r : ℕ) : ℝ)⁻¹ *
        ((M : ℝ) / ((M : ℝ) - 1) +
          (r : ℝ) * (2 * (r : ℝ) + 1) / ((M : ℝ) - (2 * (r : ℝ) + 1))) := by
  let t : ℝ := 2 * (r : ℝ) + 1
  let N : ℝ := (M + r : ℕ)
  have hMt : 2 * r + 1 < M := (show 2 * r + 1 ≤ r * (2 * r + 1) by
    simpa using Nat.mul_le_mul_right (2 * r + 1) hr).trans_lt hM
  have htM : t < (M : ℝ) := by dsimp [t]; exact_mod_cast hMt
  have ht : 1 ≤ t := by
    dsimp [t]
    linarith [show 0 ≤ 2 * (r : ℝ) by positivity]
  have hN : 0 < N := by dsimp [N]; positivity
  have hb (y : ℝ) (hy : y < (M : ℝ)) :
      Real.log ((M : ℝ) / ((M : ℝ) - y)) ≤ y / ((M : ℝ) - y) := by
    have hMreal : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    have hh := Real.log_le_sub_one_of_pos (div_pos hMreal (sub_pos.mpr hy))
    have he : (M : ℝ) / ((M : ℝ) - y) - 1 = y / ((M : ℝ) - y) := by
      field_simp [(sub_pos.mpr hy).ne']
      ring
    rwa [he] at hh
  apply (fixedReductionWitness_mutualInfo_le hr hM).trans
  change (M : ℝ) / N * Real.log ((M : ℝ) / ((M : ℝ) - 1)) +
    (r : ℝ) / N * Real.log ((M : ℝ) / ((M : ℝ) - t)) ≤ _
  have h₁ := mul_le_mul_of_nonneg_left (hb 1 (ht.trans_lt htM))
    (show 0 ≤ (M : ℝ) / N by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (hb t htM) (show 0 ≤ (r : ℝ) / N by positivity)
  calc
    _ ≤ (M : ℝ) / N * (1 / ((M : ℝ) - 1)) + (r : ℝ) / N * (t / ((M : ℝ) - t)) :=
      add_le_add h₁ h₂
    _ = _ := by simp [N, t, div_eq_mul_inv]; ring

end InfoTheory.PaperProofs.EssentialMIFixedReduction
