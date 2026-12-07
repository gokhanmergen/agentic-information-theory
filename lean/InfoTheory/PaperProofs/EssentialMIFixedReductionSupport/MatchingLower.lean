import InfoTheory.PaperProofs.EssentialMIFixedReductionSupport.QuantizerLoss
import InfoTheory.PaperProofs.EssentialMIFixedReductionSupport.WitnessLoss
import Mathlib.Data.Fintype.EquivFin

/-! # Relative loss of the matching uniform-observation construction -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.EssentialMIFixedReduction

open InfoTheory.Problems.EssentialAverageMutualInformation
open InfoTheory.Known.Certificates.EssentialAverageMutualInformation

/-- Every deterministic quantizer of the witness loses at least
\(w c_r\) nats, including when the output is not surjective. -/
theorem fixedReductionWitness_absolute_loss {M r : ℕ} (hr : 1 ≤ r)
    (hM : r * (2 * r + 1) < M) (f : Fin (M + r) → Fin M) :
    (((M + r : ℕ) : ℝ)⁻¹ / ((M - 1 : ℕ) : ℝ)) * cConst r ≤
      Real.log 2 * (mutualInfo (fixedReductionWitness hr hM) -
        quantizedInfo (fixedReductionWitness hr hM) f) := by
  classical
  let P := fixedReductionWitness hr hM
  let w := ((M + r : ℕ) : ℝ)⁻¹ / ((M - 1 : ℕ) : ℝ)
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hrreal : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  obtain ⟨g, hg, hfg⟩ := exists_surjective_quantizer_ge (Nat.le_add_right M r) P f
  calc
    w * cConst r ≤ Real.log 2 * (mutualInfo P - quantizedInfo P g) := ?_
    _ ≤ Real.log 2 * (mutualInfo P - quantizedInfo P f) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left hfg _) (Real.log_pos one_lt_two).le
  rw [quantizedInfo_loss_eq_sum_cells P (by omega) (fixedReductionWitness_uniform hr hM) g hg]
  let C := quantizerCell g
  let k := fun u => (C u).card
  have hk (u : Fin M) : 1 ≤ k u := by
    obtain ⟨i, hi⟩ := hg u
    exact Finset.card_pos.mpr ⟨i, by simp [C, quantizerCell, hi]⟩
  have hcount : ∑ u, k u = M + r := by
    simpa [k, C, quantizerCell] using
      (Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ g)
  have hdef : ∑ u, (k u - 1) = r := by
    rw [Finset.sum_tsub_distrib _ (fun i _ => hk i), hcount]
    simp
  have hkr (u : Fin M) : k u ≤ r + 1 := by
    have h := Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) => Nat.zero_le (k i - 1))
      (Finset.mem_univ u)
    rw [hdef] at h
    omega
  have hcell (u : Fin M) : w * cConst (k u - 1) ≤ ∑ c, quantizerCellLoss P g u c := by
    let e : Fin (k u) ≃ C u := (C u).equivFin.symm
    let s : Fin (k u) → Fin (M + r) := fun j => (e j).val
    have hsinj : Function.Injective s := Subtype.val_injective.comp e.injective
    have hsum (G : Fin (M + r) → ℝ) : ∑ j, G (s j) = ∑ i ∈ C u, G i := by
      exact (e.sum_comp (fun i : C u => G i.val)).trans (Finset.sum_coe_sort (C u) G)
    have hcol (c : Fin M) :
        columnEntropyLoss (fun j => P.pmf (s j, c)) = quantizerCellLoss P g u c := by
      unfold columnEntropyLoss quantizerCellLoss
      rw [hsum (fun i => P.pmf (i, c) * Real.log (P.pmf (i, c))), hsum (fun i => P.pmf (i, c))]
    simp_rw [← hcol]
    by_cases h2 : 2 ≤ k u
    · exact fixedReductionWitness_cell_loss hr hM h2 (hkr u) s hsinj
    · have h : k u - 1 = 0 := by have := hk u; omega
      simp only [h, cConst, Nat.cast_zero, zero_mul, mul_zero]
      exact Finset.sum_nonneg fun c _ => columnEntropyLoss_nonneg (hk u) _
        (fun j => P.nonneg (s j, c))
  have hpc (u : Fin M) : cConst r / (r : ℝ) * ((k u - 1 : ℕ) : ℝ) ≤ cConst (k u - 1) := by
    by_cases h : k u - 1 = 0
    · simp [h, cConst]
    · have hpos : 1 ≤ k u - 1 := by omega
      have hle : k u - 1 ≤ r := by have := hkr u; omega
      have h' := mul_le_mul_of_nonneg_right (cConst_per_deficit_ge hpos hle)
        (by positivity : 0 ≤ ((k u - 1 : ℕ) : ℝ))
      rw [div_mul_cancel₀ _ (by exact_mod_cast (show k u - 1 ≠ 0 by omega))] at h'
      exact h'
  have hcost : cConst r ≤ ∑ u, cConst (k u - 1) := by
    have h := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => hpc u
    rw [← Finset.mul_sum, ← Nat.cast_sum, hdef, div_mul_cancel₀ _ hrreal.ne'] at h
    exact h
  calc
    w * cConst r ≤ w * ∑ u, cConst (k u - 1) := mul_le_mul_of_nonneg_left hcost hw
    _ ≤ _ := by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun u _ => hcell u

/-- The witness has positive information and a relative loss at least
\(c_r/[N+r((2r+1)^2-1)]\) for the best quantizer. -/
theorem fixedReductionWitness_relative_loss {M r : ℕ} (hr : 1 ≤ r)
    (hM : r * (2 * r + 1) < M) :
    let P := fixedReductionWitness hr hM
    0 < mutualInfo P ∧
      cConst r / (((M + r : ℕ) : ℝ) + (r : ℝ) * ((2 * (r : ℝ) + 1) ^ 2 - 1)) ≤
        1 - bestQuantizerRatio P := by
  let P := fixedReductionWitness hr hM
  let N : ℝ := (M + r : ℕ)
  let t : ℝ := 2 * (r : ℝ) + 1
  let D := N + (r : ℝ) * (t ^ 2 - 1)
  let I := Real.log 2 * mutualInfo P
  have hMt : (2 * r + 1 : ℕ) < M := (show 2 * r + 1 ≤ r * (2 * r + 1) by
    simpa using Nat.mul_le_mul_right (2 * r + 1) hr).trans_lt hM
  have hM₀ : 0 < M := by omega
  have hM₁ : 1 < M := by omega
  have hN : 0 < N := by dsimp [N]; positivity
  have ht : 1 ≤ t := by
    dsimp [t]
    linarith [show 0 ≤ 2 * (r : ℝ) by positivity]
  have hMt' : (1 : ℝ) ≤ (M : ℝ) - t := by
    have hh : (2 * r + 1 : ℕ) + 1 ≤ M := by omega
    have hh' : t + 1 ≤ (M : ℝ) := by dsimp [t]; exact_mod_cast hh
    linarith
  have hMreal : (1 : ℝ) < M := by exact_mod_cast hM₁
  have hB : (0 : ℝ) < (M : ℝ) - 1 := sub_pos.mpr hMreal
  have hD : 0 < D := by
    have hh := mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ t + 1 by linarith)
    have hnn : 0 ≤ t ^ 2 - 1 := by nlinarith
    exact add_pos_of_pos_of_nonneg hN (mul_nonneg (by positivity) hnn)
  have hc : 0 < cConst r := (Nat.cast_pos.mpr (show 0 < r by omega)).trans (lt_cConst hr)
  obtain ⟨f, hf⟩ := exists_quantizedInfo_eq_iSup hM₀ P
  have hLoss := fixedReductionWitness_absolute_loss hr hM f
  rw [Nat.cast_sub hM₁.le, Nat.cast_one] at hLoss
  change (N⁻¹ / ((M : ℝ) - 1)) * cConst r ≤
    Real.log 2 * (mutualInfo P - quantizedInfo P f) at hLoss
  have hI : 0 < mutualInfo P := by
    have hh := (mul_pos (div_pos (inv_pos.mpr hN) hB) hc).trans_le hLoss
    have hdiff := pos_of_mul_pos_right hh (Real.log_pos one_lt_two).le
    linarith [quantizedInfo_nonneg P f]
  refine ⟨hI, ?_⟩
  change cConst r / D ≤ 1 - bestQuantizerRatio P
  have hnonneg : 0 ≤ 1 - bestQuantizerRatio P :=
    sub_nonneg.mpr (bestQuantizerRatio_le_one hM₀ P hI)
  have hrepr : Real.log 2 * (mutualInfo P - quantizedInfo P f) = I * (1 - bestQuantizerRatio P) := by
    unfold I bestQuantizerRatio
    rw [← hf]
    field_simp [hI.ne']
  rw [hrepr] at hLoss
  have hfactor : ((M : ℝ) - 1) / ((M : ℝ) - t) ≤ t := by
    apply (div_le_iff₀ (zero_lt_one.trans_le hMt')).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hMt')]
  have hdenom : I * (N * ((M : ℝ) - 1)) ≤ D := by
    have hh := fixedReductionWitness_mutualInfo_le_simple hr hM
    change I ≤ N⁻¹ * ((M : ℝ) / ((M : ℝ) - 1) + (r : ℝ) * t / ((M : ℝ) - t)) at hh
    calc
      _ ≤ (N⁻¹ * ((M : ℝ) / ((M : ℝ) - 1) + (r : ℝ) * t / ((M : ℝ) - t))) *
        (N * ((M : ℝ) - 1)) := mul_le_mul_of_nonneg_right hh (mul_nonneg hN.le hB.le)
      _ = (M : ℝ) + (r : ℝ) * t * (((M : ℝ) - 1) / ((M : ℝ) - t)) := by
        field_simp [hN.ne', hB.ne', (zero_lt_one.trans_le hMt').ne']
      _ ≤ (M : ℝ) + (r : ℝ) * t * t := by
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hfactor (by positivity))
      _ = D := by dsimp [D, N]; push_cast; ring
  have hmul := mul_le_mul_of_nonneg_right hLoss (mul_nonneg hN.le hB.le)
  have hcancel : (N⁻¹ / ((M : ℝ) - 1)) * cConst r * (N * ((M : ℝ) - 1)) = cConst r := by
    field_simp [hN.ne', hB.ne']
  rw [hcancel] at hmul
  apply (div_le_iff₀ hD).mpr
  have hscaled := mul_le_mul_of_nonneg_left hdenom hnonneg
  nlinarith only [hmul, hscaled]

end InfoTheory.PaperProofs.EssentialMIFixedReduction
