import InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness

/-! Extraction adapted from Leonard MacEachern's MIT-licensed FaithfulnessTest
section. The dimension-one case is already handled by the regularization bridge. -/

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder BigOperators
open InfoTheory InfoTheory.QuantumFaithfulness InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness

namespace InfoTheory.SquashedEntanglementAttempt

private theorem sum_on_support {ι M : Type*} [Fintype ι] [AddCommMonoid M]
    (p : ι → Prop) [DecidablePred p] (f : ι → M) (h : ∀ i, ¬p i → f i = 0) :
    (∑ i : {i // p i}, f i) = ∑ i, f i := by
  have he := Fintype.sum_subtype_add_sum_subtype p f
  have hz : (∑ i : {i // ¬p i}, f i) = 0 := Finset.sum_eq_zero fun i _ => h i i.property
  simpa only [hz, add_zero] using he

private theorem gain_for_protocol (gain : EntropyGainBound) {a b e : ℕ}
    (τ : DensityMatrix (a*b*e)) (ha : 1 < a) (hab : a ≤ b) (hτ : τ.mat.PosDef)
    {ι : Type} [Fintype ι] (P : Readout.Protocol ι a b) (G : ι → Matrix (Fin b) (Fin b) ℂ)
    (hG : ∀ i, (G i).PosDef) {k : ℝ} (hk : 0 < k)
    (hcap : ∀ σ : DensityMatrix (a*b), @IsSeparable a b σ →
      (σ.mat * ∑ i, kronMat (P.alice i) (G i)).trace.re ≤ k) :
    ((Regularize.marginal τ).mat * ∑ i, kronMat (P.alice i) (CFC.log (G i))).trace.re -
      Real.log k ≤ extensionCMI τ * Real.log 2 := by
  classical
  let I := {i : ι // P.alice i ≠ 0}
  let : NeZero a := ⟨by omega⟩
  have : Nonempty I := by
    by_contra hn
    have hz (i : ι) : P.alice i = 0 := by
      by_contra h
      exact hn ⟨⟨i,h⟩⟩
    have he := P.alice_sum
    simp only [hz, Finset.sum_const_zero] at he
    exact zero_ne_one he
  have hsum : (∑ i : I, P.alice i.val) = 1 :=
    (sum_on_support (fun i => P.alice i ≠ 0) P.alice (fun i h => not_not.mp h)).trans P.alice_sum
  have htest (G' : ι → Matrix (Fin b) (Fin b) ℂ) :
      (∑ i : I, kronMat (P.alice i.val) (G' i.val)) = ∑ i, kronMat (P.alice i) (G' i) := by
    apply sum_on_support (fun i => P.alice i ≠ 0) (fun i => kronMat (P.alice i) (G' i))
    intro i hi
    rw [not_not.mp hi]
    ext u v
    simp [kronMat]
  have h := gain a b e τ ha hab hτ I (fun i => P.alice i.val) (fun i => G i.val)
    (fun i => P.alice_pos i.val) (fun i => i.property) hsum (fun i => hG i.val) k hk
    (by intro σ hs; rw [htest G]; exact hcap σ hs)
  simpa only [htest (fun i => CFC.log (G i))] using h

/-- Keep the exact second-moment denominator in the full-rank entropy gain. -/
private theorem gain_exact_dimension :
    ∀ (a b e : ℕ) (τ : DensityMatrix (a*b*e)), 1 < a → a ≤ b → τ.mat.PosDef →
      (1 / ((2 * (a : ℝ) + 1) * Real.log 2)) * Regularize.sepDistance
        (Regularize.marginal τ)^2 ≤ extensionCMI τ := by
  classical
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  intro a b e τ ha hab hτ
  let ρ := Regularize.marginal τ
  have ha' : 0 < a := by omega
  obtain ⟨σ, hs, hmin, H, hh, hcontract, hsep⟩ :=
    exists_uniform_separating_witness ha' (ha'.trans_le hab) ρ
  have hdist : Regularize.sepDistance ρ = traceDistance ρ σ :=
    IsLeast.csInf_eq ⟨⟨σ,hs,rfl⟩, fun _ ⟨σ',hs',he⟩ => he ▸ hmin σ' hs'⟩
  obtain ⟨P, hmean, hsecond⟩ := Readout.gaussian_protocol_moments H hh hcontract
  let D := traceDistance ρ σ
  let M : ℝ := 2*(a:ℝ)+1
  have hM : 0 < M := by dsimp [M]; positivity
  have hD : 0 ≤ D := by
    unfold D traceDistance
    split <;> positivity
  have hgap (σ' : DensityMatrix (a*b)) (hs' : @IsSeparable a b σ') :
      2*D ≤ (∑ x, (P.distribution ρ).pmf x * P.score x) -
        ∑ x, (P.distribution σ').pmf x * P.score x := by
    rw [P.mean_gap ρ σ' hmean, Matrix.trace_mul_comm]
    exact hsep σ' hs'
  let rate := (2*D)/(2*M)
  obtain ⟨k, hk, hcap, hscore⟩ :=
    OneWayTest.exists_tilt_gain P ρ σ hs (2*D) M (by positivity) hM hgap hsecond
  have hgain := gain_for_protocol entropyGainBound_proof τ ha hab hτ P (OneWayTest.bobTilt P rate)
    (OneWayTest.bobTilt_posDef P rate) hk hcap
  have hm : (2*D)^2/(4*M) ≤ extensionCMI τ * Real.log 2 := hscore.trans hgain
  change (1 / (M * Real.log 2)) * Regularize.sepDistance ρ ^ 2 ≤ extensionCMI τ
  rw [hdist]
  apply (mul_le_mul_iff_of_pos_right hl).mp
  calc
    _ = (2*D)^2/(4*M) := by field_simp; ring
    _ ≤ _ := hm

/-- The old finite score bound with its exact denominator, for the frozen models
of trace distance, separability and squashed entanglement. -/
theorem squashed_faithfulness_exact_dimension :
    ∀ (dA dB : ℕ) (ρ : DensityMatrix (dA*dB)),
      0 < dA → 0 < dB →
      ∃ σ : DensityMatrix (dA*dB), @IsSeparable dA dB σ ∧
        (1 / (2 * (2 * ((min dA dB : ℕ) : ℝ) + 1) * Real.log 2)) *
          (traceDistance ρ σ)^2 ≤ @squashedEntanglement dA dB ρ := by
  have hleft : ∀ (a b : ℕ), 0 < a → a ≤ b → ∀ ρ : DensityMatrix (a*b),
      ∃ σ : DensityMatrix (a*b), @IsSeparable a b σ ∧
        (1 / (2 * (2 * (a : ℝ) + 1) * Real.log 2)) *
          (traceDistance ρ σ)^2 ≤ @squashedEntanglement a b ρ := by
    intro a b ha hab ρ
    by_cases ha1 : a = 1
    · subst a
      have hr := faithfulness_min_one (1 / (6 * Real.log 2)) 1 b ρ (min_eq_left hab)
      norm_num [min_eq_left hab] at hr ⊢
      exact hr
    obtain ⟨σ, hs, hm⟩ := exists_traceDistance_eq_sepInf ha (ha.trans_le hab) ρ
    change traceDistance ρ σ = Regularize.sepDistance ρ at hm
    refine ⟨σ, hs, le_squashed_of_le_extensions ρ _ ?_⟩
    intro e τ hτ
    rw [hm, ← mul_assoc]
    have he : (2 : ℝ) * (1 / (2 * (2 * (a : ℝ) + 1) * Real.log 2)) =
        1 / ((2 * (a : ℝ) + 1) * Real.log 2) := by
      have haR : 0 < (a : ℝ) := by exact_mod_cast ha
      have hl : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
      field_simp [hl]
    rw [he]
    exact Regularize.sepDistance_bound_of_fullRank _
      (fun τ' hp => gain_exact_dimension a b e τ' (by omega) hab hp) ρ τ hτ
  intro a b ρ ha hb
  rcases le_total a b with hab | hba
  · simpa only [min_eq_left hab] using hleft a b ha hab ρ
  · obtain ⟨σ, hσ, hbound⟩ := hleft b a hb hba (swapState ρ)
    refine ⟨swapState σ, isSeparable_swap hσ, ?_⟩
    rw [min_eq_right hba, ← traceDistance_swap ρ (swapState σ), swap_twice]
    simpa only [squashedEntanglement_swap] using hbound

/-- The dimension-one case is separable. Keeping the old dimension-dependent
moment gives a uniform coefficient of `1 / (5 * log 2)`. -/
theorem squashed_faithfulness_uniform_coefficient (a b : ℕ) (ρ : DensityMatrix (a*b))
    (ha : 0 < a) (hb : 0 < b) :
    ∃ σ : DensityMatrix (a*b), @IsSeparable a b σ ∧
      (1 / (5 * Real.log 2) / ((min a b : ℕ) : ℝ)) * (traceDistance ρ σ)^2 ≤
        @squashedEntanglement a b ρ := by
  by_cases hmin : min a b = 1
  · exact faithfulness_min_one _ a b ρ hmin
  obtain ⟨σ, hσ, hh⟩ := squashed_faithfulness_exact_dimension a b ρ ha hb
  refine ⟨σ, hσ, ?_⟩
  have hd : 2 ≤ ((min a b : ℕ) : ℝ) := by
    exact_mod_cast (show 2 ≤ min a b by omega)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : 2 * (2 * ((min a b : ℕ) : ℝ) + 1) * Real.log 2 ≤
      (5 * Real.log 2) * ((min a b : ℕ) : ℝ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) hl.le]
  have hcoeff := one_div_le_one_div_of_le (by positivity) hden
  rw [div_div]
  exact (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)).trans hh

#print axioms squashed_faithfulness_exact_dimension
#print axioms squashed_faithfulness_uniform_coefficient

end InfoTheory.SquashedEntanglementAttempt
