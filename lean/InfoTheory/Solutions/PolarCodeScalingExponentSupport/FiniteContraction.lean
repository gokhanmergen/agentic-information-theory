import InfoTheory.Solutions.PolarCodeScalingExponentSupport.EndpointTransfer
import InfoTheory.Solutions.PolarCodeScalingExponentSupport.OneStepPotential
import InfoTheory.Solutions.PolarCodeScalingExponentSupport.WindowTransfer

/-! The quantitative finite estimates imply a uniform entropy-potential bound. -/

open scoped BigOperators Matrix

namespace InfoTheory.Solutions.PolarCodeScalingExponent
open ReliabilityLabels

private theorem sum_potential_le {ℓ : ℕ} (G : Fin ℓ → Fin ℓ → ZMod 2) (W : FiniteBMS)
    {α a b C T : ℝ} (hα : 0 ≤ α) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (B : Finset (Fin ℓ)) (hC : (B.card : ℝ) ≤ C)
    (hB : ∀ i ∈ B, min (W.child G i).entropy (1 - (W.child G i).entropy) ≤ a * min W.entropy (1 - W.entropy))
    (hgood : ∀ i ∉ B, min (W.child G i).entropy (1 - (W.child G i).entropy) ≤ b * min W.entropy (1 - W.entropy))
    (hT : C * (2 * a) ^ α + (ℓ : ℝ) * (2 * b) ^ α ≤ T) :
    (∑ i, entropyPotential α (W.child G i).entropy) ≤ T * entropyPotential α W.entropy := by
  refine (entropyPotential_child_sum_le B W.entropy α a b _ W.entropy_mem_Icc hα ha hb
    (fun i => (W.child G i).entropy_mem_Icc) hB hgood).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (by
    unfold entropyPotential
    exact Real.rpow_nonneg (mul_nonneg W.entropy_mem_Icc.1 (sub_nonneg.mpr W.entropy_mem_Icc.2)) _)
  rw [Fintype.card_fin]
  refine (add_le_add (mul_le_mul_of_nonneg_right hC (by positivity))
    (mul_le_mul_of_nonneg_right ?_ (by positivity))).trans hT
  exact_mod_cast Nat.sub_le ℓ B.card

/-- The endpoint tests and a center-window estimate are sufficient for a
uniform one-step potential estimate. The three budgets correspond to the
noiseless endpoint, the noisy endpoint, and the interior. -/
theorem field_uniform_potential_bound {F : Type} [Field F] [Algebra (ZMod 2) F] [Fintype F] [DecidableEq F]
    {ℓ b D : ℕ} (hℓ : 1 ≤ ℓ) (hb : b ≤ ℓ) (hD : 2 ≤ D)
    (E : (Fin ℓ → ZMod 2) ≃ₗ[ZMod 2] F) (a : {a : F // a ≠ 0})
    (hDist : PassesDistances E b D a) {α C e T : ℝ} (hα : 0 ≤ α) (he : 0 ≤ e)
    (hLo : (b : ℝ) * (2 * (ℓ : ℝ)) ^ α +
      (ℓ : ℝ) * (2 * (8 * (ℓ : ℝ) ^ 2 * ((ℓ : ℝ)⁻¹) ^ (D - 2))) ^ α ≤ T)
    (hHi : (b : ℝ) * (2 * (ℓ : ℝ)) ^ α +
      (ℓ : ℝ) * (2 * ((4 * (ℓ : ℝ) / Real.log 2) * ((ℓ : ℝ)⁻¹) ^ (D - 1))) ^ α ≤ T)
    (hMid : C * (2 * (8 * (ℓ : ℝ) ^ 4)) ^ α + (ℓ : ℝ) * (2 * (8 * (ℓ : ℝ) ^ 4 * e)) ^ α ≤ T)
    (hCenter : ∀ W : FiniteBMS, ∃ B : Finset (Fin ℓ), (B.card : ℝ) ≤ C ∧
      ∀ i ∉ B, min (W.child (fun u v => multiplicationKernel E a.val u v) i).entropy
        (1 - (W.child (fun u v => multiplicationKernel E a.val u v) i).entropy) ≤ e)
    (W : FiniteBMS) :
    (∑ i, entropyPotential α (W.child (fun u v => multiplicationKernel E a.val u v) i).entropy) ≤
      T * entropyPotential α W.entropy := by
  let G (i j : Fin ℓ) := multiplicationKernel E a.val i j
  let K (i j : Fin ℓ) := multiplicationKernel E a.val⁻¹ i j
  have hK : Function.LeftInverse (kernelWord K) (kernelWord G) := by
    have h := fieldPrefixHash_encode_inverse E (scalarInverse a)
    change Function.LeftInverse (kernelWord K) (kernelWord (fun i j => multiplicationKernel E (a.val⁻¹)⁻¹ i j)) at h
    rwa [inv_inv] at h
  change (∑ i, entropyPotential α (W.child G i).entropy) ≤ T * entropyPotential α W.entropy
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hpow : 1 ≤ (ℓ : ℝ) ^ 4 := one_le_pow₀ hℓ1
  by_cases hlo : (ℓ : ℝ) ^ 4 * W.entropy ≤ 1 / 8
  · have hparent : min W.entropy (1 - W.entropy) = W.entropy := by
      have hh := (le_mul_of_one_le_left W.entropy_mem_Icc.1 hpow).trans hlo
      exact min_eq_left (by linarith only [hh])
    refine sum_potential_le G W hα (Nat.cast_nonneg ℓ) (by positivity)
      (prefixIndices ℓ b) (by rw [prefixIndices_card hb]) (fun i _ => W.child_min_le_mul G K hK i) ?_ hLo
    intro i hi
    have hi' : b ≤ i.val := by simpa [prefixIndices, not_lt] using hi
    rw [hparent]
    refine (min_le_left _ _).trans ((child_entropy_le_of_low_entropy hℓ hD G hK.injective W i hlo
      (hDist.row i hi')).trans_eq ?_)
    ring
  by_cases hhi : (ℓ : ℝ) ^ 4 * (1 - W.entropy) ≤ 1 / 8
  · have hparent : min W.entropy (1 - W.entropy) = 1 - W.entropy := by
      have hh := (le_mul_of_one_le_left (sub_nonneg.mpr W.entropy_mem_Icc.2) hpow).trans hhi
      exact min_eq_right (by linarith only [hh])
    let R := W.reliability
    have hd := W.reliability_degradation_equivalence
    have hW : W.entropy = R.channel.entropy :=
      le_antisymm (FiniteBMS.entropy_le_of_degradesTo hd.1) (FiniteBMS.entropy_le_of_degradesTo hd.2)
    have hsym (i : Fin ℓ) : (W.child G i).entropy = (R.channel.child G i).entropy :=
      le_antisymm (FiniteBMS.entropy_le_of_degradesTo (FiniteBMS.child_degradesTo hd.1 G i))
        (FiniteBMS.entropy_le_of_degradesTo (FiniteBMS.child_degradesTo hd.2 G i))
    let B := (prefixIndices ℓ (ℓ - b))ᶜ
    refine sum_potential_le G W hα (Nat.cast_nonneg ℓ) (by positivity) B ?_
      (fun i _ => W.child_min_le_mul G K hK i) ?_ hHi
    · have hc : B.card = b := by
        simp [B, Finset.card_compl, prefixIndices_card (Nat.sub_le ℓ b), Nat.sub_sub_self hb]
      rw [hc]
    · intro i hi
      have hi' : i.val < ℓ - b := by
        have h : i.val + b < ℓ := by simpa [B, prefixIndices] using hi
        omega
      have hcol := hDist.column
      rw [hparent, hW]
      refine (min_le_right _ _).trans ?_
      rw [hsym]
      apply R.child_deficit_le_of_high_entropy hℓ (by omega : 1 ≤ D) G K hK i (Nat.sub_le ℓ b) hi'
      · rwa [← hW]
      · exact hcol.1
      · exact hcol.2
  obtain ⟨B, hcard, hGood⟩ := hCenter W
  have hmin : 1 ≤ (8 * (ℓ : ℝ) ^ 4) * min W.entropy (1 - W.entropy) := by
    rw [mul_min_of_nonneg _ _ (by positivity)]
    exact le_min (by linarith only [lt_of_not_ge hlo]) (by linarith only [lt_of_not_ge hhi])
  refine sum_potential_le G W hα (by positivity) (by positivity) B hcard ?_ ?_ hMid
  · intro i _
    exact (min_le_left _ _).trans ((W.child G i).entropy_mem_Icc.2.trans hmin)
  · intro i hi
    refine (hGood i hi).trans ?_
    simpa only [mul_assoc, mul_left_comm e, mul_one] using mul_le_mul_of_nonneg_left hmin he

run_cmd do
  let decl := ``field_uniform_potential_bound
  let extra := (← Lean.collectAxioms decl).filter
    fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
