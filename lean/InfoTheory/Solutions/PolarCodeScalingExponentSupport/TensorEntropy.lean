import InfoTheory.Solutions.PolarCodeScalingExponentSupport.OperationalCriterion
import InfoTheory.Solutions.PolarCodeScalingExponentSupport.ChannelDegradation
import InfoTheory.Solutions.PolarCodeScalingExponentSupport.TensorObservation

/-! The recursive BMS tree computes the exact frozen bit-channel entropies. -/

open scoped BigOperators

namespace InfoTheory.Solutions.PolarCodeScalingExponent
open Problems.PolarCodeScalingExponent

private theorem bitNormalizer_mul (l n : ℕ) :
    bitNormalizer n * bitNormalizer l ^ n = bitNormalizer (l * n) := by
  unfold bitNormalizer
  rw [div_pow, pow_mul]
  have hn : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hl : ((2 : ℝ) ^ l) ^ n ≠ 0 := by positivity
  field_simp

private theorem normalized_tensorLikelihood_row {ℓ m : ℕ} (hℓ : 0 < ℓ)
    (G : Fin ℓ → Fin ℓ → ZMod 2) (hG : IsInvertibleKernel ℓ G)
    (W : FiniteBMS) (a : Fin ℓ) (b : Fin (ℓ ^ m))
    (o : ((Fin (m + 1) → Fin ℓ) → W.Output) × (Fin (rowMajorIndex ℓ m (a, b)).val → ZMod 2))
    (vbit : ZMod 2) :
    let r := tensorObservationEquiv hℓ G hG W a b o
    bitNormalizer (ℓ ^ m) * tensorLikelihood hℓ G (W.child G a) b r.1 r.2 vbit =
      bitNormalizer (ℓ ^ (m + 1)) *
        tensorLikelihood hℓ G W (rowMajorIndex ℓ m (a, b)) o.1 o.2 vbit := by
  classical
  rcases o with ⟨y, pre⟩
  let u := completePrefix hℓ (rowMajorIndex ℓ m (a, b)) pre
  have hu : pre = polarPrefix hℓ (rowMajorIndex ℓ m (a, b)) u :=
    (polarPrefix_completePrefix hℓ _ pre).symm
  dsimp only
  rw [hu, tensorObservationEquiv_prefix, tensorLikelihood_row_factor hℓ G hG]
  let d := bitNormalizer ℓ ^ (ℓ ^ m)
  let flags (v : PolarWord ℓ m) :=
    polarPrefix hℓ b v = polarPrefix hℓ b (tensorWordRows ℓ m u a) ∧
      v (polarIdx ℓ m hℓ b) = vbit
  let q (v : PolarWord ℓ m) (j : Fin m → Fin ℓ) :=
    childLikelihood G W a (fun k => y (Fin.cons k j))
      (fun i => polarEncode ℓ m G (tensorWordRows ℓ m u (beforeIndex a i)) j) (polarEncode ℓ m G v j)
  have hprod (v : PolarWord ℓ m) :
      (∏ j, bitNormalizer ℓ * q v j) = d * ∏ j, q v j := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    simp [d, Fintype.card_pi_const]
  unfold tensorLikelihood
  simp only [FiniteBMS.child_trans, Prod.fst, Prod.snd]
  change bitNormalizer (ℓ ^ m) * (∑ v, if flags v then ∏ j, bitNormalizer ℓ * q v j else 0) =
    bitNormalizer (ℓ ^ (m + 1)) * ∑ v, if flags v then ∏ j, q v j else 0
  have hf (v : PolarWord ℓ m) : (if flags v then d * ∏ j, q v j else 0) =
      d * (if flags v then ∏ j, q v j else 0) := by
    by_cases hv : flags v <;> simp [hv]
  simp_rw [hprod, hf, ← Finset.mul_sum]
  rw [← mul_assoc, show bitNormalizer (ℓ ^ m) * d = bitNormalizer (ℓ ^ (m + 1)) by
    change bitNormalizer (ℓ ^ m) * (bitNormalizer ℓ) ^ (ℓ ^ m) = _
    rw [bitNormalizer_mul, pow_succ']]

/-- The entropy of the normalized tensor likelihood over any finite BMS. -/
noncomputable def tensorEntropy {ℓ m : ℕ} (hℓ : 0 < ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2)
    (W : FiniteBMS) (t : Fin (ℓ ^ m)) : ℝ :=
  (1 / 2 : ℝ) *
    ∑ o : (((Fin m → Fin ℓ) → W.Output) × (Fin t.val → ZMod 2)),
      posteriorCellEntropy
        (bitNormalizer (ℓ ^ m) * tensorLikelihood hℓ G W t o.1 o.2 0)
        (bitNormalizer (ℓ ^ m) * tensorLikelihood hℓ G W t o.1 o.2 1)

theorem tensorEntropy_row {ℓ m : ℕ} (hℓ : 0 < ℓ)
    (G : Fin ℓ → Fin ℓ → ZMod 2) (hG : IsInvertibleKernel ℓ G)
    (W : FiniteBMS) (a : Fin ℓ) (b : Fin (ℓ ^ m)) :
    tensorEntropy hℓ G W (rowMajorIndex ℓ m (a, b)) = tensorEntropy hℓ G (W.child G a) b := by
  unfold tensorEntropy
  congr 1
  let e := tensorObservationEquiv hℓ G hG W a b
  refine Eq.trans (Finset.sum_congr rfl fun o _ => ?_) (e.sum_comp _)
  rw [← normalized_tensorLikelihood_row hℓ G hG W a b o 0,
    ← normalized_tensorLikelihood_row hℓ G hG W a b o 1]

private theorem tensorLikelihood_zero {ℓ : ℕ} (hℓ : 0 < ℓ)
    (G : Fin ℓ → Fin ℓ → ZMod 2) (W : FiniteBMS) (t : Fin (ℓ ^ 0))
    (y : (Fin 0 → Fin ℓ) → W.Output) (pre : Fin t.val → ZMod 2) (b : ZMod 2) :
    tensorLikelihood hℓ G W t y pre b = W.channel.trans b (y default) := by
  classical
  have ht : t.val = 0 := by have := t.isLt; simp at this; omega
  have hp : ∀ u, polarPrefix hℓ t u = pre := by
    intro u
    funext i
    have := i.isLt
    omega
  unfold tensorLikelihood
  rw [Finset.sum_eq_single (fun _ => b)]
  · rw [ite_eq_left ⟨hp _, rfl⟩, Fintype.prod_unique]
    congr 1
    unfold polarEncode
    rw [Fintype.sum_unique]
    simp
  · intro u _ hne
    have hb : u (polarIdx ℓ 0 hℓ t) ≠ b := by
      intro hu
      apply hne
      funext j
      rw [Subsingleton.elim j (polarIdx ℓ 0 hℓ t)]
      exact hu
    rw [ite_eq_right (fun h => hb h.2)]
  · simp

theorem tensorEntropy_zero {ℓ : ℕ} (hℓ : 0 < ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2)
    (W : FiniteBMS) (t : Fin (ℓ ^ 0)) : tensorEntropy hℓ G W t = W.entropy := by
  have ht : t.val = 0 := by have := t.isLt; simp at this; omega
  letI : Unique (Fin t.val → ZMod 2) := by
    rw [ht]
    infer_instance
  unfold tensorEntropy FiniteBMS.entropy
  rw [Fintype.sum_prod_type]
  simp_rw [tensorLikelihood_zero hℓ G W t, Fintype.sum_unique]
  have hn : bitNormalizer (ℓ ^ 0) = 1 := by simp [bitNormalizer]
  simp only [hn, one_mul]
  congr 1
  exact (Equiv.funUnique (Fin 0 → Fin ℓ) W.Output).sum_comp
    (fun y => posteriorCellEntropy (W.channel.trans 0 y) (W.channel.trans 1 y))

/-- Identify all leaves of the recursive channel transform with exact tensor
entropies in the frozen order. -/
theorem tensorEntropy_descend {ℓ m : ℕ} (hℓ : 0 < ℓ)
    (G : Fin ℓ → Fin ℓ → ZMod 2) (hG : IsInvertibleKernel ℓ G)
    (W : FiniteBMS) (t : Fin (ℓ ^ m)) :
    tensorEntropy hℓ G W t = (descend (FiniteBMS.child G) m W (polarIdx ℓ m hℓ t)).entropy := by
  induction m generalizing W with
  | zero => exact tensorEntropy_zero hℓ G W t
  | succ m ih =>
    obtain ⟨⟨a, b⟩, rfl⟩ := (rowMajorIndex ℓ m).surjective t
    rw [tensorEntropy_row hℓ G hG, polarIdx_rowMajor hℓ, descend]
    simp only [Fin.cons_zero, Fin.cons_succ]
    exact ih (W.child G a) b

/-- The BSC root specializes the normalized recursion to the frozen functional. -/
theorem frozen_bitEntropy_descend {ℓ m : ℕ} (hℓ : 0 < ℓ)
    (G : Fin ℓ → Fin ℓ → ZMod 2) (hG : IsInvertibleKernel ℓ G)
    (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (t : Fin (ℓ ^ m)) :
    polarBitEntropy hℓ G p hp₀ hp₁ t =
      (descend (FiniteBMS.child G) m (FiniteBMS.ofBsc p hp₀ hp₁) (polarIdx ℓ m hℓ t)).entropy := by
  rw [← tensorEntropy_descend hℓ G hG]
  unfold tensorEntropy polarBitEntropy
  change _ = (1 / 2 : ℝ) * ∑ o : PolarOutput ℓ m × (Fin t.val → ZMod 2),
    posteriorCellEntropy
      (bitNormalizer (ℓ ^ m) * tensorLikelihood hℓ G (FiniteBMS.ofBsc p hp₀ hp₁) t o.1 o.2 0)
      (bitNormalizer (ℓ ^ m) * tensorLikelihood hℓ G (FiniteBMS.ofBsc p hp₀ hp₁) t o.1 o.2 1)
  rw [Fintype.sum_prod_type]
  simp_rw [tensorLikelihood_ofBsc hℓ G p hp₀ hp₁,
    posteriorCellEntropy_mul (bitNormalizer_pos (ℓ ^ m)).le, ← Finset.mul_sum]
  rw [← mul_assoc]
  congr 1
  simp [PolarWord, Fintype.card_pi_const, ZMod.card, bitNormalizer]
  ring

/-- The frozen proposition follows from a uniform contraction over finite
BMS channels, using a single invertible kernel for each target exponent. -/
theorem statement_of_uniform_bms_contraction
    (h : ∀ ε : ℝ, 0 < ε →
      ∃ (ℓ : ℕ) (_ : 2 ≤ ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2) (α : ℝ),
        IsInvertibleKernel ℓ G ∧ 0 ≤ α ∧
          ∀ W : FiniteBMS, (∑ a, entropyPotential α (W.child G a).entropy) ≤
            (ℓ : ℝ) ^ (1 - (α + 1 / (2 + ε))) * entropyPotential α W.entropy) :
    Statement := by
  apply statement_of_one_step_contraction
  intro p ε hp₀ hp₁ hε
  obtain ⟨ℓ, hℓ, G, α, hG, hα, hcontract⟩ := h ε hε
  let W := FiniteBMS.ofBsc p hp₀.le (by linarith)
  refine ⟨ℓ, hℓ, G, α, FiniteBMS, FiniteBMS.child G, FiniteBMS.entropy, W, hG, hα,
    ?_, hcontract, fun m _ t => frozen_bitEntropy_descend (by omega) G hG p _ _ t⟩
  have hW := W.entropy_mem_Icc
  unfold entropyPotential
  have h₁ : 0 ≤ 1 - W.entropy := sub_nonneg.mpr hW.2
  have h₂ : 1 - W.entropy ≤ 1 := sub_le_self _ hW.1
  have hb : W.entropy * (1 - W.entropy) ≤ 1 := by
    simpa using mul_le_mul hW.2 h₂ h₁ zero_le_one
  simpa using Real.rpow_le_rpow (mul_nonneg hW.1 h₁) hb hα

run_cmd do
  for decl in [``frozen_bitEntropy_descend, ``statement_of_uniform_bms_contraction] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
