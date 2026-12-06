import InfoTheory.Solutions.PolarCodeScalingExponentSupport.FieldPrefix
import InfoTheory.Solutions.PolarCodeScalingExponentSupport.HighEntropy
import InfoTheory.Solutions.PolarCodeScalingExponentSupport.LabelSurprisal

/-! Per-channel center-window estimates for the field ensemble. -/

open scoped BigOperators Matrix

namespace InfoTheory.Solutions.PolarCodeScalingExponent
open Problems.PolarCodeScalingExponent

private theorem binaryWord_card_log {k : ℕ} :
    log2 (Fintype.card (Fin k → ZMod 2) : ℝ) = k := by
  simp only [Fintype.card_pi_const, ZMod.card, Nat.cast_pow, Nat.cast_ofNat, log2, Real.log_pow]
  exact mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'

private theorem binaryWord_card_exp {k : ℕ} :
    (Fintype.card (Fin k → ZMod 2) : ℝ) = Real.exp ((k : ℝ) * Real.log 2) := by
  simp only [Fintype.card_pi_const, ZMod.card, Nat.cast_pow, Nat.cast_ofNat, Real.exp_nat_mul,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)]

namespace ReliabilityLabels

variable {L : Type} [Fintype L] {F : Type} [Field F] [Algebra (ZMod 2) F] [Fintype F] [DecidableEq F]
variable {ℓ k : ℕ} (R : ReliabilityLabels L)

local instance instCenterWindowNonzeroScalar : Nonempty {a : F // a ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩

/-- Cap used to discard individually heavy words for a left-prefix test. -/
noncomputable def centerCap (ℓ : ℕ) (w : ℝ) :=
  Real.exp (-((ℓ : ℝ) * R.surprisalMean) + w)

/-- List size used to discard individually light words for a right-prefix test. -/
noncomputable def centerListBudget (ℓ : ℕ) (w : ℝ) :=
  Real.exp ((ℓ : ℝ) * R.surprisalMean + w)

theorem field_leftHash_expected (hℓ : 0 < ℓ) (E : (Fin ℓ → ZMod 2) ≃ₗ[ZMod 2] F)
    (hk : k ≤ ℓ) (w : ℝ) (hcut : (k : ℝ) * Real.log 2 ≤ (ℓ : ℝ) * R.surprisalMean - 2 * w) :
    (∑ a : {a : F // a ≠ 0}, (ProbDist.uniform : ProbDist {a : F // a ≠ 0}).pmf a *
      leftHashTest (R.labelWordLaw ℓ) R.physicalNoise (fieldPrefixHash E hk a) (R.centerCap ℓ w)) ≤
        Real.exp (-w / 2) := by
  refine (leftHashTest_expected _ _ _ _ (Real.exp_nonneg _)
    (fun x y h => fieldPrefixHash_collision_le hℓ E hk h)).trans ?_
  change Real.sqrt ((Fintype.card (Fin k → ZMod 2) : ℝ) * Real.exp (-((ℓ : ℝ) * R.surprisalMean) + w)) ≤ _
  rw [binaryWord_card_exp, ← Real.exp_add, Real.sqrt_eq_rpow, ← Real.exp_mul]
  exact Real.exp_le_exp.mpr (by linarith)

theorem field_rightHash_expected (hℓ : 0 < ℓ) (E : (Fin ℓ → ZMod 2) ≃ₗ[ZMod 2] F)
    (hk : k ≤ ℓ) (w : ℝ) (hcut : (ℓ : ℝ) * R.surprisalMean + 2 * w ≤ (k : ℝ) * Real.log 2) :
    (∑ a : {a : F // a ≠ 0}, (ProbDist.uniform : ProbDist {a : F // a ≠ 0}).pmf a *
      rightHashTest (R.labelWordLaw ℓ) R.physicalNoise (fieldPrefixHash E hk a) (R.centerListBudget ℓ w)) ≤
        Real.exp (-w) := by
  refine (rightHashTest_expected _ _ _ _ (Real.exp_pos _) (by positivity)
    (fun x y h => fieldPrefixHash_collision_le hℓ E hk h)).trans ?_
  change Real.exp ((ℓ : ℝ) * R.surprisalMean + w) * (1 / (Fintype.card (Fin k → ZMod 2) : ℝ)) ≤ _
  rw [binaryWord_card_exp, one_div, ← Real.exp_neg, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

private theorem prefix_entropy_eq_physical_hash (R : ReliabilityLabels L) (K : Fin ℓ → Fin ℓ → ZMod 2)
    (hk : k ≤ ℓ) :
    R.labelPrefixEntropy K hk =
      ∑ ls, (R.labelWordLaw ℓ).pmf ls *
        shannonEntropy ((R.physicalNoise ls).map (fun z => restrictWord hk (kernelWord K z))) := by
  unfold labelPrefixEntropy rawNoise
  simp_rw [Bridge.map_comp_eq]
  rfl

/-- A bound on the left hash test is converted to a prefix entropy
deficit by adding back the channel's discarded mass. -/
theorem field_leftHash_deficit (hℓ : 0 < ℓ) (E : (Fin ℓ → ZMod 2) ≃ₗ[ZMod 2] F)
    (a : {a : F // a ≠ 0}) (hk : k ≤ ℓ) {w t : ℝ} (hw : 0 ≤ w)
    (hw' : w ≤ (ℓ : ℝ) * (68 * Real.exp (1 / 2)))
    (h : leftHashTest (R.labelWordLaw ℓ) R.physicalNoise (fieldPrefixHash E hk a)
        (R.centerCap ℓ w) ≤ t) :
    let A := 2 * Real.exp (-(w ^ 2) / (4 * ℓ * (68 * Real.exp (1 / 2))))
    (k : ℝ) - R.labelPrefixEntropy (fun i j => multiplicationKernel E a.val i j) hk ≤
      ((1 + (k : ℝ) * Real.log 2) / Real.log 2) * (t + 2 * A) := by
  dsimp only
  have hD := (labelNoise_discards_le hℓ R hw hw').1
  change leftDiscard (R.labelWordLaw ℓ) R.physicalNoise (R.centerCap ℓ w) ≤ _ at hD
  have hh := leftHashTest_entropy_deficit (R.labelWordLaw ℓ) R.physicalNoise (fieldPrefixHash E hk a)
    (R.centerCap ℓ w)
  rw [binaryWord_card_log, binaryWord_card_exp, Real.log_exp] at hh
  rw [prefix_entropy_eq_physical_hash R (fun i j => multiplicationKernel E a.val i j) hk]
  have hb := add_le_add h (mul_le_mul_of_nonneg_left hD (show (0 : ℝ) ≤ 2 by norm_num))
  have hp : 0 ≤ (1 + (k : ℝ) * Real.log 2) / Real.log 2 :=
    div_nonneg (by positivity) (Real.log_nonneg (by norm_num))
  exact hh.trans (mul_le_mul_of_nonneg_left hb hp)

/-- The right-side residual follows from list conflicts plus the
source-side probability of missing the list. -/
theorem field_rightHash_residual (hℓ : 0 < ℓ) (E : (Fin ℓ → ZMod 2) ≃ₗ[ZMod 2] F)
    (a : {a : F // a ≠ 0}) (hk : k ≤ ℓ) {w t : ℝ} (hw : 0 ≤ w)
    (hw' : w ≤ (ℓ : ℝ) * (68 * Real.exp (1 / 2)))
    (h : rightHashTest (R.labelWordLaw ℓ) R.physicalNoise (fieldPrefixHash E hk a)
        (R.centerListBudget ℓ w) ≤ t)
    (he : t + 2 * Real.exp (-(w ^ 2) / (4 * ℓ * (68 * Real.exp (1 / 2)))) ≤ 1 / 2) :
    let error := t + 2 * Real.exp (-(w ^ 2) / (4 * ℓ * (68 * Real.exp (1 / 2))))
    (ℓ : ℝ) * R.channel.entropy - R.labelPrefixEntropy (fun i j => multiplicationKernel E a.val i j) hk ≤
      binaryEntropy error + error * ℓ := by
  dsimp only
  let K (i j : Fin ℓ) := multiplicationKernel E a.val i j
  let G (i j : Fin ℓ) := multiplicationKernel E (a.val)⁻¹ i j
  have hK : Function.LeftInverse (kernelWord K) (kernelWord G) := fieldPrefixHash_encode_inverse E a
  have hD := (labelNoise_discards_le hℓ R hw hw').2
  change rightDiscard (R.labelWordLaw ℓ) R.physicalNoise (R.centerListBudget ℓ w) ≤ _ at hD
  have hres := rightHashTest_entropy_residual (R.labelWordLaw ℓ) R.physicalNoise (fieldPrefixHash E hk a)
    (R.centerListBudget ℓ w) he (by linarith only [h, hD])
  rw [binaryWord_card_log] at hres
  rw [← labelPrefixEntropy_all R G K hK, prefix_entropy_eq_physical_hash, prefix_entropy_eq_physical_hash]
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  let e : (Fin ℓ → ZMod 2) ≃ (Fin ℓ → ZMod 2) :=
    ⟨kernelWord K, kernelWord G, kernelWord_rightInverse G K hK, hK⟩
  have hid : (fun z : Fin ℓ → ZMod 2 => restrictWord (le_refl ℓ) (kernelWord K z)) = e := rfl
  simp_rw [hid, Bridge.shannonEntropy_map_equiv]
  exact hres

end ReliabilityLabels

run_cmd do
  for decl in [``ReliabilityLabels.field_leftHash_expected, ``ReliabilityLabels.field_rightHash_expected,
      ``ReliabilityLabels.field_leftHash_deficit, ``ReliabilityLabels.field_rightHash_residual] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
