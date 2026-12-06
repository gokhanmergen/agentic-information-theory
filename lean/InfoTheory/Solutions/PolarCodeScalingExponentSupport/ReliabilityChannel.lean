import InfoTheory.Solutions.PolarCodeScalingExponentSupport.ChannelDegradation

/-! Conditional binary noise with an input-independent reliability label. -/

open scoped BigOperators

namespace InfoTheory.Solutions.PolarCodeScalingExponent

/-- A finite mixture of BSCs, with the mixture label revealed to the receiver. -/
structure ReliabilityLabels (L : Type) [Fintype L] where
  law : ProbDist L
  crossover : L → ℝ
  crossover_nonneg : ∀ l, 0 ≤ crossover l
  crossover_le_half : ∀ l, crossover l ≤ 1 / 2

namespace ReliabilityLabels

variable {L : Type} [Fintype L]

/-- Conditional noise law on the binary field. -/
def noise (R : ReliabilityLabels L) (l : L) : ProbDist (ZMod 2) where
  pmf := fun b => if b = 0 then 1 - R.crossover l else R.crossover l
  nonneg := fun b => by
    split_ifs
    · linarith [R.crossover_le_half l]
    · exact R.crossover_nonneg l
  sum_one := by
    rw [zmodTwo_sum]
    simp [show (1 : ZMod 2) ≠ 0 by decide]

theorem noise_zero (R : ReliabilityLabels L) (l : L) : (R.noise l).pmf 0 = 1 - R.crossover l := rfl

theorem noise_one (R : ReliabilityLabels L) (l : L) : (R.noise l).pmf 1 = R.crossover l := by
  simp [noise, show (1 : ZMod 2) ≠ 0 by decide]

/-- Reveal a noise-corrupted bit and its reliability label. -/
noncomputable def channel (R : ReliabilityLabels L) : FiniteBMS where
  Output := ZMod 2 × L
  channel :=
    { trans := fun b y => R.law.pmf y.2 * (R.noise y.2).pmf (y.1 + b)
      nonneg := fun b y => mul_nonneg (R.law.nonneg _) ((R.noise _).nonneg _)
      sum_one := fun b => by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp_rw [← Finset.mul_sum]
        have h (l : L) : (∑ y, (R.noise l).pmf (y + b)) = 1 :=
          (Equiv.sum_comp (Equiv.addRight b) (R.noise l).pmf).trans (R.noise l).sum_one
        simp_rw [h, mul_one, R.law.sum_one] }
  flip := fun y => (y.1 + 1, y.2)
  flip_involutive := fun y => Prod.ext (by
    change y.1 + 1 + 1 = y.1
    rw [add_assoc, show (1 : ZMod 2) + 1 = 0 by decide, add_zero]) rfl
  trans_flip := fun b y => by
    change R.law.pmf y.2 * (R.noise y.2).pmf (y.1 + 1 + (b + 1)) =
      R.law.pmf y.2 * (R.noise y.2).pmf (y.1 + b)
    rw [show y.1 + 1 + (b + 1) = y.1 + b by
      calc
        _ = y.1 + b + (1 + 1) := by ac_rfl
        _ = _ := by rw [show (1 : ZMod 2) + 1 = 0 by decide, add_zero]]

@[simp]
theorem channel_trans (R : ReliabilityLabels L) (b v : ZMod 2) (l : L) :
    R.channel.channel.trans b (v, l) = R.law.pmf l * (R.noise l).pmf (v + b) := rfl

theorem entropy_channel (R : ReliabilityLabels L) :
    R.channel.entropy = ∑ l, R.law.pmf l * binaryEntropy (R.crossover l) := by
  unfold FiniteBMS.entropy
  change (1 / 2 : ℝ) * (∑ y : ZMod 2 × L,
      posteriorCellEntropy (R.channel.channel.trans 0 y) (R.channel.channel.trans 1 y)) = _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hcell (l : L) (v : ZMod 2) :
      posteriorCellEntropy (R.channel.channel.trans 0 (v, l)) (R.channel.channel.trans 1 (v, l)) =
        R.law.pmf l * binaryEntropy (R.crossover l) := by
    rw [channel_trans, channel_trans, posteriorCellEntropy_mul (R.law.nonneg l)]
    have hle := R.crossover_le_half l
    rcases zmodTwo_eq_zero_or_one v with rfl | rfl
    · rw [zero_add, zero_add, noise_zero, noise_one, posteriorCellEntropy,
        min_eq_right (by linarith), sub_add_cancel, div_one, one_mul]
    · rw [add_zero, show (1 : ZMod 2) + 1 = 0 by decide, noise_zero, noise_one,
        posteriorCellEntropy, min_eq_left (by linarith), add_comm (R.crossover l) (1 - R.crossover l),
        sub_add_cancel, div_one, one_mul]
  simp_rw [hcell, zmodTwo_sum]
  rw [Finset.sum_add_distrib]
  ring

end ReliabilityLabels

namespace FiniteBMS

private noncomputable def outputLaw (W : FiniteBMS) : ProbDist W.Output where
  pmf := fun y => (W.channel.trans 0 y + W.channel.trans 1 y) / 2
  nonneg := fun y => div_nonneg (add_nonneg (W.channel.nonneg _ _) (W.channel.nonneg _ _)) (by norm_num)
  sum_one := by rw [← Finset.sum_div, Finset.sum_add_distrib, W.channel.sum_one, W.channel.sum_one]; norm_num

private noncomputable def preferredBit (W : FiniteBMS) (y : W.Output) : ZMod 2 :=
  if W.channel.trans 1 y ≤ W.channel.trans 0 y then 0 else 1

/-- An arbitrary finite BMS induces a distribution of posterior crossovers. -/
noncomputable def reliability (W : FiniteBMS) : ReliabilityLabels W.Output where
  law := W.outputLaw
  crossover := fun y =>
    min (W.channel.trans 0 y) (W.channel.trans 1 y) / (W.channel.trans 0 y + W.channel.trans 1 y)
  crossover_nonneg := fun y => div_nonneg
    (le_min (W.channel.nonneg _ _) (W.channel.nonneg _ _))
    (add_nonneg (W.channel.nonneg _ _) (W.channel.nonneg _ _))
  crossover_le_half := fun y => by
    have h₀ := W.channel.nonneg 0 y
    have h₁ := W.channel.nonneg 1 y
    rcases (add_nonneg h₀ h₁).eq_or_lt with h | h
    · rw [← h, div_zero]
      norm_num
    · rw [div_le_iff₀ h]
      linarith [min_le_left (W.channel.trans 0 y) (W.channel.trans 1 y),
        min_le_right (W.channel.trans 0 y) (W.channel.trans 1 y)]

private theorem reliability_noise_mass (W : FiniteBMS) (y : W.Output) (b : ZMod 2) :
    W.reliability.law.pmf y * (W.reliability.noise y).pmf b =
      (1 / 2 : ℝ) * W.channel.trans (W.preferredBit y + b) y := by
  let a := W.channel.trans 0 y
  let c := W.channel.trans 1 y
  have ha : 0 ≤ a := W.channel.nonneg 0 y
  have hc : 0 ≤ c := W.channel.nonneg 1 y
  change ((a + c) / 2) * (if b = 0 then 1 - min a c / (a + c) else min a c / (a + c)) =
    (1 / 2 : ℝ) * W.channel.trans ((if c ≤ a then 0 else 1) + b) y
  rcases (add_nonneg ha hc).eq_or_lt with h | h
  · have ha' : a = 0 := by linarith
    have hc' : c = 0 := by linarith
    rcases zmodTwo_eq_zero_or_one (W.preferredBit y + b) with hzero | hone
    · change _ = (1 / 2 : ℝ) * W.channel.trans (W.preferredBit y + b) y
      rw [hzero]
      change _ = (1 / 2 : ℝ) * a
      simp [ha', hc']
    · change _ = (1 / 2 : ℝ) * W.channel.trans (W.preferredBit y + b) y
      rw [hone]
      change _ = (1 / 2 : ℝ) * c
      simp [ha', hc']
  rcases zmodTwo_eq_zero_or_one b with rfl | rfl
  all_goals
    by_cases hca : c ≤ a
    · simp only [hca, ite_true, min_eq_right hca, zero_add, add_zero,
        show (1 : ZMod 2) ≠ 0 by decide, ite_false]
      change _ = (1 / 2 : ℝ) * _
      field_simp [h.ne'] <;> ring
    · simp only [hca, ite_false, min_eq_left (le_of_not_ge hca), add_zero,
        show (1 : ZMod 2) ≠ 0 by decide, show (1 : ZMod 2) + 1 = 0 by decide, ite_true]
      change _ = (1 / 2 : ℝ) * _
      field_simp [h.ne'] <;> ring

private noncomputable def duplicateOutput (W : FiniteBMS) (o : ZMod 2 × W.Output) : W.Output :=
  W.shift (W.preferredBit o.2 + o.1) o.2

private theorem reliability_trans (W : FiniteBMS) (b : ZMod 2) (o : ZMod 2 × W.Output) :
    W.reliability.channel.channel.trans b o =
      (1 / 2 : ℝ) * W.channel.trans b (W.duplicateOutput o) := by
  rw [ReliabilityLabels.channel_trans, reliability_noise_mass]
  unfold duplicateOutput
  have h := W.trans_shift (W.preferredBit o.2 + o.1 + b) (W.preferredBit o.2 + o.1) o.2
  have hadd (a : ZMod 2) : a + a = 0 := by
    rcases zmodTwo_eq_zero_or_one a with rfl | rfl <;> decide
  rw [show W.preferredBit o.2 + o.1 + b + (W.preferredBit o.2 + o.1) = b by
    calc
      _ = b + ((W.preferredBit o.2 + o.1) + (W.preferredBit o.2 + o.1)) := by ac_rfl
      _ = _ := by rw [hadd, add_zero]] at h
  rw [← add_assoc, ← h]

private theorem zmodTwo_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmodTwo_eq_zero_or_one a with rfl | rfl <;> decide

private noncomputable def duplicateEquiv (W : FiniteBMS) :
    (ZMod 2 × W.Output) ≃ (ZMod 2 × W.Output) where
  toFun o := (W.preferredBit o.2 + o.1, W.duplicateOutput o)
  invFun o := (W.preferredBit (W.shift o.1 o.2) + o.1, W.shift o.1 o.2)
  left_inv o := by
    have h := W.shift_involutive (W.preferredBit o.2 + o.1) o.2
    apply Prod.ext
    · change W.preferredBit (W.shift (W.preferredBit o.2 + o.1) (W.duplicateOutput o)) +
        (W.preferredBit o.2 + o.1) = o.1
      rw [duplicateOutput, h, ← add_assoc, zmodTwo_add_self, zero_add]
    · exact h
  right_inv o := by
    have h : W.preferredBit (W.shift o.1 o.2) + (W.preferredBit (W.shift o.1 o.2) + o.1) = o.1 := by
      rw [← add_assoc, zmodTwo_add_self, zero_add]
    apply Prod.ext
    · exact h
    · change W.duplicateOutput
        (W.preferredBit (W.shift o.1 o.2) + o.1, W.shift o.1 o.2) = o.2
      rw [duplicateOutput]
      change W.shift (W.preferredBit (W.shift o.1 o.2) +
        (W.preferredBit (W.shift o.1 o.2) + o.1)) (W.shift o.1 o.2) = o.2
      rw [h, W.shift_involutive]

/-- The reliability-label output adds exactly one independent fair bit and
relabels the resulting observation. It therefore preserves every
synthesized channel entropy, including at likelihood ties. -/
theorem reliability_degradation_equivalence (W : FiniteBMS) :
    W.DegradesTo W.reliability.channel ∧ W.reliability.channel.DegradesTo W := by
  classical
  let e := W.duplicateEquiv
  let d (y : W.Output) (o : ZMod 2 × W.Output) : ℝ :=
    if (e o).2 = y then 1 / 2 else 0
  let D : DMC W.Output (ZMod 2 × W.Output) :=
    { trans := d
      nonneg := fun y o => by unfold d; split_ifs <;> norm_num
      sum_one := fun y => by
        rw [← e.symm.sum_comp, Fintype.sum_prod_type]
        simp only [d, e.apply_symm_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        rw [zmodTwo_sum]
        norm_num }
  constructor
  · refine ⟨D, ?_⟩
    change ∀ b (o : ZMod 2 × W.Output), W.reliability.channel.channel.trans b o =
      ∑ y, W.channel.trans b y * D.trans y o
    intro b o
    have hdup : (e o).2 = W.duplicateOutput o := rfl
    rw [reliability_trans]
    change _ = ∑ y, W.channel.trans b y * d y o
    rw [Finset.sum_eq_single (e o).2]
    · simp [d, hdup, mul_comm]
    · intro y _ hy
      simp [d, Ne.symm hy]
    · simp
  · let D' : DMC (ZMod 2 × W.Output) W.Output :=
      { trans := fun o y => if (e o).2 = y then 1 else 0
        nonneg := fun o y => by split_ifs <;> norm_num
        sum_one := fun o => by simp }
    refine ⟨D', fun b y => ?_⟩
    change _ = ∑ o : ZMod 2 × W.Output, W.reliability.channel.channel.trans b o * D'.trans o y
    simp_rw [reliability_trans]
    change _ = ∑ o : ZMod 2 × W.Output, ((1 / 2 : ℝ) * W.channel.trans b (e o).2) * D'.trans o y
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    simp only [D', e.apply_symm_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [zmodTwo_sum]
    ring

end FiniteBMS

run_cmd do
  for decl in [``ReliabilityLabels.entropy_channel, ``FiniteBMS.reliability_degradation_equivalence] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
