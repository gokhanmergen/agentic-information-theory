import InfoTheory.Solutions.PolarCodeScalingExponentSupport.ReliabilityChannel

/-! A reliability-label coupling induces physical degradation. -/

open scoped BigOperators

namespace InfoTheory.Solutions.PolarCodeScalingExponent

private noncomputable def extraNoise (p q : ℝ) : ℝ :=
  if p < 1 / 2 ∧ p ≤ q then (q - p) / (1 - 2 * p) else 0

private theorem extraNoise_mem {p q : ℝ} (hq : q ≤ 1 / 2) :
    extraNoise p q ∈ Set.Icc (0 : ℝ) (1 / 2) := by
  unfold extraNoise
  split_ifs with h
  · have hd : 0 < 1 - 2 * p := by linarith [h.1]
    exact ⟨div_nonneg (sub_nonneg.mpr h.2) hd.le, (div_le_iff₀ hd).mpr (by linarith)⟩
  · constructor <;> norm_num

private theorem binaryConv_extraNoise {p q : ℝ} (hp : p ≤ q) (hq : q ≤ 1 / 2) :
    binaryConv p (extraNoise p q) = q := by
  unfold extraNoise
  by_cases h : p < 1 / 2
  · rw [ite_eq_left ⟨h, hp⟩]
    calc
      _ = p + (1 - 2 * p) * ((q - p) / (1 - 2 * p)) := by unfold binaryConv; ring
      _ = q := by rw [mul_div_cancel₀ _ (show 1 - 2 * p ≠ 0 by linarith)]; ring
  · rw [ite_eq_right (fun hh => h hh.1)]
    unfold binaryConv
    linarith

private noncomputable def extraNoiseMass (p q : ℝ) (b : ZMod 2) : ℝ :=
  if b = 0 then 1 - extraNoise p q else extraNoise p q

private theorem extraNoiseMass_sum_one (p q : ℝ) (b : ZMod 2) :
    ∑ v, extraNoiseMass p q (v + b) = 1 := by
  calc
    _ = ∑ v, extraNoiseMass p q v := Equiv.sum_comp (Equiv.addRight b) (extraNoiseMass p q)
    _ = 1 := by
      rw [zmodTwo_sum]
      simp [extraNoiseMass, show (1 : ZMod 2) ≠ 0 by decide]

namespace ReliabilityLabels

variable {L M : Type} [Fintype L] [Fintype M]

private theorem noise_cascade (R : ReliabilityLabels L) (S : ReliabilityLabels M)
    (l : L) (m : M) (h : R.crossover l ≤ S.crossover m) (x z : ZMod 2) :
    (∑ y, (R.noise l).pmf (y + x) *
      extraNoiseMass (R.crossover l) (S.crossover m) (z + y)) = (S.noise m).pmf (z + x) := by
  have hc := binaryConv_extraNoise h (S.crossover_le_half m)
  unfold binaryConv at hc
  rw [zmodTwo_sum]
  rcases zmodTwo_eq_zero_or_one x with rfl | rfl <;>
    rcases zmodTwo_eq_zero_or_one z with rfl | rfl <;>
    simp only [add_zero, zero_add, show (1 : ZMod 2) + 1 = 0 by decide, noise_zero, noise_one,
      extraNoiseMass, ite_true, ite_eq_right (show (1 : ZMod 2) ≠ 0 by decide)] <;>
    linarith

/-- Garble the observed label using a coupling and pass the observed bit
through the extra BSC needed to reach the destination crossover. -/
theorem degradesTo_of_label_kernel (R : ReliabilityLabels L) (S : ReliabilityLabels M)
    (K : DMC L M)
    (hmarginal : ∀ m, ∑ l, R.law.pmf l * K.trans l m = S.law.pmf m)
    (horder : ∀ l m, 0 < R.law.pmf l * K.trans l m → R.crossover l ≤ S.crossover m) :
    R.channel.DegradesTo S.channel := by
  let D : DMC (ZMod 2 × L) (ZMod 2 × M) :=
    { trans := fun y z => K.trans y.2 z.2 *
        extraNoiseMass (R.crossover y.2) (S.crossover z.2) (z.1 + y.1)
      nonneg := fun y z => mul_nonneg (K.nonneg _ _) (by
        have h := extraNoise_mem (p := R.crossover y.2) (S.crossover_le_half z.2)
        unfold extraNoiseMass
        split_ifs
        · exact sub_nonneg.mpr (h.2.trans (by norm_num))
        · exact h.1)
      sum_one := fun y => by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp_rw [← Finset.mul_sum, extraNoiseMass_sum_one, mul_one, K.sum_one] }
  refine ⟨D, fun x z => ?_⟩
  rcases z with ⟨z, m⟩
  change S.law.pmf m * (S.noise m).pmf (z + x) =
    ∑ y : ZMod 2 × L, R.law.pmf y.2 * (R.noise y.2).pmf (y.1 + x) *
      (K.trans y.2 m * extraNoiseMass (R.crossover y.2) (S.crossover m) (z + y.1))
  rw [← hmarginal, Finset.sum_mul, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  let v := R.law.pmf l * K.trans l m
  have hpoint (y : ZMod 2) : R.law.pmf l * (R.noise l).pmf (y + x) *
      (K.trans l m * extraNoiseMass (R.crossover l) (S.crossover m) (z + y)) =
        v * ((R.noise l).pmf (y + x) * extraNoiseMass (R.crossover l) (S.crossover m) (z + y)) := by
    dsimp [v]
    ring
  simp_rw [hpoint, ← Finset.mul_sum]
  change v * (S.noise m).pmf (z + x) = v * _
  rcases (mul_nonneg (R.law.nonneg l) (K.nonneg l m)).eq_or_lt with hv | hv
  · change 0 = v at hv
    simp [← hv]
  · rw [noise_cascade R S l m (horder l m hv)]

end ReliabilityLabels

run_cmd do
  let decl := ``ReliabilityLabels.degradesTo_of_label_kernel
  let extra := (← Lean.collectAxioms decl).filter
    fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
