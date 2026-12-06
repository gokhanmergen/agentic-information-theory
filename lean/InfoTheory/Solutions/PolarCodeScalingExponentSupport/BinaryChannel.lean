import InfoTheory.Solutions.PolarCodeScalingExponentSupport.BitEntropy

/-! Finite-output binary symmetric channels with a specified output involution. -/

open scoped BigOperators

namespace InfoTheory.Solutions.PolarCodeScalingExponent

/-- A binary memoryless symmetric channel with a finite output alphabet. -/
structure FiniteBMS where
  Output : Type
  [outputFintype : Fintype Output]
  channel : DMC (ZMod 2) Output
  flip : Output → Output
  flip_involutive : Function.Involutive flip
  trans_flip : ∀ b y, channel.trans (b + 1) (flip y) = channel.trans b y

attribute [instance] FiniteBMS.outputFintype

theorem zmodTwo_eq_zero_or_one (b : ZMod 2) : b = 0 ∨ b = 1 := by
  have h : b.val = 0 ∨ b.val = 1 := by have := b.val_lt; omega
  exact h.imp ((ZMod.val_eq_zero b).mp) (fun h => ZMod.val_injective 2 (h.trans (by decide)))

theorem zmodTwo_sum (f : ZMod 2 → ℝ) : ∑ b, f b = f 0 + f 1 := by
  have h : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have h01 : (0 : ZMod 2) ∉ ({1} : Finset (ZMod 2)) := by decide
  rw [h, Finset.sum_insert h01, Finset.sum_singleton]

namespace FiniteBMS

/-- Output relabeling corresponding to a given input shift. -/
def shift (W : FiniteBMS) (b : ZMod 2) (y : W.Output) : W.Output :=
  if b = 0 then y else W.flip y

theorem shift_involutive (W : FiniteBMS) (b : ZMod 2) :
    Function.Involutive (W.shift b) := by
  intro y
  rcases zmodTwo_eq_zero_or_one b with rfl | rfl
  · simp [shift]
  · have h : (1 : ZMod 2) ≠ 0 := by decide
    simp [shift, h, W.flip_involutive y]

theorem trans_shift (W : FiniteBMS) (b c : ZMod 2) (y : W.Output) :
    W.channel.trans (b + c) (W.shift c y) = W.channel.trans b y := by
  rcases zmodTwo_eq_zero_or_one c with rfl | rfl
  · simp [shift]
  · have h : (1 : ZMod 2) ≠ 0 := by decide
    simpa only [shift, ite_eq_right h] using W.trans_flip b y

/-- Mean posterior entropy under a uniform binary input. -/
noncomputable def entropy (W : FiniteBMS) : ℝ :=
  (1 / 2 : ℝ) * ∑ y, posteriorCellEntropy (W.channel.trans 0 y) (W.channel.trans 1 y)

/-- The BSC in the exact convention of the frozen decoder. -/
def ofBsc (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) : FiniteBMS where
  Output := Bool
  channel :=
    { trans := fun b y => (bsc p hp₀ hp₁).trans (decide (b = 1)) y
      nonneg := fun _ _ => (bsc p hp₀ hp₁).nonneg _ _
      sum_one := fun _ => (bsc p hp₀ hp₁).sum_one _ }
  flip := Bool.not
  flip_involutive := Bool.not_not
  trans_flip := by
    intro b y
    rcases zmodTwo_eq_zero_or_one b with rfl | rfl <;> cases y <;>
      simp [bsc, show (1 : ZMod 2) + 1 = 0 by decide]

end FiniteBMS

/-- Posterior entropy is homogeneous in the two joint masses. -/
theorem posteriorCellEntropy_mul {c a b : ℝ} (hc : 0 ≤ c) :
    posteriorCellEntropy (c * a) (c * b) = c * posteriorCellEntropy a b := by
  rcases hc.eq_or_lt with rfl | h
  · simp [posteriorCellEntropy]
  unfold posteriorCellEntropy
  rw [← mul_add, ← mul_min_of_nonneg _ _ h.le, mul_div_mul_left _ _ h.ne']
  ring

run_cmd do
  for decl in [``FiniteBMS.ofBsc, ``FiniteBMS.trans_shift, ``posteriorCellEntropy_mul] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
