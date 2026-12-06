import InfoTheory.Solutions.PolarCodeScalingExponentSupport.LabeledPrefix

/-! Entropy conservation and individual bounds from prefix estimates. -/

open scoped BigOperators

namespace InfoTheory.Solutions.PolarCodeScalingExponent

namespace ReliabilityLabels

variable {L : Type} [Fintype L] {ℓ : ℕ}
variable (R : ReliabilityLabels L) (G K : Fin ℓ → Fin ℓ → ZMod 2)
variable (hK : Function.LeftInverse (kernelWord K) (kernelWord G))

include hK

/-- Every child in a prefix has deficit bounded by the whole prefix deficit. -/
theorem child_deficit_le_prefix (a : Fin ℓ) {k : ℕ} (hk : k ≤ ℓ) (ha : a.val < k) :
    1 - (R.channel.child G a).entropy ≤ (k : ℝ) - R.labelPrefixEntropy K hk := by
  rw [labelPrefixEntropy_eq_child_sum R G K hK hk]
  have hconst : (∑ _i : Fin k, (1 : ℝ)) = k := by simp
  rw [← hconst, ← Finset.sum_sub_distrib]
  have hs := Finset.single_le_sum
    (f := fun i : Fin k => 1 - (R.channel.child G (Fin.castLE hk i)).entropy)
    (fun i _ => sub_nonneg.mpr (R.channel.child G (Fin.castLE hk i)).entropy_mem_Icc.2)
    (Finset.mem_univ (⟨a.val, ha⟩ : Fin k))
  exact hs

private theorem prefixEntropy_mono (hk : ∀ k, k ≤ ℓ → ℝ)
    (heq : ∀ k h, hk k h = R.labelPrefixEntropy K h) :
    ∀ i j (hi : i ≤ ℓ) (hj : j ≤ ℓ), i ≤ j → hk i hi ≤ hk j hj := by
  intro i j hi hj hij
  induction j with
  | zero => have : i = 0 := by omega
            subst i
            rfl
  | succ j ih =>
    rcases eq_or_lt_of_le hij with hij | hij
    · subst i
      rfl
    · have hj' : j ≤ ℓ := Nat.le_of_succ_le hj
      have h₀ := ih hj' (Nat.le_of_lt_succ hij)
      refine h₀.trans ?_
      rw [heq, heq]
      have h := R.child_entropy_eq_prefix_increment G K hK (⟨j, hj⟩ : Fin ℓ)
      change _ = R.labelPrefixEntropy K hj - R.labelPrefixEntropy K hj' at h
      exact sub_nonneg.mp (h ▸ (R.channel.child G ⟨j, hj⟩).entropy_mem_Icc.1)

/-- Every child after a prefix has entropy bounded by the whole remaining entropy. -/
theorem child_entropy_le_residual (a : Fin ℓ) {k : ℕ} (hk : k ≤ ℓ) (ha : k ≤ a.val) :
    (R.channel.child G a).entropy ≤ (ℓ : ℝ) * R.channel.entropy - R.labelPrefixEntropy K hk := by
  rw [R.child_entropy_eq_prefix_increment G K hK a, ← R.labelPrefixEntropy_all G K hK]
  refine sub_le_sub ?_ ?_
  · exact R.prefixEntropy_mono G K hK (fun _ h => R.labelPrefixEntropy K h) (by intros; rfl)
      (a.val + 1) ℓ a.isLt (le_refl ℓ) a.isLt
  · exact R.prefixEntropy_mono G K hK (fun _ h => R.labelPrefixEntropy K h) (by intros; rfl)
      k a.val hk a.isLt.le ha

end ReliabilityLabels

/-- The mean child entropy of an invertible transform is the parent entropy. -/
theorem FiniteBMS.child_entropy_sum {ℓ : ℕ} (G K : Fin ℓ → Fin ℓ → ZMod 2)
    (hK : Function.LeftInverse (kernelWord K) (kernelWord G)) (W : FiniteBMS) :
    (∑ i, (W.child G i).entropy) = (ℓ : ℝ) * W.entropy := by
  let R := W.reliability
  have hE := W.reliability_degradation_equivalence
  have h (i : Fin ℓ) : (W.child G i).entropy = (R.channel.child G i).entropy :=
    le_antisymm (FiniteBMS.entropy_le_of_degradesTo (FiniteBMS.child_degradesTo hE.1 G i))
      (FiniteBMS.entropy_le_of_degradesTo (FiniteBMS.child_degradesTo hE.2 G i))
  have hW : W.entropy = R.channel.entropy :=
    le_antisymm (FiniteBMS.entropy_le_of_degradesTo hE.1) (FiniteBMS.entropy_le_of_degradesTo hE.2)
  simp_rw [h, hW]
  rw [← R.labelPrefixEntropy_all G K hK]
  exact (R.labelPrefixEntropy_eq_child_sum G K hK (le_refl ℓ)).symm

run_cmd do
  for decl in [``ReliabilityLabels.child_deficit_le_prefix, ``ReliabilityLabels.child_entropy_le_residual,
      ``FiniteBMS.child_entropy_sum] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
