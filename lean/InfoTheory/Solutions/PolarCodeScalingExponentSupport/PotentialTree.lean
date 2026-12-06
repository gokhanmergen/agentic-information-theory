import InfoTheory.Solutions.PolarCodeScalingExponentSupport.Potential

/-! Iterating a one-step mean estimate along uniform branch sequences. -/

open scoped BigOperators

namespace InfoTheory.Solutions.PolarCodeScalingExponent

variable {S I : Type*} [Fintype I]

/-- Apply the same child map at each node in prefix order. -/
def descend (child : S → I → S) : (m : ℕ) → S → (Fin m → I) → S
  | 0, s, _ => s
  | m + 1, s, i => descend child m (child s (i 0)) (fun j => i j.succ)

/-- Uniform averaging along all length-`m` paths iterates a uniform
one-step contraction, with the same child map at every depth. -/
theorem descend_sum_le_of_child_sum (child : S → I → S) (f : S → ℝ)
    (a : ℝ) (ha : 0 ≤ a) (h : ∀ s, ∑ i, f (child s i) ≤ a * f s)
    (m : ℕ) (s : S) :
    (∑ i : Fin m → I, f (descend child m s i)) ≤ a ^ m * f s := by
  induction m generalizing s with
  | zero => simp [descend]
  | succ m ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => I)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, descend, Fin.cons_zero, Fin.cons_succ]
    calc
      _ ≤ ∑ i, a ^ m * f (child s i) := Finset.sum_le_sum fun i _ => ih (child s i)
      _ ≤ _ := by
        rw [← Finset.mul_sum, pow_succ, mul_assoc]
        exact mul_le_mul_of_nonneg_left (h s) (pow_nonneg ha m)

/-- An exact one-step sum identity also iterates. In particular the uniform
mean capacity is conserved when the sum of child capacities is multiplied
by the number of branches. -/
theorem descend_sum_of_child_sum (child : S → I → S) (f : S → ℝ)
    (a : ℝ) (ha : 0 ≤ a) (h : ∀ s, ∑ i, f (child s i) = a * f s)
    (m : ℕ) (s : S) :
    (∑ i : Fin m → I, f (descend child m s i)) = a ^ m * f s := by
  apply le_antisymm (descend_sum_le_of_child_sum child f a ha (fun s => (h s).le) m s)
  have hneg (s : S) : (∑ i, -f (child s i)) ≤ a * -f s := by
    rw [Finset.sum_neg_distrib, h, mul_neg]
  have hb := descend_sum_le_of_child_sum child (fun s => -f s) a ha hneg m s
  rw [Finset.sum_neg_distrib, mul_neg] at hb
  exact neg_le_neg_iff.mp hb

/-- Normalize the iterated sum by the number of leaves. The exponent of
the kernel size in the one-step estimate becomes an exponent of the full
tensor blocklength. -/
theorem descend_mean_le_of_child_contraction [Nonempty I]
    (child : S → I → S) (f : S → ℝ) (γ : ℝ)
    (h : ∀ s, ∑ i, f (child s i) ≤
      (Fintype.card I : ℝ) ^ (1 - γ) * f s)
    (m : ℕ) (s : S) (hs : f s ≤ 1) :
    (∑ i : Fin m → I, f (descend child m s i)) / ((Fintype.card I : ℝ) ^ m) ≤
      ((Fintype.card I : ℝ) ^ m) ^ (-γ) := by
  let q : ℝ := Fintype.card I
  have hq : 0 < q := by
    change (0 : ℝ) < (Fintype.card I : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card I)
  apply (div_le_iff₀ (pow_pos hq m)).2
  calc
    _ ≤ (q ^ (1 - γ)) ^ m * f s :=
      descend_sum_le_of_child_sum child f _ (Real.rpow_nonneg hq.le _) h m s
    _ ≤ (q ^ (1 - γ)) ^ m := by
      simpa using mul_le_mul_of_nonneg_left hs (pow_nonneg (Real.rpow_nonneg hq.le _) m)
    _ = (q ^ m) ^ (-γ) * q ^ m := by
      rw [← Real.rpow_mul_natCast hq.le, mul_comm (1 - γ), Real.rpow_natCast_mul hq.le]
      rw [sub_eq_neg_add, Real.rpow_add (pow_pos hq m), Real.rpow_one]

run_cmd do
  for decl in [``descend_sum_le_of_child_sum, ``descend_sum_of_child_sum,
      ``descend_mean_le_of_child_contraction] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
