import InfoTheory.Solutions.PolarCodeScalingExponentSupport.Translation

/-! The order and invertibility of the frozen tensor transform. -/

open scoped BigOperators

namespace InfoTheory.Solutions.PolarCodeScalingExponent
open Problems.PolarCodeScalingExponent

private def dropLastDigit (ℓ m : ℕ) (hℓ : 0 < ℓ) (t : Fin (ℓ ^ (m + 1))) :
    Fin (ℓ ^ m) :=
  ⟨t.val / ℓ, (Nat.div_lt_iff_lt_mul hℓ).mpr (by simpa only [pow_succ] using t.isLt)⟩

private theorem polarIdx_castSucc (ℓ m : ℕ) (hℓ : 0 < ℓ) (t : Fin (ℓ ^ (m + 1)))
    (s : Fin m) :
    polarIdx ℓ (m + 1) hℓ t s.castSucc =
      polarIdx ℓ m hℓ (dropLastDigit ℓ m hℓ t) s := by
  apply Fin.ext
  change (t.val / ℓ ^ (m + 1 - 1 - s.val)) % ℓ =
    (t.val / ℓ / ℓ ^ (m - 1 - s.val)) % ℓ
  rw [Nat.div_div_eq_div_mul, ← pow_succ', show m + 1 - 1 - s.val = m - 1 - s.val + 1 by omega]

/-- The frozen index formula distinguishes every index from every other index. -/
theorem polarIdx_injective (ℓ m : ℕ) (hℓ : 0 < ℓ) :
    Function.Injective (polarIdx ℓ m hℓ) := by
  induction m with
  | zero =>
    intro t u _
    exact Fin.ext (by have ht := t.isLt; have hu := u.isLt; simp only [pow_zero] at ht hu; omega)
  | succ m ih =>
    intro t u h
    have hprefix : polarIdx ℓ m hℓ (dropLastDigit ℓ m hℓ t) =
        polarIdx ℓ m hℓ (dropLastDigit ℓ m hℓ u) := by
      funext s
      rw [← polarIdx_castSucc, ← polarIdx_castSucc, h]
    have hdiv := congrArg Fin.val (ih hprefix)
    change t.val / ℓ = u.val / ℓ at hdiv
    have hmod := congrArg (fun z => (z (Fin.last m)).val) h
    simp only [polarIdx, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Nat.div_one]
      at hmod
    apply Fin.ext
    rw [← Nat.mod_add_div t.val ℓ, ← Nat.mod_add_div u.val ℓ, hmod, hdiv]

/-- Moving between the scalar SC index and the frozen tensor coordinates. -/
noncomputable def polarIndexEquiv (ℓ m : ℕ) (hℓ : 0 < ℓ) :
    Fin (ℓ ^ m) ≃ (Fin m → Fin ℓ) :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨polarIdx_injective ℓ m hℓ, by simp [Fintype.card_pi_const]⟩)

@[simp] theorem polarIndexEquiv_apply (ℓ m : ℕ) (hℓ : 0 < ℓ) (t : Fin (ℓ ^ m)) :
    polarIndexEquiv ℓ m hℓ t = polarIdx ℓ m hℓ t := rfl

/-- Applying the tensor of the given right inverse recovers every input word. -/
theorem polarEncode_tensor_right_inverse (ℓ m : ℕ) (G K : Fin ℓ → Fin ℓ → ZMod 2)
    (hK : ∀ i j, (∑ k, G i k * K k j) = if i = j then 1 else 0)
    (u : (Fin m → Fin ℓ) → ZMod 2) :
    polarEncode ℓ m K (polarEncode ℓ m G u) = u := by
  classical
  funext j
  simp only [polarEncode, Finset.sum_mul, Finset.prod_mul_distrib.symm, mul_assoc]
  rw [Finset.sum_comm]
  have hsum (i : Fin m → Fin ℓ) :
      (∑ k : Fin m → Fin ℓ, ∏ s : Fin m, (G (i s) (k s) * K (k s) (j s))) =
        if i = j then 1 else (0 : ZMod 2) := by
    rw [← Fintype.prod_sum (fun (s : Fin m) (r : Fin ℓ) => G (i s) r * K r (j s))]
    simp_rw [hK]
    by_cases hij : i = j
    · subst i
      simp
    · obtain ⟨s, hs⟩ : ∃ s, i s ≠ j s := by
        by_contra! he
        exact hij (funext he)
      rw [ite_eq_right hij]
      exact Finset.prod_eq_zero (Finset.mem_univ s) (ite_eq_right hs)
  simp_rw [← Finset.mul_sum, hsum, mul_ite, mul_one, mul_zero]
  simp

theorem polarEncode_bijective (ℓ m : ℕ) (G : Fin ℓ → Fin ℓ → ZMod 2)
    (hG : IsInvertibleKernel ℓ G) :
    Function.Bijective (polarEncode ℓ m G) := by
  obtain ⟨K, hK⟩ := hG
  apply Finite.injective_iff_bijective.mp
  exact (show Function.LeftInverse (polarEncode ℓ m K) (polarEncode ℓ m G)
    from polarEncode_tensor_right_inverse ℓ m G K hK).injective

run_cmd do
  for decl in [``polarIdx_injective, ``polarIndexEquiv, ``polarIndexEquiv_apply,
      ``polarEncode_tensor_right_inverse, ``polarEncode_bijective] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
