import InfoTheory.Solutions.PolarCodeScalingExponentSupport.Index

/-! First-digit indexing and the two-stage frozen tensor encoder. -/

open scoped BigOperators

namespace InfoTheory.Solutions.PolarCodeScalingExponent
open Problems.PolarCodeScalingExponent

/-- Row-major scalar indices at the next tensor depth. -/
def rowMajorIndex (ℓ m : ℕ) : Fin ℓ × Fin (ℓ ^ m) ≃ Fin (ℓ ^ (m + 1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ' ℓ m).symm)

@[simp] theorem rowMajorIndex_val {ℓ m : ℕ} (a : Fin ℓ) (b : Fin (ℓ ^ m)) :
    (rowMajorIndex ℓ m (a, b)).val = b.val + ℓ ^ m * a.val := rfl

/-- The frozen digit expansion sends a row-major scalar pair to the
corresponding first digit and the tail's frozen digit expansion. -/
theorem polarIdx_rowMajor {ℓ m : ℕ} (hℓ : 0 < ℓ) (a : Fin ℓ) (b : Fin (ℓ ^ m)) :
    polarIdx ℓ (m + 1) hℓ (rowMajorIndex ℓ m (a, b)) =
      Fin.cons a (polarIdx ℓ m hℓ b) := by
  funext s
  refine Fin.cases ?_ (fun i => ?_) s
  · rw [Fin.cons_zero]
    apply Fin.ext
    simp only [polarIdx, rowMajorIndex_val, Nat.add_sub_cancel, Fin.val_zero, Nat.sub_zero]
    rw [Nat.add_mul_div_left _ _ (pow_pos hℓ m), Nat.div_eq_of_lt b.isLt, zero_add,
      Nat.mod_eq_of_lt a.isLt]
  · rw [Fin.cons_succ]
    apply Fin.ext
    simp only [polarIdx, rowMajorIndex_val, Nat.add_sub_cancel, Fin.val_succ]
    have he : m - (i.val + 1) = m - 1 - i.val := by omega
    rw [he]
    let r := m - 1 - i.val
    have hpow : ℓ ^ m = ℓ ^ r * (ℓ * ℓ ^ i.val) := by
      rw [← pow_succ', ← pow_add]
      congr 1
      dsimp [r]
      omega
    change ((b.val + ℓ ^ m * a.val) / ℓ ^ r) % ℓ = _
    have hmul := congrArg (fun n : ℕ => n * a.val) hpow
    rw [hmul, mul_assoc, Nat.add_mul_div_left _ _ (pow_pos hℓ r), mul_assoc,
      Nat.add_mul_mod_self_left]

/-- Comparing scalar SC indices is exactly lexicographic comparison of
the first digit and the tail's scalar index. -/
theorem rowMajorIndex_lt_iff {ℓ m : ℕ} (a c : Fin ℓ) (b d : Fin (ℓ ^ m)) :
    rowMajorIndex ℓ m (a, b) < rowMajorIndex ℓ m (c, d) ↔
      a < c ∨ a = c ∧ b < d := by
  change b.val + ℓ ^ m * a.val < d.val + ℓ ^ m * c.val ↔
    a.val < c.val ∨ a = c ∧ b.val < d.val
  constructor
  · intro h
    rcases lt_trichotomy a.val c.val with ha | ha | ha
    · exact Or.inl ha
    · have he := congrArg (fun n : ℕ => ℓ ^ m * n) ha
      exact Or.inr ⟨Fin.ext ha, by omega⟩
    · exfalso
      have hmul := Nat.mul_le_mul_left (ℓ ^ m) (show c.val + 1 ≤ a.val by omega)
      rw [Nat.mul_add, Nat.mul_one] at hmul
      have hd := d.isLt
      omega
  · rintro (ha | ⟨rfl, hb⟩)
    · have hmul := Nat.mul_le_mul_left (ℓ ^ m) (show a.val + 1 ≤ c.val by omega)
      rw [Nat.mul_add, Nat.mul_one] at hmul
      have hb := b.isLt
      omega
    · omega

/-- Encode within each raw row and apply the original kernel across rows
in each column. This equals the frozen tensor encoding exactly. -/
theorem polarEncode_row_then_column {ℓ m : ℕ} (G : Fin ℓ → Fin ℓ → ZMod 2)
    (u : (Fin (m + 1) → Fin ℓ) → ZMod 2) (j : Fin ℓ) (v : Fin m → Fin ℓ) :
    polarEncode ℓ (m + 1) G u (Fin.cons j v) =
      ∑ i : Fin ℓ, polarEncode ℓ m G (fun a => u (Fin.cons i a)) v * G i j := by
  unfold polarEncode
  rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Fin ℓ)).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  ring

run_cmd do
  for decl in [``polarIdx_rowMajor, ``rowMajorIndex_lt_iff, ``polarEncode_row_then_column] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
