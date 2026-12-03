import PartyMajor

open scoped BigOperators Matrix ComplexOrder
open Matrix

namespace InfoTheory.Attempts.NptBoundEntanglement

private abbrev SquareParty (d : ℕ) := Matrix (BipartiteIndex d d) (BipartiteIndex d d) ℂ

/-- The swap in the party-major basis. -/
def partySwap (d : ℕ) : SquareParty d :=
  Matrix.of fun x y => if x = y.swap then 1 else 0

@[simp] private theorem partySwap_apply {d : ℕ} (x y : BipartiteIndex d d) :
    partySwap d x y = if x = y.swap then 1 else 0 := rfl

private theorem partySwap_conjTranspose (d : ℕ) : (partySwap d)ᴴ = partySwap d := by
  ext x y
  have h : y = x.swap ↔ x = y.swap := by constructor <;> intro h <;> rw [h, Prod.swap_swap]
  simp only [Matrix.conjTranspose_apply, partySwap_apply, h]
  split_ifs <;> simp

private theorem partySwap_mul_self (d : ℕ) : partySwap d * partySwap d = 1 := by
  classical
  ext x y
  simp only [Matrix.mul_apply, partySwap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Prod.swap_swap]

private theorem one_sub_partySwap_psd (d : ℕ) : (1 - partySwap d).PosSemidef := by
  have hs : (1 - partySwap d)ᴴ * (1 - partySwap d) =
      (2 : ℂ) • (1 - partySwap d) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, partySwap_conjTranspose,
      sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, partySwap_mul_self]
    module
  have h : (1 / 2 : ℂ) • ((1 - partySwap d)ᴴ * (1 - partySwap d)) = 1 - partySwap d := by
    rw [hs, smul_smul]
    norm_num
  rw [← h]
  exact (Matrix.posSemidef_conjTranspose_mul_self _).smul (by norm_num [Complex.le_def])

private theorem partySwap_trace (d : ℕ) : (partySwap d).trace = d := by
  rw [Matrix.trace]
  change (∑ x : BipartiteIndex d d, if x = x.swap then (1 : ℂ) else 0) = _
  rw [Fintype.sum_prod_type]
  have h (i j : Fin d) : (i, j) = (j, i) ↔ j = i := by
    simp [Prod.mk.injEq, eq_comm]
  simp only [Prod.swap_prod_mk, h, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one]

/-- The paper's normalized Werner witness, represented in the local party-major basis. -/
noncomputable def werner (d : ℕ) (a b z : ℂ) : SquareParty d :=
  z⁻¹ • (a • 1 - b • partySwap d)

theorem werner_psd (d : ℕ) {a b z : ℂ} (hab : 0 ≤ a - b) (hb : 0 ≤ b) (hz : 0 ≤ z) :
    (werner d a b z).PosSemidef := by
  have h : (a • (1 : SquareParty d) - b • partySwap d) =
      (a - b) • 1 + b • (1 - partySwap d) := by module
  rw [werner, h]
  exact ((Matrix.PosSemidef.one.smul hab).add ((one_sub_partySwap_psd d).smul hb)).smul
    (inv_nonneg.mpr hz)

theorem werner_trace (d : ℕ) {a b z : ℂ} (hz : z ≠ 0)
    (h : z = a * (d * d : ℕ) - b * d) : (werner d a b z).trace = 1 := by
  rw [werner, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_prod, Fintype.card_fin, partySwap_trace]
  simp only [smul_eq_mul]
  rw [← h, inv_mul_cancel₀ hz]

/-- The unnormalized diagonal Bell vector. -/
private def bellIndicator (d : ℕ) (x : BipartiteIndex d d) : ℂ :=
  if x.1 = x.2 then 1 else 0

private theorem bobPartialTranspose_werner (d : ℕ) (a b z : ℂ) :
    bobPartialTranspose (werner d a b z) =
      z⁻¹ • (a • 1 - b • Matrix.vecMulVec (bellIndicator d) (star (bellIndicator d))) := by
  have hone : bobPartialTranspose (1 : SquareParty d) = 1 := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [bobPartialTranspose, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases hjl : j = l
    · simp [hjl]
    · have hlj : l ≠ j := Ne.symm hjl
      simp [hjl, hlj]
  have hswap : bobPartialTranspose (partySwap d) =
      Matrix.vecMulVec (bellIndicator d) (star (bellIndicator d)) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [bobPartialTranspose, Matrix.of_apply, partySwap_apply, Prod.swap_prod_mk,
      Prod.mk.injEq, Matrix.vecMulVec_apply, Pi.star_apply, bellIndicator]
    by_cases hij : i = j <;> by_cases hkl : k = l <;> simp [hij, hkl, eq_comm]
  have hlin : bobPartialTranspose (werner d a b z) =
      z⁻¹ • (a • bobPartialTranspose (1 : SquareParty d) -
        b • bobPartialTranspose (partySwap d)) := rfl
  rw [hlin, hone, hswap]

private theorem bellIndicator_dot (d : ℕ) :
    star (bellIndicator d) ⬝ᵥ bellIndicator d = d := by
  simp [dotProduct, Fintype.sum_prod_type, bellIndicator]

private theorem werner_bell_quadratic (d : ℕ) (a b z : ℂ) :
    star (bellIndicator d) ⬝ᵥ (bobPartialTranspose (werner d a b z) *ᵥ bellIndicator d) =
      z⁻¹ * (a - b * d) * d := by
  rw [bobPartialTranspose_werner, Matrix.smul_mulVec, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec,
    dotProduct_smul, dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_smul,
    bellIndicator_dot]
  simp only [smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  ring

/-- Verify the finite-dimensional parts of the eight-dimensional witness used by NPTEnt. -/
theorem wernerEight_density_npt :
    (werner 8 23 3 1448).PosSemidef ∧ (werner 8 23 3 1448).trace = 1 ∧
      ¬ (bobPartialTranspose (werner 8 23 3 1448)).PosSemidef := by
  refine ⟨werner_psd 8 (by norm_num [Complex.le_def]) (by norm_num [Complex.le_def])
    (by norm_num [Complex.le_def]), werner_trace 8 (by norm_num) (by norm_num), ?_⟩
  intro h
  have hq := h.dotProduct_mulVec_nonneg (bellIndicator 8)
  rw [werner_bell_quadratic] at hq
  norm_num [Complex.le_def] at hq

/-- Verify the finite-dimensional parts of the two-qutrit witness in Faisal v2. -/
theorem wernerThree_density_npt :
    (werner 3 1579 543 12582).PosSemidef ∧ (werner 3 1579 543 12582).trace = 1 ∧
      ¬ (bobPartialTranspose (werner 3 1579 543 12582)).PosSemidef := by
  refine ⟨werner_psd 3 (by norm_num [Complex.le_def]) (by norm_num [Complex.le_def])
    (by norm_num [Complex.le_def]), werner_trace 3 (by norm_num) (by norm_num), ?_⟩
  intro h
  have hq := h.dotProduct_mulVec_nonneg (bellIndicator 3)
  rw [werner_bell_quadratic] at hq
  norm_num [Complex.le_def] at hq

/-- The all-copy rank-two inequality in the same basis as the two explicit witnesses. -/
def AllCopiesNonnegative {d : ℕ} (R : SquareParty d) : Prop :=
  ∀ n : ℕ, 0 < n →
    ∀ (a₀ a₁ b₀ b₁ : (Fin n → Fin d) → ℂ),
      0 ≤ (∑ x : PartyWords d d n, ∑ y : PartyWords d d n,
        star (testVector a₀ a₁ b₀ b₁ x) *
          (∏ i : Fin n, R (x.1 i, y.2 i) (y.1 i, x.2 i)) *
          testVector a₀ a₁ b₀ b₁ y).re

theorem statement_of_wernerEight_allCopies (hall : AllCopiesNonnegative (werner 8 23 3 1448)) :
    InfoTheory.Problems.NptBoundEntanglement.Statement := by
  obtain ⟨hpsd, htr, hnpt⟩ := wernerEight_density_npt
  exact statement_of_party_major (by decide) (by decide) _ hpsd htr hnpt hall

theorem statement_of_wernerThree_allCopies
    (hall : AllCopiesNonnegative (werner 3 1579 543 12582)) :
    InfoTheory.Problems.NptBoundEntanglement.Statement := by
  obtain ⟨hpsd, htr, hnpt⟩ := wernerThree_density_npt
  exact statement_of_party_major (by decide) (by decide) _ hpsd htr hnpt hall

end InfoTheory.Attempts.NptBoundEntanglement

#print axioms InfoTheory.Attempts.NptBoundEntanglement.statement_of_wernerEight_allCopies
#print axioms InfoTheory.Attempts.NptBoundEntanglement.statement_of_wernerThree_allCopies
