import InfoTheory.PaperProofs.CantorMmseMidpointSupport.GaussianRiskSymmetry

open MeasureTheory Set
open scoped BigOperators

namespace InfoTheory.PaperProofs.CantorMmseMidpoint

noncomputable section

/-- The two independent fair-digit blocks in the paper's finite approximation. -/
abbrev CantorDigitBlocks (m r : ℕ) := (Fin m → Bool) × (Fin r → Bool)

private def digitValue (b : Bool) : ℝ := if b then 1 else 0

/-- The atom X_{m,r} with the finite fractional block centered by M^(-r)/2. -/
def finiteCantorAtom (M m r : ℕ) (b : CantorDigitBlocks m r) : ℝ :=
  (∑ j : Fin m, ((M : ℝ)-1) * digitValue (b.1 j) * (M : ℝ)^j.val) +
  (∑ i : Fin r, ((M : ℝ)-1) * digitValue (b.2 i) / (M : ℝ)^(i.val+1)) +
  ((M : ℝ)^r)⁻¹ / 2

/-- Each finite digit pair has the same probability 2^(-(m+r)). -/
def finiteCantorMass (m r : ℕ) (_ : CantorDigitBlocks m r) : ℝ :=
  ((2 : ℝ)^(m+r))⁻¹

def finiteCantorLaw (M m r : ℕ) : Measure ℝ :=
  finiteAtomicLaw (finiteCantorAtom M m r) (finiteCantorMass m r)

theorem finiteCantorMass_pos (m r : ℕ) (b : CantorDigitBlocks m r) :
    0 < finiteCantorMass m r b := by unfold finiteCantorMass; positivity

theorem finiteCantorMass_sum (m r : ℕ) : ∑ b, finiteCantorMass m r b = 1 := by
  simp only [finiteCantorMass, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  exact mul_inv_cancel₀ (by positivity)

private def flipDigits (m r : ℕ) : CantorDigitBlocks m r ≃ CantorDigitBlocks m r where
  toFun b := (fun i => !b.1 i, fun i => !b.2 i)
  invFun b := (fun i => !b.1 i, fun i => !b.2 i)
  left_inv b := Prod.ext (funext fun i => Bool.not_not (b.1 i)) (funext fun i => Bool.not_not (b.2 i))
  right_inv b := Prod.ext (funext fun i => Bool.not_not (b.1 i)) (funext fun i => Bool.not_not (b.2 i))

private theorem digitValue_flip_add (b : Bool) : digitValue (!b) + digitValue b = 1 := by
  cases b <;> norm_num [digitValue]

private theorem sum_coarse_digits (q : ℝ) (m : ℕ) :
    (∑ i : Fin m, (q-1)*q^i.val) = q^m-1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (q-1)*q^i), ← Finset.mul_sum, mul_comm]
  exact geom_sum_mul q m

private theorem sum_fine_digits (q : ℝ) (hq : q ≠ 0) (r : ℕ) :
    (∑ i : Fin r, (q-1)/q^(i.val+1)) = 1-(q^r)⁻¹ := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (q-1)/q^(i+1))]
  have h (i : ℕ) : (q-1)/q^(i+1) = (q⁻¹)^i * (1-q⁻¹) := by
    rw [pow_succ, inv_pow]
    field_simp
  simp_rw [h]
  rw [← Finset.sum_mul, geom_sum_mul_neg, inv_pow]

/-- Flipping all fair digits reflects the atom around its exact center M^m/2. -/
theorem finiteCantorAtom_reflect (M m r : ℕ) (hM : 1 ≤ M) :
    ∃ e : CantorDigitBlocks m r ≃ CantorDigitBlocks m r,
      (∀ b, finiteCantorAtom M m r (e b) = (M : ℝ)^m - finiteCantorAtom M m r b) ∧
      (∀ b, finiteCantorMass m r (e b) = finiteCantorMass m r b) := by
  have hM₁ : (1 : ℝ) ≤ M := by exact_mod_cast hM
  refine ⟨flipDigits m r, ?_, fun _ => rfl⟩
  intro b
  unfold finiteCantorAtom
  change (∑ j : Fin m, ((M : ℝ)-1) * digitValue (!b.1 j) * (M : ℝ)^j.val) +
    (∑ i : Fin r, ((M : ℝ)-1) * digitValue (!b.2 i) / (M : ℝ)^(i.val+1)) +
    ((M : ℝ)^r)⁻¹ / 2 = _
  have hc : (∑ j : Fin m, ((M : ℝ)-1) * digitValue (!b.1 j) * (M : ℝ)^j.val) +
      (∑ j : Fin m, ((M : ℝ)-1) * digitValue (b.1 j) * (M : ℝ)^j.val) = (M : ℝ)^m-1 := by
    rw [← Finset.sum_add_distrib, ← sum_coarse_digits]
    apply Finset.sum_congr rfl
    intro j _
    linear_combination ((M : ℝ)-1) * (M : ℝ)^j.val * digitValue_flip_add (b.1 j)
  have hf : (∑ i : Fin r, ((M : ℝ)-1) * digitValue (!b.2 i) / (M : ℝ)^(i.val+1)) +
      (∑ i : Fin r, ((M : ℝ)-1) * digitValue (b.2 i) / (M : ℝ)^(i.val+1)) =
      1-((M : ℝ)^r)⁻¹ := by
    rw [← Finset.sum_add_distrib, ← sum_fine_digits (M : ℝ) (by linarith)]
    apply Finset.sum_congr rfl
    intro i _
    linear_combination (((M : ℝ)-1) / (M : ℝ)^(i.val+1)) * digitValue_flip_add (b.2 i)
  linarith only [hc,hf]

private theorem finiteCantorAtom_nonneg (M m r : ℕ) (hM : 1 ≤ M) (b : CantorDigitBlocks m r) :
    0 ≤ finiteCantorAtom M m r b := by
  have hM₁ : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hd (b : Bool) : 0 ≤ digitValue b := by cases b <;> norm_num [digitValue]
  unfold finiteCantorAtom
  have hpart₁ : 0 ≤ ∑ j : Fin m, ((M : ℝ)-1) * digitValue (b.1 j) * (M : ℝ)^j.val :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hM₁) (hd _)) (by positivity)
  have hpart₂ : 0 ≤ ∑ i : Fin r, ((M : ℝ)-1) * digitValue (b.2 i) / (M : ℝ)^(i.val+1) :=
    Finset.sum_nonneg fun i _ =>
      div_nonneg (mul_nonneg (sub_nonneg.mpr hM₁) (hd _)) (by positivity)
  exact add_nonneg (add_nonneg hpart₁ hpart₂) (by positivity)

/-- The finite approximation is supported on the required interval. -/
theorem finiteCantorAtom_mem_Icc (M m r : ℕ) (hM : 1 ≤ M) (b : CantorDigitBlocks m r) :
    finiteCantorAtom M m r b ∈ Icc 0 ((M : ℝ)^m) := by
  obtain ⟨e, he, _⟩ := finiteCantorAtom_reflect M m r hM
  have h := finiteCantorAtom_nonneg M m r hM (e b)
  rw [he] at h
  exact ⟨finiteCantorAtom_nonneg M m r hM b, sub_nonneg.mp h⟩

/-- The paper's centered finite law has the exact doubled left risk integral. -/
theorem mmse_finiteCantorLaw_eq_twice_Iic (M m r : ℕ) (hM : 1 ≤ M) (γ : ℝ) :
    mmse (finiteCantorLaw M m r) γ =
      ENNReal.ofReal (2 * ∫ y in Iic (√γ * (M : ℝ)^m / 2),
        finiteMMSEIntegrand (finiteCantorAtom M m r)
          (finiteGaussianWeights (finiteCantorMass m r)) (√γ) y) := by
  obtain ⟨e, he, hw⟩ := finiteCantorAtom_reflect M m r hM
  exact mmse_finiteAtomicLaw_eq_twice_Iic _ _ (finiteCantorMass_pos m r) e _ γ he hw

/-- The lower and upper quadrature enclosures, including the infinite
observation tail, for the actual scaled MMSE of the finite Cantor law. -/
theorem finiteCantorLaw_midpoint_enclosure (M m r : ℕ) (hM : 1 ≤ M)
    (γ : ℝ) (hγ : 0 ≤ γ) {h : ℝ} (hh : 0 < h) (K : ℕ) :
    let A := (M : ℝ)^m
    let c := √γ * A / 2
    let f := finiteMMSEIntegrand (finiteCantorAtom M m r)
      (finiteGaussianWeights (finiteCantorMass m r)) (√γ)
    let C (k : ℕ) := (deriv (deriv f)) '' Icc (c - (k + 1 : ℝ) * h) (c - (k : ℝ) * h)
    let L := (K : ℝ) * h - c
    let risk := γ * (mmse (finiteCantorLaw M m r) γ).toReal
    2 * γ * (∑ k ∈ Finset.range K,
      max 0 (h * f (c - (k + 1/2 : ℝ) * h) + h^3/24 * sInf (C k))) ≤ risk ∧
    (0 ≤ L → risk ≤ 2 * γ * ((∑ k ∈ Finset.range K,
      (h * f (c - (k + 1/2 : ℝ) * h) + h^3/24 * sSup (C k))) +
      A^2/4 * Real.exp (-L^2/2))) := by
  dsimp only
  let A := (M : ℝ)^m
  let a := finiteCantorAtom M m r
  let p := finiteCantorMass m r
  let s := √γ
  let c := s*A/2
  let f := finiteMMSEIntegrand a (finiteGaussianWeights p) s
  let d := c - (K : ℝ)*h
  have hnon (y : ℝ) : 0 ≤ f y :=
    finiteMMSEIntegrand_nonneg _ _ (finiteGaussianWeights_pos p (finiteCantorMass_pos m r)) _ _
  have hfi : Integrable f := finiteMMSEIntegrand_integrable a p (finiteCantorMass_pos m r) s
  have hdc : d ≤ c := sub_le_self _ (mul_nonneg (by positivity) hh.le)
  have hsets : Iic d ∪ Ioc d c = Iic c := by
    ext y
    simp only [mem_union, mem_Iic, mem_Ioc]
    constructor
    · rintro (hd | hy)
      · exact hd.trans hdc
      · exact hy.2
    · intro hy
      exact (le_or_gt y d).imp id (fun hd => ⟨hd,hy⟩)
  have hdis : Disjoint (Iic d) (Ioc d c) := by
    exact Set.disjoint_left.mpr fun _ hy hz => (not_lt_of_ge hy) hz.1
  have hsplit := setIntegral_union (f := f) hdis measurableSet_Ioc hfi.integrableOn hfi.integrableOn
  rw [hsets, ← intervalIntegral.integral_of_le hdc] at hsplit
  have hpos : 0 ≤ ∫ y in Iic c, f y := setIntegral_nonneg measurableSet_Iic fun y _ => hnon y
  have hpos' : 0 ≤ ∫ y in Iic d, f y := setIntegral_nonneg measurableSet_Iic fun y _ => hnon y
  have hrisk : γ * (mmse (finiteCantorLaw M m r) γ).toReal =
      2*γ*((∫ y in Iic d, f y) + ∫ y in d..c, f y) := by
    rw [mmse_finiteCantorLaw_eq_twice_Iic M m r hM, ENNReal.toReal_ofReal (by positivity)]
    change γ*(2 * ∫ y in Iic c, f y) = _
    rw [hsplit]
    ring
  obtain ⟨hlo,hhi⟩ := finiteMMSEIntegrand_composite_extrema a (finiteGaussianWeights p)
    (finiteGaussianWeights_pos p (finiteCantorMass_pos m r)) s c hh K
  dsimp only at hlo hhi
  rw [hrisk]
  constructor
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact hlo.trans (le_add_of_nonneg_left hpos')
  · intro hL
    have hd : d = -((K : ℝ)*h-c) := by unfold d; ring
    have ht := finiteMMSEIntegrand_Iic_le_gaussian_tail a p (finiteCantorMass_pos m r)
      (finiteCantorMass_sum m r) A s ((K : ℝ)*h-c) (Real.sqrt_nonneg _) hL
      (fun i => (finiteCantorAtom_mem_Icc M m r hM i).1)
      (fun i => (finiteCantorAtom_mem_Icc M m r hM i).2)
    rw [← hd] at ht
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hhalf : Real.exp (-((K : ℝ)*h-c)^2/2)/2 ≤ Real.exp (-((K : ℝ)*h-c)^2/2) := by
      linarith only [Real.exp_pos (-((K : ℝ)*h-c)^2/2)]
    have ht' := ht.trans (mul_le_mul_of_nonneg_left hhalf (by positivity))
    exact (add_le_add ht' hhi).trans_eq (add_comm _ _)

end

end InfoTheory.PaperProofs.CantorMmseMidpoint
