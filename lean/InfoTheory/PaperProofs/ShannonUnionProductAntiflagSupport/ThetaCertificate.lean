import InfoTheory.PaperProofs.ShannonUnionProductAntiflagSupport.Capacity
import Mathlib.Analysis.Matrix.PosDef

/-! Passing a regular positive semidefinite certificate to the representation definition of theta. -/

namespace InfoTheory.PaperProofs.ShannonUnionProductAntiflag

open InfoTheory.Known Matrix
open scoped Matrix

private theorem constant_direction_bound {V : Type*} [Fintype V] [Nonempty V]
    (M : Matrix V V ℝ) (hM : M.PosSemidef) (ρ : ℝ) (hrow : ∀ x, ∑ y, M x y = ρ)
    (f : V → ℝ) :
    (ρ / Fintype.card V) * (∑ x, f x) ^ 2 ≤ f ⬝ᵥ (M *ᵥ f) := by
  let e : V → ℝ := fun _ => 1
  let N : ℝ := Fintype.card V
  let b := (∑ x, f x) / N
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hMe : M *ᵥ e = ρ • e := by
    ext x
    simpa [Matrix.mulVec, dotProduct, e] using hrow x
  have hfe : f ⬝ᵥ e = ∑ x, f x := by simp [dotProduct, e]
  have hef : e ⬝ᵥ f = ∑ x, f x := by simp [dotProduct, e]
  have hee : e ⬝ᵥ e = N := by simp [dotProduct, e, N]
  have hsym : Mᵀ = M := Matrix.isHermitian_iff_isSymm.mp hM.1
  have heMf : e ⬝ᵥ (M *ᵥ f) = ρ * ∑ x, f x := by
    calc
      _ = e ⬝ᵥ (Mᵀ *ᵥ f) := by rw [hsym]
      _ = f ⬝ᵥ (M *ᵥ e) := dotProduct_transpose_mulVec M e f
      _ = _ := by rw [hMe, dotProduct_smul, hfe, smul_eq_mul]
  have h := hM.dotProduct_mulVec_nonneg (f - b • e)
  simp only [star_trivial, mulVec_sub, mulVec_smul, hMe, sub_dotProduct, dotProduct_sub,
    dotProduct_smul, smul_dotProduct, hfe, hee, heMf, smul_eq_mul] at h
  have heq : (f ⬝ᵥ (M *ᵥ f)) - b * (ρ * ∑ x, f x) -
      b * (ρ * ((∑ x, f x) - b * N)) =
      (f ⬝ᵥ (M *ᵥ f)) - (ρ / N) * (∑ x, f x) ^ 2 := by
    dsimp only [b]
    field_simp
    ring
  exact sub_nonneg.mp (heq ▸ h)

/-- A PSD matrix with unit diagonal, zero entries on graph edges and constant row sum
certifies that row sum as a lower bound on the representation theta. -/
theorem theta_ge_of_regular_psd {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (M : Matrix V V ℝ) (hM : M.PosSemidef)
    (hdiag : ∀ x, M x x = 1) (hzero : ∀ x y, G.Adj x y → M x y = 0)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hrow : ∀ x, ∑ y, M x y = ρ) :
    ρ ≤ lovaszTheta G := by
  classical
  apply le_csInf (lovaszTheta_set_nonempty G)
  rintro t ⟨d, u, c, hu, hcn, ht⟩
  let h (x : V) := ∑ i, c i * u x i
  let f (i : Fin d) (x : V) := u x i / h x
  let N : ℝ := Fintype.card V
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hn (x : V) : h x ≠ 0 := (ht x).1
  have ht' (x : V) : 1 / h x ^ 2 ≤ t := (ht x).2
  have hc (x : V) : ∑ i, c i * f i x = 1 := by
    simp only [f, mul_div_assoc', ← Finset.sum_div]
    exact div_self (hn x)
  have hsum : (∑ i, c i * (∑ x, f i x)) = N := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [hc, N]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c (fun i => ∑ x, f i x)
  rw [hsum, hcn, one_mul] at hCS
  have hd (x y : V) :
      (∑ i, f i x * (M x y * f i y)) = if x = y then 1 / h x ^ 2 else 0 := by
    have he (i : Fin d) : f i x * (M x y * f i y) =
        (M x y / (h x * h y)) * (u x i * u y i) := by
      simp only [f, div_eq_mul_inv, _root_.mul_inv_rev]
      ring
    simp_rw [he, ← Finset.mul_sum]
    by_cases hxy : x = y
    · subst y
      rw [ite_eq_left rfl, hdiag, ← pow_two]
      simp only [← sq, hu.1 x, mul_one]
    · rw [ite_eq_right hxy]
      by_cases ha : G.Adj x y
      · simp [hzero _ _ ha]
      · simp [hu.2 _ _ hxy ha]
  have htotal : (∑ i, (f i) ⬝ᵥ (M *ᵥ f i)) = ∑ x, 1 / h x ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    simp only [Finset.sum_comm (s := (Finset.univ : Finset (Fin d))), hd, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  have hquad := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    constant_direction_bound M hM ρ hrow (f i)
  rw [← Finset.mul_sum, htotal] at hquad
  have hupper : ∑ x, 1 / h x ^ 2 ≤ N * t := by
    simpa [N, nsmul_eq_mul] using (Finset.sum_le_sum (s := Finset.univ) fun x _ => ht' x)
  have hlower := (mul_le_mul_of_nonneg_left hCS (div_nonneg hρ hN.le)).trans (hquad.trans hupper)
  apply le_of_mul_le_mul_left _ hN
  convert hlower using 1
  field_simp

/-- Cohomomorphisms (maps preserving distinct non-edges) are monotone for Lovász theta. -/
theorem theta_mono_nonadj {V W : Type*} [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (hf : ∀ u v, u ≠ v → ¬ G.Adj u v → f u ≠ f v ∧ ¬ H.Adj (f u) (f v)) :
    lovaszTheta G ≤ lovaszTheta H := by
  apply csInf_le_csInf (lovaszTheta_set_bddBelow G) (lovaszTheta_set_nonempty H)
  rintro t ⟨d, u, c, hu, hcn, ht⟩
  refine ⟨d, fun v => u (f v), c, ⟨fun v => hu.1 (f v), ?_⟩, hcn, fun v => ht (f v)⟩
  intro v w hne hna
  exact hu.2 (f v) (f w) (hf v w hne hna).1 (hf v w hne hna).2

end InfoTheory.PaperProofs.ShannonUnionProductAntiflag
