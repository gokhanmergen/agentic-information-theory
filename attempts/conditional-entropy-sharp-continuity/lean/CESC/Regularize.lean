import CESC.Main

/-!
# CESC.Regularize: from faithful to arbitrary states

Paper, proof of Thm 1.1, step "regularisation": mix both states with the maximally mixed
state, `X_s = (1-s) X + (s/N)·1`. Then `X_s > 0`, `Tr X_s = 1`,
`½‖ρ_s - σ_s‖₁ = (1-s)·½‖ρ - σ‖₁ ≤ δ`, and `S(A|B)_{X_s} → S(A|B)_X` as `s → 0⁺`
(eigenvalues of `X_s` are `(1-s)λᵢ + s/N`, and `x log x` is continuous).

`main_ineq_psd`: the one-sided bound of `main_ineq` for arbitrary density matrices
(still assuming DPI for faithful states).
-/

open scoped Matrix ComplexOrder MatrixOrder Kronecker Topology

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CESC

open Matrix Filter

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma tnorm_nonneg {X : Matrix n n ℂ} (hX : X.IsHermitian) : 0 ≤ tnorm X := by
  rw [tnorm_eq_sum hX]; exact Finset.sum_nonneg fun i _ => abs_nonneg _

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- One-sided sharp bound for arbitrary density matrices, assuming DPI (for faithful states). -/
theorem main_ineq_psd (hDPI : DPIPartialTrace α β) (hd : 2 ≤ Fintype.card α)
    {ρ σ : Matrix (α × β) (α × β) ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hρ1 : ρ.trace = 1) (hσ1 : σ.trace = 1) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1 - 1 / (Fintype.card α : ℝ) ^ 2) (hT : tnorm (ρ - σ) / 2 ≤ δ) :
    condEnt ρ - condEnt σ ≤ δ * Real.log ((Fintype.card α : ℝ) ^ 2 - 1) + hNat δ := by
  set N : ℝ := (Fintype.card (α × β) : ℝ) with hNdef
  have hcard : Fintype.card (α × β) ≠ 0 := by
    intro h
    have : IsEmpty (α × β) := Fintype.card_eq_zero_iff.mp h
    have h0 : ρ.trace = 0 := by simp [Matrix.trace]
    rw [h0] at hρ1; exact zero_ne_one hρ1
  have hN : 0 < N := by rw [hNdef]; exact_mod_cast Nat.pos_of_ne_zero hcard
  set reg : ℝ → Matrix (α × β) (α × β) ℂ → Matrix (α × β) (α × β) ℂ :=
    fun s X => (1 - s) • X + ((1 / N) * s) • (1 : Matrix (α × β) (α × β) ℂ) with hreg
  have hreg_pd : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ X : Matrix (α × β) (α × β) ℂ, X.PosSemidef →
      (reg s X).PosDef := by
    intro s hs X hX
    exact Matrix.PosDef.posSemidef_add (hX.smul (by linarith [hs.2]))
      (PosDef.one.smul (mul_pos (one_div_pos.mpr hN) hs.1))
  have hreg_tr : ∀ s : ℝ, ∀ X : Matrix (α × β) (α × β) ℂ, X.trace = 1 → (reg s X).trace = 1 := by
    intro s X hX1
    simp only [hreg]
    rw [trace_add, trace_smul, trace_smul, hX1, trace_one]
    have hNc : ((Fintype.card (α × β) : ℕ) : ℂ) = (N : ℂ) := by rw [hNdef]; push_cast; rfl
    rw [hNc]
    have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    simp only [Complex.real_smul, smul_eq_mul, mul_one]
    push_cast
    field_simp
    ring
  have hreg_sub : ∀ s : ℝ, reg s ρ - reg s σ = (1 - s) • (ρ - σ) := by
    intro s; simp only [hreg, smul_sub]; abel
  have hreg_ptA : ∀ s : ℝ, ∀ X : Matrix (α × β) (α × β) ℂ,
      ptA (reg s X) = (1 - s) • ptA X +
        ((Fintype.card α / N) * s) • (1 : Matrix β β ℂ) := by
    intro s X
    simp only [hreg]
    rw [ptA_add, ptA_smul, ptA_smul, ptA_one, smul_smul]
    congr 2
    ring
  have hlim : ∀ X : Matrix (α × β) (α × β) ℂ, X.IsHermitian →
      Tendsto (fun s => condEnt (reg s X)) (𝓝 0) (𝓝 (condEnt X)) := by
    intro X hX
    simp only [condEnt, hreg_ptA]
    exact (tendsto_ent_affine hX (1 / N)).sub
      (tendsto_ent_affine (ptA_isHermitian hX) (Fintype.card α / N))
  have hΔ : (ρ - σ).IsHermitian := hρ.isHermitian.sub hσ.isHermitian
  have hbound : ∀ s ∈ Set.Ioo (0 : ℝ) 1, condEnt (reg s ρ) - condEnt (reg s σ) ≤
      δ * Real.log ((Fintype.card α : ℝ) ^ 2 - 1) + hNat δ := by
    intro s hs
    refine main_ineq hDPI hd (hreg_pd s hs ρ hρ) (hreg_pd s hs σ hσ) (hreg_tr s ρ hρ1)
      (hreg_tr s σ hσ1) hδ0 hδ1 ?_
    rw [hreg_sub, tnorm_smul (by linarith [hs.2]) hΔ]
    have h0 := tnorm_nonneg hΔ
    nlinarith [hs.1, hs.2]
  have hlim2 : Tendsto (fun s => condEnt (reg s ρ) - condEnt (reg s σ)) (𝓝[>] 0)
      (𝓝 (condEnt ρ - condEnt σ)) :=
    ((hlim ρ hρ.isHermitian).sub (hlim σ hσ.isHermitian)).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto hlim2 (by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs using hbound s hs)

end CESC
