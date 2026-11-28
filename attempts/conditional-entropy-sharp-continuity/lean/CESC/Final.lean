import CESC.Regularize
import InfoTheory.Problems.ConditionalEntropySharpContinuity

/-!
# CESC.Final: the frozen `Statement`, conditional on the data-processing inequality

`statement_of_dpi`: if the data-processing inequality for the Umegaki relative entropy under
`Tr_A` holds for faithful density matrices on `ℂ^{d_A} ⊗ ℂ^{d_B}` (for all `d_A, d_B`), then
`InfoTheory.Problems.ConditionalEntropySharpContinuity.Statement` holds.

This file links Core's definitions (`vonNeumannEntropy`, `matEntropy`, `partialTraceA`,
`traceDistance`, `binaryEntropy`, `log2`, all base 2, on `Fin (dA * dB)` with the index
convention `a·dB + b`) to the natural-log CFC quantities on `Fin dA × Fin dB` used in
`CESC.Main`, via `finProdFinEquiv` (which sends `(a, b)` to `b + dB·a`).
-/

open scoped Matrix ComplexOrder MatrixOrder Kronecker

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CESC

open Matrix InfoTheory

/-! ### Reindexing invariance -/

section Reindex

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

lemma trace_submatrix_equiv (e : m ≃ n) (M : Matrix n n ℂ) :
    (M.submatrix e e).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp e (fun j => M j j)

lemma continuous_submatrix (e : m ≃ n) :
    Continuous (fun M : Matrix n n ℂ => M.submatrix e e) :=
  continuous_matrix fun i j => continuous_id.matrix_elem (e i) (e j)

lemma cfc_submatrix (e : m ≃ n) {M : Matrix n n ℂ} (hM : M.IsHermitian) (f : ℝ → ℝ) :
    cfc f (M.submatrix e e) = (cfc f M).submatrix e e := by
  have hre : ∀ X : Matrix n n ℂ, (reindexStarAlgEquiv ℂ ℂ e.symm) X = X.submatrix e e := by
    intro X; simp [coe_reindexStarAlgEquiv, reindex_apply]
  have hcont : Continuous (reindexStarAlgEquiv ℂ ℂ e.symm) := by
    have : ⇑(reindexStarAlgEquiv ℂ ℂ e.symm) = fun X : Matrix n n ℂ => X.submatrix e e :=
      funext hre
    rw [this]; exact continuous_submatrix e
  have hsa : IsSelfAdjoint ((reindexStarAlgEquiv ℂ ℂ e.symm) M) := by
    rw [hre]; exact (hM.submatrix e : (M.submatrix e e).IsHermitian)
  have h := StarAlgHomClass.map_cfc (S := ℂ) (reindexStarAlgEquiv ℂ ℂ e.symm) f M
    (contOn f M) hcont hM.isSelfAdjoint hsa
  rw [hre, hre] at h
  exact h.symm

lemma ent_submatrix (e : m ≃ n) {M : Matrix n n ℂ} (hM : M.IsHermitian) :
    ent (M.submatrix e e) = ent M := by
  rw [ent, ent, mlog, mlog, cfc_submatrix e hM, submatrix_mul_equiv, trace_submatrix_equiv]

lemma tnorm_submatrix (e : m ≃ n) {M : Matrix n n ℂ} (hM : M.IsHermitian) :
    tnorm (M.submatrix e e) = tnorm M := by
  rw [tnorm, tnorm, cfc_submatrix e hM, trace_submatrix_equiv]

end Reindex

/-! ### Core's base-2 quantities in terms of `ent`, `tnorm`, `hNat` -/

lemma negPLogP_eq {p : ℝ} (hp : 0 ≤ p) : negPLogP p = -(p * Real.log p) / Real.log 2 := by
  unfold negPLogP log2
  split_ifs with h
  · have : p = 0 := le_antisymm h hp
    subst this; simp
  · ring

lemma sum_negPLogP_eq {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.PosSemidef) :
    ∑ i, negPLogP (hM.isHermitian.eigenvalues i) = ent M / Real.log 2 := by
  rw [ent_eq_sum hM.isHermitian,
    Finset.sum_congr rfl (fun i _ => negPLogP_eq (hM.eigenvalues_nonneg i)),
    ← Finset.sum_div, Finset.sum_neg_distrib]

lemma vonNeumannEntropy_eq_ent {d : ℕ} (ρ : DensityMatrix d) :
    vonNeumannEntropy ρ = ent ρ.mat / Real.log 2 :=
  sum_negPLogP_eq ρ.posSemidef

lemma matEntropy_eq_ent {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.PosSemidef) :
    matEntropy M = ent M / Real.log 2 := by
  unfold matEntropy
  rw [dite_eq_left hM.isHermitian]
  exact sum_negPLogP_eq hM

lemma traceDistance_eq_tnorm {d : ℕ} (ρ σ : DensityMatrix d) :
    traceDistance ρ σ = tnorm (ρ.mat - σ.mat) / 2 := by
  have h : (ρ.mat - σ.mat).IsHermitian := ρ.posSemidef.isHermitian.sub σ.posSemidef.isHermitian
  unfold traceDistance
  rw [dite_eq_left h, tnorm_eq_sum h]
  ring

lemma binaryEntropy_eq_hNat {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    binaryEntropy x = hNat x / Real.log 2 := by
  unfold binaryEntropy hNat
  rw [negPLogP_eq h0, negPLogP_eq (by linarith)]
  ring

/-! ### Core's `Fin (dA * dB)` indexing versus `Fin dA × Fin dB` -/

/-- `(a, b) ↦ b + dB·a`, i.e. Core's `a·dB + b`. -/
def prodEquiv (dA dB : ℕ) : Fin dA × Fin dB ≃ Fin (dA * dB) := finProdFinEquiv

lemma partialTraceA_eq_ptA {dA dB : ℕ} (M : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ) :
    @partialTraceA dA dB M = ptA (M.submatrix (prodEquiv dA dB) (prodEquiv dA dB)) := by
  ext b b'
  simp only [partialTraceA, Matrix.of_apply, ptA_apply, Matrix.submatrix_apply, prodEquiv]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1 <;> ext <;> simp [finProdFinEquiv_apply_val] <;> ring

/-! ### The conditional theorem -/

/-- **Sharp continuity of conditional entropy (BCKLZ Thm 1.1 with `δ = ε`), conditional on
the data-processing inequality for relative entropy under `Tr_A`.** -/
theorem statement_of_dpi (hDPI : ∀ dA dB : ℕ, DPIPartialTrace (Fin dA) (Fin dB)) :
    InfoTheory.Problems.ConditionalEntropySharpContinuity.Statement := by
  intro dA dB ρ σ hdA _hdB ε hε
  set e := prodEquiv dA dB with he
  set ρ' := ρ.mat.submatrix e e with hρ'
  set σ' := σ.mat.submatrix e e with hσ'
  have hρ'psd : ρ'.PosSemidef := ρ.posSemidef.submatrix e
  have hσ'psd : σ'.PosSemidef := σ.posSemidef.submatrix e
  have hρ'1 : ρ'.trace = 1 := by rw [hρ', trace_submatrix_equiv, ρ.trace_one]
  have hσ'1 : σ'.trace = 1 := by rw [hσ', trace_submatrix_equiv, σ.trace_one]
  have hSρ : vonNeumannEntropy ρ - matEntropy (@partialTraceA dA dB ρ.mat) =
      condEnt ρ' / Real.log 2 := by
    rw [vonNeumannEntropy_eq_ent, partialTraceA_eq_ptA, matEntropy_eq_ent (ptA_posSemidef hρ'psd),
      condEnt, ent_submatrix e ρ.posSemidef.isHermitian]
    ring
  have hSσ : vonNeumannEntropy σ - matEntropy (@partialTraceA dA dB σ.mat) =
      condEnt σ' / Real.log 2 := by
    rw [vonNeumannEntropy_eq_ent, partialTraceA_eq_ptA, matEntropy_eq_ent (ptA_posSemidef hσ'psd),
      condEnt, ent_submatrix e σ.posSemidef.isHermitian]
    ring
  have hΔ : (ρ.mat - σ.mat).IsHermitian := ρ.posSemidef.isHermitian.sub σ.posSemidef.isHermitian
  have hΔ' : (ρ' - σ').IsHermitian := hρ'psd.isHermitian.sub hσ'psd.isHermitian
  have hε_eq : ε = tnorm (ρ' - σ') / 2 := by
    show traceDistance ρ σ = _
    have hsub : ρ.mat.submatrix e e - σ.mat.submatrix e e = (ρ.mat - σ.mat).submatrix e e := by
      ext i j; simp
    rw [traceDistance_eq_tnorm, hρ', hσ', hsub, tnorm_submatrix e hΔ]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdA' : Fintype.card (Fin dA) = dA := Fintype.card_fin dA
  have hcast : ((dA * dA : ℕ) : ℝ) = (Fintype.card (Fin dA) : ℝ) ^ 2 := by
    rw [hdA']; push_cast; ring
  have hcast2 : ((dA * dA - 1 : ℕ) : ℝ) = (Fintype.card (Fin dA) : ℝ) ^ 2 - 1 := by
    rw [hdA', Nat.cast_sub (by nlinarith : 1 ≤ dA * dA)]; push_cast; ring
  have hε0 : 0 ≤ ε := by rw [hε_eq]; exact div_nonneg (tnorm_nonneg hΔ') zero_le_two
  rw [hSρ, hSσ, ← sub_div, abs_div, abs_of_pos hlog2]
  rcases eq_or_lt_of_le hε0 with h0 | hpos
  · -- `ε = 0`: then `ρ = σ`
    have hz : ρ' - σ' = 0 := eq_zero_of_tnorm_eq_zero hΔ' (by linarith [hε_eq])
    rw [sub_eq_zero.mp hz, sub_self, abs_zero, zero_div, ← h0, binaryEntropy_eq_hNat le_rfl zero_le_one]
    simp [hNat]
  · have hδ1 : ε ≤ 1 - 1 / (Fintype.card (Fin dA) : ℝ) ^ 2 := by rw [← hcast]; exact hε
    have hd : 2 ≤ Fintype.card (Fin dA) := by rw [hdA']; exact hdA
    have hεlt1 : ε < 1 := by
      have : 0 < 1 / (Fintype.card (Fin dA) : ℝ) ^ 2 := by
        have : (0 : ℝ) < Fintype.card (Fin dA) := by exact_mod_cast (by omega : 0 < Fintype.card (Fin dA))
        positivity
      linarith
    have h1 := main_ineq_psd (hDPI dA dB) hd hρ'psd hσ'psd hρ'1 hσ'1 hpos hδ1
      (le_of_eq hε_eq.symm)
    have h2 := main_ineq_psd (hDPI dA dB) hd hσ'psd hρ'psd hσ'1 hρ'1 hpos hδ1
      (by rw [← neg_sub, tnorm_neg hΔ']; exact le_of_eq hε_eq.symm)
    rw [div_le_iff₀ hlog2, binaryEntropy_eq_hNat hpos.le hεlt1.le, hcast2, log2]
    have hrhs : (ε * (Real.log ((Fintype.card (Fin dA) : ℝ) ^ 2 - 1) / Real.log 2) +
        hNat ε / Real.log 2) * Real.log 2 =
        ε * Real.log ((Fintype.card (Fin dA) : ℝ) ^ 2 - 1) + hNat ε := by
      field_simp
    rw [hrhs, abs_le]
    constructor <;> linarith

end CESC

/-! ### Axiom audit -/

#print axioms CESC.main_ineq
#print axioms CESC.main_ineq_psd
#print axioms CESC.statement_of_dpi
