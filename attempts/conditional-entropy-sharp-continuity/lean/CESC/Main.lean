import CESC.Bipartite

/-!
# CESC.Main: the one-sided sharp bound for positive definite states, assuming DPI

This is the core of the proof of Theorem 1.1 of arXiv:2607.24687v2, for faithful states:
for `d = d_A ≥ 2`, `0 < δ ≤ 1 - 1/d²`, `½‖ρ - σ‖₁ ≤ δ`,

  `S(A|B)_ρ - S(A|B)_σ ≤ δ log(d² - 1) + h(δ)`     (natural logarithms).

The only ingredient that is **not** proved here is the data-processing inequality for the
Umegaki relative entropy under the partial trace `Tr_A` (Lindblad 1975, Uhlmann 1977),
which enters as the hypothesis `DPIPartialTrace α β`.

Proof (paper's notation): `σ̂ = (d·1⊗σ_B - σ)/(d²-1)`, `τ = (1-δ)σ + δσ̂ = aσ + b(1⊗σ_B)` with
`a = 1 - d²δ/(d²-1) ≥ 0`, `b = dδ/(d²-1) > 0`; pinching gives
`b(1⊗σ_B) ≤ τ ≤ d(1-δ)(1⊗σ_B)` and `(1-δ)σ ≤ τ`; operator monotonicity of `log`
(`CFC.log_le_log`, Mathlib) turns these into bounds on `G = 1⊗log σ_B - log τ`; then
`S(A|B)_ρ - S(A|B)_σ = Tr[(ρ-σ)G] + D(σ‖τ) + D(ρ_B‖σ_B) - D(ρ‖τ)`, and each term is bounded.
-/

open scoped Matrix ComplexOrder MatrixOrder Kronecker

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CESC

open Matrix

/-! ### Operator monotonicity of `log` and `log (r X)` (from Mathlib's `CFC.log`) -/

section LogFacts

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.L2Operator in
/-- Operator monotonicity of the matrix logarithm (Mathlib: `CFC.log_le_log`). -/
lemma mlog_le_mlog {X Y : Matrix n n ℂ} (hX : X.PosDef) (hXY : X ≤ Y) : mlog X ≤ mlog Y :=
  CFC.log_le_log hXY hX.isStrictlyPositive

open scoped Matrix.Norms.L2Operator in
lemma mlog_smul {X : Matrix n n ℂ} (hX : X.PosDef) {r : ℝ} (hr : 0 < r) :
    mlog (r • X) = Real.log r • (1 : Matrix n n ℂ) + mlog X := by
  have := CFC.log_smul' X hr hX.isStrictlyPositive
  rw [Algebra.algebraMap_eq_smul_one] at this
  exact this

end LogFacts

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

variable (α β) in
/-- **Data-processing inequality** for the Umegaki relative entropy under the partial trace
over `A`, for positive definite density matrices (Lindblad 1975; Uhlmann 1977).
Not proved in this development: it is the one hypothesis of the conditional theorems. -/
def DPIPartialTrace : Prop :=
  ∀ ρ τ : Matrix (α × β) (α × β) ℂ, ρ.PosDef → τ.PosDef → ρ.trace = 1 → τ.trace = 1 →
    relEnt (ptA ρ) (ptA τ) ≤ relEnt ρ τ

/-- Natural-log binary entropy. -/
noncomputable def hNat (x : ℝ) : ℝ := -(x * Real.log x) - (1 - x) * Real.log (1 - x)

/-- Conditional entropy `S(A|B) = S(AB) - S(B)` (natural log). -/
noncomputable def condEnt (X : Matrix (α × β) (α × β) ℂ) : ℝ := ent X - ent (ptA X)

/-- **One-sided sharp bound, faithful states, assuming DPI.** -/
theorem main_ineq (hDPI : DPIPartialTrace α β) (hd : 2 ≤ Fintype.card α)
    {ρ σ : Matrix (α × β) (α × β) ℂ} (hρ : ρ.PosDef) (hσ : σ.PosDef)
    (hρ1 : ρ.trace = 1) (hσ1 : σ.trace = 1) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1 - 1 / (Fintype.card α : ℝ) ^ 2) (hT : tnorm (ρ - σ) / 2 ≤ δ) :
    condEnt ρ - condEnt σ ≤ δ * Real.log ((Fintype.card α : ℝ) ^ 2 - 1) + hNat δ := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  set D : ℝ := (Fintype.card α : ℝ) with hD
  have hD2 : (2 : ℝ) ≤ D := by rw [hD]; exact_mod_cast hd
  have hDpos : 0 < D := by linarith
  have hD21 : 0 < D ^ 2 - 1 := by nlinarith
  have hkey : D ^ 2 * δ ≤ D ^ 2 - 1 := by
    have h := mul_le_mul_of_nonneg_right hδ1 (le_of_lt (by positivity : (0 : ℝ) < D ^ 2))
    have : (1 - 1 / D ^ 2) * D ^ 2 = D ^ 2 - 1 := by field_simp
    linarith
  have hδlt1 : δ < 1 := by
    have : 0 < 1 / D ^ 2 := by positivity
    linarith
  -- the reference objects
  set σB := ptA σ with hσBdef
  have hσB : σB.PosDef := ptA_posDef hσ
  set L := lift α σB with hLdef
  have hL : L.PosDef := lift_posDef hσB
  have hpin : σ ≤ D • L := pinching hσ.posSemidef
  set a : ℝ := 1 - D ^ 2 * δ / (D ^ 2 - 1) with ha_def
  set b : ℝ := D * δ / (D ^ 2 - 1) with hb_def
  have ha : 0 ≤ a := by
    rw [ha_def, sub_nonneg, div_le_one hD21]; linarith
  have hb : 0 < b := div_pos (mul_pos hDpos hδ0) hD21
  have hab : a + b * D = 1 := by rw [ha_def, hb_def]; field_simp; ring
  have haD : a * D + b = D * (1 - δ) := by rw [ha_def, hb_def]; field_simp; ring
  have ha' : a = (1 - δ) - δ / (D ^ 2 - 1) := by rw [ha_def]; field_simp; ring
  have hb' : b = δ / (D ^ 2 - 1) * D := by rw [hb_def]; field_simp
  set τ := a • σ + b • L with hτdef
  -- Löwner bounds on τ
  have hτ_lower : b • L ≤ τ := by
    rw [Matrix.le_iff, hτdef, add_sub_cancel_right]
    exact hσ.posSemidef.smul ha
  have hτ_upper : τ ≤ (D * (1 - δ)) • L := by
    rw [Matrix.le_iff]
    have : (D * (1 - δ)) • L - τ = a • (D • L - σ) := by
      rw [hτdef, ← haD, add_smul, mul_smul, smul_sub]; abel
    rw [this]
    exact (Matrix.le_iff.mp hpin).smul ha
  have hτ_σ : (1 - δ) • σ ≤ τ := by
    rw [Matrix.le_iff]
    have : τ - (1 - δ) • σ = (δ / (D ^ 2 - 1)) • (D • L - σ) := by
      rw [hτdef, ha', hb', sub_smul, mul_smul, smul_sub]; abel
    rw [this]
    exact (Matrix.le_iff.mp hpin).smul (div_nonneg hδ0.le hD21.le)
  have hτ : τ.PosDef := Matrix.PosDef.posSemidef_add (hσ.posSemidef.smul ha) (hL.smul hb)
  have hτB : ptA τ = σB := by
    rw [hτdef, ptA_add, ptA_smul, ptA_smul, hLdef, ptA_lift, ← hD, smul_smul, ← add_smul,
      mul_comm b D]
    have : a + D * b = 1 := by linarith [hab]
    rw [this, one_smul]
  have hτ1 : τ.trace = 1 := by rw [← trace_ptA, hτB, hσBdef, trace_ptA, hσ1]
  -- logarithms
  have hlogL : mlog L = lift α (mlog σB) := mlog_lift hσB.isHermitian
  have hl1 : Real.log b • (1 : Matrix (α × β) (α × β) ℂ) + lift α (mlog σB) ≤ mlog τ := by
    rw [← hlogL, ← mlog_smul hL hb]
    exact mlog_le_mlog (hL.smul hb) hτ_lower
  have hD1δ : 0 < D * (1 - δ) := mul_pos hDpos (by linarith)
  have hl2 : mlog τ ≤ Real.log (D * (1 - δ)) • (1 : Matrix (α × β) (α × β) ℂ) +
      lift α (mlog σB) := by
    rw [← hlogL, ← mlog_smul hL hD1δ]
    exact mlog_le_mlog hτ hτ_upper
  have hl3 : Real.log (1 - δ) • (1 : Matrix (α × β) (α × β) ℂ) + mlog σ ≤ mlog τ := by
    rw [← mlog_smul hσ (by linarith : (0 : ℝ) < 1 - δ)]
    exact mlog_le_mlog (hσ.smul (by linarith : (0 : ℝ) < 1 - δ)) hτ_σ
  set G := lift α (mlog σB) - mlog τ with hGdef
  have hG2 : G ≤ (-Real.log b) • (1 : Matrix (α × β) (α × β) ℂ) := by
    rw [Matrix.le_iff]
    have : (-Real.log b) • (1 : Matrix (α × β) (α × β) ℂ) - G =
        mlog τ - (Real.log b • (1 : Matrix (α × β) (α × β) ℂ) + lift α (mlog σB)) := by
      rw [hGdef, neg_smul]; abel
    rw [this]; exact Matrix.le_iff.mp hl1
  have hG1 : (-Real.log (D * (1 - δ))) • (1 : Matrix (α × β) (α × β) ℂ) ≤ G := by
    rw [Matrix.le_iff]
    have : G - (-Real.log (D * (1 - δ))) • (1 : Matrix (α × β) (α × β) ℂ) =
        (Real.log (D * (1 - δ)) • (1 : Matrix (α × β) (α × β) ℂ) + lift α (mlog σB)) -
          mlog τ := by
      rw [hGdef, neg_smul]; abel
    rw [this]; exact Matrix.le_iff.mp hl2
  -- the expansion identity
  have hexp : condEnt ρ - condEnt σ =
      ((ρ - σ) * G).trace.re + relEnt σ τ + (relEnt (ptA ρ) (ptA τ) - relEnt ρ τ) := by
    rw [hτB]
    simp only [condEnt, ent, relEnt, hGdef, Matrix.mul_sub, Matrix.sub_mul, trace_sub,
      Complex.sub_re]
    rw [trace_mul_lift ρ, trace_mul_lift σ]
    ring
  -- the three bounds
  have hΔ : (ρ - σ).IsHermitian := hρ.isHermitian.sub hσ.isHermitian
  have hΔtr : (ρ - σ).trace = 0 := by rw [trace_sub, hρ1, hσ1, sub_self]
  have hJ := re_trace_mul_le hΔ hΔtr hG1 hG2
  have hble : b ≤ D * (1 - δ) := by
    rw [hb_def, div_le_iff₀ hD21]; nlinarith
  have hgap : 0 ≤ -Real.log b - -Real.log (D * (1 - δ)) := by
    have := Real.log_le_log hb hble; linarith
  have hJ' : ((ρ - σ) * G).trace.re ≤ δ * (-Real.log b - -Real.log (D * (1 - δ))) :=
    hJ.trans (mul_le_mul_of_nonneg_right hT hgap)
  have hrel : relEnt σ τ ≤ -Real.log (1 - δ) := by
    have h : mlog σ - mlog τ ≤ (-Real.log (1 - δ)) • (1 : Matrix (α × β) (α × β) ℂ) := by
      rw [Matrix.le_iff]
      have : (-Real.log (1 - δ)) • (1 : Matrix (α × β) (α × β) ℂ) - (mlog σ - mlog τ) =
          mlog τ - (Real.log (1 - δ) • (1 : Matrix (α × β) (α × β) ℂ) + mlog σ) := by
        rw [neg_smul]; abel
      rw [this]; exact Matrix.le_iff.mp hl3
    have := re_trace_mul_mono hσ.posSemidef h
    rw [re_trace_mul_smul_one, hσ1, Complex.one_re, mul_one] at this
    exact this
  have hdpi : relEnt (ptA ρ) (ptA τ) - relEnt ρ τ ≤ 0 :=
    sub_nonpos.mpr (hDPI ρ τ hρ hτ hρ1 hτ1)
  -- scalar algebra
  have hlogb : Real.log b = Real.log D + Real.log δ - Real.log (D ^ 2 - 1) := by
    rw [hb_def, Real.log_div (mul_pos hDpos hδ0).ne' hD21.ne',
      Real.log_mul hDpos.ne' hδ0.ne']
  have hlogD1 : Real.log (D * (1 - δ)) = Real.log D + Real.log (1 - δ) :=
    Real.log_mul hDpos.ne' (by linarith)
  rw [hexp]
  have hfinal : δ * (-Real.log b - -Real.log (D * (1 - δ))) + -Real.log (1 - δ) =
      δ * Real.log (D ^ 2 - 1) + hNat δ := by
    rw [hlogb, hlogD1, hNat]; ring
  linarith

end CESC
