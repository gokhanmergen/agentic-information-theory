import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.Matrix.Order
import InfoTheory.Problems.ConditionalEntropySharpContinuity

/-!
# Sharp continuity of quantum conditional entropy: a formal proof

`InfoTheory.Solutions.ConditionalEntropySharpContinuity.proof` proves
`InfoTheory.Problems.ConditionalEntropySharpContinuity.Statement`: for `d_A ≥ 2`, `d_B ≥ 1`
and density matrices `ρ, σ` on `ℂ^{d_A} ⊗ ℂ^{d_B}` with `ε = ½‖ρ - σ‖₁ ≤ 1 - 1/d_A²`,

  `|S(A|B)_ρ - S(A|B)_σ| ≤ ε log₂(d_A² - 1) + h(ε)`.

This formalizes the proof of Theorem 1.1 of M. Berta, P. Costa Rico, G. Kossmann, L. Lami,
J. A. Zeiss, *Sharp continuity of quantum conditional entropy*, arXiv:2607.24687v2 (2026).
It also proves the one external ingredient that proof uses: the data-processing inequality
for the Umegaki relative entropy under the partial trace.

Structure (each part was developed as a separate module in
`attempts/conditional-entropy-sharp-continuity/lean/CESC/`):

1. **Basic**: matrix log, entropy, relative entropy and trace norm via the CFC;
   `Tr f(X) = ∑ f(λᵢ)`; `Tr(AB) ≥ 0` for `A, B ≥ 0`; the Jordan-decomposition bound
   `Re Tr(ΔG) ≤ ½‖Δ‖₁ (c₂ - c₁)`; entropy along `(1-s)X + cs·1`.
2. **Bipartite**: partial trace `ptA`, `lift = 1 ⊗ ·`, `Tr(X(1⊗Y)) = Tr(ptA X · Y)`, positivity
   of `ptA`, the pinching inequality `X ≤ d_A (1 ⊗ ptA X)`, `log(1 ⊗ Y) = 1 ⊗ log Y`.
3. **Main**: the paper's argument for faithful states, assuming DPI (`main_ineq`). Operator
   monotonicity of `log` is Mathlib's `CFC.log_le_log`.
4. **Regularize**: removes the faithfulness assumption by mixing with `1/N`.
5. **Final**: matches Core's base-2 definitions on `Fin (dA*dB)` to the natural-log CFC
   quantities on `Fin dA × Fin dB`; `statement_of_dpi`.
6. **JointConvexity**: joint convexity of the relative entropy (Lindblad 1974), via
   the Nussbaum–Szkoła representation, the affine minorants
   `β_s(W;X,Y) = 2Re Tr(W*X) - Re Tr(W*YW) - s Re Tr(W*WX)` whose supremum `ψ_s` is attained,
   and `D(X‖Y) = ∫₀^∞ (ψ_s(X,Y) - Tr X/(1+s)) ds`.
7. **Twirl**: DPI under `Tr_A`, from joint convexity, unitary invariance and the
   sign-and-shift twirl `∑_{m,s} G X G* = 2^d (1 ⊗ Tr_A X)`.
-/

open scoped Matrix ComplexOrder MatrixOrder Kronecker Topology

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace InfoTheory.Solutions.ConditionalEntropySharpContinuity

section Basic

/-!
## Part: CESC.Basic: matrix-analytic toolkit

Part of a Lean formalization of the proof of Theorem 1.1 of Berta, Costa Rico, Kossmann,
Lami, Zeiss, *Sharp continuity of quantum conditional entropy* (arXiv:2607.24687v2).

Generic finite index type `n`. Everything is phrased with the continuous functional calculus
(`cfc`) on `Matrix n n ℂ`, with the Löwner order from `open scoped MatrixOrder`.

* `mlog`, `ent`, `relEnt`, `tnorm`: matrix log, natural-log von Neumann entropy,
  Umegaki relative entropy, trace norm.
* `trace_cfc`, `re_trace_cfc`: `Tr f(X) = ∑ f(λᵢ)`.
* `trace_mul_nonneg`, `re_trace_mul_mono`: `Tr(AB) ≥ 0` for `A, B ≥ 0`; trace monotonicity.
* `re_trace_mul_le`: the Jordan-decomposition bound
  `Re Tr(Δ G) ≤ ½‖Δ‖₁ (c₂ - c₁)` for `Tr Δ = 0`, `c₁ ≤ G ≤ c₂`.
* `ent_cfc`, `tendsto_ent_affine`: entropy of `g(X)` and continuity along `(1-s)X + cs·1`.
-/

open scoped Matrix ComplexOrder MatrixOrder


open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Matrix logarithm via the CFC (`Real.log 0 = 0`, so it is total). -/
noncomputable def mlog (X : Matrix n n ℂ) : Matrix n n ℂ := cfc Real.log X

/-- Natural-log von Neumann entropy `-Re Tr (X log X)`. -/
noncomputable def ent (X : Matrix n n ℂ) : ℝ := -((X * mlog X).trace.re)

/-- Umegaki relative entropy `Re Tr X (log X - log Y)` (natural log). -/
noncomputable def relEnt (X Y : Matrix n n ℂ) : ℝ := (X * (mlog X - mlog Y)).trace.re

/-- Trace norm `‖X‖₁ = Re Tr |X|`. -/
noncomputable def tnorm (X : Matrix n n ℂ) : ℝ := (cfc (fun x : ℝ => |x|) X).trace.re

lemma contOn (f : ℝ → ℝ) (X : Matrix n n ℂ) : ContinuousOn f (spectrum ℝ X) :=
  X.finite_real_spectrum.continuousOn f

lemma contOn_image (g f : ℝ → ℝ) (X : Matrix n n ℂ) : ContinuousOn g (f '' spectrum ℝ X) :=
  (X.finite_real_spectrum.image f).continuousOn g

/-! ### Traces of functional calculus -/

lemma trace_cfc {X : Matrix n n ℂ} (hX : X.IsHermitian) (f : ℝ → ℝ) :
    (cfc f X).trace = ∑ i, ((f (hX.eigenvalues i) : ℝ) : ℂ) := by
  rw [hX.cfc_eq f, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, trace_diagonal]
  rfl

lemma re_trace_cfc {X : Matrix n n ℂ} (hX : X.IsHermitian) (f : ℝ → ℝ) :
    (cfc f X).trace.re = ∑ i, f (hX.eigenvalues i) := by
  rw [trace_cfc hX f, Complex.re_sum]
  simp

lemma mul_mlog {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    X * mlog X = cfc (fun x => x * Real.log x) X := by
  rw [mlog, cfc_mul (fun x => x) Real.log X (contOn _ X) (contOn _ X)]
  congr 1
  exact (cfc_id' ℝ X hX.isSelfAdjoint).symm

lemma ent_eq_sum {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    ent X = -∑ i, hX.eigenvalues i * Real.log (hX.eigenvalues i) := by
  rw [ent, mul_mlog hX, re_trace_cfc hX]

lemma tnorm_eq_sum {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    tnorm X = ∑ i, |hX.eigenvalues i| := by
  rw [tnorm, re_trace_cfc hX]

/-! ### Positivity of traces and the Löwner order -/

lemma trace_mul_nonneg {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  have hB0 : (0 : Matrix n n ℂ) ≤ B := hB.nonneg
  set S := CFC.sqrt B with hSdef
  have hSS : S * S = B := CFC.sqrt_mul_sqrt_self B hB0
  have hSsa : Sᴴ = S := (CFC.sqrt_nonneg B).isSelfAdjoint
  rw [← hSS, ← Matrix.mul_assoc, trace_mul_cycle]
  have := (hA.conjTranspose_mul_mul_same S).trace_nonneg
  rwa [hSsa] at this

lemma re_trace_mul_nonneg {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re :=
  (Complex.le_def.mp (trace_mul_nonneg hA hB)).1

lemma re_trace_mul_mono {A Y Z : Matrix n n ℂ} (hA : A.PosSemidef) (h : Y ≤ Z) :
    (A * Y).trace.re ≤ (A * Z).trace.re := by
  have := re_trace_mul_nonneg hA (Matrix.le_iff.mp h)
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re] at this
  linarith

lemma re_trace_mul_smul_one (A : Matrix n n ℂ) (c : ℝ) :
    (A * (c • (1 : Matrix n n ℂ))).trace.re = c * A.trace.re := by
  rw [Matrix.mul_smul, Matrix.mul_one, trace_smul, Complex.smul_re, smul_eq_mul]


omit [DecidableEq n] in
lemma le_of_quad {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : ∀ v : n → ℂ, (star v ⬝ᵥ (A *ᵥ v)).re ≤ (star v ⬝ᵥ (B *ᵥ v)).re) : A ≤ B := by
  rw [Matrix.le_iff]
  refine PosSemidef.of_dotProduct_mulVec_nonneg (hB.sub hA) fun v => ?_
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.le_def]
  refine ⟨?_, ?_⟩
  · simp only [Complex.zero_re, Complex.sub_re]; linarith [h v]
  · have h1 := hA.im_star_dotProduct_mulVec_self v
    have h2 := hB.im_star_dotProduct_mulVec_self v
    simp only [RCLike.im_to_complex] at h1 h2
    simp [Complex.sub_im, h1, h2]

/-! ### Trace norm and the Jordan decomposition bound -/

lemma re_trace_mul_le {Δ G : Matrix n n ℂ} (hΔ : Δ.IsHermitian) (htr : Δ.trace = 0)
    {c₁ c₂ : ℝ} (h1 : c₁ • (1 : Matrix n n ℂ) ≤ G) (h2 : G ≤ c₂ • (1 : Matrix n n ℂ)) :
    (Δ * G).trace.re ≤ tnorm Δ / 2 * (c₂ - c₁) := by
  set P := cfc (fun x : ℝ => max x 0) Δ with hPdef
  set N := cfc (fun x : ℝ => max (-x) 0) Δ with hNdef
  have hPN : Δ = P - N := by
    rw [hPdef, hNdef, ← cfc_sub (fun x : ℝ => max x 0) (fun x : ℝ => max (-x) 0) Δ
      (contOn _ Δ) (contOn _ Δ)]
    conv_lhs => rw [← cfc_id' ℝ Δ hΔ.isSelfAdjoint]
    refine cfc_congr fun x _ => ?_
    rcases le_total x 0 with hx | hx
    · rw [max_eq_right hx, max_eq_left (by linarith)]; ring
    · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
  have hP : P.PosSemidef := (cfc_nonneg fun x _ => le_max_right x 0).posSemidef
  have hN : N.PosSemidef := (cfc_nonneg fun x _ => le_max_right (-x) 0).posSemidef
  have htP : P.trace.re = ∑ i, max (hΔ.eigenvalues i) 0 := re_trace_cfc hΔ _
  have htN : N.trace.re = ∑ i, max (-hΔ.eigenvalues i) 0 := re_trace_cfc hΔ _
  have hsum : tnorm Δ = P.trace.re + N.trace.re := by
    rw [tnorm_eq_sum hΔ, htP, htN, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases le_total (hΔ.eigenvalues i) 0 with hx | hx
    · rw [abs_of_nonpos hx, max_eq_right hx, max_eq_left (by linarith)]; ring
    · rw [abs_of_nonneg hx, max_eq_left hx, max_eq_right (by linarith)]; ring
  have hdiff : P.trace.re = N.trace.re := by
    have := congrArg Complex.re htr
    rw [hPN, trace_sub, Complex.sub_re, Complex.zero_re] at this
    linarith
  have e1 : (P * G).trace.re ≤ c₂ * P.trace.re := by
    have := re_trace_mul_mono hP h2
    rwa [re_trace_mul_smul_one] at this
  have e2 : c₁ * N.trace.re ≤ (N * G).trace.re := by
    have := re_trace_mul_mono hN h1
    rwa [re_trace_mul_smul_one] at this
  have hsplit : (Δ * G).trace.re = (P * G).trace.re - (N * G).trace.re := by
    conv_lhs => rw [hPN]
    rw [Matrix.sub_mul, trace_sub, Complex.sub_re]
  rw [hsplit]
  have hPt : P.trace.re = tnorm Δ / 2 := by linarith
  have hNt : N.trace.re = tnorm Δ / 2 := by linarith
  rw [hPt] at e1
  rw [hNt] at e2
  nlinarith

lemma tnorm_neg {X : Matrix n n ℂ} (hX : X.IsHermitian) : tnorm (-X) = tnorm X := by
  rw [tnorm, tnorm, ← cfc_comp_neg (fun x : ℝ => |x|) X (contOn_image _ _ X) hX.isSelfAdjoint]
  simp only [abs_neg]

lemma tnorm_smul {c : ℝ} (hc : 0 ≤ c) {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    tnorm (c • X) = c * tnorm X := by
  rw [tnorm, tnorm, ← cfc_comp_smul c (fun x : ℝ => |x|) X (contOn_image _ _ X) hX.isSelfAdjoint]
  have : (fun x : ℝ => |c • x|) = fun x => c * |x| := by
    funext x; rw [smul_eq_mul, abs_mul, abs_of_nonneg hc]
  rw [this, cfc_const_mul c (fun x : ℝ => |x|) X (contOn _ X), trace_smul, Complex.smul_re,
    smul_eq_mul]

lemma eq_zero_of_tnorm_eq_zero {X : Matrix n n ℂ} (hX : X.IsHermitian) (h : tnorm X = 0) :
    X = 0 := by
  rw [tnorm_eq_sum hX, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg _)] at h
  rw [← hX.eigenvalues_eq_zero_iff]
  funext i
  simpa using h i (Finset.mem_univ i)

/-! ### Entropy of a function of a matrix, and continuity along affine paths -/

lemma ent_cfc {X : Matrix n n ℂ} (hX : X.IsHermitian) (g : ℝ → ℝ) :
    ent (cfc g X) = -∑ i, g (hX.eigenvalues i) * Real.log (g (hX.eigenvalues i)) := by
  have hg : (cfc g X).IsHermitian := (cfc_predicate g X : IsSelfAdjoint (cfc g X))
  rw [ent, mul_mlog hg, ← cfc_comp (fun x => x * Real.log x) g X hX.isSelfAdjoint
    (contOn_image _ _ X) (contOn _ X), re_trace_cfc hX]
  rfl

lemma affine_eq_cfc {X : Matrix n n ℂ} (hX : X.IsHermitian) (p c : ℝ) :
    p • X + c • (1 : Matrix n n ℂ) = cfc (fun x => p * x + c) X := by
  rw [cfc_add (a := X) (fun x => p * x) (fun _ => c) (contOn _ X) (contOn _ X),
    cfc_const_mul p (fun x => x) X (contOn _ X), cfc_id' ℝ X hX.isSelfAdjoint,
    cfc_const c X hX.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]

lemma ent_affine {X : Matrix n n ℂ} (hX : X.IsHermitian) (p c : ℝ) :
    ent (p • X + c • (1 : Matrix n n ℂ)) =
      -∑ i, (p * hX.eigenvalues i + c) * Real.log (p * hX.eigenvalues i + c) := by
  rw [affine_eq_cfc hX, ent_cfc hX]

lemma tendsto_ent_affine {X : Matrix n n ℂ} (hX : X.IsHermitian) (c : ℝ) :
    Filter.Tendsto (fun s : ℝ => ent ((1 - s) • X + (c * s) • (1 : Matrix n n ℂ)))
      (nhds 0) (nhds (ent X)) := by
  simp_rw [ent_affine hX]
  have hcont : Continuous fun s : ℝ =>
      -∑ i, ((1 - s) * hX.eigenvalues i + c * s) * Real.log ((1 - s) * hX.eigenvalues i + c * s) := by
    refine Continuous.neg (continuous_finsetSum _ fun i _ => ?_)
    exact Real.continuous_mul_log.comp (by fun_prop)
  have := hcont.tendsto 0
  simp only [sub_zero, one_mul, mul_zero, add_zero] at this
  rwa [ent_eq_sum hX]

end Basic

section Bipartite

/-!
## Part: CESC.Bipartite: partial trace, `1 ⊗ Y`, and the pinching inequality

Bipartite index type `α × β` (system `A` first). Definitions:

* `ptA X` — partial trace over `A`: `(ptA X) b b' = ∑ₐ X (a,b) (a,b')`;
* `lift α Y = 1_A ⊗ₖ Y`.

Main results:

* `trace_mul_lift`: `Tr (X (1 ⊗ Y)) = Tr (ptA X · Y)` (partial-trace duality);
* `ptA_posDef`: partial trace of a positive definite matrix is positive definite;
* `pinching`: `X ≥ 0 → X ≤ d_A · (1 ⊗ ptA X)` (paper, proof of Thm 1.1, the pinching step);
* `mlog_lift`: `log (1 ⊗ Y) = 1 ⊗ log Y` (star-algebra homomorphisms commute with `cfc`).
-/

open scoped Matrix ComplexOrder MatrixOrder Kronecker



open Matrix

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Partial trace over the first tensor factor. -/
def ptA (X : Matrix (α × β) (α × β) ℂ) : Matrix β β ℂ :=
  Matrix.of fun b b' => ∑ a, X (a, b) (a, b')

variable (α) in
/-- `1_A ⊗ Y`. -/
def lift (Y : Matrix β β ℂ) : Matrix (α × β) (α × β) ℂ := (1 : Matrix α α ℂ) ⊗ₖ Y

@[simp] lemma ptA_apply (X : Matrix (α × β) (α × β) ℂ) (b b' : β) :
    ptA X b b' = ∑ a, X (a, b) (a, b') := rfl

lemma lift_apply (Y : Matrix β β ℂ) (p q : α × β) :
    lift α Y p q = (1 : Matrix α α ℂ) p.1 q.1 * Y p.2 q.2 := rfl

/-! ### Linearity -/

lemma ptA_add (X Y : Matrix (α × β) (α × β) ℂ) : ptA (X + Y) = ptA X + ptA Y := by
  ext b b'; simp [Finset.sum_add_distrib]

lemma ptA_sub (X Y : Matrix (α × β) (α × β) ℂ) : ptA (X - Y) = ptA X - ptA Y := by
  ext b b'; simp [Finset.sum_sub_distrib]

lemma ptA_smul (c : ℝ) (X : Matrix (α × β) (α × β) ℂ) : ptA (c • X) = c • ptA X := by
  ext b b'; simp [Finset.smul_sum]

lemma ptA_lift (Y : Matrix β β ℂ) : ptA (lift α Y) = (Fintype.card α : ℝ) • Y := by
  ext b b'
  simp [lift_apply, Matrix.one_apply]

lemma ptA_one : ptA (1 : Matrix (α × β) (α × β) ℂ) = (Fintype.card α : ℝ) • 1 := by
  have : (1 : Matrix (α × β) (α × β) ℂ) = lift α 1 := by
    simp [lift, one_kronecker_one]
  rw [this, ptA_lift]

lemma trace_ptA (X : Matrix (α × β) (α × β) ℂ) : (ptA X).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag, ptA_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

lemma mul_lift_apply (X : Matrix (α × β) (α × β) ℂ) (Y : Matrix β β ℂ) (a : α) (b : β)
    (p : α × β) : (X * lift α Y) p (a, b) = ∑ b', X p (a, b') * Y b' b := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp [lift_apply]
  · intro a' _ h; simp [lift_apply, Matrix.one_apply_ne h]
  · simp

lemma lift_mulVec_apply (Y : Matrix β β ℂ) (v : α × β → ℂ) (a : α) (b : β) :
    (lift α Y *ᵥ v) (a, b) = ∑ b', Y b b' * v (a, b') := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp [lift_apply]
  · intro a' _ h; simp [lift_apply, Matrix.one_apply_ne' h]
  · simp

lemma trace_mul_lift (X : Matrix (α × β) (α × β) ℂ) (Y : Matrix β β ℂ) :
    (X * lift α Y).trace = (ptA X * Y).trace := by
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, mul_lift_apply]
  simp only [Matrix.mul_apply, ptA_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  exact Finset.sum_comm

/-! ### Properties of `lift` -/

lemma lift_add (Y Z : Matrix β β ℂ) : lift α (Y + Z) = lift α Y + lift α Z := by
  simp [lift, kronecker_add]

lemma lift_sub (Y Z : Matrix β β ℂ) : lift α (Y - Z) = lift α Y - lift α Z := by
  ext p q; simp [lift_apply, mul_sub]

lemma lift_smul (c : ℝ) (Y : Matrix β β ℂ) : lift α (c • Y) = c • lift α Y := by
  ext p q; simp [lift_apply, mul_left_comm]

lemma lift_isHermitian {Y : Matrix β β ℂ} (hY : Y.IsHermitian) : (lift α Y).IsHermitian := by
  rw [IsHermitian, lift, conjTranspose_kronecker, conjTranspose_one, hY.eq]

lemma lift_posSemidef {Y : Matrix β β ℂ} (hY : Y.PosSemidef) : (lift α Y).PosSemidef :=
  PosSemidef.one.kronecker hY

lemma lift_posDef {Y : Matrix β β ℂ} (hY : Y.PosDef) : (lift α Y).PosDef :=
  PosDef.one.kronecker hY

lemma lift_mono {Y Z : Matrix β β ℂ} (h : Y ≤ Z) : lift α Y ≤ lift α Z := by
  rw [Matrix.le_iff, ← lift_sub]
  exact lift_posSemidef (Matrix.le_iff.mp h)

/-- `Y ↦ 1_A ⊗ Y` as a star-algebra homomorphism. -/
noncomputable def liftHom : Matrix β β ℂ →⋆ₐ[ℂ] Matrix (α × β) (α × β) ℂ where
  toFun := lift α
  map_one' := by simp [lift, one_kronecker_one]
  map_mul' X Y := by
    simp only [lift]
    rw [← mul_kronecker_mul, Matrix.one_mul]
  map_zero' := by simp [lift]
  map_add' X Y := lift_add X Y
  commutes' r := by
    simp only [lift, Algebra.algebraMap_eq_smul_one, kronecker_smul, one_kronecker_one]
  map_star' X := by
    simp only [lift, star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one]

lemma continuous_lift : Continuous (lift (β := β) α) := by
  refine continuous_matrix fun p q => ?_
  simp only [lift_apply]
  exact continuous_const.mul ((continuous_id.matrix_elem p.2 q.2))

lemma mlog_lift {Y : Matrix β β ℂ} (hY : Y.IsHermitian) :
    mlog (lift α Y) = lift α (mlog Y) := by
  have h := StarAlgHom.map_cfc (liftHom (α := α) (β := β)) Real.log Y (contOn _ Y)
    continuous_lift hY.isSelfAdjoint (lift_isHermitian hY).isSelfAdjoint
  exact h.symm

/-! ### Quadratic forms -/

/-- `e_a ⊗ w`. -/
def emb (a : α) (w : β → ℂ) : α × β → ℂ := fun p => if p.1 = a then w p.2 else 0

lemma mulVec_emb (X : Matrix (α × β) (α × β) ℂ) (c : α) (w : β → ℂ) (p : α × β) :
    (X *ᵥ emb c w) p = ∑ b', X p (c, b') * w b' := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single c]
  · simp [emb]
  · intro a' _ h; simp [emb, h]
  · simp

lemma emb_dotProduct (c : α) (w : β → ℂ) (u : α × β → ℂ) :
    star (emb c w) ⬝ᵥ u = ∑ b, star (w b) * u (c, b) := by
  rw [dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single c]
  · simp [emb]
  · intro a' _ h; simp [emb, h]
  · simp

lemma quad_emb (X : Matrix (α × β) (α × β) ℂ) (c : α) (w : β → ℂ) :
    star (emb c w) ⬝ᵥ (X *ᵥ emb c w) = ∑ b, star (w b) * ∑ b', X (c, b) (c, b') * w b' := by
  rw [emb_dotProduct]
  simp only [mulVec_emb]

lemma quad_ptA (X : Matrix (α × β) (α × β) ℂ) (w : β → ℂ) :
    star w ⬝ᵥ (ptA X *ᵥ w) = ∑ c, star (emb c w) ⬝ᵥ (X *ᵥ emb c w) := by
  simp only [quad_emb]
  rw [Finset.sum_comm]
  simp only [dotProduct, mulVec, ptA_apply, Pi.star_apply, ← Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  exact Finset.sum_comm

lemma quad_lift (Y : Matrix β β ℂ) (v : α × β → ℂ) :
    star v ⬝ᵥ (lift α Y *ᵥ v) = ∑ a, star (fun b => v (a, b)) ⬝ᵥ (Y *ᵥ fun b => v (a, b)) := by
  conv_lhs => rw [dotProduct, Fintype.sum_prod_type]
  simp only [lift_mulVec_apply]
  rfl

lemma emb_ne_zero (c : α) {w : β → ℂ} (hw : w ≠ 0) : emb c w ≠ 0 := by
  intro h
  apply hw
  funext b
  have := congrFun h (c, b)
  simpa [emb] using this

/-! ### Positivity of the partial trace -/

lemma ptA_isHermitian {X : Matrix (α × β) (α × β) ℂ} (hX : X.IsHermitian) :
    (ptA X).IsHermitian := by
  ext b b'
  simp only [conjTranspose_apply, ptA_apply, star_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← conjTranspose_apply, hX.eq]

lemma ptA_posSemidef {X : Matrix (α × β) (α × β) ℂ} (hX : X.PosSemidef) :
    (ptA X).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (ptA_isHermitian hX.isHermitian) fun w => ?_
  rw [quad_ptA]
  exact Finset.sum_nonneg fun c _ => hX.dotProduct_mulVec_nonneg _

lemma ptA_posDef [Nonempty α] {X : Matrix (α × β) (α × β) ℂ} (hX : X.PosDef) :
    (ptA X).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (ptA_isHermitian hX.isHermitian) fun w hw => ?_
  rw [quad_ptA]
  obtain ⟨c⟩ := ‹Nonempty α›
  exact Finset.sum_pos' (fun c _ => hX.posSemidef.dotProduct_mulVec_nonneg _)
    ⟨c, Finset.mem_univ c, hX.dotProduct_mulVec_pos (emb_ne_zero c hw)⟩

/-! ### Pinching -/

lemma sum_emb (v : α × β → ℂ) : ∑ a, emb a (fun b => v (a, b)) = v := by
  funext p
  simp [emb, Finset.sum_apply]

/-- `Re q(v) ≤ d ∑ₐ Re q(xₐ)` for a PSD form and `v = ∑ₐ xₐ`. -/
lemma quad_sum_le {X : Matrix (α × β) (α × β) ℂ} (hX : X.PosSemidef) (x : α → α × β → ℂ) :
    (star (∑ a, x a) ⬝ᵥ (X *ᵥ ∑ a, x a)).re ≤
      (Fintype.card α : ℝ) * ∑ a, (star (x a) ⬝ᵥ (X *ᵥ x a)).re := by
  set q : (α × β → ℂ) → (α × β → ℂ) → ℂ := fun u w => star u ⬝ᵥ (X *ᵥ w) with hq
  have hexp : ∀ u w, q (u - w) (u - w) = q u u - q u w - q w u + q w w := by
    intro u w
    simp only [hq, star_sub, mulVec_sub, dotProduct_sub, sub_dotProduct]
    ring
  have hnn : 0 ≤ ∑ a, ∑ a', (q (x a - x a') (x a - x a')).re :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun a' _ =>
      hX.re_dotProduct_nonneg _
  have hcross : ∑ a, ∑ a', q (x a) (x a') = q (∑ a, x a) (∑ a, x a) := by
    simp only [hq, star_sum, mulVec_sum, dotProduct_sum, sum_dotProduct]
    exact Finset.sum_comm
  have hcross' : ∑ a, ∑ a', q (x a') (x a) = q (∑ a, x a) (∑ a, x a) := by
    rw [Finset.sum_comm]; exact hcross
  simp only [hexp, Complex.add_re, Complex.sub_re, Finset.sum_add_distrib,
    Finset.sum_sub_distrib] at hnn
  have h1 : ∑ a, ∑ a' : α, (q (x a) (x a)).re = (Fintype.card α : ℝ) * ∑ a, (q (x a) (x a)).re := by
    simp [Finset.sum_const, Finset.card_univ, Finset.mul_sum]
  have h2 : ∑ a : α, ∑ a', (q (x a') (x a')).re =
      (Fintype.card α : ℝ) * ∑ a, (q (x a) (x a)).re := by
    simp [Finset.sum_const, Finset.card_univ, Finset.mul_sum]
  have h3 : ∑ a, ∑ a', (q (x a) (x a')).re = (q (∑ a, x a) (∑ a, x a)).re := by
    rw [← hcross]; simp [Complex.re_sum]
  have h4 : ∑ a, ∑ a', (q (x a') (x a)).re = (q (∑ a, x a) (∑ a, x a)).re := by
    rw [← hcross']; simp [Complex.re_sum]
  rw [h1, h2, h3, h4] at hnn
  show (q (∑ a, x a) (∑ a, x a)).re ≤ _
  linarith

/-- **Pinching inequality.** `X ≥ 0 → X ≤ d_A · (1_A ⊗ Tr_A X)`. -/
lemma pinching {X : Matrix (α × β) (α × β) ℂ} (hX : X.PosSemidef) :
    X ≤ (Fintype.card α : ℝ) • lift α (ptA X) := by
  have hL : (lift α (ptA X)).IsHermitian := lift_isHermitian (ptA_isHermitian hX.isHermitian)
  have hdL : ((Fintype.card α : ℝ) • lift α (ptA X)).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, hL.eq, star_trivial]
  refine le_of_quad hX.isHermitian hdL fun v => ?_
  rw [smul_mulVec, dotProduct_smul, Complex.smul_re, smul_eq_mul, quad_lift]
  -- `v = ∑ₐ emb a (v a ·)`
  have hv := quad_sum_le hX (fun a => emb a (fun b => v (a, b)))
  rw [sum_emb] at hv
  refine hv.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [Complex.re_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [quad_ptA, Complex.re_sum]
  exact Finset.single_le_sum (f := fun c => (star (emb c (fun b => v (a, b))) ⬝ᵥ
      (X *ᵥ emb c (fun b => v (a, b)))).re)
    (fun c _ => hX.re_dotProduct_nonneg _) (Finset.mem_univ a)

end Bipartite

section Main

/-!
## Part: CESC.Main: the one-sided sharp bound for positive definite states, assuming DPI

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

end Main

section Regularize

/-!
## Part: CESC.Regularize: from faithful to arbitrary states

Paper, proof of Thm 1.1, step "regularisation": mix both states with the maximally mixed
state, `X_s = (1-s) X + (s/N)·1`. Then `X_s > 0`, `Tr X_s = 1`,
`½‖ρ_s - σ_s‖₁ = (1-s)·½‖ρ - σ‖₁ ≤ δ`, and `S(A|B)_{X_s} → S(A|B)_X` as `s → 0⁺`
(eigenvalues of `X_s` are `(1-s)λᵢ + s/N`, and `x log x` is continuous).

`main_ineq_psd`: the one-sided bound of `main_ineq` for arbitrary density matrices
(still assuming DPI for faithful states).
-/

open scoped Matrix ComplexOrder MatrixOrder Kronecker Topology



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

end Regularize

section Final

/-!
## Part: CESC.Final: the frozen `Statement`, conditional on the data-processing inequality

`statement_of_dpi`: if the data-processing inequality for the Umegaki relative entropy under
`Tr_A` holds for faithful density matrices on `ℂ^{d_A} ⊗ ℂ^{d_B}` (for all `d_A, d_B`), then
`InfoTheory.Problems.ConditionalEntropySharpContinuity.Statement` holds.

This file links Core's definitions (`vonNeumannEntropy`, `matEntropy`, `partialTraceA`,
`traceDistance`, `binaryEntropy`, `log2`, all base 2, on `Fin (dA * dB)` with the index
convention `a·dB + b`) to the natural-log CFC quantities on `Fin dA × Fin dB` used in
`CESC.Main`, via `finProdFinEquiv` (which sends `(a, b)` to `b + dB·a`).
-/

open scoped Matrix ComplexOrder MatrixOrder Kronecker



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

end Final

section JointConvexity

/-!
## Part: CESC.JointConvexity: joint convexity of the Umegaki relative entropy

For positive definite `X = V Λ V*`, `Y = U M U*` (spectral decompositions), put
`T = U* V`, `w_ij = |T_ij|²`. Then

* (Nussbaum–Szkoła) `D(X‖Y) = ∑_ij w_ij λ_j (log λ_j - log μ_i)`;
* for `s > 0` and every matrix `W`,
  `β_s(W; X, Y) := 2 Re Tr(W*X) - Re Tr(W*YW) - s Re Tr(W*WX) ≤ ψ_s(X,Y)
     := ∑_ij w_ij λ_j² / (μ_i + s λ_j)`, with equality for some `W`
  (coordinates `Z = U* W V`; termwise `2λ Re(z̄ t) - c|z|² ≤ λ²|t|²/c`);
* `D(X‖Y) = ∫_{s>0} (ψ_s(X,Y) - Tr X/(1+s)) ds`
  (`∫₀^∞ (λ/(μ+sλ) - 1/(1+s)) ds = log λ - log μ`).

Since `β_s(W; ·, ·)` is jointly linear, `ψ_s` is jointly convex, hence so is `D`
(`relEnt_jointly_convex`). Joint convexity is due to Lindblad (1974), building on Lieb's
concavity theorem (1973); the route used here (affine minorants plus an integral
representation) is a standard one, written without superoperators.
-/

open scoped Matrix ComplexOrder MatrixOrder



open Matrix MeasureTheory Set Filter

/-! ### A scalar improper integral -/

lemma scalar_integral {lam mu : ℝ} (hl : 0 < lam) (hm : 0 < mu) :
    IntegrableOn (fun s : ℝ => lam / (mu + s * lam) - 1 / (1 + s)) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), (lam / (mu + s * lam) - 1 / (1 + s)) = Real.log lam - Real.log mu := by
  set g : ℝ → ℝ := fun s => Real.log (mu + s * lam) - Real.log (1 + s) with hg
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt g (lam / (mu + x * lam) - 1 / (1 + x)) x := by
    intro x hx
    have hx0 : (0 : ℝ) ≤ x := hx
    have h1 : 0 < mu + x * lam := by positivity
    have h2 : 0 < 1 + x := by linarith
    have d1 : HasDerivAt (fun s : ℝ => mu + s * lam) lam x := by
      simpa using ((hasDerivAt_id x).mul_const lam).const_add mu
    have d2 : HasDerivAt (fun s : ℝ => 1 + s) 1 x := by
      simpa using (hasDerivAt_id x).const_add 1
    have h := (d1.log h1.ne').sub (d2.log h2.ne')
    have hfun : g = (fun y : ℝ => Real.log (mu + y * lam)) - (fun y : ℝ => Real.log (1 + y)) := rfl
    rw [hfun]
    exact h
  have hlim : Tendsto g atTop (nhds (Real.log lam)) := by
    have hratio : Tendsto (fun s : ℝ => (mu + s * lam) / (1 + s)) atTop (nhds lam) := by
      have hinv : Tendsto (fun s : ℝ => (1 + s)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 tendsto_id)
      have : Tendsto (fun s : ℝ => lam + (mu - lam) * (1 + s)⁻¹) atTop (nhds (lam + (mu - lam) * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
      rw [mul_zero, add_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      field_simp
      ring
    have hlog := (Real.continuousAt_log hl.ne').tendsto.comp hratio
    refine hlog.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    simp only [Function.comp, hg]
    rw [Real.log_div (by positivity) (by positivity)]
  have hg0 : g 0 = Real.log mu := by simp [hg]
  have hsign : ∀ x ∈ Ioi (0 : ℝ),
      lam / (mu + x * lam) - 1 / (1 + x) = (lam - mu) / ((mu + x * lam) * (1 + x)) := by
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    have h1 : 0 < mu + x * lam := by positivity
    field_simp
    ring
  rcases le_total mu lam with hle | hle
  · have hpos : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ lam / (mu + x * lam) - 1 / (1 + x) := by
      intro x hx
      have hx0 : (0 : ℝ) < x := hx
      rw [hsign x hx]
      exact div_nonneg (by linarith) (by positivity)
    refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hpos hlim, ?_⟩
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos hlim, hg0]
  · have hneg : ∀ x ∈ Ioi (0 : ℝ), lam / (mu + x * lam) - 1 / (1 + x) ≤ 0 := by
      intro x hx
      have hx0 : (0 : ℝ) < x := hx
      rw [hsign x hx]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    refine ⟨integrableOn_Ioi_deriv_of_nonpos' hderiv hneg hlim, ?_⟩
    rw [integral_Ioi_of_hasDerivAt_of_nonpos' hderiv hneg hlim, hg0]

/-! ### Termwise maximisation -/

lemma re_star_mul (z t : ℂ) : (star z * t).re = z.re * t.re + z.im * t.im := by
  simp [Complex.mul_re]

lemma term_le {lam c : ℝ} (hc : 0 < c) (z t : ℂ) :
    2 * lam * (star z * t).re - c * Complex.normSq z ≤ lam ^ 2 * Complex.normSq t / c := by
  rw [le_div_iff₀ hc, re_star_mul, Complex.normSq_apply, Complex.normSq_apply]
  have key : lam ^ 2 * (t.re * t.re + t.im * t.im) -
      (2 * lam * (z.re * t.re + z.im * t.im) - c * (z.re * z.re + z.im * z.im)) * c =
      (c * z.re - lam * t.re) ^ 2 + (c * z.im - lam * t.im) ^ 2 := by ring
  nlinarith [sq_nonneg (c * z.re - lam * t.re), sq_nonneg (c * z.im - lam * t.im)]

lemma term_eq {lam c : ℝ} (hc : 0 < c) (t : ℂ) :
    2 * lam * (star (((lam / c : ℝ) : ℂ) * t) * t).re -
      c * Complex.normSq (((lam / c : ℝ) : ℂ) * t) = lam ^ 2 * Complex.normSq t / c := by
  rw [re_star_mul, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_apply]
  have h1 : (((lam / c : ℝ) : ℂ) * t).re = lam / c * t.re := by simp
  have h2 : (((lam / c : ℝ) : ℂ) * t).im = lam / c * t.im := by simp
  rw [h1, h2]
  field_simp
  ring

/-! ### Coordinates -/

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma trace_conj_unitary {V : Matrix n n ℂ} (hV : star V * V = 1) (A : Matrix n n ℂ) :
    (V * A * star V).trace = A.trace := by
  rw [trace_mul_cycle, hV, Matrix.one_mul]

/-- Trace identities in the coordinates `Z` (with `W = U Z V*`). -/
lemma traces_coord {U V : Matrix n n ℂ} (hU : star U * U = 1) (hV : star V * V = 1)
    (Λ M Z : Matrix n n ℂ) :
    (star (U * Z * star V) * (V * Λ * star V)).trace = (star Z * (star U * V) * Λ).trace ∧
    (star (U * Z * star V) * (U * M * star U) * (U * Z * star V)).trace =
      (star Z * M * Z).trace ∧
    (star (U * Z * star V) * (U * Z * star V) * (V * Λ * star V)).trace =
      (star Z * Z * Λ).trace := by
  have hU' : ∀ X : Matrix n n ℂ, star U * (U * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
  have hV' : ∀ X : Matrix n n ℂ, star V * (V * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hV, Matrix.one_mul]
  have e1 : star (U * Z * star V) * (V * Λ * star V) = V * (star Z * (star U * V) * Λ) * star V := by
    simp only [star_mul, star_star, Matrix.mul_assoc]
  have e2 : star (U * Z * star V) * (U * M * star U) * (U * Z * star V) =
      V * (star Z * M * Z) * star V := by
    simp only [star_mul, star_star, Matrix.mul_assoc, hU']
  have e3 : star (U * Z * star V) * (U * Z * star V) * (V * Λ * star V) =
      V * (star Z * Z * Λ) * star V := by
    simp only [star_mul, star_star, Matrix.mul_assoc, hU', hV']
  rw [e1, e2, e3, trace_conj_unitary hV, trace_conj_unitary hV, trace_conj_unitary hV]
  exact ⟨rfl, rfl, rfl⟩

lemma trace_ZTL (Z T : Matrix n n ℂ) (lam : n → ℝ) :
    (star Z * T * diagonal (fun j => (lam j : ℂ))).trace =
      ∑ j, ∑ i, star (Z i j) * T i j * (lam j : ℂ) := by
  rw [Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_diagonal]
  simp only [Matrix.mul_apply, Matrix.star_apply, Finset.sum_mul]

lemma trace_ZMZ (Z : Matrix n n ℂ) (mu : n → ℝ) :
    (star Z * diagonal (fun i => (mu i : ℂ)) * Z).trace =
      ∑ j, ∑ i, star (Z i j) * (mu i : ℂ) * Z i j := by
  have h : diagonal (fun i => (mu i : ℂ)) * Z = Matrix.of fun i j => (mu i : ℂ) * Z i j := by
    ext i j; exact Matrix.diagonal_mul _ _ _ _
  rw [Matrix.mul_assoc, h, Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.of_apply, Matrix.star_apply, mul_assoc]

lemma trace_ZZL (Z : Matrix n n ℂ) (lam : n → ℝ) :
    (star Z * Z * diagonal (fun j => (lam j : ℂ))).trace =
      ∑ j, ∑ i, star (Z i j) * Z i j * (lam j : ℂ) := by
  rw [Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_diagonal]
  simp only [Matrix.mul_apply, Matrix.star_apply, Finset.sum_mul]

lemma trace_ZDZL (Z : Matrix n n ℂ) (mu lam : n → ℝ) :
    (star Z * diagonal (fun i => (mu i : ℂ)) * Z * diagonal (fun j => (lam j : ℂ))).trace =
      ∑ j, ∑ i, star (Z i j) * (mu i : ℂ) * Z i j * (lam j : ℂ) := by
  have h : star Z * diagonal (fun i => (mu i : ℂ)) = Matrix.of fun j i => star (Z i j) * (mu i : ℂ) := by
    ext j i; rw [Matrix.mul_diagonal, Matrix.star_apply]; rfl
  rw [h, Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_diagonal]
  simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]

lemma re_szt (z t : ℂ) (r : ℝ) : (star z * t * (r : ℂ)).re = (star z * t).re * r := by
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_im]
  ring

lemma re_star_self (z : ℂ) : (star z * z).re = Complex.normSq z := by
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.normSq_apply]
  ring

lemma re_szz (z : ℂ) (r : ℝ) : (star z * z * (r : ℂ)).re = Complex.normSq z * r := by
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_im, Complex.normSq_apply]
  ring

lemma re_srz (z : ℂ) (r : ℝ) : (star z * (r : ℂ) * z).re = r * Complex.normSq z := by
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_im, Complex.normSq_apply]
  ring

lemma re_srzr (z : ℂ) (r q : ℝ) :
    (star z * (r : ℂ) * z * (q : ℂ)).re = r * Complex.normSq z * q := by
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_im, Complex.normSq_apply]
  ring

/-! ### Spectral data -/

section Eigen

variable {X Y : Matrix n n ℂ}

/-- The eigenvector unitary as a matrix. -/
noncomputable abbrev eU (hX : X.IsHermitian) : Matrix n n ℂ := (hX.eigenvectorUnitary : Matrix n n ℂ)

lemma eU_star_mul (hX : X.IsHermitian) : star (eU hX) * eU hX = 1 :=
  Unitary.coe_star_mul_self _

lemma eU_mul_star (hX : X.IsHermitian) : eU hX * star (eU hX) = 1 :=
  Unitary.coe_mul_star_self _

lemma spectral (hX : X.IsHermitian) :
    X = eU hX * diagonal (fun j => (hX.eigenvalues j : ℂ)) * star (eU hX) := by
  conv_lhs => rw [hX.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply]
  rfl

lemma mlog_spectral (hX : X.IsHermitian) :
    mlog X = eU hX * diagonal (fun j => (Real.log (hX.eigenvalues j) : ℂ)) * star (eU hX) := by
  rw [mlog, hX.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

/-- Overlap matrix `T = U* V` of the eigenbases of `Y` (rows) and `X` (columns). -/
noncomputable def ovl (hX : X.IsHermitian) (hY : Y.IsHermitian) : Matrix n n ℂ :=
  star (eU hY) * eU hX

lemma sum_normSq_ovl (hX : X.IsHermitian) (hY : Y.IsHermitian) (j : n) :
    ∑ i, Complex.normSq (ovl hX hY i j) = 1 := by
  have hT : star (ovl hX hY) * ovl hX hY = 1 := by
    rw [ovl, star_mul, star_star, Matrix.mul_assoc, ← Matrix.mul_assoc (eU hY), eU_mul_star,
      Matrix.one_mul, eU_star_mul]
  have h := congrFun (congrFun hT j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  have h' : ∑ i, ((Complex.normSq (ovl hX hY i j) : ℝ) : ℂ) = 1 := by
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.star_apply, Complex.normSq_eq_conj_mul_self]
    rfl
  exact_mod_cast h'

lemma trace_re_eq_sum (hX : X.IsHermitian) : X.trace.re = ∑ j, hX.eigenvalues j := by
  rw [hX.trace_eq_sum_eigenvalues, Complex.re_sum]
  simp

/-- **Nussbaum–Szkoła representation** of the relative entropy. -/
theorem relEnt_eq_NS (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    relEnt X Y = ∑ i, ∑ j, Complex.normSq (ovl hX hY i j) * hX.eigenvalues j *
      (Real.log (hX.eigenvalues j) - Real.log (hY.eigenvalues i)) := by
  set T := ovl hX hY with hTdef
  have h1 : (X * mlog X).trace.re = ∑ j, hX.eigenvalues j * Real.log (hX.eigenvalues j) := by
    rw [mul_mlog hX, re_trace_cfc hX]
  have hVV : ∀ A : Matrix n n ℂ, eU hX * (star (eU hX) * A) = A := fun A => by
    rw [← Matrix.mul_assoc, eU_mul_star, Matrix.one_mul]
  have h2 : mlog Y * X = eU hX * (star T * diagonal (fun i => (Real.log (hY.eigenvalues i) : ℂ)) *
      T * diagonal (fun j => (hX.eigenvalues j : ℂ))) * star (eU hX) := by
    conv_lhs => rw [spectral hX, mlog_spectral hY]
    rw [hTdef, ovl, star_mul, star_star]
    simp only [Matrix.mul_assoc, hVV]
  rw [relEnt, Matrix.mul_sub, trace_sub, Complex.sub_re, h1, trace_mul_comm X (mlog Y), h2,
    trace_conj_unitary (eU_star_mul hX), trace_ZDZL]
  simp only [Complex.re_sum, re_srzr]
  conv_rhs => rw [Finset.sum_comm]
  have h3 : ∑ j, hX.eigenvalues j * Real.log (hX.eigenvalues j) =
      ∑ j, ∑ i, Complex.normSq (T i j) * (hX.eigenvalues j * Real.log (hX.eigenvalues j)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, sum_normSq_ovl hX hY j, one_mul]
  rw [h3, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end Eigen

/-! ### The functional `ψ_s` and the affine minorants `β_s(W; ·, ·)` -/

section Psi

variable {X Y : Matrix n n ℂ}

lemma eU_cancel (hX : X.IsHermitian) (A : Matrix n n ℂ) : star (eU hX) * (eU hX * A) = A := by
  rw [← Matrix.mul_assoc, eU_star_mul, Matrix.one_mul]

lemma eU_cancel' (hX : X.IsHermitian) (A : Matrix n n ℂ) : eU hX * (star (eU hX) * A) = A := by
  rw [← Matrix.mul_assoc, eU_mul_star, Matrix.one_mul]

/-- `ψ_s(X, Y) = ∑_ij |T_ij|² λ_j² / (μ_i + s λ_j)`. -/
noncomputable def psi (s : ℝ) (hX : X.IsHermitian) (hY : Y.IsHermitian) : ℝ :=
  ∑ i, ∑ j, Complex.normSq (ovl hX hY i j) * hX.eigenvalues j ^ 2 /
    (hY.eigenvalues i + s * hX.eigenvalues j)

/-- `β_s(W; X, Y) = 2 Re Tr(W*X) - Re Tr(W*YW) - s Re Tr(W*WX)`, jointly linear in `(X, Y)`. -/
noncomputable def brk (s : ℝ) (W X Y : Matrix n n ℂ) : ℝ :=
  2 * (star W * X).trace.re - (star W * Y * W).trace.re - s * (star W * W * X).trace.re

lemma brk_coord (s : ℝ) (W : Matrix n n ℂ) (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    brk s W X Y = ∑ j, ∑ i,
      (2 * hX.eigenvalues j * (star ((star (eU hY) * W * eU hX) i j) * ovl hX hY i j).re -
        (hY.eigenvalues i + s * hX.eigenvalues j) *
          Complex.normSq ((star (eU hY) * W * eU hX) i j)) := by
  set Z := star (eU hY) * W * eU hX with hZ
  have hW : W = eU hY * Z * star (eU hX) := by
    rw [hZ]
    simp only [Matrix.mul_assoc, eU_mul_star, Matrix.mul_one, eU_cancel']
  obtain ⟨t1, t2, t3⟩ := traces_coord (eU_star_mul hY) (eU_star_mul hX)
    (diagonal (fun j => (hX.eigenvalues j : ℂ))) (diagonal (fun i => (hY.eigenvalues i : ℂ))) Z
  rw [← spectral hX, ← hW] at t1
  rw [← spectral hY, ← hW] at t2
  rw [← spectral hX, ← hW] at t3
  rw [brk, t1, t2, t3, trace_ZTL, trace_ZMZ, trace_ZZL]
  simp only [Complex.re_sum, re_szt, re_srz, re_szz, re_star_self, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [ovl]
  ring

lemma brk_le_psi {s : ℝ} (hs : 0 ≤ s) (W : Matrix n n ℂ) (hX : X.PosDef) (hY : Y.PosDef) :
    brk s W X Y ≤ psi s hX.1 hY.1 := by
  rw [brk_coord s W hX.1 hY.1]
  conv_rhs => rw [psi, Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
  have hc : 0 < hY.1.eigenvalues i + s * hX.1.eigenvalues j := by
    have := hY.eigenvalues_pos i
    have := hX.eigenvalues_pos j
    positivity
  refine (term_le (lam := hX.1.eigenvalues j) hc ((star (eU hY.1) * W * eU hX.1) i j)
    (ovl hX.1 hY.1 i j)).trans_eq ?_
  ring

lemma exists_brk_eq {s : ℝ} (hs : 0 ≤ s) (hX : X.PosDef) (hY : Y.PosDef) :
    ∃ W, brk s W X Y = psi s hX.1 hY.1 := by
  set Z : Matrix n n ℂ := Matrix.of fun i j =>
    ((hX.1.eigenvalues j / (hY.1.eigenvalues i + s * hX.1.eigenvalues j) : ℝ) : ℂ) *
      ovl hX.1 hY.1 i j with hZdef
  refine ⟨eU hY.1 * Z * star (eU hX.1), ?_⟩
  have hZ : star (eU hY.1) * (eU hY.1 * Z * star (eU hX.1)) * eU hX.1 = Z := by
    simp only [Matrix.mul_assoc, eU_star_mul, Matrix.mul_one, eU_cancel]
  rw [brk_coord s _ hX.1 hY.1, hZ]
  conv_rhs => rw [psi, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hc : 0 < hY.1.eigenvalues i + s * hX.1.eigenvalues j := by
    have := hY.eigenvalues_pos i
    have := hX.eigenvalues_pos j
    positivity
  simp only [hZdef, Matrix.of_apply]
  rw [term_eq hc]
  ring

lemma brk_sum {ι : Type*} [Fintype ι] (s : ℝ) (W : Matrix n n ℂ) (p : ι → ℝ)
    (X Y : ι → Matrix n n ℂ) :
    brk s W (∑ k, p k • X k) (∑ k, p k • Y k) = ∑ k, p k * brk s W (X k) (Y k) := by
  simp only [brk, Matrix.mul_sum, Matrix.sum_mul, trace_sum, Matrix.mul_smul, Matrix.smul_mul,
    trace_smul, Complex.re_sum, Complex.smul_re, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-! ### Integral representation and joint convexity -/

theorem relEnt_integral (hX : X.PosDef) (hY : Y.PosDef) :
    IntegrableOn (fun s => psi s hX.1 hY.1 - X.trace.re / (1 + s)) (Ioi 0) ∧
      relEnt X Y = ∫ s in Ioi (0 : ℝ), (psi s hX.1 hY.1 - X.trace.re / (1 + s)) := by
  have hfun : (fun s => psi s hX.1 hY.1 - X.trace.re / (1 + s)) = fun s => ∑ i, ∑ j,
      (Complex.normSq (ovl hX.1 hY.1 i j) * hX.1.eigenvalues j) *
        (hX.1.eigenvalues j / (hY.1.eigenvalues i + s * hX.1.eigenvalues j) - 1 / (1 + s)) := by
    funext s
    rw [psi, trace_re_eq_sum hX.1, Finset.sum_div]
    have h : ∑ j, hX.1.eigenvalues j / (1 + s) =
        ∑ i, ∑ j, Complex.normSq (ovl hX.1 hY.1 i j) * hX.1.eigenvalues j / (1 + s) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_div, ← Finset.sum_mul, sum_normSq_ovl, one_mul]
    rw [h, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hint : ∀ i j, IntegrableOn (fun s : ℝ =>
      (Complex.normSq (ovl hX.1 hY.1 i j) * hX.1.eigenvalues j) *
        (hX.1.eigenvalues j / (hY.1.eigenvalues i + s * hX.1.eigenvalues j) - 1 / (1 + s)))
        (Ioi 0) := fun i j =>
    (scalar_integral (hX.eigenvalues_pos j) (hY.eigenvalues_pos i)).1.const_mul _
  rw [hfun]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j, ?_⟩
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hint i j),
    relEnt_eq_NS hX.1 hY.1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hint i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, (scalar_integral (hX.eigenvalues_pos j) (hY.eigenvalues_pos i)).2]

/-- **Joint convexity of the Umegaki relative entropy** (Lindblad 1974),
for positive definite matrices and arbitrary nonnegative weights. -/
theorem relEnt_jointly_convex {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : ∀ k, 0 ≤ p k)
    (X Y : ι → Matrix n n ℂ) (hX : ∀ k, (X k).PosDef) (hY : ∀ k, (Y k).PosDef)
    (hXm : (∑ k, p k • X k).PosDef) (hYm : (∑ k, p k • Y k).PosDef) :
    relEnt (∑ k, p k • X k) (∑ k, p k • Y k) ≤ ∑ k, p k * relEnt (X k) (Y k) := by
  obtain ⟨hint_m, heq_m⟩ := relEnt_integral hXm hYm
  have hk := fun k => relEnt_integral (hX k) (hY k)
  have hrhs : ∑ k, p k * relEnt (X k) (Y k) = ∫ s in Ioi (0 : ℝ),
      ∑ k, p k * (psi s (hX k).1 (hY k).1 - (X k).trace.re / (1 + s)) := by
    rw [integral_finsetSum _ (fun k _ => ((hk k).1.const_mul (p k)))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, ← (hk k).2]
  rw [heq_m, hrhs]
  refine setIntegral_mono_on hint_m
    (integrable_finsetSum _ fun k _ => (hk k).1.const_mul (p k)) measurableSet_Ioi
    fun s hs => ?_
  have hs0 : 0 ≤ s := le_of_lt (mem_Ioi.mp hs)
  obtain ⟨W, hW⟩ := exists_brk_eq hs0 hXm hYm
  have htr : (∑ k, p k • X k).trace.re = ∑ k, p k * (X k).trace.re := by
    simp only [trace_sum, trace_smul, Complex.re_sum, Complex.smul_re, smul_eq_mul]
  rw [← hW, brk_sum, htr, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have h1 := brk_le_psi hs0 W (hX k) (hY k)
  have h2 := mul_le_mul_of_nonneg_left h1 (hp k)
  calc p k * brk s W (X k) (Y k) - p k * (X k).trace.re / (1 + s)
      ≤ p k * psi s (hX k).1 (hY k).1 - p k * (X k).trace.re / (1 + s) := by linarith
    _ = p k * (psi s (hX k).1 (hY k).1 - (X k).trace.re / (1 + s)) := by ring

end Psi

end JointConvexity

section Twirl

/-!
## Part: CESC.Twirl: data processing under `Tr_A` from joint convexity

Standard twirling argument (monotonicity under partial trace goes back to Lindblad 1975).
For `A = ℂ^d`, the `d·2^d` unitaries
`G_{m,s} = g_{m,s} ⊗ 1_B`, `g_{m,s}|c⟩ = sgn(s c)|c + m⟩` (`m ∈ ℤ/d`, `s ∈ {±1}^d`) satisfy

  `∑_{m,s} G (X) G* = 2^d · (1_A ⊗ Tr_A X)`.

With unitary invariance and joint convexity of `D`,
`D(ρ_B‖τ_B) = D(1/d ⊗ ρ_B ‖ 1/d ⊗ τ_B) ≤ avg D(GρG*‖GτG*) = D(ρ‖τ)`.

Main result: `dpi_fin : DPIPartialTrace (Fin d) β` for every `d` and `β`.
-/

open scoped Matrix ComplexOrder MatrixOrder Kronecker



open Matrix

/-! ### Unitary invariance of the relative entropy -/

section UnitaryInv

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma mlog_conj (u : unitary (Matrix n n ℂ)) {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    mlog ((u : Matrix n n ℂ) * X * star (u : Matrix n n ℂ)) =
      (u : Matrix n n ℂ) * mlog X * star (u : Matrix n n ℂ) := by
  have hfun : ⇑(Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) u) =
      fun Z => (u : Matrix n n ℂ) * Z * star (u : Matrix n n ℂ) := by
    funext Z; exact Unitary.conjStarAlgAut_apply _ _
  have hcont : Continuous (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) u) := by
    rw [hfun]; exact (continuous_const.mul continuous_id).mul continuous_const
  have hsa : IsSelfAdjoint ((Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) u) X) := by
    rw [hfun]; exact hX.isSelfAdjoint.conjugate _
  have h := StarAlgHomClass.map_cfc (S := ℂ) (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) u)
    Real.log X (contOn _ X) hcont hX.isSelfAdjoint hsa
  rw [hfun] at h
  exact h.symm

lemma relEnt_conj (u : unitary (Matrix n n ℂ)) {X Y : Matrix n n ℂ} (hX : X.IsHermitian)
    (hY : Y.IsHermitian) :
    relEnt ((u : Matrix n n ℂ) * X * star (u : Matrix n n ℂ))
      ((u : Matrix n n ℂ) * Y * star (u : Matrix n n ℂ)) = relEnt X Y := by
  rw [relEnt, relEnt, mlog_conj u hX, mlog_conj u hY]
  have hu : star (u : Matrix n n ℂ) * (u : Matrix n n ℂ) = 1 := Unitary.coe_star_mul_self u
  have hc : ∀ Z : Matrix n n ℂ, star (u : Matrix n n ℂ) * ((u : Matrix n n ℂ) * Z) = Z :=
    fun Z => by rw [← Matrix.mul_assoc, hu, Matrix.one_mul]
  have e : (u : Matrix n n ℂ) * X * star (u : Matrix n n ℂ) *
      ((u : Matrix n n ℂ) * mlog X * star (u : Matrix n n ℂ) -
        (u : Matrix n n ℂ) * mlog Y * star (u : Matrix n n ℂ)) =
      (u : Matrix n n ℂ) * (X * (mlog X - mlog Y)) * star (u : Matrix n n ℂ) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hc]
  rw [e, trace_conj_unitary hu]

end UnitaryInv

/-! ### Relative entropy of `c · (1 ⊗ X)` -/

section LiftEnt

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

lemma lift_mul (X Y : Matrix β β ℂ) : lift α X * lift α Y = lift α (X * Y) :=
  ((liftHom (α := α) (β := β)).map_mul X Y).symm

lemma trace_lift (Z : Matrix β β ℂ) : (lift α Z).trace = (Fintype.card α : ℂ) * Z.trace := by
  rw [lift, trace_kronecker, trace_one]

lemma relEnt_smul_lift {c : ℝ} (hc : 0 < c) {X Y : Matrix β β ℂ} (hX : X.PosDef)
    (hY : Y.PosDef) :
    relEnt (c • lift α X) (c • lift α Y) = c * Fintype.card α * relEnt X Y := by
  rw [relEnt, mlog_smul (lift_posDef hX) hc, mlog_smul (lift_posDef hY) hc,
    mlog_lift hX.isHermitian, mlog_lift hY.isHermitian, add_sub_add_left_eq_sub, ← lift_sub,
    Matrix.smul_mul, lift_mul, trace_smul, trace_lift, Complex.smul_re, relEnt]
  simp only [smul_eq_mul, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
    sub_zero]
  ring

end LiftEnt

/-! ### The twirling family -/

section Twirl

variable {d : ℕ} [NeZero d] {β : Type*} [Fintype β] [DecidableEq β]

/-- `±1` from a Boolean. -/
def sgn (b : Bool) : ℂ := if b then 1 else -1

lemma sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]

lemma star_sgn (b : Bool) : star (sgn b) = sgn b := by cases b <;> simp [sgn]

lemma sgn_not (b : Bool) : sgn (!b) = -sgn b := by cases b <;> simp [sgn]

/-- `g_{m,s}|c⟩ = sgn(s c)|c + m⟩`, i.e. `g a c = sgn(s c)` iff `c = a - m`. -/
def gmat (m : Fin d) (s : Fin d → Bool) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun a c => if c = a - m then sgn (s c) else 0

lemma gmat_star_mul (m : Fin d) (s : Fin d → Bool) : star (gmat m s) * gmat m s = 1 := by
  ext c c'
  rw [Matrix.mul_apply, Fintype.sum_eq_single (c + m)]
  · simp only [gmat, Matrix.of_apply, Matrix.star_apply, add_sub_cancel_right, ite_true,
      star_sgn, Matrix.one_apply]
    by_cases h : c = c'
    · subst h; simp [sgn_mul_self]
    · simp [h, Ne.symm h]
  · intro a ha
    have : c ≠ a - m := fun h => ha (by rw [h, sub_add_cancel])
    simp [gmat, Matrix.star_apply, this]

lemma gmat_mul_star (m : Fin d) (s : Fin d → Bool) : gmat m s * star (gmat m s) = 1 := by
  ext a a'
  rw [Matrix.mul_apply, Fintype.sum_eq_single (a - m)]
  · simp only [gmat, Matrix.of_apply, Matrix.star_apply, ite_true, Matrix.one_apply, sub_left_inj]
    by_cases h : a = a'
    · subst h; simp [star_sgn, sgn_mul_self]
    · simp [h, Ne.symm h]
  · intro c hc
    simp [gmat, hc]

/-- `G_{m,s} = g_{m,s} ⊗ 1_B`. -/
def Gmat (k : Fin d × (Fin d → Bool)) : Matrix (Fin d × β) (Fin d × β) ℂ :=
  gmat k.1 k.2 ⊗ₖ (1 : Matrix β β ℂ)

lemma Gmat_star_mul (k : Fin d × (Fin d → Bool)) :
    star (Gmat (β := β) k) * Gmat k = 1 := by
  rw [Gmat, star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one,
    ← mul_kronecker_mul, ← star_eq_conjTranspose, gmat_star_mul, Matrix.one_mul,
    one_kronecker_one]

lemma Gmat_mul_star (k : Fin d × (Fin d → Bool)) :
    Gmat (β := β) k * star (Gmat k) = 1 := by
  rw [Gmat, star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one,
    ← mul_kronecker_mul, ← star_eq_conjTranspose, gmat_mul_star, Matrix.one_mul,
    one_kronecker_one]

/-- `G` as an element of the unitary group. -/
def Gunit (k : Fin d × (Fin d → Bool)) : unitary (Matrix (Fin d × β) (Fin d × β) ℂ) :=
  ⟨Gmat k, Unitary.mem_iff.mpr ⟨Gmat_star_mul k, Gmat_mul_star k⟩⟩

lemma Gmat_mul_apply (k : Fin d × (Fin d → Bool)) (X : Matrix (Fin d × β) (Fin d × β) ℂ)
    (p q : Fin d × β) :
    (Gmat k * X : Matrix (Fin d × β) (Fin d × β) ℂ) p q =
      sgn (k.2 (p.1 - k.1)) * X (p.1 - k.1, p.2) q := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (p.1 - k.1, p.2)]
  · simp [Gmat, gmat, Matrix.kroneckerMap_apply]
  · intro t ht
    by_cases h1 : t.1 = p.1 - k.1
    · have h2 : t.2 ≠ p.2 := fun h2 => ht (Prod.ext h1 h2)
      simp [Gmat, Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm h2)]
    · simp [Gmat, gmat, Matrix.kroneckerMap_apply, h1]

lemma mul_star_Gmat_apply (k : Fin d × (Fin d → Bool)) (X : Matrix (Fin d × β) (Fin d × β) ℂ)
    (p q : Fin d × β) :
    (X * star (Gmat k) : Matrix (Fin d × β) (Fin d × β) ℂ) p q =
      X p (q.1 - k.1, q.2) * sgn (k.2 (q.1 - k.1)) := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (q.1 - k.1, q.2)]
  · simp [Gmat, gmat, Matrix.kroneckerMap_apply, Matrix.star_apply, star_sgn]
  · intro t ht
    by_cases h1 : t.1 = q.1 - k.1
    · have h2 : t.2 ≠ q.2 := fun h2 => ht (Prod.ext h1 h2)
      simp [Gmat, Matrix.kroneckerMap_apply, Matrix.star_apply, Matrix.one_apply_ne (Ne.symm h2)]
    · simp [Gmat, gmat, Matrix.kroneckerMap_apply, Matrix.star_apply, h1]

lemma twirl_apply (k : Fin d × (Fin d → Bool)) (M : Matrix (Fin d × β) (Fin d × β) ℂ)
    (p q : Fin d × β) :
    (Gmat k * M * star (Gmat k) : Matrix (Fin d × β) (Fin d × β) ℂ) p q =
      sgn (k.2 (p.1 - k.1)) * sgn (k.2 (q.1 - k.1)) * M (p.1 - k.1, p.2) (q.1 - k.1, q.2) := by
  rw [Matrix.mul_assoc, Gmat_mul_apply, mul_star_Gmat_apply]
  ring

omit [NeZero d] in
lemma sign_sum (x y : Fin d) :
    ∑ s : Fin d → Bool, sgn (s x) * sgn (s y) = if x = y then (2 : ℂ) ^ d else 0 := by
  by_cases hxy : x = y
  · subst hxy
    simp only [sgn_mul_self, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; ring
  · simp only [hxy, ↓reduceIte]
    set F : (Fin d → Bool) → ℂ := fun s => sgn (s x) * sgn (s y) with hF
    have hinv : Function.Involutive (fun s : Fin d → Bool => Function.update s x (!s x)) := by
      intro s; funext z
      by_cases hz : z = x
      · subst hz; simp
      · simp [Function.update_of_ne hz]
    have hneg : ∀ s, F (Function.update s x (!s x)) = -F s := by
      intro s
      simp only [hF, Function.update_self, Function.update_of_ne (Ne.symm hxy), sgn_not]
      ring
    have hsum : ∑ s, F s = ∑ s, F (Function.update s x (!s x)) :=
      (Fintype.sum_equiv hinv.toPerm _ _ (fun s => rfl)).symm
    simp only [hneg, Finset.sum_neg_distrib] at hsum
    have : (2 : ℂ) * ∑ s, F s = 0 := by rw [two_mul]; nth_rewrite 2 [hsum]; ring
    simpa using this

lemma twirl_sum (M : Matrix (Fin d × β) (Fin d × β) ℂ) :
    ∑ k : Fin d × (Fin d → Bool), Gmat k * M * star (Gmat k) =
      ((2 : ℝ) ^ d) • lift (Fin d) (ptA M) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [Matrix.sum_apply, twirl_apply, Fintype.sum_prod_type]
  have hinner : ∀ m : Fin d, ∑ s : Fin d → Bool,
      sgn (s (a - m)) * sgn (s (a' - m)) * M (a - m, b) (a' - m, b') =
      (if a = a' then (2 : ℂ) ^ d else 0) * M (a - m, b) (a' - m, b') := by
    intro m
    rw [← Finset.sum_mul, sign_sum]
    simp only [sub_left_inj]
  simp only [hinner]
  rw [Matrix.smul_apply, lift_apply, ptA_apply]
  by_cases h : a = a'
  · subst h
    simp only [ite_true, Matrix.one_apply_eq, one_mul, ← Finset.mul_sum]
    rw [show (∑ m : Fin d, M (a - m, b) (a - m, b')) = ∑ c : Fin d, M (c, b) (c, b') from
      Fintype.sum_equiv (Equiv.subLeft a) _ _ (fun m => rfl)]
    simp [Complex.real_smul]
  · simp [h, Matrix.one_apply_ne h]

end Twirl

/-! ### Data processing under `Tr_A` -/

theorem dpi_fin (d : ℕ) (β : Type*) [Fintype β] [DecidableEq β] :
    DPIPartialTrace (Fin d) β := by
  intro ρ τ hρ hτ hρ1 _hτ1
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    exfalso
    have : ρ.trace = 0 := by simp [Matrix.trace]
    rw [this] at hρ1
    exact zero_ne_one hρ1
  have : NeZero d := ⟨hd.ne'⟩
  set K := Fin d × (Fin d → Bool)
  have hKcard : (Fintype.card K : ℝ) = d * 2 ^ d := by
    simp [K, Fintype.card_prod, Fintype.card_fun]
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hKpos : (0 : ℝ) < Fintype.card K := by rw [hKcard]; positivity
  set p : K → ℝ := fun _ => 1 / (Fintype.card K : ℝ) with hp
  set X : K → Matrix (Fin d × β) (Fin d × β) ℂ := fun k => Gmat k * ρ * star (Gmat k)
  set Y : K → Matrix (Fin d × β) (Fin d × β) ℂ := fun k => Gmat k * τ * star (Gmat k)
  have hinj : ∀ k : K, Function.Injective (Gmat (β := β) k).vecMul := by
    intro k v w h
    have := congrArg (fun z => z ᵥ* star (Gmat (β := β) k)) h
    simpa [Matrix.vecMul_vecMul, Gmat_mul_star] using this
  have hXpd : ∀ k, (X k).PosDef := fun k => by
    have := hρ.mul_mul_conjTranspose_same (hinj k)
    rwa [← star_eq_conjTranspose] at this
  have hYpd : ∀ k, (Y k).PosDef := fun k => by
    have := hτ.mul_mul_conjTranspose_same (hinj k)
    rwa [← star_eq_conjTranspose] at this
  have hmix : ∀ Z : Matrix (Fin d × β) (Fin d × β) ℂ,
      ∑ k, p k • (Gmat k * Z * star (Gmat k)) = (1 / (d : ℝ)) • lift (Fin d) (ptA Z) := by
    intro Z
    rw [← Finset.smul_sum, twirl_sum, smul_smul, hKcard]
    congr 1
    field_simp
  have hXm : (∑ k, p k • X k).PosDef := by
    rw [hmix]; exact (lift_posDef (ptA_posDef hρ)).smul (by positivity)
  have hYm : (∑ k, p k • Y k).PosDef := by
    rw [hmix]; exact (lift_posDef (ptA_posDef hτ)).smul (by positivity)
  have hjc := relEnt_jointly_convex p (fun _ => by positivity) X Y hXpd hYpd hXm hYm
  have hconj : ∀ k, relEnt (X k) (Y k) = relEnt ρ τ := fun k =>
    relEnt_conj (Gunit k) hρ.isHermitian hτ.isHermitian
  simp only [hconj] at hjc
  rw [hmix, hmix, relEnt_smul_lift (by positivity) (ptA_posDef hρ) (ptA_posDef hτ),
    Fintype.card_fin, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hjc
  have h1 : (1 / (d : ℝ)) * d = 1 := by field_simp
  have h2 : (Fintype.card K : ℝ) * (1 / (Fintype.card K : ℝ)) = 1 := by field_simp
  rw [h1, one_mul, h2, one_mul] at hjc
  exact hjc

end Twirl

/-- **Sharp continuity of quantum conditional entropy** (Berta–Costa Rico–Kossmann–Lami–Zeiss
2026, Thm 1.1 with `δ = ε`). -/
theorem proof : InfoTheory.Problems.ConditionalEntropySharpContinuity.Statement :=
  statement_of_dpi fun dA dB => dpi_fin dA (Fin dB)

end InfoTheory.Solutions.ConditionalEntropySharpContinuity
