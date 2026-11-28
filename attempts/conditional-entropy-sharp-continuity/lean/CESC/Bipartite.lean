import CESC.Basic

/-!
# CESC.Bipartite: partial trace, `1 ⊗ Y`, and the pinching inequality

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

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CESC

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

end CESC
