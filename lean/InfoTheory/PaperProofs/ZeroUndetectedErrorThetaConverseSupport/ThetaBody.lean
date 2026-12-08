import InfoTheory.Known.ZeroError
import Mathlib.Analysis.Matrix.Order

/-! The theta body with zeros on the edges of the given graph. -/

open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

variable {V : Type*} [Fintype V]

/-- The witnesses for the theta body, with `none` indexing the unit handle. -/
def ThetaMatrix (G : SimpleGraph V) (A : Matrix (Option V) (Option V) ℝ) : Prop :=
  A.PosSemidef ∧ A none none = 1 ∧
    (∀ v, A none (some v) = A (some v) (some v)) ∧
    ∀ v w, G.Adj v w → A (some v) (some w) = 0

/-- The theta body of a graph, in the edge-zero convention. -/
def InThetaBody (G : SimpleGraph V) (u : V → ℝ) : Prop :=
  ∃ A, ThetaMatrix G A ∧ ∀ v, A (some v) (some v) = u v

theorem psd_comm {I : Type*} {A : Matrix I I ℝ} (hA : A.PosSemidef) (i j : I) :
    A i j = A j i := by
  have h := congrFun (congrFun hA.isHermitian.eq j) i
  simpa using h

/-- A bordered diagonal PSD matrix has at most one unit of total weight. -/
theorem sum_le_one_of_bordered {u : V → ℝ} {A : Matrix (Option V) (Option V) ℝ}
    (hA : A.PosSemidef) (h00 : A none none = 1)
    (h0 : ∀ v, A none (some v) = u v) (hd : ∀ v, A (some v) (some v) = u v)
    (hz : ∀ v w, v ≠ w → A (some v) (some w) = 0) :
    ∑ v, u v ≤ 1 := by
  classical
  let s : Option V → ℝ := fun i => i.elim (-1) fun _ => 1
  have h := hA.dotProduct_mulVec_nonneg s
  have hrow (v : V) : ∑ w : V, A (some v) (some w) = u v := by
    rw [Finset.sum_eq_single v]
    · exact hd v
    · intro w _ hw
      exact hz v w hw.symm
    · simp
  have hcol (v : V) : A (some v) none = u v := (psd_comm hA _ _).trans (h0 v)
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_option, star_trivial, s, Option.elim_none,
    Option.elim_some, mul_one, mul_neg_one, neg_one_mul, h00, h0, hrow, hcol,
    neg_add_cancel, mul_zero, Finset.sum_const_zero, add_zero] at h
  linarith

/-- Weak antiblocking, by the Schur product of the two witnesses. -/
theorem thetaBody_dot_le_one {G : SimpleGraph V} {u w : V → ℝ}
    (hu : InThetaBody G u) (hw : InThetaBody Gᶜ w) :
    ∑ v, u v * w v ≤ 1 := by
  rcases hu with ⟨A, ⟨hA, ha00, ha0, ha⟩, had⟩
  rcases hw with ⟨B, ⟨hB, hb00, hb0, hb⟩, hbd⟩
  refine sum_le_one_of_bordered (hA.hadamard hB) (by simp [ha00, hb00])
    (fun v => by simp [ha0, hb0, had, hbd]) (fun v => by simp [had, hbd]) ?_
  intro v z hvz
  by_cases h : G.Adj v z
  · simp [ha _ _ h]
  · simp [hb _ _ ((G.compl_adj _ _).mpr ⟨hvz, h⟩)]

omit [Fintype V] in
theorem thetaBody_nonneg {G : SimpleGraph V} {u : V → ℝ} (hu : InThetaBody G u) (v : V) :
    0 ≤ u v := by
  rcases hu with ⟨A, hA, hdiag⟩
  rw [← hdiag v]
  exact hA.1.diag_nonneg

omit [Fintype V] in
/-- Pull back a theta witness along a map that preserves adjacency. -/
theorem thetaBody_pullback {U : Type*} {G : SimpleGraph V} {H : SimpleGraph U}
    (f : U → V) (hf : ∀ i j, H.Adj i j → G.Adj (f i) (f j))
    {u : V → ℝ} (hu : InThetaBody G u) : InThetaBody H (u ∘ f) := by
  rcases hu with ⟨A, ⟨hp, hh, h0, he⟩, hd⟩
  exact ⟨A.submatrix (Option.map f) (Option.map f),
    ⟨hp.submatrix _, hh, fun i => h0 (f i), fun i j hij => he _ _ (hf i j hij)⟩,
    fun i => hd (f i)⟩

omit [Fintype V] in
/-- The characteristic function of any independent set belongs to the theta body. -/
theorem thetaBody_indicator {G : SimpleGraph V} (s : V → Prop) [DecidablePred s]
    (hs : ∀ i j, G.Adj i j → s i → ¬ s j) :
    InThetaBody G (fun i => if s i then 1 else 0) := by
  let a : Option V → ℝ := fun v => v.elim 1 (fun i => if s i then 1 else 0)
  have hd (i : V) : a (some i) * a (some i) = a (some i) := by
    by_cases h : s i <;> simp [a, h]
  refine ⟨Matrix.vecMulVec a a, ⟨?_, by simp [Matrix.vecMulVec_apply, a], fun i => ?_, fun i j hij => ?_⟩, hd⟩
  · simpa using Matrix.posSemidef_vecMulVec_self_star a
  · simpa [Matrix.vecMulVec_apply, a] using (hd i).symm
  · by_cases h : s i
    · simp [Matrix.vecMulVec_apply, a, h, hs i j hij h]
    · simp [Matrix.vecMulVec_apply, a, h]

theorem thetaBody_le_one {G : SimpleGraph V} {u : V → ℝ} (hu : InThetaBody G u) (v : V) :
    u v ≤ 1 := by
  classical
  have h := thetaBody_indicator (G := Gᶜ) (fun i => i = v) (by
    rintro i j hij rfl rfl
    exact (Gᶜ).loopless.irrefl _ hij)
  simpa [mul_ite] using thetaBody_dot_le_one hu h

/-- Gram matrices of real vectors indexed by a finite coordinate type. -/
theorem posSemidef_gram {I J : Type*} [Fintype J] (a : I → J → ℝ) :
    (Matrix.of fun i j => ∑ k, a i k * a j k).PosSemidef := by
  convert Matrix.posSemidef_self_mul_conjTranspose (Matrix.of a) using 1
  ext i j
  simp [Matrix.mul_apply]

omit [Fintype V] in
theorem thetaBody_of_rep {G : SimpleGraph V} {d : ℕ} {a : V → Fin d → ℝ}
    {c : Fin d → ℝ} (ha : IsOrthonormalRep G d a) (hc : ∑ k, (c k)^2 = 1) :
    InThetaBody Gᶜ (fun v => (∑ k, c k * a v k)^2) := by
  let t (v : V) := ∑ k, c k * a v k
  let b : Option V → Fin d → ℝ := fun i => i.elim c (fun v k => t v * a v k)
  have hd (v : V) : ∑ k, b (some v) k * b (some v) k = t v ^ 2 := by
    change ∑ k, (t v * a v k) * (t v * a v k) = _
    calc
      _ = ∑ k, t v ^ 2 * (a v k)^2 := by
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = _ := by rw [← Finset.mul_sum, ha.1, mul_one]
  refine ⟨Matrix.of (fun i j => ∑ k, b i k * b j k),
    ⟨posSemidef_gram b, ?_, fun v => ?_, fun v w hvw => ?_⟩, hd⟩
  · simpa only [Matrix.of_apply, b, Option.elim_none, ← sq] using hc
  · change ∑ k, c k * (t v * a v k) = ∑ k, b (some v) k * b (some v) k
    rw [hd]
    simp_rw [show ∀ k, c k * (t v * a v k) = t v * (c k * a v k) by intros; ring,
      ← Finset.mul_sum]
    exact (sq (t v)).symm
  · change ∑ k, (t v * a v k) * (t w * a w k) = 0
    simp_rw [show ∀ k, (t v * a v k) * (t w * a w k) = (t v * t w) * (a v k * a w k)
      by intros; ring, ← Finset.mul_sum, ha.2 v w hvw.1 hvw.2, mul_zero]

omit [Fintype V] in
/-- The theta body is closed under decreasing nonnegative coordinates. -/
theorem thetaBody_downward {G : SimpleGraph V} {u z : V → ℝ} (hu : InThetaBody G u)
    (hz : ∀ v, 0 ≤ z v) (hzu : ∀ v, z v ≤ u v) : InThetaBody G z := by
  classical
  rcases hu with ⟨A, ⟨hA, h00, h0, he⟩, hd⟩
  let r : Option V → ℝ := fun i => i.elim 1 (fun v => z v / u v)
  have hn (i : Option V) : 0 ≤ r i := by
    cases i with
    | none => exact zero_le_one
    | some v => exact div_nonneg (hz v) ((hz v).trans (hzu v))
  have hl (i : Option V) : r i ≤ 1 := by
    cases i with
    | none => exact le_rfl
    | some v =>
      rcases eq_or_lt_of_le ((hz v).trans (hzu v)) with h | h
      · simp [r, ← h]
      · exact (div_le_one h).mpr (hzu v)
  let B := Matrix.vecMulVec r r + Matrix.diagonal (fun i => r i * (1 - r i))
  have hB : B.PosSemidef := by
    exact (show (Matrix.vecMulVec r r).PosSemidef by
      simpa using Matrix.posSemidef_vecMulVec_self_star r).add
      (Matrix.PosSemidef.diagonal fun i => mul_nonneg (hn i) (sub_nonneg.mpr (hl i)))
  have hdiag (i : Option V) : B i i = r i := by
    simp only [B, Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.diagonal_apply_eq]
    ring
  have hborder (v : V) : B none (some v) = r (some v) := by
    simp [B, Matrix.vecMulVec_apply, Matrix.diagonal_apply_ne, r]
  refine ⟨A ⊙ B, ⟨hA.hadamard hB, by simp [h00, hdiag, r],
    fun v => by simp [hborder, hdiag, h0], fun v w hvw => by simp [he _ _ hvw]⟩, ?_⟩
  intro v
  rw [Matrix.hadamard_apply, hd, hdiag]
  change u v * (z v / u v) = z v
  by_cases h : u v = 0
  · have h' : z v = 0 := le_antisymm (by simpa [h] using hzu v) (hz v)
    simp [h, h']
  · exact mul_div_cancel₀ _ h

omit [Fintype V] in
/-- Convexity follows from the affine entries of the spectrahedral witness. -/
theorem thetaBody_convex (G : SimpleGraph V) : Convex ℝ {u | InThetaBody G u} := by
  intro u hu z hz a b ha hb hab
  rcases hu with ⟨A, ⟨hA, h00, h0, he⟩, hd⟩
  rcases hz with ⟨B, ⟨hB, h00', h0', he'⟩, hd'⟩
  refine ⟨a • A + b • B, ⟨(hA.smul ha).add (hB.smul hb), ?_, ?_, ?_⟩, ?_⟩
  · simpa [Matrix.smul_apply, h00, h00'] using hab
  · intro v
    simp [Matrix.smul_apply, h0, h0']
  · intro v w hvw
    simp [Matrix.smul_apply, he _ _ hvw, he' _ _ hvw]
  · intro v
    simp [Matrix.smul_apply, hd, hd']

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse
