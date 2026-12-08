import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.ThetaBody

/-! Compactness and the link to the orthonormal-representation definition of theta. -/

open scoped BigOperators Matrix MatrixOrder
open Set

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

variable {V : Type*} [Fintype V]

/-- Every finite real PSD matrix has a real Gram factor with one coordinate per index. -/
theorem exists_gram {I : Type*} [Fintype I] {A : Matrix I I ℝ} (h : A.PosSemidef) :
    ∃ b : I → I → ℝ, ∀ i j, A i j = ∑ k, b i k * b j k := by
  classical
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  refine ⟨fun i k => B k i, fun i j => ?_⟩
  rw [hB]
  simp [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply]

theorem thetaMatrix_isClosed (G : SimpleGraph V) : IsClosed {A | ThetaMatrix G A} := by
  let eval (i j : Option V) : Matrix (Option V) (Option V) ℝ → ℝ := fun A => A i j
  have hc (i j) : Continuous (eval i j) := (continuous_apply j).comp (continuous_apply i)
  have he :
      {A | ThetaMatrix G A} =
        {A : Matrix (Option V) (Option V) ℝ | A.PosSemidef} ∩
        ((eval none none) ⁻¹' {1} ∩
          ((⋂ v : V, {A | eval none (some v) A = eval (some v) (some v) A}) ∩
            ⋂ v : V, ⋂ w : V, ⋂ _ : G.Adj v w, (eval (some v) (some w)) ⁻¹' {0})) := by
    ext A
    simp [ThetaMatrix, eval]
  rw [he]
  exact IsClosed.inter isClosed_setOfPred_posSemidef
    ((isClosed_singleton.preimage (hc _ _)).inter
      ((isClosed_iInter fun _ => isClosed_eq (hc _ _) (hc _ _)).inter
        (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
          isClosed_singleton.preimage (hc _ _))))

theorem thetaMatrix_isCompact (G : SimpleGraph V) : IsCompact {A | ThetaMatrix G A} := by
  classical
  apply (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).matrix.of_isClosed_subset (thetaMatrix_isClosed G)
  intro A hA i j
  have hd (i : Option V) : A i i ≤ 1 := by
    cases i with
    | none => rw [hA.2.1]
    | some v => exact thetaBody_le_one ⟨A, hA, fun _ => rfl⟩ v
  obtain ⟨b, hb⟩ := exists_gram hA.1
  have hj (i : Option V) : ∑ k, b i k ^ 2 = A i i := by simp only [hb i i, sq]
  have hsq : (A i j)^2 ≤ 1 := by
    calc
      _ ≤ (∑ k, b i k ^ 2) * (∑ k, b j k ^ 2) := by
        rw [hb i j]
        exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ 1 := by
        rw [hj, hj, ← one_mul (1 : ℝ)]
        exact mul_le_mul (hd i) (hd j) (hA.1.diag_nonneg) zero_le_one
  change -1 ≤ A i j ∧ A i j ≤ 1
  constructor <;> nlinarith [sq_nonneg (A i j + 1), sq_nonneg (A i j - 1)]

/-- The body is the continuous image of a compact spectrahedron. -/
theorem thetaBody_isCompact (G : SimpleGraph V) : IsCompact {u | InThetaBody G u} := by
  let diag : Matrix (Option V) (Option V) ℝ → (V → ℝ) := fun A v => A (some v) (some v)
  have hc : Continuous diag := continuous_pi fun _ => (continuous_apply _).comp (continuous_apply _)
  convert (thetaMatrix_isCompact G).image hc using 1
  ext u
  simp only [mem_setOf_eq, mem_image, InThetaBody]
  exact ⟨fun ⟨A, hA, h⟩ => ⟨A, hA, funext h⟩,
    fun ⟨A, hA, h⟩ => ⟨A, hA, congrFun h⟩⟩

/-- Positive weights in the complementary theta body give an orthonormal
representation with exactly those squared handle overlaps. -/
theorem thetaBody_positive_rep {G : SimpleGraph V} {w : V → ℝ}
    (hw : InThetaBody Gᶜ w) (hp : ∀ v, 0 < w v) :
    ∃ (a : V → Fin (Fintype.card (Option V)) → ℝ) (c : Fin (Fintype.card (Option V)) → ℝ),
      IsOrthonormalRep G _ a ∧ (∑ k, (c k)^2 = 1) ∧
      ∀ v, (∑ k, c k * a v k)^2 = w v := by
  classical
  rcases hw with ⟨A, ⟨hA, h00, h0v, he⟩, hvv⟩
  obtain ⟨b, hb⟩ := exists_gram hA
  let e := (Fintype.equivFin (Option V)).symm
  let a (v : V) (k : Fin (Fintype.card (Option V))) := b (some v) (e k) / Real.sqrt (w v)
  let c (k : Fin (Fintype.card (Option V))) := b none (e k)
  have hs (i j : Option V) : ∑ k, b i (e k) * b j (e k) = A i j :=
    (e.sum_comp (fun k => b i k * b j k)).trans (hb i j).symm
  refine ⟨a, c, ⟨fun v => ?_, fun v z hvz hn => ?_⟩, ?_, fun v => ?_⟩
  · simp only [a, div_pow, ← Finset.sum_div, Real.sq_sqrt (hp v).le, sq (b _ _)]
    rw [hs, hvv, div_self (hp v).ne']
  · simp only [a, div_mul_div_comm, ← Finset.sum_div]
    rw [hs, he _ _ ⟨hvz, hn⟩, zero_div]
  · simpa only [c, sq] using (hs none none).trans h00
  · simp only [a, c, ← mul_div_assoc, ← Finset.sum_div]
    rw [hs, h0v, hvv, div_pow, Real.sq_sqrt (hp v).le, pow_two,
      mul_div_cancel_right₀ _ (hp v).ne']

private theorem constant_weight_feasible (G : SimpleGraph V) [Nonempty V] :
    InThetaBody Gᶜ (fun _ => ((Fintype.card V : ℝ)⁻¹)) := by
  classical
  let N : ℕ := Fintype.card V
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr Fintype.card_pos
  let e := Fintype.equivFin V
  let a (v : V) (i : Fin N) : ℝ := if i = e v then 1 else 0
  let c (_ : Fin N) : ℝ := (Real.sqrt N)⁻¹
  have ha : IsOrthonormalRep G N a := by
    constructor
    · intro v
      simp [a]
    · intro v z hvz _
      simp [a, hvz.symm]
  have hc : ∑ k, c k ^ 2 = 1 := by
    simp [c, inv_pow, Real.sq_sqrt hN.le, nsmul_eq_mul, N, hN.ne']
  simpa [a, c, inv_pow, Real.sq_sqrt hN.le, N] using thetaBody_of_rep ha hc

/-- The reciprocal of the largest feasible constant weight is the frozen
orthonormal-representation theta, and a witness attains that weight. -/
theorem lovaszTheta_constant [Nonempty V] (G : SimpleGraph V) :
    ∃ s : ℝ, 0 < s ∧ InThetaBody Gᶜ (fun _ => s) ∧
      lovaszTheta G = s⁻¹ ∧ ∀ t, InThetaBody Gᶜ (fun _ => t) → t ≤ s := by
  classical
  let C : Set ℝ := (fun t : ℝ => fun _ : V => t) ⁻¹' {w | InThetaBody Gᶜ w}
  have hc : IsClosed C := (thetaBody_isCompact Gᶜ).isClosed.preimage
    (continuous_pi fun _ => continuous_id)
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hmem : (Fintype.card V : ℝ)⁻¹ ∈ C := constant_weight_feasible G
  have hbdd : BddAbove C := ⟨1, fun _ ht => thetaBody_le_one ht (Classical.arbitrary V)⟩
  let s := sSup C
  have hs : s ∈ C := hc.csSup_mem ⟨_, hmem⟩ hbdd
  have hspos := hpos.trans_le (le_csSup hbdd hmem)
  have hmax (t : ℝ) (ht : t ∈ C) : t ≤ s := le_csSup hbdd ht
  refine ⟨s, hspos, hs, le_antisymm ?_ ?_, hmax⟩
  · obtain ⟨a, c, ha, hc, hv⟩ := thetaBody_positive_rep hs (fun _ => hspos)
    apply csInf_le (InfoTheory.Known.lovaszTheta_set_bddBelow G)
    refine ⟨_, a, c, ha, hc, fun v => ⟨?_, ?_⟩⟩
    · intro hz
      have hv' := hv v
      rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hv'
      exact hspos.ne' hv'.symm
    · rw [hv, one_div]
  · apply le_csInf (InfoTheory.Known.lovaszTheta_set_nonempty G)
    rintro t ⟨d, a, c, ha, hc, hv⟩
    obtain ⟨v⟩ := ‹Nonempty V›
    have ht : 0 < t := (div_pos one_pos (sq_pos_of_ne_zero (hv v).1)).trans_le (hv v).2
    have hm (v : V) : t⁻¹ ≤ (∑ k, c k * a v k)^2 := by
      rw [inv_le_iff_one_le_mul₀ ht, mul_comm]
      exact (div_le_iff₀ (sq_pos_of_ne_zero (hv v).1)).mp (hv v).2
    exact inv_le_of_inv_le₀ ht (hmax _ (thetaBody_downward (thetaBody_of_rep ha hc)
      (fun _ => (inv_pos.mpr ht).le) hm))

/-- A witness can be pulled back to a subset of another graph and extended by
zero whenever adjacency is respected on that subset. -/
theorem thetaBody_extend {U : Type*} {G : SimpleGraph V} {H : SimpleGraph U}
    (s : U → Prop) [DecidablePred s] (f : U → V)
    (hf : ∀ a b, H.Adj a b → s a → s b → G.Adj (f a) (f b))
    {u : V → ℝ} (hu : InThetaBody G u) :
    InThetaBody H (fun a => if s a then u (f a) else 0) := by
  rcases hu with ⟨A, ⟨hp, h00, h0, he⟩, hd⟩
  obtain ⟨b, hb⟩ := exists_gram hp
  let c : Option U → Option V → ℝ :=
    fun i => i.elim (b none) (fun a k => if s a then b (some (f a)) k else 0)
  let B : Matrix (Option U) (Option U) ℝ := Matrix.of fun i j => ∑ k, c i k * c j k
  refine ⟨B, ⟨posSemidef_gram c, ?_, ?_, ?_⟩, ?_⟩
  · simpa [B, c] using (hb none none).symm.trans h00
  · intro a
    by_cases h : s a
    · simpa only [B, Matrix.of_apply, c, Option.elim_some, Option.elim_none, if_pos h, ← hb] using h0 (f a)
    · simp [B, c, h]
  · intro a z haz
    by_cases ha : s a <;> by_cases hz : s z
    · simpa only [B, Matrix.of_apply, c, Option.elim_some, if_pos ha, if_pos hz, ← hb] using he _ _ (hf _ _ haz ha hz)
    · simp [B, c, hz]
    · simp [B, c, ha]
    · simp [B, c, ha]
  · intro a
    by_cases h : s a
    · simpa only [B, Matrix.of_apply, c, Option.elim_some, if_pos h, ← hb] using hd (f a)
    · simp [B, c, h]

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse
