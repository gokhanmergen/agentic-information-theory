import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.Antiblocker

/-! Strict rational witnesses are dense in the theta spectrahedron. -/

open scoped BigOperators Matrix MatrixOrder Classical

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

variable {I : Type*} [Fintype I] [Nonempty I]

private theorem posDef_of_close {A : Matrix I I ℝ} (hA : A.PosDef) :
    ∃ δ > 0, ∀ B : Matrix I I ℝ, B.IsHermitian → (∀ i j, |B i j - A i j| < δ) → B.PosDef := by
  classical
  obtain ⟨r, hr, hrA⟩ := (CFC.exists_pos_algebraMap_le_iff A).mpr
    (fun _ hx => hA.isStrictlyPositive.spectrum_pos hx)
  let n := (Fintype.card I : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let δ := r / (2*n)
  refine ⟨δ, div_pos hr (by positivity), fun B hB hclose => ?_⟩
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hB ?_
  intro x hx
  have hxp : 0 < ∑ i, (x i)^2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact (sq_pos_of_ne_zero hi).trans_le
      (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i))
  have hQ := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hrA)).dotProduct_mulVec_nonneg x
  have hlow : r * ∑ i, (x i)^2 ≤ ∑ i, ∑ j, x i * (A i j * x j) := by
    have hrI : algebraMap ℝ (Matrix I I ℝ) r = r • (1 : Matrix I I ℝ) :=
      by rw [Algebra.smul_def, mul_one]
    rw [hrI] at hQ
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul] at hQ
    simp only [dotProduct, ← sq, Matrix.mulVec, Finset.mul_sum] at hQ
    rw [← Finset.mul_sum] at hQ
    exact sub_nonneg.mp hQ
  have hδ : 0 ≤ δ := div_nonneg hr.le (by positivity)
  have hb (i j : I) : x i * ((A i j - B i j) * x j) ≤ (δ/2) * ((x i)^2 + (x j)^2) := by
    calc
      _ ≤ |x i| * (|A i j - B i j| * |x j|) := by
        simpa only [abs_mul] using le_abs_self (x i * ((A i j - B i j) * x j))
      _ ≤ |x i| * (δ * |x j|) := by
        rw [abs_sub_comm]
        gcongr
        exact (hclose i j).le
      _ = δ * (|x i| * |x j|) := by ring
      _ ≤ δ * (((x i)^2 + (x j)^2)/2) := by
        apply mul_le_mul_of_nonneg_left _ hδ
        nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
      _ = _ := by ring
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hb i j))
  have he :
      (∑ i, ∑ j, (δ/2) * ((x i)^2 + (x j)^2)) = (r/2) * ∑ i, (x i)^2 := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => δ / 2 * (x j)^2)]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, ← Finset.mul_sum]
    have hcoef : n * (δ/2) = r/4 := by
      dsimp [δ]
      field_simp [hn.ne']
      ring
    change n * (δ / 2) * (∑ i, (x i)^2) + n * (δ / 2) * (∑ i, (x i)^2) = _
    rw [hcoef]
    ring
  rw [he] at hsum
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib] at hsum
  simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
  have hprod := mul_pos (half_pos hr) hxp
  linarith

variable {V : Type*} [Fintype V]

private noncomputable def rationalProjection (G : SimpleGraph V) (C : Matrix (Option V) (Option V) ℚ) :
    Matrix (Option V) (Option V) ℚ :=
  Matrix.of fun i j => match i, j with
    | none, none => 1
    | none, some v => C (some v) (some v)
    | some v, none => C (some v) (some v)
    | some v, some w =>
      if G.Adj v w then 0 else (C (some v) (some w) + C (some w) (some v)) / 2

private theorem exists_rat_posDef_close (G : SimpleGraph V)
    {A : Matrix (Option V) (Option V) ℝ} (hA : ThetaMatrix G A) (hp : A.PosDef)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : Matrix (Option V) (Option V) ℚ,
      let B := C.map fun q => (q : ℝ)
      ThetaMatrix G B ∧ B.PosDef ∧ ∀ i j, |B i j - A i j| < ε := by
  classical
  obtain ⟨δ, hδ, hstab⟩ := posDef_of_close hp
  let t := min δ ε
  have ht : 0 < t := lt_min hδ hε
  have hr (i j : Option V) : ∃ q : ℚ, |(q : ℝ) - A i j| < t := by
    obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn
      (show A i j - t < A i j + t by linarith)
    exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose C hC using hr
  let D := rationalProjection G (Matrix.of C)
  let B : Matrix (Option V) (Option V) ℝ := D.map fun q => (q : ℝ)
  have hb (i j) : |B i j - A i j| < t := by
    cases i with
    | none =>
      cases j with
      | none => simpa [B, D, rationalProjection, hA.2.1] using ht
      | some j => simpa [B, D, rationalProjection, hA.2.2.1 j] using hC (some j) (some j)
    | some i =>
      cases j with
      | none => simpa [B, D, rationalProjection, ← psd_comm hA.1 none (some i), hA.2.2.1 i]
          using hC (some i) (some i)
      | some j =>
        by_cases h : G.Adj i j
        · simpa [B, D, rationalProjection, h, hA.2.2.2 _ _ h] using ht
        · have h₁ := abs_lt.mp (hC (some i) (some j))
          have h₂ := abs_lt.mp (hC (some j) (some i))
          rw [psd_comm hA.1 (some j) (some i)] at h₂
          apply abs_lt.mpr
          simp [B, D, rationalProjection, h]
          constructor <;> linarith
  have hsym : B.IsHermitian := by
    ext i j
    cases i <;> cases j <;>
      simp [B, D, rationalProjection, SimpleGraph.adj_comm, add_comm]
  have hpB := hstab B hsym (fun i j => (hb i j).trans_le (min_le_left _ _))
  refine ⟨D, ⟨hpB.posSemidef, ?_, ?_, ?_⟩, hpB, fun i j => (hb i j).trans_le (min_le_right _ _)⟩
  · simp [B, D, rationalProjection]
  · intro v
    simp [B, D, rationalProjection]
  · intro v w h
    simp [B, D, rationalProjection, h]

/-- Every feasible theta witness admits arbitrarily close rational positive
definite witnesses with all the same affine constraints. -/
theorem rational_thetaMatrix_dense (G : SimpleGraph V)
    {A : Matrix (Option V) (Option V) ℝ} (hA : ThetaMatrix G A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : Matrix (Option V) (Option V) ℚ,
      let B := C.map fun q => (q : ℝ)
      ThetaMatrix G B ∧ B.PosDef ∧ ∀ i j, |B i j - A i j| < ε := by
  classical
  obtain ⟨S, hS, hSp⟩ := exists_posDef_thetaMatrix G
  let b := 1 + ∑ i, ∑ j, |S i j - A i j|
  have hb : 0 < b := by
    have h : 0 ≤ ∑ i, ∑ j, |S i j - A i j| :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
    dsimp [b]
    linarith
  let t := min (1 / 2 : ℝ) (ε / (4 * b))
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have ht' : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let T := (1 - t) • A + t • S
  have hTp : T.PosDef := Matrix.PosDef.posSemidef_add (hA.1.smul (sub_nonneg.mpr ht')) (hSp.smul ht)
  have hT : ThetaMatrix G T := by
    refine ⟨hTp.posSemidef, ?_, ?_, ?_⟩
    · simp [T, Matrix.smul_apply, hA.2.1, hS.2.1]
    · intro v
      simp [T, Matrix.smul_apply, hA.2.2.1 v, hS.2.2.1 v]
    · intro v w h
      simp [T, Matrix.smul_apply, hA.2.2.2 _ _ h, hS.2.2.2 _ _ h]
  have hnear (i j) : |T i j - A i j| ≤ ε/4 := by
    have he : T i j - A i j = t * (S i j - A i j) := by
      simp only [T, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [he, abs_mul, abs_of_pos ht]
    have hsmall : |S i j - A i j| ≤ b := by
      have hl := (Finset.single_le_sum (fun k (_ : k ∈ Finset.univ) => abs_nonneg
        (S i k - A i k)) (Finset.mem_univ j)).trans (Finset.single_le_sum
        (fun k (_ : k ∈ Finset.univ) => Finset.sum_nonneg
          (fun l _ => abs_nonneg (S k l - A k l))) (Finset.mem_univ i))
      dsimp [b]
      linarith
    calc
      _ ≤ t * b := mul_le_mul_of_nonneg_left hsmall ht.le
      _ ≤ (ε / (4*b)) * b := mul_le_mul_of_nonneg_right (min_le_right _ _) hb.le
      _ = _ := by field_simp
  obtain ⟨C, hc, hp, hC⟩ := exists_rat_posDef_close G hT hTp (half_pos hε)
  refine ⟨C, hc, hp, fun i j => ?_⟩
  have h := abs_add_le (↑(C i j) - T i j) (T i j - A i j)
  rw [sub_add_sub_cancel] at h
  have hh := hC i j
  change |↑(C i j) - T i j| < ε / 2 at hh
  exact h.trans_lt (by linarith [hnear i j])

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse
