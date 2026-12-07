import InfoTheory.PaperProofs.ShannonUnionProductAntiflagSupport.AntiflagMatrices

/-! A spectral bound by extending a zero-marginal eigenvector to all point–hyperplane pairs. -/

namespace InfoTheory.PaperProofs.ShannonUnionProductAntiflag

open Matrix
open scoped Matrix Classical

noncomputable section

variable {F : Type*} [Field F] [Finite F] {n : ℕ}

local notation "P" => ProjectivePoint F (n + 2)
local notation "A" => Antiflag F (n + 2)
local notation "q" => (Nat.card F : ℝ)
local notation "k" => (projectiveCount F (n + 1) : ℝ)
local notation "s" => (q ^ n)
local notation "l" => (projectiveCount F n : ℝ)
local notation "K" => (incidenceMatrix (F := F) (n := n))
local notation "D" => (crossMatrix (F := F) (n := n))
local notation "E₁" => (pointFiberMatrix (F := F) (n := n))
local notation "E₂" => (hyperplaneFiberMatrix (F := F) (n := n))
local notation "λ₀" => (s * Real.sqrt s)

private theorem sum_mulVec {X Y : Type*} [Fintype X] [Fintype Y]
    (M : Matrix X Y ℝ) (x : Y → ℝ) :
    (∑ i, (M *ᵥ x) i) = ∑ j, (∑ i, M i j) * x j := by
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_comm

private theorem K_sq_vec (x : P → ℝ) (hx : ∑ p, x p = 0) : K *ᵥ K *ᵥ x = s • x := by
  rw [mulVec_mulVec, incidenceMatrix_sq, add_mulVec, smul_mulVec, one_mulVec]
  have hJ : (allOnes : Matrix P P ℝ) *ᵥ x = 0 := by
    ext i
    simpa [Matrix.mulVec, dotProduct, allOnes] using hx
  rw [smul_mulVec, hJ, smul_zero, add_zero]

private theorem K_sum_sq (x : P → ℝ) (hx : ∑ p, x p = 0) :
    (∑ p, (K *ᵥ x) p ^ 2) = s * ∑ p, x p ^ 2 := by
  calc
    _ = (K *ᵥ x) ⬝ᵥ (Kᵀ *ᵥ x) := by rw [incidenceMatrix_transpose]; simp [dotProduct, pow_two]
    _ = x ⬝ᵥ (K *ᵥ K *ᵥ x) := by
      rw [dotProduct_transpose_mulVec, dotProduct_comm]
    _ = _ := by rw [K_sq_vec x hx, dotProduct_smul]; simp [dotProduct, pow_two]

private def extendAntiflag (x : A → ℝ) : Matrix P P ℝ :=
  fun p h => if hi : ¬incident p h then x ⟨(p,h), hi⟩ else 0

omit [Finite F] in
@[simp] private theorem extend_value (x : A → ℝ) (a : A) :
    extendAntiflag x a.val.1 a.val.2 = x a := by
  simp only [extendAntiflag, dite_eq_left a.property]
  rfl

private theorem sum_extend (x : A → ℝ) (f : P × P → ℝ) :
    (∑ z : P × P, f z * extendAntiflag x z.1 z.2) =
      ∑ a : A, f a.val * x a := by
  let S := (Finset.univ : Finset (P × P)).filter fun z => ¬incident z.1 z.2
  calc
    _ = ∑ z ∈ S, f z * extendAntiflag x z.1 z.2 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro z _ hz
      have h : ¬¬incident z.1 z.2 := fun hz' => hz (by simp [S, hz'])
      simp [extendAntiflag, h]
    _ = ∑ a : A, f a.val * extendAntiflag x a.val.1 a.val.2 :=
      Finset.sum_subtype S (fun z => by simp [S]) _
    _ = _ := by simp

private theorem extend_row (x : A → ℝ) (p : P) :
    (∑ h, extendAntiflag x p h) = (E₁ᵀ *ᵥ x) p := by
  have h := sum_extend x (fun z => if z.1 = p then 1 else 0)
  simpa [Fintype.sum_prod_type, Matrix.mulVec, dotProduct, pointFiberMatrix, ite_mul] using h

private theorem extend_col (x : A → ℝ) (h : P) :
    (∑ p, extendAntiflag x p h) = (E₂ᵀ *ᵥ x) h := by
  have he := sum_extend x (fun z => if z.2 = h then 1 else 0)
  simpa [Fintype.sum_prod_type, Matrix.mulVec, dotProduct, hyperplaneFiberMatrix, ite_mul] using he

private theorem extend_norm (x : A → ℝ) :
    (∑ p, ∑ h, extendAntiflag x p h ^ 2) = ∑ a, x a ^ 2 := by
  simpa [Fintype.sum_prod_type, sq] using
    sum_extend x (fun z => extendAntiflag x z.1 z.2)

private theorem extend_action (x : A → ℝ) (a : A) :
    (K * (extendAntiflag x)ᵀ * K) a.val.1 a.val.2 = (D *ᵥ x) a := by
  calc
    _ = ∑ z : P × P, (K a.val.1 z.2 * K z.1 a.val.2) * extendAntiflag x z.1 z.2 := by
      rw [Fintype.sum_prod_type, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro p _
      rw [Matrix.mul_apply, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro h _
      change K a.val.1 h * extendAntiflag x p h * K p a.val.2 = _
      ring
    _ = ∑ b : A, (K a.val.1 b.val.2 * K b.val.1 a.val.2) * x b :=
      sum_extend x _
    _ = _ := by
      rw [Matrix.mulVec, dotProduct]
      apply Finset.sum_congr rfl
      intro b _
      by_cases h₁ : incident a.val.1 b.val.2 <;>
        by_cases h₂ : incident b.val.1 a.val.2 <;> simp [crossMatrix, incidenceMatrix, h₁, h₂]

private theorem extend_action_norm (x : A → ℝ)
    (hr : ∀ p, (E₁ᵀ *ᵥ x) p = 0) (hc : ∀ h, (E₂ᵀ *ᵥ x) h = 0) :
    (∑ p, ∑ h, (K * (extendAntiflag x)ᵀ * K) p h ^ 2) = s ^ 2 * ∑ a, x a ^ 2 := by
  let X := extendAntiflag x
  let Y := K * Xᵀ
  have hy (p : P) : ∑ h, Y p h = 0 := by
    have hX : Xᵀ *ᵥ (fun _ => 1) = 0 := by
      ext h
      simpa [Matrix.mulVec, dotProduct, X] using (extend_col x h).trans (hc h)
    have hh := congrFun (show Y *ᵥ (fun _ => 1) = 0 by
      rw [← mulVec_mulVec, hX, mulVec_zero]) p
    simpa [Matrix.mulVec, dotProduct] using hh
  have hright (p : P) : (Y * K) p = K *ᵥ Y p := by
    rw [← incidenceMatrix_transpose (F := F) (n := n), mulVec_transpose, incidenceMatrix_transpose]
    rfl
  have hleft (h : P) : (fun p => Y p h) = K *ᵥ X h := rfl
  change (∑ p, ∑ h, (Y * K) p h ^ 2) = _
  calc
    _ = s * ∑ p, ∑ h, Y p h ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by rw [hright, K_sum_sq _ (hy p)]
    _ = s * (s * ∑ h, ∑ p, X h p ^ 2) := by
      congr 1
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun h _ => by
        change (∑ p, (fun i => Y i h) p ^ 2) = _
        rw [hleft, K_sum_sq _ ((extend_row x h).trans (hr h))]
    _ = _ := by rw [extend_norm x, pow_two, mul_assoc]

private theorem D_eigenvalue_bound (x : A → ℝ) (hx : x ≠ 0) (μ : ℝ) (he : D *ᵥ x = μ • x) :
    -λ₀ ≤ μ := by
  by_contra! hμ
  obtain ⟨_, hs, hk⟩ := projective_parameters (F := F) (n := n)
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  have hroot : 1 ≤ Real.sqrt s := Real.le_sqrt_of_sq_le (by simpa using hs)
  have hshift : 0 < λ₀ := mul_pos hs₀ (zero_lt_one.trans_le hroot)
  have hμ₀ : μ < 0 := hμ.trans (neg_neg_of_pos hshift)
  have hsums : ∑ a, x a = 0 := by
    have h := congrArg (fun v : A → ℝ => ∑ a, v a) he
    have hcol (b : A) : ∑ a, D a b = s * k := by
      calc
        _ = ∑ a, D b a := Finset.sum_congr rfl fun a _ =>
          congrFun (congrFun (crossMatrix_transpose (F := F) (n := n)) b) a
        _ = _ := crossMatrix_rows b
    rw [sum_mulVec] at h
    simp only [hcol, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at h
    exact (mul_left_cancel₀ (show s * k - μ ≠ 0 from (sub_pos.mpr
      (hμ₀.trans (mul_pos hs₀ hk))).ne') (show (s * k - μ) * (∑ a, x a) =
      (s * k - μ) * 0 by rw [sub_mul, h]; ring))
  let u := E₁ᵀ *ᵥ x
  let v := E₂ᵀ *ᵥ x
  have hsu : ∑ p, u p = 0 := by
    rw [show (∑ p, u p) = ∑ p, (E₁ᵀ *ᵥ x) p from rfl, sum_mulVec]
    simpa [pointFiberMatrix] using hsums
  have hsv : ∑ p, v p = 0 := by
    rw [show (∑ p, v p) = ∑ p, (E₂ᵀ *ᵥ x) p from rfl, sum_mulVec]
    simpa [hyperplaneFiberMatrix] using hsums
  have hpt : μ • u = s • (K *ᵥ v) := by
    have h := congrArg Matrix.transpose (crossMatrix_pointFiber (F := F) (n := n))
    simp only [transpose_mul, transpose_smul, incidenceMatrix_transpose, crossMatrix_transpose] at h
    change μ • (E₁ᵀ *ᵥ x) = s • (K *ᵥ E₂ᵀ *ᵥ x)
    rw [← mulVec_smul, ← he, mulVec_mulVec, h, smul_mulVec, ← mulVec_mulVec]
  have hht : μ • v = s • (K *ᵥ u) := by
    have h := congrArg Matrix.transpose (crossMatrix_hyperplaneFiber (F := F) (n := n))
    simp only [transpose_mul, transpose_smul, incidenceMatrix_transpose, crossMatrix_transpose] at h
    change μ • (E₂ᵀ *ᵥ x) = s • (K *ᵥ E₁ᵀ *ᵥ x)
    rw [← mulVec_smul, ← he, mulVec_mulVec, h, smul_mulVec, ← mulVec_mulVec]
  have hsq : λ₀ ^ 2 = s ^ 3 := by rw [mul_pow, Real.sq_sqrt hs₀.le]; ring
  have hdiff : μ ^ 2 - s ^ 3 ≠ 0 := by
    rw [← hsq]
    have hh := mul_pos (show 0 < -μ - λ₀ by linarith) (show 0 < -μ + λ₀ by linarith)
    exact (show 0 < μ ^ 2 - λ₀ ^ 2 by nlinarith only [hh]).ne'
  have zero_of_marginal {u v : P → ℝ} (hu : ∑ p, u p = 0)
      (h₁ : μ • u = s • (K *ᵥ v)) (h₂ : μ • v = s • (K *ᵥ u)) : ∀ p, u p = 0 := by
    intro p
    have hh : μ • (μ • u) = s • (s • (s • u)) := by
      calc
        _ = s • (K *ᵥ (μ • v)) := by rw [h₁, mulVec_smul, smul_comm μ s]
        _ = _ := by rw [h₂, mulVec_smul, K_sq_vec u hu]
    have hp := congrFun hh p
    simp only [Pi.smul_apply, smul_eq_mul] at hp
    exact (mul_eq_zero.mp (show (μ ^ 2 - s ^ 3) * u p = 0 by nlinarith only [hp])).resolve_left hdiff
  have hu := zero_of_marginal hsu hpt hht
  have hv := zero_of_marginal hsv hht hpt
  let Y := K * (extendAntiflag x)ᵀ * K
  have hambient : (∑ a : A, Y a.val.1 a.val.2 ^ 2) ≤ ∑ p, ∑ h, Y p h ^ 2 := by
    let S := (Finset.univ : Finset (P × P)).filter fun z => ¬incident z.1 z.2
    calc
      _ = ∑ z ∈ S, Y z.1 z.2 ^ 2 := (Finset.sum_subtype
        (p := fun z : P × P => ¬incident z.1 z.2) (F := inferInstanceAs (Fintype A))
        S (fun z => by simp [S]) (fun z => Y z.1 z.2 ^ 2)).symm
      _ ≤ ∑ z : P × P, Y z.1 z.2 ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ = _ := Fintype.sum_prod_type _
  have hre (a : A) : Y a.val.1 a.val.2 = μ * x a :=
    (extend_action x a).trans (congrFun he a)
  rw [extend_action_norm x hu hv] at hambient
  simp_rw [hre, mul_pow, ← Finset.mul_sum] at hambient
  have hnorm : 0 < ∑ a, x a ^ 2 := by
    have hn : 0 ≤ ∑ a, x a ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    apply lt_of_le_of_ne hn
    intro heq
    apply hx
    ext a
    have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg (x a))).1 heq.symm a (Finset.mem_univ _)
    simpa using ha
  have hsmall := (le_of_mul_le_mul_right hambient hnorm)
  have hsShift : s ≤ λ₀ := le_mul_of_one_le_right hs₀.le hroot
  have hlarge : s < -μ := hsShift.trans_lt (by linarith)
  nlinarith only [hsmall, mul_pos (sub_pos.mpr hlarge) (by linarith : 0 < -μ + s)]

/-- The explicit positive semidefinite Gram matrix for the complement. -/
def crossGram : Matrix A A ℝ := 1 + λ₀⁻¹ • D

theorem crossGram_posSemidef : (crossGram (F := F) (n := n)).PosSemidef := by
  classical
  have hshift : 0 < λ₀ := by
    have hs : 0 < s := zero_lt_one.trans_le (projective_parameters (F := F) (n := n)).2.1
    positivity
  have hD : (D).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr crossMatrix_transpose
  have hB : (crossGram (F := F) (n := n)).IsHermitian :=
    isHermitian_one.add (hD.smul (by simp [IsSelfAdjoint]))
  apply hB.posSemidef_iff_eigenvalues_nonneg.2
  intro i
  let v : A → ℝ := ⇑(hB.eigenvectorBasis i)
  let e := hB.eigenvalues i
  have hv : v ≠ 0 := by
    intro h
    have hh : hB.eigenvectorBasis i = 0 := WithLp.ofLp_injective 2 h
    have hn := hB.eigenvectorBasis.orthonormal.1 i
    rw [hh, norm_zero] at hn
    norm_num at hn
  have he : crossGram *ᵥ v = e • v := hB.mulVec_eigenvectorBasis i
  rw [crossGram, add_mulVec, one_mulVec, smul_mulVec] at he
  have hv' : D *ᵥ v = (λ₀ * (e - 1)) • v := by
    ext a
    have h := congrFun he a
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
    have hh : (D *ᵥ v) a / λ₀ = (e - 1) * v a := by
      rw [← inv_mul_eq_div]
      nlinarith only [h]
    simpa only [mul_assoc, mul_left_comm, mul_comm] using (div_eq_iff hshift.ne').mp hh
  have h := D_eigenvalue_bound v hv _ hv'
  change 0 ≤ e
  by_contra! hn
  nlinarith only [h, mul_neg_of_pos_of_neg hshift hn]

end

end InfoTheory.PaperProofs.ShannonUnionProductAntiflag
