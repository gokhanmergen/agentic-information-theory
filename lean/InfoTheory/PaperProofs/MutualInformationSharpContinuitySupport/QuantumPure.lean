import InfoTheory.PaperProofs.MutualInformationSharpContinuitySupport.Asymptotics
import InfoTheory.Bridge.Quantum

/-!
# Quantum part: the pure-state pair `(|Φ_d⟩, |00⟩)` (Theorem 5(1), attaining pair of Theorem 4(3))

All objects are the Core quantum definitions: `DensityMatrix`, `vonNeumannEntropy`,
`matEntropy` (eigenvalue-based), `partialTraceA/B` (on `Fin (dA * dB)` with index `a * dB + b`),
and `traceDistance ρ σ = ½ ∑ |λᵢ(ρ - σ)|`. The quantum mutual information is
`I(A;B)_ρ = S(ρ_A) + S(ρ_B) - S(ρ_AB)`.

* Trace norm via a positive square root: if `A` is Hermitian, `B ⪰ 0` and `B² = A²`, then
  `∑ |λᵢ(A)| = tr B`.
* Pure states: `T(|ψ⟩⟨ψ|, |φ⟩⟨φ|) = √(1 - |⟨φ|ψ⟩|²)`.
* `I(A;B)_{Φ_d} = 2 log₂ d`, `I(A;B)_{|00⟩} = 0`, `T = √(1 - 1/d)`, and
  `h(ε) + ε log₂(d² - 1) < 2 log₂ d` at `ε = √(1 - 1/d) < 1 - 1/d²`.
-/

open scoped BigOperators Matrix ComplexOrder
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.MutualInformationSharpContinuity

section TraceNorm

variable {n : ℕ}

private lemma roots_prod_X_sub_C' {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    (∏ i : ι, (Polynomial.X - Polynomial.C (f i : ℂ))).roots =
      Finset.univ.val.map (fun i => (f i : ℂ)) := by
  have hne : ∏ i : ι, (Polynomial.X - Polynomial.C (f i : ℂ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    exact Polynomial.X_sub_C_ne_zero _
  rw [Polynomial.roots_prod _ _ hne]
  simp only [Polynomial.roots_X_sub_C]
  exact Multiset.bind_singleton _ _

/-- `charpoly(A²) = ∏ (X - λᵢ²)` for Hermitian `A`. -/
lemma charpoly_sq_eq {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    (A * A).charpoly = ∏ i, (Polynomial.X - Polynomial.C ((hA.eigenvalues i ^ 2 : ℝ) : ℂ)) := by
  set U : Matrix (Fin n) (Fin n) ℂ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  set D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)
  have hU : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
  have hspec : A = U * D * star U := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]
  have hAA : A * A = U * (D * D) * star U := by
    rw [hspec]
    calc U * D * star U * (U * D * star U) = U * D * (star U * U) * D * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * (D * D) * star U := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hDD : D * D = Matrix.diagonal (fun i => ((hA.eigenvalues i ^ 2 : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    simp [pow_two]
  rw [hAA]
  calc (U * (D * D) * star U).charpoly = (star U * (U * (D * D))).charpoly :=
        Matrix.charpoly_mul_comm _ _
    _ = ((star U * U) * (D * D)).charpoly := by rw [Matrix.mul_assoc]
    _ = (D * D).charpoly := by rw [hU, Matrix.one_mul]
    _ = _ := by rw [hDD, Matrix.charpoly_diagonal]

/-- **Trace norm via a positive square root.** If `A` is Hermitian, `B ⪰ 0` and `B * B = A * A`,
then `∑ᵢ |λᵢ(A)| = Re tr B`. -/
lemma sum_abs_eigenvalues_eq {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (hB : B.PosSemidef) (hBA : B * B = A * A) :
    ∑ i, |hA.eigenvalues i| = (B.trace).re := by
  have h1 := charpoly_sq_eq hA
  have h2 := charpoly_sq_eq hB.isHermitian
  rw [hBA, h1] at h2
  have hroots := congrArg Polynomial.roots h2
  rw [roots_prod_X_sub_C', roots_prod_X_sub_C'] at hroots
  have hre := congrArg (Multiset.map (fun z : ℂ => Real.sqrt z.re)) hroots
  simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_re] at hre
  have hsum := congrArg Multiset.sum hre
  change ∑ i, Real.sqrt (hA.eigenvalues i ^ 2) = ∑ i, Real.sqrt (hB.isHermitian.eigenvalues i ^ 2)
    at hsum
  simp_rw [Real.sqrt_sq_eq_abs] at hsum
  rw [hsum, hB.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [abs_of_nonneg (hB.eigenvalues_nonneg i)]
  simp

end TraceNorm

section PureTrace

variable {n : ℕ}

/-- `|u⟩⟨v|`. -/
def outer (u v : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => u i * star (v j)

/-- `⟨v|w⟩ = ∑ v̄ₖ wₖ`. -/
def ip (v w : Fin n → ℂ) : ℂ := ∑ k, star (v k) * w k

lemma ip_swap (v w : Fin n → ℂ) : ip v w = star (ip w v) := by
  unfold ip
  rw [star_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [star_mul', star_star, mul_comm]

lemma ip_self_eq (ψ : Fin n → ℂ) (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1) : ip ψ ψ = 1 := by
  unfold ip
  have : ∀ k, star (ψ k) * ψ k = ((‖ψ k‖ ^ 2 : ℝ) : ℂ) := fun k => by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [this]
  rw [← Complex.ofReal_sum, hψ, Complex.ofReal_one]

lemma outer_mul_outer (u v w x : Fin n → ℂ) :
    outer u v * outer w x = ip v w • outer u x := by
  ext i j
  simp only [outer, ip, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

lemma trace_outer (u v : Fin n → ℂ) : (outer u v).trace = ip v u := by
  simp only [outer, ip, Matrix.trace, Matrix.diag, Matrix.of_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

lemma outer_self_hermitian (u : Fin n → ℂ) : (outer u u).IsHermitian := by
  ext i j
  simp [outer, Matrix.conjTranspose_apply, mul_comm]

lemma pureState_mat (ψ : Fin n → ℂ) (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1) :
    (pureState ψ hψ).mat = outer ψ ψ := rfl

/-- The cube identity `A³ = (1 - |c|²) A` for `A = |ψ⟩⟨ψ| - |φ⟩⟨φ|`, `c = ⟨φ|ψ⟩`. -/
lemma pure_diff_cube (ψ φ : Fin n → ℂ) (hψ : ip ψ ψ = 1) (hφ : ip φ φ = 1) :
    (outer ψ ψ - outer φ φ) * (outer ψ ψ - outer φ φ) * (outer ψ ψ - outer φ φ) =
      (1 - ip φ ψ * star (ip φ ψ)) • (outer ψ ψ - outer φ φ) := by
  have hc : ip ψ φ = star (ip φ ψ) := ip_swap ψ φ
  simp only [sub_mul, mul_sub, outer_mul_outer, smul_mul_assoc, smul_sub, sub_smul, smul_smul,
    hψ, hφ, hc, one_smul]
  module

lemma trace_pure_diff_sq (ψ φ : Fin n → ℂ) (hψ : ip ψ ψ = 1) (hφ : ip φ φ = 1) :
    ((outer ψ ψ - outer φ φ) * (outer ψ ψ - outer φ φ)).trace =
      2 - 2 * (ip φ ψ * star (ip φ ψ)) := by
  have hc : ip ψ φ = star (ip φ ψ) := ip_swap ψ φ
  simp only [sub_mul, mul_sub, outer_mul_outer, Matrix.trace_sub, Matrix.trace_smul,
    trace_outer, hψ, hφ, hc, smul_eq_mul]
  ring

/-- **Trace distance of two pure states**: `T(|ψ⟩⟨ψ|, |φ⟩⟨φ|) = √(1 - |⟨φ|ψ⟩|²)` when
`|⟨φ|ψ⟩| < 1`. -/
lemma traceDistance_pure (ψ φ : Fin n → ℂ) (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1)
    (hφ : ∑ i, ‖φ i‖ ^ 2 = 1) (hlt : ‖ip φ ψ‖ < 1) :
    traceDistance (pureState ψ hψ) (pureState φ hφ) = Real.sqrt (1 - ‖ip φ ψ‖ ^ 2) := by
  have hψ1 := ip_self_eq ψ hψ
  have hφ1 := ip_self_eq φ hφ
  set c := ip φ ψ with hcdef
  set A := outer ψ ψ - outer φ φ with hAdef
  have hA : A.IsHermitian := (outer_self_hermitian ψ).sub (outer_self_hermitian φ)
  have hcc : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  set t : ℝ := 1 - ‖c‖ ^ 2 with ht
  have htpos : 0 < t := by
    have : ‖c‖ ^ 2 < 1 := by nlinarith [norm_nonneg c]
    linarith
  set s := Real.sqrt t with hs
  have hspos : 0 < s := Real.sqrt_pos.mpr htpos
  have hss : s * s = t := Real.mul_self_sqrt htpos.le
  have hcube : A * A * A = ((t : ℝ) : ℂ) • A := by
    rw [hAdef, pure_diff_cube ψ φ hψ1 hφ1, ← hcdef, hcc, ht]
    push_cast; ring_nf
  set B : Matrix (Fin n) (Fin n) ℂ := ((1 / s : ℝ) : ℂ) • (A * A) with hBdef
  have hAA : (A * A).PosSemidef := by
    have := Matrix.posSemidef_conjTranspose_mul_self A
    rwa [hA.eq] at this
  have hBpsd : B.PosSemidef :=
    hAA.smul (Complex.zero_le_real.mpr (by positivity : (0 : ℝ) ≤ 1 / s))
  have hBB : B * B = A * A := by
    rw [hBdef, smul_mul_smul_comm, show A * A * (A * A) = A * A * A * A by
      simp only [Matrix.mul_assoc], hcube, smul_mul_assoc, smul_smul]
    rw [show ((1 / s : ℝ) : ℂ) * ((1 / s : ℝ) : ℂ) * ((t : ℝ) : ℂ) = 1 by
      rw [← hss]; push_cast; field_simp, one_smul]
  have htr : (B.trace).re = 2 * s := by
    rw [hBdef, Matrix.trace_smul, hAdef, trace_pure_diff_sq ψ φ hψ1 hφ1, ← hcdef, hcc]
    simp only [smul_eq_mul]
    rw [show (2 : ℂ) - 2 * ((‖c‖ ^ 2 : ℝ) : ℂ) = ((2 * t : ℝ) : ℂ) by rw [ht]; push_cast; ring,
      ← Complex.ofReal_mul, Complex.ofReal_re, ← hss]
    field_simp
  unfold traceDistance
  have hAeq : (pureState ψ hψ).mat - (pureState φ hφ).mat = A := rfl
  rw [dite_eq_left_of_eq_true (eq_true (hAeq ▸ hA))]
  have key := sum_abs_eigenvalues_eq hA hBpsd hBB
  have : ∑ i, |(hAeq ▸ hA : ((pureState ψ hψ).mat - (pureState φ hφ).mat).IsHermitian).eigenvalues i|
      = ∑ i, |hA.eigenvalues i| := rfl
  rw [this, key, htr]
  ring

end PureTrace

section MaxEnt

/-- Quantum mutual information `I(A;B)_ρ = S(ρ_A) + S(ρ_B) - S(ρ_AB)` of a bipartite density
matrix on `ℂ^{dA} ⊗ ℂ^{dB}` (index `a * dB + b`). -/
noncomputable def qMutualInfo (dA dB : ℕ) (ρ : DensityMatrix (dA * dB)) : ℝ :=
  matEntropy (partialTraceB (dA := dA) (dB := dB) ρ.mat) +
    matEntropy (partialTraceA (dA := dA) (dB := dB) ρ.mat) - vonNeumannEntropy ρ

variable {d : ℕ}

/-- `|Φ_d⟩ = d^{-1/2} ∑ᵢ |i, i⟩`. -/
noncomputable def phiVec (d : ℕ) (i : Fin (d * d)) : ℂ :=
  if (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm i).2 then ((Real.sqrt d)⁻¹ : ℝ) else 0

/-- `|0, 0⟩`. -/
def e00 (d : ℕ) (i : Fin (d * d)) : ℂ := if i.1 = 0 then 1 else 0

/-- `|0⟩` on `ℂ^d`. -/
def e0 (d : ℕ) (i : Fin d) : ℂ := if i.1 = 0 then 1 else 0

lemma idx_eq (a b : Fin d) (h : a.1 * d + b.1 < d * d) :
    (⟨a.1 * d + b.1, h⟩ : Fin (d * d)) = finProdFinEquiv (a, b) := by
  ext; simp [finProdFinEquiv]; ring

lemma phiVec_idx (a b : Fin d) (h : a.1 * d + b.1 < d * d) :
    phiVec d ⟨a.1 * d + b.1, h⟩ = if a = b then (((Real.sqrt d)⁻¹ : ℝ) : ℂ) else 0 := by
  rw [idx_eq a b h]
  simp only [phiVec, Equiv.symm_apply_apply]

lemma phiVec_norm (hd : 0 < d) : ∑ i, ‖phiVec d i‖ ^ 2 = 1 := by
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have : ∀ a b : Fin d, ‖phiVec d (finProdFinEquiv (a, b))‖ ^ 2 =
      if a = b then 1 / (d : ℝ) else 0 := by
    intro a b
    simp only [phiVec, Equiv.symm_apply_apply]
    split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hd0.le, one_div]
    · simp
  simp_rw [this, Finset.sum_ite_eq, Finset.mem_univ]
  simp only [ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

lemma e00_norm (hd : 0 < d) : ∑ i, ‖e00 d i‖ ^ 2 = 1 := by
  have h0 : 0 < d * d := Nat.mul_pos hd hd
  rw [Finset.sum_eq_single (⟨0, h0⟩ : Fin (d * d))]
  · simp [e00]
  · intro i _ hi
    have : i.1 ≠ 0 := fun h => hi (Fin.ext h)
    simp [e00, this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma e0_norm (hd : 0 < d) : ∑ i, ‖e0 d i‖ ^ 2 = 1 := by
  rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
  · simp [e0]
  · intro i _ hi
    have : i.1 ≠ 0 := fun h => hi (Fin.ext h)
    simp [e0, this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma ptB_phi (hd : 0 < d) :
    partialTraceB (dA := d) (dB := d) (pureState (phiVec d) (phiVec_norm hd)).mat =
      (maxMixedState d hd).mat := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  ext a₁ a₂
  simp only [partialTraceB, Matrix.of_apply, pureState_mat, outer, phiVec_idx, maxMixedState,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [Finset.sum_eq_single a₁]
  · by_cases h : a₁ = a₂
    · subst h
      simp only [↓reduceIte, mul_one]
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      congr 1
      rw [← mul_inv, Real.mul_self_sqrt hd0.le, one_div]
    · simp [h, Ne.symm h]
  · intro b _ hb; simp [Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma ptA_phi (hd : 0 < d) :
    partialTraceA (dA := d) (dB := d) (pureState (phiVec d) (phiVec_norm hd)).mat =
      (maxMixedState d hd).mat := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  ext b₁ b₂
  simp only [partialTraceA, Matrix.of_apply, pureState_mat, outer, phiVec_idx, maxMixedState,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [Finset.sum_eq_single b₁]
  · by_cases h : b₁ = b₂
    · subst h
      simp only [↓reduceIte, mul_one]
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      congr 1
      rw [← mul_inv, Real.mul_self_sqrt hd0.le, one_div]
    · simp [h]
  · intro a _ ha; simp [ha]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma e00_idx (a b : Fin d) (h : a.1 * d + b.1 < d * d) :
    e00 d ⟨a.1 * d + b.1, h⟩ = if a.1 = 0 ∧ b.1 = 0 then 1 else 0 := by
  unfold e00
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) b.2
  congr 1
  apply propext
  constructor
  · intro h0
    have h0' : a.1 * d + b.1 = 0 := h0
    have hb : b.1 = 0 := by omega
    have ha : a.1 * d = 0 := by omega
    exact ⟨(Nat.mul_eq_zero.mp ha).resolve_right (by omega), hb⟩
  · rintro ⟨ha, hb⟩; simp [ha, hb]

lemma ptB_e00 (hd : 0 < d) :
    partialTraceB (dA := d) (dB := d) (pureState (e00 d) (e00_norm hd)).mat =
      (pureState (e0 d) (e0_norm hd)).mat := by
  ext a₁ a₂
  simp only [partialTraceB, Matrix.of_apply, pureState_mat, outer, e00_idx, e0]
  rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
  · by_cases h1 : a₁.1 = 0 <;> by_cases h2 : a₂.1 = 0 <;> simp [h1, h2]
  · intro b _ hb
    have : b.1 ≠ 0 := fun h => hb (Fin.ext h)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma ptA_e00 (hd : 0 < d) :
    partialTraceA (dA := d) (dB := d) (pureState (e00 d) (e00_norm hd)).mat =
      (pureState (e0 d) (e0_norm hd)).mat := by
  ext b₁ b₂
  simp only [partialTraceA, Matrix.of_apply, pureState_mat, outer, e00_idx, e0]
  rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
  · by_cases h1 : b₁.1 = 0 <;> by_cases h2 : b₂.1 = 0 <;> simp [h1, h2]
  · intro a _ ha
    have : a.1 ≠ 0 := fun h => ha (Fin.ext h)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `I(A;B)_{Φ_d} = 2 log₂ d`. -/
lemma qMI_phi (hd : 0 < d) :
    qMutualInfo d d (pureState (phiVec d) (phiVec_norm hd)) = 2 * log2 d := by
  unfold qMutualInfo
  rw [ptB_phi hd, ptA_phi hd, matEntropy_eq_vonNeumannEntropy, vonNeumannEntropy_maxMixed,
    vonNeumannEntropy_pure]
  ring

/-- `I(A;B)_{|00⟩} = 0`. -/
lemma qMI_e00 (hd : 0 < d) : qMutualInfo d d (pureState (e00 d) (e00_norm hd)) = 0 := by
  unfold qMutualInfo
  rw [ptB_e00 hd, ptA_e00 hd, matEntropy_eq_vonNeumannEntropy, vonNeumannEntropy_pure,
    vonNeumannEntropy_pure]
  ring

lemma ip_e00_phi (hd : 0 < d) : ip (e00 d) (phiVec d) = ((Real.sqrt d)⁻¹ : ℝ) := by
  have h0 : 0 < d * d := Nat.mul_pos hd hd
  unfold ip
  rw [Finset.sum_eq_single (⟨0, h0⟩ : Fin (d * d))]
  · have hidx : (⟨0, h0⟩ : Fin (d * d)) = finProdFinEquiv ((⟨0, hd⟩ : Fin d), (⟨0, hd⟩ : Fin d)) := by
      ext; simp [finProdFinEquiv]
    simp only [e00, ↓reduceIte, star_one, one_mul]
    rw [hidx]
    simp [phiVec]
  · intro i _ hi
    have : i.1 ≠ 0 := fun h => hi (Fin.ext h)
    simp [e00, this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `T(Φ_d, |00⟩) = √(1 - 1/d)`. -/
lemma traceDistance_phi_e00 (hd : 2 ≤ d) :
    traceDistance (pureState (phiVec d) (phiVec_norm (by omega)))
      (pureState (e00 d) (e00_norm (by omega))) = Real.sqrt (1 - 1 / d) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hc : ‖ip (e00 d) (phiVec d)‖ ^ 2 = 1 / d := by
    rw [ip_e00_phi (by omega), Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt hd0.le, one_div]
  have hlt : ‖ip (e00 d) (phiVec d)‖ < 1 := by
    have h1 : ‖ip (e00 d) (phiVec d)‖ ^ 2 < 1 := by
      rw [hc, div_lt_one hd0]; linarith
    nlinarith [norm_nonneg (ip (e00 d) (phiVec d))]
  rw [traceDistance_pure _ _ _ _ hlt, hc]

end MaxEnt

section Refutation

/-- `√(1 - 1/d) < 1 - 1/d²` for `d ≥ 2`. -/
lemma sqrt_lt_one_sub_inv_sq {d : ℕ} (hd : 2 ≤ d) :
    Real.sqrt (1 - 1 / (d : ℝ)) < 1 - 1 / (d : ℝ) ^ 2 := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  rw [Real.sqrt_lt' (by
    have : 1 / (d : ℝ) ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith)]
  rw [show (1 - 1 / (d : ℝ) ^ 2) ^ 2 = 1 - 2 / (d : ℝ) ^ 2 + 1 / (d : ℝ) ^ 4 by field_simp; ring]
  have key : (1 : ℝ) / d - 2 / (d : ℝ) ^ 2 + 1 / (d : ℝ) ^ 4 > 0 := by
    rw [show (1 : ℝ) / d - 2 / (d : ℝ) ^ 2 + 1 / (d : ℝ) ^ 4 =
      ((d : ℝ) ^ 3 - 2 * (d : ℝ) ^ 2 + 1) / (d : ℝ) ^ 4 by field_simp]
    apply div_pos _ (by positivity)
    nlinarith
  linarith

/-- Strict Fano-type inequality: `h(t) + t log₂(D-1) < log₂ D` for `0 < t < 1`, `t ≠ 1 - 1/D`. -/
lemma fano_strict {D t : ℝ} (hD : 2 ≤ D) (h0 : 0 < t) (h1 : t < 1) (hne : t * D ≠ D - 1) :
    binaryEntropy t + t * log2 (D - 1) < log2 D := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set x : ℝ := 1 / (1 - t)
  set y : ℝ := (D - 1) / t
  have hx : 0 < x := by positivity
  have hy : 0 < y := div_pos (by linarith) h0
  have hxy : x ≠ y := by
    intro h
    apply hne
    have h' : 1 / (1 - t) = (D - 1) / t := h
    field_simp at h'
    linarith
  have hsc := strictConcaveOn_log_Ioi.2 (Set.mem_Ioi.mpr hx) (Set.mem_Ioi.mpr hy) hxy
    (by linarith : 0 < 1 - t) h0 (by ring)
  simp only [smul_eq_mul] at hsc
  have hcomb : (1 - t) * x + t * y = D := by
    simp only [x, y]; field_simp; ring
  rw [hcomb] at hsc
  have hL : binaryEntropy t + t * log2 (D - 1) =
      ((1 - t) * Real.log x + t * Real.log y) / Real.log 2 := by
    unfold binaryEntropy
    rw [nplp_eq_log h0.le, nplp_eq_log (by linarith : (0 : ℝ) ≤ 1 - t)]
    simp only [x, y, log2]
    rw [one_div, Real.log_inv, Real.log_div (by linarith) h0.ne']
    field_simp
    ring
  rw [hL, log2, div_lt_div_iff_of_pos_right hl]
  exact hsc

end Refutation

end InfoTheory.PaperProofs.MutualInformationSharpContinuity
