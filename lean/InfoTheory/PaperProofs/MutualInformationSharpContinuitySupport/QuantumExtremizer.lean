import InfoTheory.PaperProofs.MutualInformationSharpContinuitySupport.QuantumSubadd

/-!
# Theorem 4(3): the lower bound `T(ρ, σ) ≥ √(1 - 1/d)` for exact quantum extremizers

Let `ρ, σ` be states on `ℂ^d ⊗ ℂ^{d_B}` with `I(A;B)_ρ = 2 log₂ d` and `I(A;B)_σ = 0`.

* `σ = σ_A ⊗ σ_B` (equality in subadditivity).
* With `ρ = ∑ₖ μₖ |ψₖ⟩⟨ψₖ|`, the Gram matrix `G_{(a,k),(a',l)} = √(μₖ μₗ) ∑_b ψ̄ₖ(a,b) ψₗ(a',b)`
  is the state of `AE` for the canonical purification; `S(G) = S(ρ_B)`, `tr_E G = ρ_Aᵀ`,
  `tr_A G = diag(μ)`. Subadditivity for `G` gives `I(A;B)_ρ ≤ 2 S(A) ≤ 2 log₂ d` (Araki–Lieb),
  and equality forces `ρ_A = I/d` and `G = (I/d) ⊗ diag(μ)`, i.e.
  `∑_b ψ̄ₖ(a,b) ψₗ(a',b) = δ_{aa'} δ_{kl}/d` whenever `μₖ, μₗ > 0`.
* Test projection: with `σ_A = ∑ᵢ pᵢ |uᵢ⟩⟨uᵢ|` and a unit weight vector `v`, the vectors
  `xₖ = ∑ᵢ vᵢ uᵢ ⊗ gₖᵢ`, `gₖᵢ = √d ∑_{a'} ū_i(a') ψₖ(a', ·)` are orthonormal, and
  `X = ∑_{μₖ>0} |xₖ⟩⟨xₖ|` gives `T(ρ, σ) ≥ tr X(ρ - σ) = (∑ vᵢ)²/d - ∑ᵢ vᵢ² pᵢ qᵢ` with
  `qᵢ ≥ 0`, `∑ qᵢ ≤ 1`. This replaces the paper's recovery channel, phase twirl, Weyl interlacing
  and secular equation by one explicit test operator.
* The secular inequality `∑ᵢ 1/(λ₀ + sᵢ²) ≥ d` for `sᵢ ≥ 0`, `∑ sᵢ ≤ 1`, `λ₀ = √(1 - 1/d)`, and
  the choice `vᵢ ∝ 1/(λ₀ + pᵢ qᵢ)`, give `T(ρ, σ) ≥ λ₀`.
-/

open scoped BigOperators Matrix ComplexOrder
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.MutualInformationSharpContinuity

section Secular

/-- The two-variable polynomial inequality behind the large-coordinate case. -/
lemma secular_big {L s : ℝ} (hL2 : 1 ≤ 2 * L ^ 2) (hL1 : L < 1) (hL0 : 0 < L) (hs : L ≤ s)
    (hs1 : s ≤ 1) :
    s ^ 2 / (L + s ^ 2) + (1 - s) ^ 2 / L ≤ 1 / (L + 1) := by
  have hpos1 : 0 < L + s ^ 2 := by positivity
  have hpos2 : 0 < L + 1 := by linarith
  rw [div_add_div _ _ hpos1.ne' hL0.ne', div_le_div_iff₀ (by positivity) hpos2]
  set t := 1 - s with ht
  have ht0 : 0 ≤ t := by linarith
  have ht1 : t ≤ 1 - L := by linarith
  have hs' : s = 1 - t := by linarith
  rw [hs']
  -- `g ≥ 0` with `g = L²(2 - t) - (L+1) t (L + (1-t)²)`
  have hg : 0 ≤ L ^ 2 * (2 - t) - (L + 1) * t * (L + (1 - t) ^ 2) := by
    have h1 : (L + 1) * t * (L + (1 - t) ^ 2) ≤ (L + 1) ^ 2 * t := by
      have : L + (1 - t) ^ 2 ≤ L + 1 := by nlinarith
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ L + 1) ht0]
    have h2 : (L + 1) ^ 2 * t ≤ L ^ 2 * (2 - t) := by
      have hc : (1 - L) * (L ^ 2 + (L + 1) ^ 2) ≤ 2 * L ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right ht1 (by positivity : (0 : ℝ) ≤ L ^ 2 + (L + 1) ^ 2)]
    linarith
  nlinarith [mul_nonneg ht0 hg]

/-- **The secular inequality** (eq. (secular-ineq) of the paper, in the form used here):
for `d ≥ 2`, `λ₀ = √(1 - 1/d)`, `sᵢ ≥ 0` with `∑ sᵢ ≤ 1`, `∑ᵢ 1/(λ₀ + sᵢ²) ≥ d`. -/
theorem secular_ineq {d : ℕ} (hd : 2 ≤ d) (s : Fin d → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hsum : ∑ i, s i ≤ 1) :
    (d : ℝ) ≤ ∑ i, 1 / (Real.sqrt (1 - 1 / d) + s i ^ 2) := by
  set L := Real.sqrt (1 - 1 / (d : ℝ)) with hLdef
  have hD : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hD0 : (0 : ℝ) < d := by linarith
  have hLsq : L ^ 2 = 1 - 1 / d := Real.sq_sqrt (by
    have : 1 / (d : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hD0 (by norm_num)]; linarith
    linarith)
  have hL0 : 0 < L := Real.sqrt_pos.mpr (by
    have : 1 / (d : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hD0 (by norm_num)]; linarith
    linarith)
  have hL2 : 1 ≤ 2 * L ^ 2 := by
    rw [hLsq]
    have : 1 / (d : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hD0 (by norm_num)]; linarith
    linarith
  have hL1 : L < 1 := by
    have h1 : 0 < 1 / (d : ℝ) := by positivity
    have : L ^ 2 < 1 := by rw [hLsq]; linarith
    nlinarith
  have hLhalf : 1 / 2 < L := by nlinarith
  -- `d (1 - L) = 1/(L + 1)`
  have hdL : (d : ℝ) * (1 - L) = 1 / (L + 1) := by
    have : (d : ℝ) * (1 - L) * (L + 1) = 1 := by
      have : (d : ℝ) * (1 - L ^ 2) = 1 := by rw [hLsq]; field_simp; ring
      nlinarith
    field_simp; linarith
  -- the key bound `∑ sᵢ²/(L + sᵢ²) ≤ 1/(L+1)`
  have hkey : ∑ i, s i ^ 2 / (L + s i ^ 2) ≤ 1 / (L + 1) := by
    by_cases hall : ∀ i, s i ≤ L
    · have hterm : ∀ i, s i ^ 2 / (L + s i ^ 2) ≤ s i / (L + 1) := by
        intro i
        have hsi := hs i
        rw [div_le_div_iff₀ (by positivity) (by linarith)]
        have : 0 ≤ (1 - s i) * (L - s i) := mul_nonneg (by linarith [hall i]) (by linarith [hall i])
        nlinarith [mul_nonneg hsi this]
      calc ∑ i, s i ^ 2 / (L + s i ^ 2) ≤ ∑ i, s i / (L + 1) := Finset.sum_le_sum fun i _ => hterm i
        _ = (∑ i, s i) / (L + 1) := by rw [Finset.sum_div]
        _ ≤ 1 / (L + 1) := div_le_div_of_nonneg_right hsum (by linarith)
    · simp only [not_forall, not_le] at hall
      obtain ⟨j, hj⟩ := hall
      have hsj1 : s j ≤ 1 := by
        have := Finset.single_le_sum (fun i _ => hs i) (Finset.mem_univ j)
        linarith
      have hrest : ∑ i ∈ Finset.univ.erase j, s i ≤ 1 - s j := by
        have := Finset.add_sum_erase Finset.univ s (Finset.mem_univ j)
        linarith
      have hrest0 : 0 ≤ ∑ i ∈ Finset.univ.erase j, s i := Finset.sum_nonneg fun i _ => hs i
      have hsq : ∑ i ∈ Finset.univ.erase j, s i ^ 2 ≤ (∑ i ∈ Finset.univ.erase j, s i) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => hs i
      have hother : ∑ i ∈ Finset.univ.erase j, s i ^ 2 / (L + s i ^ 2) ≤ (1 - s j) ^ 2 / L := by
        calc ∑ i ∈ Finset.univ.erase j, s i ^ 2 / (L + s i ^ 2)
            ≤ ∑ i ∈ Finset.univ.erase j, s i ^ 2 / L := by
              refine Finset.sum_le_sum fun i _ => ?_
              exact div_le_div_of_nonneg_left (sq_nonneg _) hL0 (by nlinarith [sq_nonneg (s i)])
          _ = (∑ i ∈ Finset.univ.erase j, s i ^ 2) / L := by rw [Finset.sum_div]
          _ ≤ (1 - s j) ^ 2 / L := by
              apply div_le_div_of_nonneg_right _ hL0.le
              calc _ ≤ (∑ i ∈ Finset.univ.erase j, s i) ^ 2 := hsq
                _ ≤ (1 - s j) ^ 2 := pow_le_pow_left₀ hrest0 hrest 2
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      have := secular_big hL2 hL1 hL0 hj.le hsj1
      linarith
  -- convert
  have hsplit : ∀ i, 1 / (L + s i ^ 2) = 1 / L - (s i ^ 2 / (L + s i ^ 2)) / L := by
    intro i
    have : 0 < L + s i ^ 2 := by positivity
    field_simp
    ring
  simp_rw [hsplit]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_div]
  have h : (∑ i, s i ^ 2 / (L + s i ^ 2)) / L ≤ (1 / (L + 1)) / L :=
    div_le_div_of_nonneg_right hkey hL0.le
  have e : (d : ℝ) * (1 / L) - (1 / (L + 1)) / L = d := by
    rw [← hdL]; field_simp; ring
  linarith

end Secular

section Gram

variable {d dB : ℕ} (ρ : DensityMatrix (d * dB))

/-- The eigenvector `ψₖ` of `ρ`, reshaped as a `d × d_B` matrix. -/
noncomputable def psiM (k : Fin (d * dB)) : Matrix (Fin d) (Fin dB) ℂ :=
  Matrix.of fun a b => eU ρ.posSemidef.isHermitian (finProdFinEquiv (a, b)) k

/-- `μₖ`, the eigenvalues of `ρ`. -/
noncomputable def muR (k : Fin (d * dB)) : ℝ := ρ.posSemidef.isHermitian.eigenvalues k

lemma muR_nonneg (k : Fin (d * dB)) : 0 ≤ muR ρ k := ρ.posSemidef.eigenvalues_nonneg k

lemma rho_entry (i j : Fin (d * dB)) :
    ρ.mat i j = ∑ k, eU ρ.posSemidef.isHermitian i k * ((muR ρ k : ℝ) : ℂ) *
      star (eU ρ.posSemidef.isHermitian j k) :=
  entry_eq_sum _ i j

/-- `M_{(a,k), b} = √μₖ · ψ̄ₖ(a,b)`; `G = M M†` is the `AE` state of the canonical
purification. -/
noncomputable def gramM : Matrix (Fin (d * (d * dB))) (Fin dB) ℂ :=
  Matrix.of fun i b =>
    ((Real.sqrt (muR ρ (finProdFinEquiv.symm i).2) : ℝ) : ℂ) *
      star (psiM ρ (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm i).1 b)

lemma gramM_pair (a : Fin d) (k : Fin (d * dB)) (b : Fin dB) :
    gramM ρ (finProdFinEquiv (a, k)) b =
      ((Real.sqrt (muR ρ k) : ℝ) : ℂ) * star (psiM ρ k a b) := by
  simp only [gramM, Matrix.of_apply, Equiv.symm_apply_apply]

lemma sqrt_mul_sqrt_c (x : ℝ) (hx : 0 ≤ x) :
    ((Real.sqrt x : ℝ) : ℂ) * ((Real.sqrt x : ℝ) : ℂ) = ((x : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt hx]

/-- `M† M = ρ_B`. -/
lemma gramM_conj_mul : (gramM ρ)ᴴ * gramM ρ = partialTraceA (dA := d) (dB := dB) ρ.mat := by
  ext b b'
  rw [Matrix.mul_apply, ptA_pair, sum_fin_mul_eq (m := d) (n := d * dB)]
  simp only [Matrix.conjTranspose_apply, gramM_pair, rho_entry]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [psiM, Matrix.of_apply, star_mul', Complex.star_def, Complex.conj_ofReal,
    Complex.conj_conj]
  rw [← sqrt_mul_sqrt_c _ (muR_nonneg ρ k)]
  ring

/-- The Gram state `G = M M†` on `ℂ^d ⊗ ℂ^{d·d_B}`. -/
noncomputable def gramState : DensityMatrix (d * (d * dB)) where
  mat := gramM ρ * (gramM ρ)ᴴ
  posSemidef := Matrix.posSemidef_self_mul_conjTranspose _
  trace_one := by
    rw [Matrix.trace_mul_comm, gramM_conj_mul, partialTraceA_trace, ρ.trace_one]

lemma gram_entry (a a' : Fin d) (k l : Fin (d * dB)) :
    (gramState ρ).mat (finProdFinEquiv (a, k)) (finProdFinEquiv (a', l)) =
      ((Real.sqrt (muR ρ k) : ℝ) : ℂ) * ((Real.sqrt (muR ρ l) : ℝ) : ℂ) *
        (psiM ρ l * (psiM ρ k)ᴴ) a' a := by
  change (gramM ρ * (gramM ρ)ᴴ) _ _ = _
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, gramM_pair, star_mul',
    Complex.star_def, Complex.conj_ofReal, Complex.conj_conj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-- `tr_A G = diag(μ)`. -/
lemma gram_ptA : partialTraceA (dA := d) (dB := d * dB) (gramState ρ).mat =
    Matrix.diagonal fun k => ((muR ρ k : ℝ) : ℂ) := by
  have hU := eU_conj_mul ρ.posSemidef.isHermitian
  ext k l
  rw [ptA_pair]
  simp only [gram_entry]
  have hsum : ∑ a : Fin d, (psiM ρ l * (psiM ρ k)ᴴ) a a =
      ∑ i, star (eU ρ.posSemidef.isHermitian i k) * eU ρ.posSemidef.isHermitian i l := by
    rw [sum_fin_mul_eq]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, psiM, Matrix.of_apply]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [← Finset.mul_sum, hsum]
  have h1 := congrFun (congrFun hU k) l
  rw [Matrix.mul_apply] at h1
  simp only [Matrix.conjTranspose_apply] at h1
  rw [h1]
  by_cases hkl : k = l
  · subst hkl
    simp only [Matrix.one_apply_eq, mul_one, Matrix.diagonal_apply_eq]
    exact sqrt_mul_sqrt_c _ (muR_nonneg ρ k)
  · simp [Matrix.one_apply_ne hkl, Matrix.diagonal_apply_ne _ hkl]

/-- `tr_E G = ρ_Aᵀ`. -/
lemma gram_ptB : partialTraceB (dA := d) (dB := d * dB) (gramState ρ).mat =
    (partialTraceB (dA := d) (dB := dB) ρ.mat).transpose := by
  ext a a'
  rw [ptB_pair, Matrix.transpose_apply, ptB_pair]
  simp only [gram_entry]
  have : ∀ k, ((Real.sqrt (muR ρ k) : ℝ) : ℂ) * ((Real.sqrt (muR ρ k) : ℝ) : ℂ) *
      (psiM ρ k * (psiM ρ k)ᴴ) a' a =
      ∑ b, eU ρ.posSemidef.isHermitian (finProdFinEquiv (a', b)) k * ((muR ρ k : ℝ) : ℂ) *
        star (eU ρ.posSemidef.isHermitian (finProdFinEquiv (a, b)) k) := by
    intro k
    rw [sqrt_mul_sqrt_c _ (muR_nonneg ρ k), Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Matrix.conjTranspose_apply, psiM, Matrix.of_apply]
    ring
  simp_rw [this, rho_entry]
  exact Finset.sum_comm

/-- `S(G) = S(ρ_B)`, `S(tr_E G) = S(ρ_A)`, `S(tr_A G) = S(ρ)`. -/
lemma gram_entropies :
    vonNeumannEntropy (gramState ρ) = matEntropy (partialTraceA (dA := d) (dB := dB) ρ.mat) ∧
    matEntropy (partialTraceB (dA := d) (dB := d * dB) (gramState ρ).mat) =
      matEntropy (partialTraceB (dA := d) (dB := dB) ρ.mat) ∧
    matEntropy (partialTraceA (dA := d) (dB := d * dB) (gramState ρ).mat) =
      vonNeumannEntropy ρ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← matEntropy_eq_vonNeumannEntropy]
    change matEntropy (gramM ρ * (gramM ρ)ᴴ) = _
    rw [matEntropy_mul_conjTranspose_eq_conjTranspose_mul, gramM_conj_mul]
  · rw [gram_ptB, matEntropy_transpose]
  · rw [gram_ptA, matEntropy_diag_real, vonNeumannEntropy]
    rfl

/-- **Araki–Lieb for the exact extremizer, with equality**: `I(A;B)_ρ ≤ 2 log₂ d`, and if
`I(A;B)_ρ = 2 log₂ d` then `ρ_A = I/d` and `ψₗ ψₖ† = δₖₗ I/d` (as `d × d_B` matrices) whenever
`μₖ, μₗ > 0`. -/
theorem rho_structure (hd : 0 < d) (h : qMutualInfo d dB ρ = 2 * log2 d) :
    partialTraceB (dA := d) (dB := dB) ρ.mat =
        (((1 : ℝ) / d : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) ∧
      ∀ k l, 0 < muR ρ k → 0 < muR ρ l →
        psiM ρ l * (psiM ρ k)ᴴ =
          if k = l then (((1 : ℝ) / d : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) else 0 := by
  obtain ⟨hG, hGB, hGA⟩ := gram_entropies ρ
  obtain ⟨hsub, hsubeq⟩ := subadd_with_eq (gramState ρ)
  rw [hG, hGB, hGA] at hsub
  have hAle := matEntropy_le_log2_of_posSemidef_trace_one
    (partialTraceB_posSemidef ρ.posSemidef) (by rw [partialTraceB_trace, ρ.trace_one]) hd
  unfold qMutualInfo at h
  have hSA : matEntropy (partialTraceB (dA := d) (dB := dB) ρ.mat) = log2 d := by linarith
  have hρA := eq_maxMixed_of_entropy (partialTraceB_posSemidef ρ.posSemidef)
    (by rw [partialTraceB_trace, ρ.trace_one]) hSA
  refine ⟨hρA, fun k l hk hl => ?_⟩
  have heq := hsubeq (by rw [hG, hGB, hGA]; linarith)
  rw [gram_ptA, gram_ptB, hρA] at heq
  ext a' a
  have e := congrFun (congrFun heq (finProdFinEquiv (a, k))) (finProdFinEquiv (a', l))
  rw [gram_entry, kron_pair] at e
  have hsk : ((Real.sqrt (muR ρ k) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hk).ne'
  have hsl : ((Real.sqrt (muR ρ l) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hl).ne'
  by_cases hkl : k = l
  · subst hkl
    rw [sqrt_mul_sqrt_c _ (muR_nonneg ρ k), Matrix.diagonal_apply_eq] at e
    have hmu : ((muR ρ k : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    simp only [↓reduceIte]
    rw [Matrix.transpose_apply] at e
    have e' := mul_left_cancel₀ hmu (e.trans (mul_comm _ _))
    rw [e']
  · rw [Matrix.diagonal_apply_ne _ hkl, mul_zero] at e
    simp only [hkl, ↓reduceIte, Matrix.zero_apply]
    rcases mul_eq_zero.mp e with h0 | h0
    · exact absurd h0 (mul_ne_zero hsk hsl)
    · exact h0

end Gram

section Vec

variable {m n : ℕ}

/-- Row-major vectorization `Matrix (Fin m) (Fin n) → ℂ^{m n}` (index `a * n + b`). -/
def vecM (A : Matrix (Fin m) (Fin n) ℂ) : Fin (m * n) → ℂ :=
  fun j => A (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2

lemma vecM_pair (A : Matrix (Fin m) (Fin n) ℂ) (a : Fin m) (b : Fin n) :
    vecM A (finProdFinEquiv (a, b)) = A a b := by
  simp only [vecM, Equiv.symm_apply_apply]

lemma ip_vecM (A B : Matrix (Fin m) (Fin n) ℂ) : ip (vecM A) (vecM B) = (Aᴴ * B).trace := by
  unfold ip
  rw [sum_fin_mul_eq]
  simp only [vecM_pair, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact Finset.sum_comm

lemma kron_mulVec_vecM (S : Matrix (Fin m) (Fin m) ℂ) (T : Matrix (Fin n) (Fin n) ℂ)
    (A : Matrix (Fin m) (Fin n) ℂ) : kronMat S T *ᵥ vecM A = vecM (S * A * Tᵀ) := by
  funext j
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_fin_mul_eq, vecM_pair]
  simp only [kron_pair, vecM_pair, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun a' _ => by ring

lemma trace_outer_mul {N : ℕ} (x : Fin N → ℂ) (M : Matrix (Fin N) (Fin N) ℂ) :
    (outer x x * M).trace = ip x (M *ᵥ x) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, outer, Matrix.of_apply, ip,
    Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

end Vec

section Proj

variable {N : ℕ}

lemma psd_of_herm_idem {Q : Matrix (Fin N) (Fin N) ℂ} (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) :
    Q.PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self Q
  rwa [hQ.eq, hQQ] at h

lemma one_sub_herm_idem {Q : Matrix (Fin N) (Fin N) ℂ} (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) :
    (1 - Q).IsHermitian ∧ (1 - Q) * (1 - Q) = 1 - Q := by
  refine ⟨Matrix.isHermitian_one.sub hQ, ?_⟩
  rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hQQ]
  abel

/-- `0 ≤ Re tr(S Q)` for `S ⪰ 0` and a Hermitian idempotent `Q`. -/
lemma trace_psd_mul_proj_nonneg {S Q : Matrix (Fin N) (Fin N) ℂ} (hS : S.PosSemidef)
    (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) : 0 ≤ (S * Q).trace.re := by
  have h : (S * Q).trace = (Q * S * Qᴴ).trace := by
    rw [hQ.eq]
    calc (S * Q).trace = (S * (Q * Q)).trace := by rw [hQQ]
      _ = (S * Q * Q).trace := by rw [Matrix.mul_assoc]
      _ = (Q * (S * Q)).trace := Matrix.trace_mul_comm _ _
      _ = (Q * S * Q).trace := by rw [Matrix.mul_assoc]
  rw [h]
  exact (Complex.nonneg_iff.mp (hS.mul_mul_conjTranspose_same Q).trace_nonneg).1

/-- A finite family of orthonormal vectors gives a Hermitian idempotent `∑ |xₖ⟩⟨xₖ|`. -/
lemma orthonormal_proj {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → Fin N → ℂ)
    (hx : ∀ k ∈ s, ∀ l ∈ s, ip (x k) (x l) = if k = l then 1 else 0) :
    (∑ k ∈ s, outer (x k) (x k)).IsHermitian ∧
      (∑ k ∈ s, outer (x k) (x k)) * (∑ k ∈ s, outer (x k) (x k)) =
        ∑ k ∈ s, outer (x k) (x k) := by
  refine ⟨?_, ?_⟩
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun k _ => (outer_self_hermitian (x k)).eq
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mul_sum]
    simp_rw [outer_mul_outer]
    rw [Finset.sum_eq_single k]
    · rw [hx k hk k hk]; simp
    · intro l hl hlk
      rw [hx k hk l hl]; simp [Ne.symm hlk]
    · intro h; exact absurd hk h

end Proj

section Test

variable {d dB : ℕ} (ρ : DensityMatrix (d * dB)) {σA : Matrix (Fin d) (Fin d) ℂ}
  (hσA : σA.IsHermitian) (v : Fin d → ℝ)

/-- `diag(v)`. -/
noncomputable def Dv : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun i => ((v i : ℝ) : ℂ)

/-- `V = U diag(v) U†` with `U` an eigenbasis of `σ_A`. -/
noncomputable def Vv : Matrix (Fin d) (Fin d) ℂ := eU hσA * Dv v * (eU hσA)ᴴ

/-- `gₖ = √d U† ψₖ` (rows `gₖᵢ`). -/
noncomputable def gk (k : Fin (d * dB)) : Matrix (Fin d) (Fin dB) ℂ :=
  ((Real.sqrt d : ℝ) : ℂ) • ((eU hσA)ᴴ * psiM ρ k)

/-- `xₖ = √d V ψₖ = ∑ᵢ vᵢ uᵢ ⊗ gₖᵢ`. -/
noncomputable def xk (k : Fin (d * dB)) : Matrix (Fin d) (Fin dB) ℂ :=
  ((Real.sqrt d : ℝ) : ℂ) • (Vv hσA v * psiM ρ k)

lemma Dv_herm : (Dv v)ᴴ = Dv v := by
  unfold Dv
  rw [Matrix.diagonal_conjTranspose]
  congr 1

lemma Vv_herm : (Vv hσA v)ᴴ = Vv hσA v := by
  unfold Vv
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Dv_herm, Matrix.mul_assoc]

lemma trace_Vv : (Vv hσA v).trace = ((∑ i, v i : ℝ) : ℂ) := by
  unfold Vv
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, eU_conj_mul, Matrix.one_mul, Dv,
    Matrix.trace_diagonal, Complex.ofReal_sum]

lemma trace_Vv_sq : (Vv hσA v * Vv hσA v).trace = ((∑ i, v i ^ 2 : ℝ) : ℂ) := by
  have hU := eU_conj_mul hσA
  have : Vv hσA v * Vv hσA v = eU hσA * (Dv v * Dv v) * (eU hσA)ᴴ := by
    unfold Vv
    calc eU hσA * Dv v * (eU hσA)ᴴ * (eU hσA * Dv v * (eU hσA)ᴴ)
        = eU hσA * Dv v * ((eU hσA)ᴴ * eU hσA) * Dv v * (eU hσA)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [this, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, Dv,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => by push_cast; ring

lemma xk_eq (k : Fin (d * dB)) : xk ρ hσA v k = eU hσA * Dv v * gk ρ hσA k := by
  unfold xk gk Vv
  rw [Matrix.mul_smul]
  simp only [Matrix.mul_assoc]

lemma sqrt_d_sq (d : ℕ) :
    ((Real.sqrt d : ℝ) : ℂ) * ((Real.sqrt d : ℝ) : ℂ) = (d : ℂ) := by
  rw [sqrt_mul_sqrt_c _ (Nat.cast_nonneg d), Complex.ofReal_natCast]

lemma conjT_real_smul {p q : ℕ} (c : ℝ) (A : Matrix (Fin p) (Fin q) ℂ) :
    (((c : ℝ) : ℂ) • A)ᴴ = ((c : ℝ) : ℂ) • Aᴴ := by
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]

variable {ρ}

/-- The structural hypothesis furnished by `rho_structure`. -/
def Struct (ρ : DensityMatrix (d * dB)) : Prop :=
  ∀ k l, 0 < muR ρ k → 0 < muR ρ l →
    psiM ρ l * (psiM ρ k)ᴴ =
      if k = l then (((1 : ℝ) / d : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) else 0

/-- **(X1)** `⟨xₖ, xₗ⟩ = δₖₗ ∑ vᵢ²` on the support of `ρ`. -/
lemma ip_xk (hd : 0 < d) (hS : Struct ρ) {k l : Fin (d * dB)} (hk : 0 < muR ρ k)
    (hl : 0 < muR ρ l) :
    ip (vecM (xk ρ hσA v k)) (vecM (xk ρ hσA v l)) =
      if k = l then ((∑ i, v i ^ 2 : ℝ) : ℂ) else 0 := by
  rw [ip_vecM, Matrix.trace_mul_comm]
  unfold xk
  rw [conjT_real_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sqrt_d_sq d,
    Matrix.conjTranspose_mul, Vv_herm,
    show Vv hσA v * psiM ρ l * ((psiM ρ k)ᴴ * Vv hσA v) =
      Vv hσA v * (psiM ρ l * (psiM ρ k)ᴴ) * Vv hσA v by simp only [Matrix.mul_assoc],
    hS k l hk hl]
  by_cases hkl : k = l
  · simp only [hkl, ↓reduceIte, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.trace_smul, trace_Vv_sq, smul_eq_mul]
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    push_cast
    field_simp
  · simp [hkl]

lemma vecM_psiM (m : Fin (d * dB)) :
    vecM (psiM ρ m) = fun j => eU ρ.posSemidef.isHermitian j m := by
  funext j
  simp only [vecM, psiM, Matrix.of_apply, Prod.mk.eta, Equiv.apply_symm_apply]

/-- **(X2)** `⟨xₖ, ψₘ⟩ = δₖₘ (∑ vᵢ)/√d` on the support of `ρ`. -/
lemma ip_xk_psi (hd : 0 < d) (hS : Struct ρ) {k m : Fin (d * dB)} (hk : 0 < muR ρ k)
    (hm : 0 < muR ρ m) :
    ip (vecM (xk ρ hσA v k)) (vecM (psiM ρ m)) =
      if k = m then (((Real.sqrt d)⁻¹ * ∑ i, v i : ℝ) : ℂ) else 0 := by
  rw [ip_vecM, Matrix.trace_mul_comm]
  unfold xk
  rw [conjT_real_smul, Matrix.mul_smul, Matrix.conjTranspose_mul, Vv_herm, ← Matrix.mul_assoc,
    hS k m hk hm]
  by_cases hkm : k = m
  · simp only [hkm, ↓reduceIte, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, trace_Vv,
      smul_eq_mul]
    have hD : (0 : ℝ) < d := by exact_mod_cast hd
    have hs : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
    have : Real.sqrt d * (1 / d) = (Real.sqrt d)⁻¹ := by
      calc Real.sqrt d * (1 / d) = Real.sqrt d / (Real.sqrt d * Real.sqrt d) := by
            rw [Real.mul_self_sqrt hD.le]; ring
        _ = (Real.sqrt d)⁻¹ := by field_simp
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_assoc, this]
  · simp [hkm]

/-- **(X3)** `⟨xₖ, (σ_A ⊗ σ_B) xₖ⟩ = ∑ᵢ vᵢ² pᵢ (gₖ σ_Bᵀ gₖ†)ᵢᵢ`. -/
lemma ip_xk_sigma (σB : Matrix (Fin dB) (Fin dB) ℂ) (k : Fin (d * dB)) :
    ip (vecM (xk ρ hσA v k)) (kronMat σA σB *ᵥ vecM (xk ρ hσA v k)) =
      ∑ i, ((v i ^ 2 * hσA.eigenvalues i : ℝ) : ℂ) *
        (gk ρ hσA k * σBᵀ * (gk ρ hσA k)ᴴ) i i := by
  rw [kron_mulVec_vecM, ip_vecM, xk_eq]
  have hspec := eU_conj_spectral hσA
  have : (eU hσA * Dv v * gk ρ hσA k)ᴴ * (σA * (eU hσA * Dv v * gk ρ hσA k) * σBᵀ) =
      (gk ρ hσA k)ᴴ * (Dv v * ((eU hσA)ᴴ * σA * eU hσA) * Dv v) * (gk ρ hσA k * σBᵀ) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Dv_herm]
    simp only [Matrix.mul_assoc]
  rw [this, hspec, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc]
  rw [show Dv v * Matrix.diagonal (fun i => ((hσA.eigenvalues i : ℝ) : ℂ)) * Dv v =
      Matrix.diagonal (fun i => ((v i ^ 2 * hσA.eigenvalues i : ℝ) : ℂ)) by
    unfold Dv
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; push_cast; ring]
  rw [show Matrix.diagonal (fun i => ((v i ^ 2 * hσA.eigenvalues i : ℝ) : ℂ)) *
      (gk ρ hσA k * σBᵀ) * (gk ρ hσA k)ᴴ =
      Matrix.diagonal (fun i => ((v i ^ 2 * hσA.eigenvalues i : ℝ) : ℂ)) *
      (gk ρ hσA k * σBᵀ * (gk ρ hσA k)ᴴ) by simp only [Matrix.mul_assoc]]
  simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]

/-- **(X4)** `∑_{μₖ>0} gₖ† gₖ` is a Hermitian idempotent. -/
lemma gk_proj (hd : 0 < d) (hS : Struct ρ) :
    (∑ k ∈ Finset.univ.filter (fun k => 0 < muR ρ k), (gk ρ hσA k)ᴴ * gk ρ hσA k).IsHermitian ∧
    (∑ k ∈ Finset.univ.filter (fun k => 0 < muR ρ k), (gk ρ hσA k)ᴴ * gk ρ hσA k) *
      (∑ k ∈ Finset.univ.filter (fun k => 0 < muR ρ k), (gk ρ hσA k)ᴴ * gk ρ hσA k) =
      ∑ k ∈ Finset.univ.filter (fun k => 0 < muR ρ k), (gk ρ hσA k)ᴴ * gk ρ hσA k := by
  have hgg : ∀ k ∈ Finset.univ.filter (fun k => 0 < muR ρ k),
      ∀ l ∈ Finset.univ.filter (fun k => 0 < muR ρ k),
      gk ρ hσA k * (gk ρ hσA l)ᴴ = if k = l then 1 else 0 := by
    intro k hk l hl
    rw [Finset.mem_filter] at hk hl
    unfold gk
    rw [conjT_real_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sqrt_d_sq d,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      show (eU hσA)ᴴ * psiM ρ k * ((psiM ρ l)ᴴ * eU hσA) =
        (eU hσA)ᴴ * (psiM ρ k * (psiM ρ l)ᴴ) * eU hσA by simp only [Matrix.mul_assoc],
      hS l k hl.2 hk.2]
    by_cases hkl : k = l
    · subst hkl
      simp only [↓reduceIte, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, eU_conj_mul,
        smul_smul]
      have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
      rw [show (d : ℂ) * (((1 : ℝ) / d : ℝ) : ℂ) = 1 by push_cast; field_simp, one_smul]
    · simp [hkl, Ne.symm hkl]
  refine ⟨?_, ?_⟩
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mul_sum]
    rw [Finset.sum_eq_single k]
    · rw [show (gk ρ hσA k)ᴴ * gk ρ hσA k * ((gk ρ hσA k)ᴴ * gk ρ hσA k) =
          (gk ρ hσA k)ᴴ * (gk ρ hσA k * (gk ρ hσA k)ᴴ) * gk ρ hσA k by
          simp only [Matrix.mul_assoc], hgg k hk k hk]
      simp
    · intro l hl hlk
      rw [show (gk ρ hσA k)ᴴ * gk ρ hσA k * ((gk ρ hσA l)ᴴ * gk ρ hσA l) =
          (gk ρ hσA k)ᴴ * (gk ρ hσA k * (gk ρ hσA l)ᴴ) * gk ρ hσA l by
          simp only [Matrix.mul_assoc], hgg k hk l hl]
      simp [Ne.symm hlk]
    · intro h; exact absurd hk h

end Test

section Choose

/-- The weight choice `vᵢ ∝ 1/(λ₀ + rᵢ)`: if `rᵢ ≥ 0` and `∑ √rᵢ ≤ 1`, some unit `v` has
`(d^{-1/2} ∑ vᵢ)² - ∑ vᵢ² rᵢ ≥ λ₀ = √(1 - 1/d)`. -/
lemma choose_v {d : ℕ} (hd : 2 ≤ d) (r : Fin d → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hcs : ∑ i, Real.sqrt (r i) ≤ 1) :
    ∃ v : Fin d → ℝ, ∑ i, v i ^ 2 = 1 ∧
      Real.sqrt (1 - 1 / d) ≤ ((Real.sqrt d)⁻¹ * ∑ i, v i) ^ 2 - ∑ i, v i ^ 2 * r i := by
  set L := Real.sqrt (1 - 1 / (d : ℝ)) with hL
  have hD : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hD0 : (0 : ℝ) < d := by linarith
  have hL0 : 0 < L := Real.sqrt_pos.mpr (by
    have : 1 / (d : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hD0 (by norm_num)]; linarith
    linarith)
  have hsec := secular_ineq hd (fun i => Real.sqrt (r i)) (fun i => Real.sqrt_nonneg _) hcs
  simp only [Real.sq_sqrt (hr _)] at hsec
  rw [← hL] at hsec
  set c : Fin d → ℝ := fun i => 1 / (L + r i) with hc
  have hcpos : ∀ i, 0 < c i := fun i => by have := hr i; positivity
  set S1 := ∑ i, c i with hS1
  set S2 := ∑ i, c i ^ 2 with hS2
  have hd0 : 0 < d := by omega
  have hS2pos : 0 < S2 := by
    have : (0 : ℝ) < c ⟨0, hd0⟩ ^ 2 := by have := hcpos ⟨0, hd0⟩; positivity
    exact lt_of_lt_of_le this (Finset.single_le_sum (fun i _ => sq_nonneg (c i))
      (Finset.mem_univ _))
  have hS1d : (d : ℝ) ≤ S1 := hsec
  set t := Real.sqrt S2 with ht
  have htpos : 0 < t := Real.sqrt_pos.mpr hS2pos
  have htt : t ^ 2 = S2 := Real.sq_sqrt hS2pos.le
  refine ⟨fun i => c i / t, ?_, ?_⟩
  · simp only [div_pow, ← Finset.sum_div, htt]
    exact div_self hS2pos.ne'
  · have hcr : ∀ i, c i ^ 2 * r i = c i - L * c i ^ 2 := by
      intro i
      have : c i * (L + r i) = 1 := by
        rw [hc]; have := hr i; field_simp
      linear_combination c i * this
    have e1 : ∑ i, (c i / t) ^ 2 * r i = (S1 - L * S2) / S2 := by
      simp only [div_pow, htt]
      rw [show ∑ i, c i ^ 2 / S2 * r i = (∑ i, c i ^ 2 * r i) / S2 by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring]
      simp_rw [hcr]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have e2 : ((Real.sqrt d)⁻¹ * ∑ i, c i / t) ^ 2 = S1 ^ 2 / (d * S2) := by
      have : ∑ i, c i / t = S1 / t := by rw [Finset.sum_div]
      rw [this, mul_pow, div_pow, htt, inv_pow, Real.sq_sqrt hD0.le]
      field_simp
    rw [e1, e2]
    have hS1pos : 0 < S1 := by linarith
    have key : 0 ≤ S1 ^ 2 / (d * S2) - (S1 - L * S2) / S2 - L := by
      have : S1 ^ 2 / (d * S2) - (S1 - L * S2) / S2 - L = S1 * (S1 - d) / (d * S2) := by
        field_simp; ring
      rw [this]
      apply div_nonneg (mul_nonneg hS1pos.le (by linarith)) (by positivity)
    linarith

end Choose

section Assembly

variable {d dB : ℕ}

lemma ip_sub_right {N : ℕ} (x y z : Fin N → ℂ) : ip x (y - z) = ip x y - ip x z := by
  unfold ip
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp [mul_sub]

lemma ip_rho (ρ : DensityMatrix (d * dB)) (x : Fin (d * dB) → ℂ) :
    ip x (ρ.mat *ᵥ x) = ∑ m, ((muR ρ m : ℝ) : ℂ) * ip x (vecM (psiM ρ m)) *
      ip (vecM (psiM ρ m)) x := by
  set U := eU ρ.posSemidef.isHermitian
  have h1 : ip x (ρ.mat *ᵥ x) = ∑ i, ∑ m, ∑ j,
      ((muR ρ m : ℝ) : ℂ) * (star (x i) * U i m) * (star (U j m) * x j) := by
    simp only [ip, Matrix.mulVec, dotProduct, rho_entry, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ m, ((muR ρ m : ℝ) : ℂ) * ip x (vecM (psiM ρ m)) * ip (vecM (psiM ρ m)) x =
      ∑ m, ∑ i, ∑ j, ((muR ρ m : ℝ) : ℂ) * (star (x i) * U i m) * (star (U j m) * x j) := by
    simp only [ip, vecM_psiM, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]
  rw [h1, h2, Finset.sum_comm]

/-- **Theorem 4(3), lower bound for exact extremizers.** If `ρ, σ` are states on
`ℂ^d ⊗ ℂ^{d_B}` with `d ≥ 2`, `I(A;B)_ρ = 2 log₂ d` and `I(A;B)_σ = 0`, then
`T(ρ, σ) ≥ √(1 - 1/d)`. -/
theorem extremizer_lower (hd : 2 ≤ d) (ρ σ : DensityMatrix (d * dB))
    (hρ : qMutualInfo d dB ρ = 2 * log2 d) (hσ : qMutualInfo d dB σ = 0) :
    Real.sqrt (1 - 1 / d) ≤ traceDistance ρ σ := by
  have hd0 : 0 < d := by omega
  obtain ⟨-, hS⟩ := rho_structure ρ hd0 hρ
  have hσk := eq_kron_of_qMI_eq_zero σ hσ
  set σA := partialTraceB (dA := d) (dB := dB) σ.mat with hσAdef
  set σB := partialTraceA (dA := d) (dB := dB) σ.mat with hσBdef
  have hσApsd : σA.PosSemidef := partialTraceB_posSemidef σ.posSemidef
  have hσA : σA.IsHermitian := hσApsd.isHermitian
  have hσBpsd : σB.PosSemidef := partialTraceA_posSemidef σ.posSemidef
  have htrA : σA.trace = 1 := by rw [hσAdef, partialTraceB_trace, σ.trace_one]
  have htrB : σB.trace = 1 := by rw [hσBdef, partialTraceA_trace, σ.trace_one]
  set p := hσA.eigenvalues with hp
  have hp0 : ∀ i, 0 ≤ p i := hσApsd.eigenvalues_nonneg
  have hpsum : ∑ i, p i = 1 := by rw [hp, sum_eigenvalues_re, htrA, Complex.one_re]
  set K := Finset.univ.filter (fun k => 0 < muR ρ k) with hK
  set Q : Fin (d * dB) → Matrix (Fin d) (Fin d) ℂ :=
    fun k => gk ρ hσA k * σBᵀ * (gk ρ hσA k)ᴴ with hQ
  have hQpsd : ∀ k, (Q k).PosSemidef := fun k =>
    hσBpsd.transpose.mul_mul_conjTranspose_same (gk ρ hσA k)
  set q : Fin d → ℝ := fun i => ∑ k ∈ K, (Q k i i).re with hq
  have hq0 : ∀ i, 0 ≤ q i := fun i =>
    Finset.sum_nonneg fun k _ => diag_re_nonneg (hQpsd k) i
  have hqsum : ∑ i, q i ≤ 1 := by
    obtain ⟨hPh, hPP⟩ := gk_proj (ρ := ρ) hσA hd0 hS
    set P := ∑ k ∈ K, (gk ρ hσA k)ᴴ * gk ρ hσA k with hP
    obtain ⟨h1h, h1P⟩ := one_sub_herm_idem hPh hPP
    have hnn := trace_psd_mul_proj_nonneg hσBpsd.transpose h1h h1P
    have htrQ : ∀ k, (Q k).trace = (σBᵀ * ((gk ρ hσA k)ᴴ * gk ρ hσA k)).trace := by
      intro k
      rw [hQ]
      dsimp only
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
    have hsum : ∑ i, q i = (σBᵀ * P).trace.re := by
      simp only [hq]
      rw [Finset.sum_comm, hP, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← htrQ k, Matrix.trace, Complex.re_sum]
      rfl
    rw [hsum]
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re,
      Matrix.trace_transpose, htrB, Complex.one_re] at hnn
    linarith
  -- Cauchy–Schwarz
  have hcs : ∑ i, Real.sqrt (p i * q i) ≤ 1 := by
    have h := Real.sum_sqrt_mul_sqrt_le Finset.univ hp0 hq0
    simp_rw [← Real.sqrt_mul (hp0 _)] at h
    rw [hpsum, Real.sqrt_one, one_mul] at h
    calc _ ≤ Real.sqrt (∑ i, q i) := h
      _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hqsum
      _ = 1 := Real.sqrt_one
  obtain ⟨v, hv1, hval⟩ := choose_v hd (fun i => p i * q i)
    (fun i => mul_nonneg (hp0 i) (hq0 i)) hcs
  -- the test projection
  set x : Fin (d * dB) → Fin (d * dB) → ℂ := fun k => vecM (xk ρ hσA v k) with hx
  have horth : ∀ k ∈ K, ∀ l ∈ K, ip (x k) (x l) = if k = l then 1 else 0 := by
    intro k hk l hl
    rw [Finset.mem_filter] at hk hl
    rw [hx, ip_xk hσA v hd0 hS hk.2 hl.2, hv1, Complex.ofReal_one]
  obtain ⟨hXh, hXX⟩ := orthonormal_proj K x horth
  obtain ⟨h1h, h1X⟩ := one_sub_herm_idem hXh hXX
  have hT := trace_test_le_traceDistance ρ σ (psd_of_herm_idem hXh hXX) (psd_of_herm_idem h1h h1X)
  -- evaluate the test
  set c0 : ℝ := (Real.sqrt d)⁻¹ * ∑ i, v i with hc0
  have hrho : ∀ k ∈ K, ip (x k) (ρ.mat *ᵥ x k) = ((muR ρ k * c0 ^ 2 : ℝ) : ℂ) := by
    intro k hk
    rw [Finset.mem_filter] at hk
    rw [ip_rho, Finset.sum_eq_single k]
    · rw [ip_swap (vecM (psiM ρ k)), hx, ip_xk_psi hσA v hd0 hS hk.2 hk.2]
      simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal]
      rw [hc0]
      push_cast; ring
    · intro m _ hmk
      by_cases hm : 0 < muR ρ m
      · rw [hx, ip_xk_psi hσA v hd0 hS hk.2 hm]
        simp [Ne.symm hmk]
      · have : muR ρ m = 0 := le_antisymm (not_lt.mp hm) (muR_nonneg ρ m)
        simp [this]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hsig : ∀ k, ip (x k) (σ.mat *ᵥ x k) =
      ∑ i, ((v i ^ 2 * p i : ℝ) : ℂ) * (Q k i i) := by
    intro k
    rw [hσk, hx]
    exact ip_xk_sigma hσA v σB k
  have hmuK : ∑ k ∈ K, muR ρ k = 1 := by
    rw [hK, Finset.sum_filter_of_ne]
    · have := sum_eigenvalues_re ρ.posSemidef.isHermitian
      rw [ρ.trace_one, Complex.one_re] at this
      exact this
    · intro k _ hk
      exact lt_of_le_of_ne (muR_nonneg ρ k) (Ne.symm hk)
  have heval : (Matrix.trace ((∑ k ∈ K, outer (x k) (x k)) * (ρ.mat - σ.mat))).re =
      c0 ^ 2 - ∑ i, v i ^ 2 * (p i * q i) := by
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    have : ∀ k ∈ K, (Matrix.trace (outer (x k) (x k) * (ρ.mat - σ.mat))).re =
        muR ρ k * c0 ^ 2 - ∑ i, v i ^ 2 * p i * (Q k i i).re := by
      intro k hk
      rw [trace_outer_mul, Matrix.sub_mulVec, ip_sub_right, hrho k hk, hsig k, Complex.sub_re,
        Complex.ofReal_re, Complex.re_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [Complex.re_ofReal_mul]
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.sum_mul, hmuK, one_mul,
      Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hq, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  linarith

end Assembly

end InfoTheory.PaperProofs.MutualInformationSharpContinuity
