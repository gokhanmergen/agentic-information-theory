import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SyndromeKraus
import Mathlib.Analysis.Matrix.Spectrum

/-! Diagonalizing a common scalar leakage Gram gives orthogonal
syndrome copies of the logical qubit. Zero eigenvalues contribute
no leakage vectors. -/

open scoped BigOperators Matrix ComplexOrder

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {S K : Type*} [Fintype S] [DecidableEq S] [Fintype K] [DecidableEq K]

/-- A unitary mixing of an arbitrary set of leakage matrices. -/
def mixLeakage (E : K → Matrix S Bool ℂ) (U : Matrix K K ℂ) (k : K) : Matrix S Bool ℂ :=
  ∑ l, U l k • E l

/-- The matrix of scalar leakage overlaps transforms by the usual
unitary conjugation. -/
theorem mixLeakage_gram (E : K → Matrix S Bool ℂ) (G U : Matrix K K ℂ)
    (hG : ∀ a b, (E a)ᴴ * E b = G a b • 1) (i j : K) :
    (mixLeakage E U i)ᴴ * mixLeakage E U j = (Uᴴ*G*U) i j • (1 : Matrix Bool Bool ℂ) := by
  unfold mixLeakage
  calc
    _ = ∑ a : K, ∑ b : K, (star (U a i) * (U b j*G a b)) • (1 : Matrix Bool Bool ℂ) := by
      rw [Matrix.conjTranspose_sum,Matrix.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [Matrix.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,hG,smul_smul,smul_smul,mul_assoc]
    _ = _ := by
      simp_rw [← Finset.sum_smul]
      congr 1
      rw [Matrix.mul_assoc]
      simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring

/-- Inverting the unitary mixing recovers every original operator. -/
theorem mixLeakage_unmix (E : K → Matrix S Bool ℂ) (U : Matrix K K ℂ) (hU : U*Uᴴ=1) (k : K) :
    (∑ l, star (U k l) • mixLeakage E U l) = E k := by
  unfold mixLeakage
  simp only [Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  have h (a : K) : (∑ l, star (U k l)*U a l) = (U*Uᴴ) a k := by
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro l _
    exact mul_comm _ _
  simp_rw [← Finset.sum_smul,h,hU]
  rw [Finset.sum_eq_single k]
  · simp
  · intro a _ ha
    simp [Matrix.one_apply,ha]
  · simp

/-- A zero eigenvalue yields a zero mixed error, by its self Gram. -/
theorem mixLeakage_zero_of_gram_diagonal (E : K → Matrix S Bool ℂ) (G U : Matrix K K ℂ)
    (hG : ∀ a b, (E a)ᴴ*E b = G a b • 1) (v : K → ℝ)
    (hdiag : Uᴴ * G * U = Matrix.diagonal (fun k => (v k:ℂ))) (k : K) (hzero : v k=0) :
    mixLeakage E U k = 0 := by
  apply Matrix.conjTranspose_mul_self_eq_zero.mp
  rw [mixLeakage_gram E G U hG,hdiag,Matrix.diagonal_apply_eq,hzero,Complex.ofReal_zero,zero_smul]

/-- The normalized mixed error for each genuinely occupied syndrome. -/
def normalizedLeakage (E : K → Matrix S Bool ℂ) (U : Matrix K K ℂ) (v : K → ℝ)
    (k : {k : K // 0 < v k}) : Matrix S Bool ℂ :=
  ((Real.sqrt (v k.1):ℂ)⁻¹) • mixLeakage E U k.1

/-- Positive eigenvalues give mutually orthogonal isometric copies
of the full logical qubit. -/
theorem normalizedLeakage_gram (E : K → Matrix S Bool ℂ) (G U : Matrix K K ℂ)
    (hG : ∀ a b, (E a)ᴴ*E b = G a b • 1) (v : K → ℝ)
    (hdiag : Uᴴ*G*U=Matrix.diagonal (fun k => (v k:ℂ)))
    (a b : {k : K // 0 < v k}) :
    (normalizedLeakage E U v a)ᴴ * normalizedLeakage E U v b = if a=b then 1 else 0 := by
  unfold normalizedLeakage
  rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,mixLeakage_gram E G U hG,hdiag]
  by_cases h : a=b
  · subst b
    rw [if_pos rfl,Matrix.diagonal_apply_eq,smul_smul,smul_smul]
    have hstar : star ((Real.sqrt (v a.1):ℂ)⁻¹) = (Real.sqrt (v a.1):ℂ)⁻¹ := by
      rw [← Complex.ofReal_inv]
      exact Complex.conj_ofReal _
    rw [hstar]
    have hroot : (Real.sqrt (v a.1):ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 a.2).ne'
    have hsq : (Real.sqrt (v a.1):ℂ)^2 = (v a.1:ℂ) := by
      exact_mod_cast Real.sq_sqrt a.2.le
    rw [← hsq]
    have hcoef : ((Real.sqrt (v a.1):ℂ)⁻¹ * (Real.sqrt (v a.1):ℂ)⁻¹) *
        (Real.sqrt (v a.1):ℂ)^2 = 1 := by field_simp
    rw [hcoef,one_smul]
  · have ha : a.1≠b.1 := fun h' => h (Subtype.ext h')
    rw [if_neg h,Matrix.diagonal_apply_ne _ ha,zero_smul,smul_zero,smul_zero]

/-- The scalar form of a positive leakage Gram admits the exact
matrix diagonalization used in recovery. -/
theorem leakageGram_diagonalize (G : Matrix K K ℂ) (hG : G.PosSemidef) :
    let U : Matrix K K ℂ := hG.isHermitian.eigenvectorUnitary
    (U*Uᴴ=1) ∧
    (Uᴴ*G*U=Matrix.diagonal (fun k => (hG.isHermitian.eigenvalues k:ℂ))) ∧
    ∀ k, 0 ≤ hG.isHermitian.eigenvalues k := by
  dsimp only
  constructor
  · exact Unitary.coe_mul_star_self _
  constructor
  · simpa only [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose, RCLike.ofReal_eq_complex_ofReal, Function.comp_def] using
      hG.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  · exact hG.eigenvalues_nonneg

/-- The code is the distinguished copy, with one additional copy for
each positive eigenvalue of the leakage form. -/
def leakageSyndromeFrame (V : Matrix S Bool ℂ) (E : K → Matrix S Bool ℂ)
    (U : Matrix K K ℂ) (v : K → ℝ) : Option {k : K // 0 < v k} → Matrix S Bool ℂ
  | none => V
  | some k => normalizedLeakage E U v k

/-- Inserting the code alongside the normalized error syndromes gives
a single orthogonal frame. -/
theorem leakageSyndromeFrame_isometries (V : Matrix S Bool ℂ)
    (E : K → Matrix S Bool ℂ) (G U : Matrix K K ℂ) (v : K → ℝ)
    (hv : Vᴴ*V=1) (hEV : ∀ k, Vᴴ*E k=0) (hG : ∀ a b, (E a)ᴴ*E b=G a b • 1)
    (hdiag : Uᴴ*G*U=Matrix.diagonal (fun k => (v k:ℂ))) :
    SyndromeIsometries (leakageSyndromeFrame V E U v) := by
  intro i j
  have horth (k : {k : K // 0 < v k}) : Vᴴ*normalizedLeakage E U v k=0 := by
    simp [normalizedLeakage,mixLeakage,Matrix.mul_sum,Matrix.mul_smul,hEV]
  cases i with
  | none =>
    cases j with
    | none => simpa [leakageSyndromeFrame] using hv
    | some j => simpa [leakageSyndromeFrame] using horth j
  | some i =>
    cases j with
    | none =>
      have h := congrArg Matrix.conjTranspose (horth i)
      simpa [leakageSyndromeFrame,Matrix.conjTranspose_mul] using h
    | some j =>
      simpa [leakageSyndromeFrame] using normalizedLeakage_gram E G U hG v hdiag i j

/-- Unitary reconstruction uses just the occupied syndromes. The
mixture coefficient includes the square root of its Gram eigenvalue. -/
theorem normalizedLeakage_reconstruct (E : K → Matrix S Bool ℂ) (G U : Matrix K K ℂ)
    (hU : U*Uᴴ=1) (hG : ∀ a b, (E a)ᴴ*E b=G a b • 1) (v : K → ℝ)
    (hv : ∀ k, 0 ≤ v k) (hdiag : Uᴴ*G*U=Matrix.diagonal (fun k => (v k:ℂ))) (k : K) :
    (∑ l : {l : K // 0 < v l},
      (star (U k l.1)*(Real.sqrt (v l.1):ℂ)) • normalizedLeakage E U v l) = E k := by
  have hterm (l : {l : K // 0 < v l}) :
      (star (U k l.1)*(Real.sqrt (v l.1):ℂ)) • normalizedLeakage E U v l =
        star (U k l.1) • mixLeakage E U l.1 := by
    unfold normalizedLeakage
    rw [smul_smul,mul_assoc,mul_inv_cancel₀,mul_one]
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 l.2).ne'
  simp_rw [hterm]
  let f (l : K) := star (U k l) • mixLeakage E U l
  have hzero : (∑ l : {l : K // ¬ 0 < v l}, f l) = 0 := by
    apply Finset.sum_eq_zero
    intro l _
    have hz : v l.1 = 0 := le_antisymm (le_of_not_gt l.2) (hv l.1)
    simp [f,mixLeakage_zero_of_gram_diagonal E G U hG v hdiag l.1 hz]
  have hsum := Fintype.sum_subtype_add_sum_subtype (fun l => 0 < v l) f
  rw [hzero,add_zero] at hsum
  change (∑ l : {l : K // 0 < v l}, f l) = E k
  rw [hsum]
  exact mixLeakage_unmix E U hU k


end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
