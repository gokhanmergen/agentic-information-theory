import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.DiagonalDephasing
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.GaussianChannel
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.GaussianGauge
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.GaussianTangentOperator
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.GaussianMoments
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.GaussianOperatorMoments
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.ControlledTangent
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.StinespringTensor
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.StinespringTangent
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.StinespringMarginal
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.StinespringRows
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.StinespringProtocol
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.StinespringParallel
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.StinespringPhysicalParallel
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SpinGaussianBounds
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.RamseyBlocks
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.DephasingGaugeReduction
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SLDMeasurement
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SLDChannel
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SLDDerivative
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SLDProduct
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.RamseySLD
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Finite-dimensional variational claims for correlated quantum metrology

The statements concern the box objectives of the correlated-dephasing model.
`σ.PosSemidef` is the real symmetric positive-semidefinite condition; `signal`
and `noise` are the linear form and quadratic form specified in the paper.
-/

open scoped BigOperators InnerProductSpace

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Correlation (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

variable {n : ℕ}

def inBox (w : Vec n) : Prop := ∀ i, |w i| ≤ 1

def signal (g w : Vec n) : ℝ := g ⬝ᵥ w

def noise (σ : Correlation n) (w : Vec n) : ℝ := w ⬝ᵥ (Matrix.mulVec σ w)

def scaledNoise (t γ : ℝ) (σ : Correlation n) (w : Vec n) : ℝ := 4 * γ * t * noise σ w

def numerator (t : ℝ) (g w : Vec n) : ℝ := 4 * t ^ 2 * signal g w ^ 2

noncomputable def variational (t γ : ℝ) (σ : Correlation n) (g : Vec n) : ℝ :=
  sSup {r | ∃ w : Vec n, inBox w ∧ r = numerator t g w / (1 + scaledNoise t γ σ w)}

noncomputable def adaptive (t γ : ℝ) (σ : Correlation n) (g : Vec n) : ℝ :=
  sSup {r | ∃ w : Vec n, inBox w ∧ scaledNoise t γ σ w ≤ 1 ∧ r = numerator t g w}

private theorem smul_signal (g w : Vec n) (c : ℝ) :
    signal g (c • w) = c * signal g w := by
  simp only [signal, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem smul_noise (σ : Correlation n) (w : Vec n) (c : ℝ) :
    noise σ (c • w) = c ^ 2 * noise σ w := by
  simp only [noise, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem smul_scaledNoise (σ : Correlation n) (w : Vec n) (t γ c : ℝ) :
    scaledNoise t γ σ (c • w) = c ^ 2 * scaledNoise t γ σ w := by
  unfold scaledNoise
  rw [smul_noise]
  ring

private theorem smul_numerator (t : ℝ) (g w : Vec n) (c : ℝ) :
    numerator t g (c • w) = c ^ 2 * numerator t g w := by
  unfold numerator
  rw [smul_signal]
  ring

private theorem numerator_nonneg (t : ℝ) (g w : Vec n) : 0 ≤ numerator t g w := by
  unfold numerator
  positivity

private theorem signal_abs_le (g w : Vec n) (hw : inBox w) :
    |signal g w| ≤ ∑ i, |g i| := by
  unfold signal dotProduct
  calc
    |∑ i, g i * w i| ≤ ∑ i, |g i * w i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |g i| := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hw i)

private theorem numerator_le (t : ℝ) (g w : Vec n) (hw : inBox w) :
    numerator t g w ≤ 4 * t ^ 2 * (∑ i, |g i|) ^ 2 := by
  have h := signal_abs_le g w hw
  unfold numerator
  rw [← sq_abs (signal g w)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h _) (by positivity)

private theorem scaledNoise_nonneg (t γ : ℝ) (σ : Correlation n) (w : Vec n)
    (ht : 0 ≤ t) (hγ : 0 ≤ γ) (hσ : σ.PosSemidef) : 0 ≤ scaledNoise t γ σ w :=
  mul_nonneg (by positivity) (by simpa [noise, star_trivial] using hσ.dotProduct_mulVec_nonneg w)

private theorem box_smul (w : Vec n) (hw : inBox w) {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) :
    inBox (c • w) := by
  intro i
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc]
  exact (mul_le_of_le_one_right hc (hw i)).trans hc'

/-- The exact two-sided comparison between the box objectives in Theorem 1(a).
Both suprema are over their stated feasible sets with the same time and noise normalization. -/
theorem variational_sandwich (t γ : ℝ) (σ : Correlation n) (g : Vec n)
    (ht : 0 < t) (hγ : 0 ≤ γ) (hσ : σ.PosSemidef) :
    variational t γ σ g ≤ adaptive t γ σ g ∧ adaptive t γ σ g ≤ 2 * variational t γ σ g := by
  have hn (w : Vec n) := scaledNoise_nonneg t γ σ w ht.le hγ hσ
  have hV : BddAbove {r | ∃ w : Vec n, inBox w ∧
      r = numerator t g w / (1 + scaledNoise t γ σ w)} :=
    ⟨_, by
      rintro _ ⟨w, hw, rfl⟩
      exact (div_le_self (numerator_nonneg t g w) (by linarith [hn w])).trans (numerator_le t g w hw)⟩
  have hA : BddAbove {r | ∃ w : Vec n, inBox w ∧ scaledNoise t γ σ w ≤ 1 ∧
      r = numerator t g w} :=
    ⟨_, by rintro _ ⟨w, hw, _, rfl⟩; exact numerator_le t g w hw⟩
  have hV₀ : Set.Nonempty {r | ∃ w : Vec n, inBox w ∧
      r = numerator t g w / (1 + scaledNoise t γ σ w)} :=
    ⟨_, 0, by intro i; simp, rfl⟩
  have hA₀ : Set.Nonempty {r | ∃ w : Vec n, inBox w ∧ scaledNoise t γ σ w ≤ 1 ∧
      r = numerator t g w} :=
    ⟨_, 0, by intro i; simp, by simp [scaledNoise, noise], rfl⟩
  constructor
  · apply csSup_le hV₀
    rintro _ ⟨w, hw, rfl⟩
    let q := scaledNoise t γ σ w
    let c := (Real.sqrt (1 + q))⁻¹
    have hpos : 0 < 1 + q := by dsimp [q]; linarith [hn w]
    have hs : 0 < Real.sqrt (1 + q) := Real.sqrt_pos.2 hpos
    have hc : 0 ≤ c := inv_nonneg.mpr hs.le
    have hc' : c ≤ 1 := by
      apply inv_le_one_of_one_le₀
      simpa using Real.sqrt_le_sqrt (show 1 ≤ 1 + q by dsimp [q]; linarith [hn w])
    have hsq : c ^ 2 = (1 + q)⁻¹ := by
      dsimp [c]
      rw [inv_pow, Real.sq_sqrt hpos.le]
    apply le_csSup hA
    refine ⟨c • w, box_smul w hw hc hc', ?_, ?_⟩
    · rw [smul_scaledNoise, hsq]
      change (1 + q)⁻¹ * q ≤ 1
      rw [mul_comm, ← div_eq_mul_inv, div_le_iff₀ hpos]
      linarith
    · rw [smul_numerator, hsq, div_eq_mul_inv, mul_comm]
  · apply csSup_le hA₀
    rintro _ ⟨w, hw, hq, rfl⟩
    have h := le_csSup hV ⟨w, hw, rfl⟩
    have hden : 0 < 1 + scaledNoise t γ σ w := by linarith [hn w]
    have hnum := numerator_nonneg t g w
    have hmul : numerator t g w ≤
        2 * (numerator t g w / (1 + scaledNoise t γ σ w)) := by
      rw [← mul_div_assoc, le_div_iff₀ hden]
      nlinarith [mul_le_mul_of_nonneg_left hq hnum]
    exact hmul.trans (mul_le_mul_of_nonneg_left h (by norm_num))

/-- The box LP for two constraint matrices. In the three-axis model these are
`γZ • Z` and `(γX * γY) • Matrix.hadamard X Y`. -/
noncomputable def lambdaBox (A B : Correlation n) (g : Vec n) : ℝ :=
  sSup {r | ∃ w : Vec n, inBox w ∧ A.mulVec w = 0 ∧ B.mulVec w = 0 ∧ r = signal g w}

private theorem lambdaBox_zero_iff_annihilates (A B : Correlation n) (g : Vec n) :
    lambdaBox A B g = 0 ↔
      ∀ w : Vec n, A.mulVec w = 0 → B.mulVec w = 0 → signal g w = 0 := by
  have hb : BddAbove {r | ∃ w : Vec n, inBox w ∧ A.mulVec w = 0 ∧
      B.mulVec w = 0 ∧ r = signal g w} :=
    ⟨_, by rintro _ ⟨w, hw, _, _, rfl⟩; exact (le_abs_self _).trans (signal_abs_le g w hw)⟩
  have hmem : (0 : ℝ) ∈ {r | ∃ w : Vec n, inBox w ∧ A.mulVec w = 0 ∧
      B.mulVec w = 0 ∧ r = signal g w} :=
    ⟨0, by intro i; simp, by simp, by simp, by simp [signal]⟩
  constructor
  · intro h w hA hB
    let S : ℝ := 1 + ∑ i, |w i|
    have hS : 0 < S := by
      have hsum : 0 ≤ ∑ i, |w i| := Finset.sum_nonneg fun i _ => abs_nonneg (w i)
      dsimp [S]
      linarith
    let c := S⁻¹
    have hc : 0 < c := inv_pos.mpr hS
    have hw : inBox (c • w) := by
      intro i
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc.le]
      have h := Finset.single_le_sum (f := fun j => |w j|) (fun j _ => abs_nonneg (w j))
        (Finset.mem_univ i)
      change S⁻¹ * |w i| ≤ 1
      rw [mul_comm, ← div_eq_mul_inv, div_le_iff₀ hS]
      dsimp [S]
      linarith
    have hAc : A.mulVec (c • w) = 0 := by rw [Matrix.mulVec_smul, hA, smul_zero]
    have hBc : B.mulVec (c • w) = 0 := by rw [Matrix.mulVec_smul, hB, smul_zero]
    have hpos := le_csSup hb ⟨c • w, hw, hAc, hBc, rfl⟩
    change _ ≤ lambdaBox A B g at hpos
    rw [h, smul_signal] at hpos
    have hwn : inBox (-(c • w)) := fun i => by simpa only [Pi.neg_apply, abs_neg] using hw i
    have hAn : A.mulVec (-(c • w)) = 0 := by rw [Matrix.mulVec_neg, hAc, neg_zero]
    have hBn : B.mulVec (-(c • w)) = 0 := by rw [Matrix.mulVec_neg, hBc, neg_zero]
    have hneg := le_csSup hb ⟨-(c • w), hwn, hAn, hBn, rfl⟩
    change _ ≤ lambdaBox A B g at hneg
    change g ⬝ᵥ (-(c • w)) ≤ lambdaBox A B g at hneg
    rw [h, dotProduct_neg] at hneg
    change -signal g (c • w) ≤ 0 at hneg
    rw [smul_signal] at hneg
    exact (mul_eq_zero.mp (le_antisymm hpos (by linarith))).resolve_left hc.ne'
  · intro h
    apply le_antisymm _ (le_csSup hb hmem)
    apply csSup_le ⟨0, hmem⟩
    rintro _ ⟨w, _, hA, hB, rfl⟩
    rw [h w hA hB]

/-- In the three-axis LP the zero amplitude is equivalent to the signal vanishing on
the common kernel, including all zero-rate cases. -/
theorem threePauli_zero_iff_annihilates (X Y Z : Correlation n) (g : Vec n) (γX γY γZ : ℝ) :
    lambdaBox (γZ • Z) ((γX * γY) • Matrix.hadamard X Y) g = 0 ↔
      ∀ w : Vec n, (γZ • Z).mulVec w = 0 →
        ((γX * γY) • Matrix.hadamard X Y).mulVec w = 0 → signal g w = 0 :=
  lambdaBox_zero_iff_annihilates _ _ _

private theorem annihilates_iff_in_column_sum (A B : Correlation n) (g : Vec n)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (∀ w : Vec n, A.mulVec w = 0 → B.mulVec w = 0 → signal g w = 0) ↔
      ∃ u v : Vec n, g = A.mulVec u + B.mulVec v := by
  let M := A.toEuclideanLin
  let N := B.toEuclideanLin
  have hM : M.adjoint = M := by
    dsimp [M]
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hA.eq]
  have hN : N.adjoint = N := by
    dsimp [N]
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hB.eq]
  have horth : (M.ker ⊓ N.ker)ᗮ = M.range ⊔ N.range := by
    -- Use the orthogonal complement of the sum of the column spaces.
    have heq : (M.range ⊔ N.range)ᗮ = M.ker ⊓ N.ker := by
      rw [← Submodule.inf_orthogonal, LinearMap.orthogonal_range, LinearMap.orthogonal_range, hM, hN]
    rw [← heq, Submodule.orthogonal_orthogonal]
  have hsignal (w : EuclideanSpace ℝ (Fin n)) :
      ⟪WithLp.toLp 2 g, w⟫_ℝ = signal g w.ofLp := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simpa [signal, star_trivial] using dotProduct_comm w.ofLp g
  have hcasts (w : EuclideanSpace ℝ (Fin n)) :
      (M w = 0 ↔ A.mulVec w.ofLp = 0) ∧ (N w = 0 ↔ B.mulVec w.ofLp = 0) := by
    change (WithLp.toLp 2 (A.mulVec w.ofLp) = WithLp.toLp 2 0 ↔ _) ∧
      (WithLp.toLp 2 (B.mulVec w.ofLp) = WithLp.toLp 2 0 ↔ _)
    exact ⟨(WithLp.equiv 2 (Vec n)).symm.injective.eq_iff,
      (WithLp.equiv 2 (Vec n)).symm.injective.eq_iff⟩
  have hrange :
      WithLp.toLp 2 g ∈ M.range ⊔ N.range ↔ ∃ u v : Vec n, g = A.mulVec u + B.mulVec v := by
    rw [Submodule.mem_sup]
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, h⟩
      exact ⟨u.ofLp, v.ofLp, (congrArg WithLp.ofLp h).symm⟩
    · rintro ⟨u, v, hu⟩
      refine ⟨M (WithLp.toLp 2 u), ⟨_, rfl⟩, N (WithLp.toLp 2 v), ⟨_, rfl⟩, ?_⟩
      exact congrArg (WithLp.toLp 2) hu.symm
  rw [← hrange, ← horth, Submodule.mem_orthogonal']
  constructor
  · intro h w hw
    have hw' : M w = 0 ∧ N w = 0 := hw
    exact (hsignal w).trans (h w.ofLp ((hcasts w).1.mp hw'.1) ((hcasts w).2.mp hw'.2))
  · intro h w hu hv
    let w' : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 w
    exact (hsignal w').symm.trans (h w' ⟨(hcasts w').1.mpr hu, (hcasts w').2.mpr hv⟩)

/-- The exact column-space criterion for the zero value of the box LP in Theorem 2(b).
Take `A = γZ • Z`, `B = (γX * γY) • Matrix.hadamard X Y`. -/
theorem lambdaBox_zero_iff_in_column_sum (A B : Correlation n) (g : Vec n)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    lambdaBox A B g = 0 ↔ ∃ u v : Vec n, g = A.mulVec u + B.mulVec v :=
  (lambdaBox_zero_iff_annihilates _ _ _).trans (annihilates_iff_in_column_sum A B g hA hB)

/-- The two-variable inequality used to evaluate the localized-block objective. -/
theorem localized_block_scalar (t γ m : ℝ) (ht : 0 < t) (hγ : 0 < γ)
    (hm : 1 ≤ 8 * γ * t * m) :
    IsGreatest
      {z | ∃ y ∈ Set.Icc (-m) m, z = 4 * t ^ 2 * (2 + y) ^ 2 / (1 + 4 * γ * t * y ^ 2)}
      (16 * t ^ 2 + t / γ) := by
  have hp : 0 < 8 * γ * t := by positivity
  have ymem : (1 / (8 * γ * t) : ℝ) ∈ Set.Icc (-m) m := by
    have hle := (div_le_iff₀ hp).2 (by simpa [mul_comm] using hm)
    have hy : 0 ≤ 1 / (8 * γ * t) := by positivity
    exact ⟨by linarith, hle⟩
  have hid (y : ℝ) :
      (16 * t ^ 2 + t / γ) * (1 + 4 * γ * t * y ^ 2) -
        4 * t ^ 2 * (2 + y) ^ 2 = t / γ * (8 * γ * t * y - 1) ^ 2 := by
    field_simp [hγ.ne']
    ring
  constructor
  · refine ⟨_, ymem, ?_⟩
    have hpos : 0 < 1 + 4 * γ * t * (1 / (8 * γ * t)) ^ 2 := by positivity
    rw [eq_div_iff hpos.ne']
    have h := hid (1 / (8 * γ * t))
    rw [mul_one_div_cancel hp.ne', sub_self, zero_pow (by decide), mul_zero] at h
    linarith
  · rintro _ ⟨y, _, rfl⟩
    have hpos : 0 < 1 + 4 * γ * t * y ^ 2 := by positivity
    rw [div_le_iff₀ hpos]
    have hg : 0 ≤ t / γ * (8 * γ * t * y - 1) ^ 2 := by positivity
    linarith [hid y]

private theorem noise_of_constant_one (σ : Correlation n) (lam : ℝ)
    (hrow : σ.mulVec (1 : Vec n) = fun _ => lam) :
    noise σ (1 : Vec n) = lam * n := by
  rw [noise, hrow]
  simp [dotProduct, mul_comm]

/-- The constant-row-sum formula in Proposition 1, item 4. It includes the zero,
independent, and collective row sums of items 1–3. -/
theorem variational_constant_row_sum (hn : 0 < n) (t γ lam : ℝ) (ht : 0 < t) (hγ : 0 ≤ γ)
    (σ : Correlation n) (hσ : σ.PosSemidef) (hrow : σ.mulVec (1 : Vec n) = fun _ => lam) :
    variational t γ σ (1 : Vec n) = 4 * t ^ 2 * (n : ℝ) ^ 2 / (1 + 4 * γ * lam * t * n) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hqone := noise_of_constant_one σ lam hrow
  have hlam : 0 ≤ lam := by
    have hp : 0 ≤ noise σ (1 : Vec n) := by
      simpa [noise, star_trivial] using hσ.dotProduct_mulVec_nonneg (1 : Vec n)
    rw [hqone] at hp
    exact nonneg_of_mul_nonneg_left hp hn'
  have hsignalOne : signal (1 : Vec n) (1 : Vec n) = (n : ℝ) := by simp [signal, dotProduct]
  have hnumOne : numerator t (1 : Vec n) (1 : Vec n) = 4 * t ^ 2 * (n : ℝ) ^ 2 := by
    rw [numerator, hsignalOne]
  have hscaledOne : scaledNoise t γ σ (1 : Vec n) = 4 * γ * lam * t * n := by
    rw [scaledNoise, hqone]
    ring
  have hsymmetric : σ.transpose = σ := by simpa using hσ.isHermitian.eq
  have hcross (v w : Vec n) :
      v ⬝ᵥ σ.mulVec w = w ⬝ᵥ σ.mulVec v := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hsymmetric, dotProduct_comm]
  have hmax : IsGreatest {r | ∃ w : Vec n, inBox w ∧
      r = numerator t (1 : Vec n) w / (1 + scaledNoise t γ σ w)}
      (numerator t (1 : Vec n) (1 : Vec n) / (1 + scaledNoise t γ σ (1 : Vec n))) := by
    refine ⟨⟨1, by intro i; simp, rfl⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    let μ := signal (1 : Vec n) w / n
    let v : Vec n := w - μ • 1
    have hbox : |μ| ≤ 1 := by
      have h := signal_abs_le (1 : Vec n) w hw
      change |signal (1 : Vec n) w| ≤ ∑ i : Fin n, |(1 : Vec n) i| at h
      simp at h
      change |signal (1 : Vec n) w / n| ≤ 1
      rwa [abs_div, abs_of_pos hn', div_le_one hn']
    have hv : v + μ • (1 : Vec n) = w := sub_add_cancel _ _
    have hsum : signal (1 : Vec n) v = 0 := by
      unfold v signal
      rw [dotProduct_sub, dotProduct_smul]
      change signal (1 : Vec n) w - μ * signal (1 : Vec n) (1 : Vec n) = 0
      rw [hsignalOne]
      dsimp [μ]
      rw [div_mul_cancel₀ _ hn'.ne', sub_self]
    have hcross₀ : v ⬝ᵥ σ.mulVec (μ • (1 : Vec n)) = 0 := by
      rw [Matrix.mulVec_smul, hrow, dotProduct_smul]
      have he : v ⬝ᵥ (fun _ => lam) = lam * signal (1 : Vec n) v := by
        rw [show (fun _ : Fin n => lam) = lam • (1 : Vec n) by funext i; simp]
        rw [dotProduct_smul, smul_eq_mul, dotProduct_comm]
        rfl
      rw [he, hsum]
      simp
    have hq : noise σ w = noise σ v + μ ^ 2 * noise σ (1 : Vec n) := by
      rw [← hv]
      have he : noise σ (v + μ • (1 : Vec n)) = noise σ v + noise σ (μ • (1 : Vec n)) := by
        unfold noise
        rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hcross₀,
          hcross (μ • (1 : Vec n)) v, hcross₀, add_zero, zero_add]
      rw [he, smul_noise]
    have hqp : 0 ≤ noise σ v := by simpa [noise, star_trivial] using hσ.dotProduct_mulVec_nonneg v
    have hscaled : μ ^ 2 * scaledNoise t γ σ (1 : Vec n) ≤ scaledNoise t γ σ w := by
      unfold scaledNoise
      rw [hq]
      nlinarith [mul_nonneg (show 0 ≤ 4 * γ * t by positivity) hqp]
    have hnumer : numerator t (1 : Vec n) w = μ ^ 2 * numerator t (1 : Vec n) (1 : Vec n) := by
      rw [numerator, hnumOne]
      dsimp [μ]
      field_simp
    have hsq : μ ^ 2 ≤ 1 := by rwa [← sq_abs μ, sq_le_one_iff_abs_le_one, abs_abs]
    have hnon := scaledNoise_nonneg t γ σ (1 : Vec n) ht.le hγ hσ
    have hpos : 0 < 1 + μ ^ 2 * scaledNoise t γ σ (1 : Vec n) := by positivity
    have hpos' : 0 < 1 + scaledNoise t γ σ w := by
      linarith [scaledNoise_nonneg t γ σ w ht.le hγ hσ]
    have hN := numerator_nonneg t (1 : Vec n) (1 : Vec n)
    calc
      _ ≤ numerator t (1 : Vec n) w / (1 + μ ^ 2 * scaledNoise t γ σ (1 : Vec n)) :=
        div_le_div_of_nonneg_left (numerator_nonneg _ _ _) hpos (by linarith)
      _ ≤ _ := by
        rw [hnumer, div_le_div_iff₀ hpos (by linarith)]
        nlinarith [mul_le_mul_of_nonneg_right hsq hN]
  unfold variational
  rw [hmax.csSup_eq, hnumOne, hscaledOne]

def staggered (m : ℕ) : Vec (2 * m) := fun i => (-1 : ℝ) ^ i.val

private theorem sum_staggered (m : ℕ) : (∑ i, staggered m i) = 0 := by
  unfold staggered
  rw [Fin.sum_univ_eq_sum_range]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    have he : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
    rw [pow_succ _ (2 * m), he]
    norm_num

/-- The finite matrix assertions of Corollary 1 for the collective/staggered example.
The zero-based staggered signs give the same outer product as one-based signs. -/
theorem staggered_corollary_matrices (m : ℕ) :
    let v := staggered m
    let X : Correlation (2 * m) := Matrix.vecMulVec (1 : Vec (2 * m)) 1
    let Y := Matrix.vecMulVec v v
    X.PosSemidef ∧ Y.PosSemidef ∧ (∀ i, X i i = 1 ∧ Y i i = 1) ∧
      Matrix.hadamard X Y = Y ∧ Y.mulVec 1 = 0 ∧
      lambdaBox 0 (Matrix.hadamard X Y) (1 : Vec (2 * m)) = (2 * m : ℕ) := by
  dsimp only
  let v := staggered m
  let X : Correlation (2 * m) := Matrix.vecMulVec (1 : Vec (2 * m)) 1
  let Y := Matrix.vecMulVec v v
  change X.PosSemidef ∧ Y.PosSemidef ∧ (∀ i, X i i = 1 ∧ Y i i = 1) ∧
    Matrix.hadamard X Y = Y ∧ Y.mulVec 1 = 0 ∧
    lambdaBox 0 (Matrix.hadamard X Y) (1 : Vec (2 * m)) = (2 * m : ℕ)
  have psd (a : Vec (2 * m)) : (Matrix.vecMulVec a a).PosSemidef := by
    simpa [star_trivial] using Matrix.posSemidef_vecMulVec_self_star a
  have hdiag i : X i i = 1 ∧ Y i i = 1 := by
    constructor
    · simp [X]
    · change (-1 : ℝ) ^ i.val * (-1 : ℝ) ^ i.val = 1
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
  have hHad : Matrix.hadamard X Y = Y := by
    ext i j
    simp [X]
  have hker : Y.mulVec 1 = 0 := by
    have hs : v ⬝ᵥ (1 : Vec (2 * m)) = 0 := by
      simpa [dotProduct, v] using sum_staggered m
    dsimp [Y]
    rw [Matrix.vecMulVec_mulVec, hs]
    ext i
    simp
  have hopt : IsGreatest {r | ∃ w : Vec (2 * m), inBox w ∧
      (0 : Correlation (2 * m)).mulVec w = 0 ∧ Y.mulVec w = 0 ∧
      r = signal (1 : Vec (2 * m)) w} ((2 * m : ℕ) : ℝ) := by
    constructor
    · exact ⟨1, by intro i; simp, by simp, hker, by simp [signal, dotProduct]⟩
    · rintro _ ⟨w, hw, _, _, rfl⟩
      exact (le_abs_self _).trans (by simpa using signal_abs_le (1 : Vec (2 * m)) w hw)
  exact ⟨psd 1, psd v, hdiag, hHad, hker, by rw [hHad]; exact hopt.csSup_eq⟩

end InfoTheory.PaperProofs.CorrelatedQuantumMetrology

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.diagonalLindblad_apply,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.diagonalDephasingStep_zero,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.diagonalDephasingStep_add,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.diagonalDephasingStep_hasDerivAt,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.diagonalDephasingStep_equal_subdivision,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.diagonalGaussianDensity_formula,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.integral_diagonalGaussianDensity,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.norm_diagonalGaussianUnitaryEntry,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.diagonalGaussian_randomUnitary_apply,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.diagonalGaussianAmplitude_nonneg,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.diagonalGaussianAmplitude_sq,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.gaugedGaussianEntry_hasDerivAt,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.gaugedGaussian_reduced_apply,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.gaugedGaussian_norm_sq_integral,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.gaugedGaussianIsometry,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.gaugedGaussianIsometry_apply_ae,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.hasDerivAt_L2_of_envelope,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.gaugedGaussianIsometry_hasDerivAt,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.exists_gaugedGaussianIsometry_strongDerivative,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.integrable_diagonalGaussian_coordinate,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.integral_diagonalGaussian_coordinate,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.integrable_diagonalGaussian_coordinate_pair,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.integral_diagonalGaussian_coordinate_pair,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.integrable_diagonalGaussian_linear,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.integrable_diagonalGaussian_linear_sq,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.integral_diagonalGaussian_linear,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.integral_diagonalGaussian_linear_sq,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.diagonalProbeMultiplier_apply,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.gaugedGaussian_adjoint_moments,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.norm_spinDiagonal_eq_sum_abs,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.strongIsometry_hasDerivAt_apply,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.norm_isometricProtocolState,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.isometricProtocolState_hasDerivAt,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.isometricProtocolInsertions_add,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.isometricProtocolInsertions_perp_sq_le,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.isometricProtocolInsertions_parallel_norm_le,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.isometricProtocolInsertions_norm_le,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.adaptiveStinespring_derivative_norm_le,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.adaptiveStinespring_purified_information_le,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.strongIsometry_tensor_hasDerivAt,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.strongIsometry_tensor_control_hasDerivAt,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.tensor_control_inner_perp,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.norm_tensor_control_le,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.stinespring_tangent_skew,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.stinespring_tangent_split,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.trace_purificationCross_mul,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.trace_purificationCross_self,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.purificationCross_self_posSemidef,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.purificationMarginal_hasDerivAt,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.purification_norm_tangent_re_zero,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.purificationMarginal_sld_information_le,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.purificationMarginal_path_information_le,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.adaptiveStinespring_marginal_information_le,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.tensorRowsIsometry,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.tensorRowsEquiv,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.squareRootPurification,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.krausPurificationIsometry,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.krausPurification_cross,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.krausPurificationMarginal,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.stinespringMarginalMap,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.stinespringLift_cross,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.stinespringProtocolOutput_purifies,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.stinespringProtocolOutput_information_le,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.parallelTangent_norm_sq_le_of_contractions,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.parallelIsometry_hasDerivAt,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.parallelStinespring_derivative_norm_sq_le,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.parallelStinespring_marginal_information_le,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.stinespringMarginalMap_information_le,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.stinespringAncilla_marginalMap,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.stinespringAncillaProtocolOutput_information_le,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.stinespringChannelWithAncilla_information_le,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.stinespringMUseAdaptive_information_le,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.parallelProbeDimension_eq_pow,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.parallelPhysical_marginalMap_withAncilla,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.parallelChannelWithAncilla_information_le,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.gaugedGaussianRows_marginalMap,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.gaugedGaussianRows_channelWithAncilla,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.gaugedGaussianProtocol_eq_diagonalControlledOutput,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.diagonalControlledOutput_information_le,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.diagonalDephasingWithAncilla_information_le,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.norm_shiftedSpinGaussianSignal,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.spinGaussianAdaptive_information_le,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.spinGaussianSingleInterrogation_information_le,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.ramseyBlockCount_lower_bound,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.ramseyBlockCount_information_lower_bound,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.fullDiagonalGauge_dominates_reduced,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.reducedDiagonalGauge_realized,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.diagonalGauge_infimum_eq,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.variational_sandwich,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.threePauli_zero_iff_annihilates,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.lambdaBox_zero_iff_in_column_sum,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.localized_block_scalar,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.variational_constant_row_sum,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.staggered_corollary_matrices,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.sld_variational,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.sld_information_unique,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.sld_information_convex,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.sld_error_propagation,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.exists_sld_of_zero_eigenblock,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.tangent_zero_eigenblock_of_densityPath,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.exists_sld_of_density_derivative,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.product_is_sld,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.product_sld_information,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.measurement_tangent_zero_of_probability_zero,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.finite_measurement_information_le_sld,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.finite_measurement_cramer_rao,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.finite_measurement_information_eq_sld_of_eigen,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.exists_finite_measurement_information_eq_sld,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.finite_measurement_information_isGreatest,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.finite_povm_unbiased_variance_bound,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.krausAdjoint_posSemidef,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.krausAdjoint_trace_duality,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.finite_povm_kraus_pullback,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.finite_measurement_information_kraus_pullback,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.sld_information_le_of_kraus,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.sld_information_le_of_kraus_density_path,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.pure_state_sld_information,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.pure_state_path_sld_information,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.ramsey_sld_information] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
