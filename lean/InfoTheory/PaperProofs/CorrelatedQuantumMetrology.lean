import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.LocalizedBlockCovariance
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SpikyScaling
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.PauliOperationalLiminf
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.PauliBareOperational
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.PauliAsymptoticConverse
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.PauliCovarianceEvolution
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.PauliHybridBound
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.LindbladOperationalBounds
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.LindbladEulerGaugeLimit
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.LindbladEulerGaugePath
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.PauliRamseyQFI
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.LindbladPhysicalStates
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.LindbladGauge
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.PauliRecoveryLimit
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.PauliSyndromeRecovery
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.AncillaFreePauli
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.PauliGram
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
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SpinVariationalDual
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.RamseyBlocks
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.RaisedCosine
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SqueezedAchievability
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.DephasingLongTimeGeometry
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.DephasingLongTimeRatio
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SqueezedPhysicalMemory
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SqueezedMemoryLimit
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SqueezedOperationalMemory
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SqueezedDickeLadder
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.RecoveryEntangledMemory
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.RecoveryEntangledSchedule
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SqueezedDickeOperators
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.RaisedCosineLimit
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SqueezedSpinMoments
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SqueezedDicke
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.RecoverySchedule
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.RecoveryState
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.RecoveryLogical
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.RecoveryMemory
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SpinProductCode
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.DephasingGaugeReduction
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SLDLimit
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

open scoped BigOperators InnerProductSpace Topology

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

/-- The kernel regime in Proposition 1, with its actual maximizing vector. -/
theorem variational_uniform_kernel (hn : 0 < n) (t γ : ℝ) (ht : 0 < t) (hγ : 0 < γ)
    (σ : Correlation n) (hσ : σ.PosSemidef) (hker : σ.mulVec (1 : Vec n) = 0) :
    inBox (1 : Vec n) ∧
    numerator t 1 (1 : Vec n)/(1+scaledNoise t γ σ 1) = 4*(n:ℝ)^2*t^2 ∧
    variational t γ σ 1 = 4*(n:ℝ)^2*t^2 := by
  have h := variational_constant_row_sum hn t γ 0 ht hγ.le σ hσ hker
  refine ⟨fun i => by simp,?_,?_⟩
  · have hS : signal 1 (1 : Vec n) = n := by simp [signal,dotProduct]
    rw [numerator,hS,scaledNoise,noise,hker,dotProduct_zero]
    ring
  · simpa [mul_comm, mul_left_comm, mul_assoc] using h

/-- The constant-positive-row-sum variational law tends to its SQL
term in asymptotic equivalence, with the exact rate coefficient. -/
theorem variational_uniform_row_sum_ratio (hn : 0 < n) (γ lam : ℝ)
    (hγ : 0 < γ) (hlam : 0 < lam) (σ : Correlation n) (hσ : σ.PosSemidef)
    (hrow : σ.mulVec (1 : Vec n) = fun _ => lam) :
    Filter.Tendsto (fun t : ℝ => variational t γ σ (1 : Vec n)/((n:ℝ)*t/(γ*lam)))
      Filter.atTop (𝓝 1) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let c := 4*γ*lam*n
  have hc : 0 < c := by dsimp only [c]; positivity
  have hi : Filter.Tendsto (fun t : ℝ => c⁻¹*t⁻¹) Filter.atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul c⁻¹
  have h : Filter.Tendsto (fun t : ℝ => (1+c⁻¹*t⁻¹)⁻¹) Filter.atTop (𝓝 1) := by
    have hAdd : Filter.Tendsto (fun t : ℝ => 1+c⁻¹*t⁻¹) Filter.atTop (𝓝 1) := by
      simpa only [add_zero] using hi.const_add 1
    simpa only [inv_one] using hAdd.inv₀ (one_ne_zero : (1:ℝ) ≠ 0)
  apply h.congr'
  filter_upwards [Filter.eventually_ge_atTop (1:ℝ)] with t ht
  have ht' : 0 < t := by linarith
  rw [variational_constant_row_sum hn t γ lam ht' hγ.le σ hσ hrow]
  have hden : 1+4*γ*lam*t*n ≠ 0 := by positivity
  have hden' : 1+c⁻¹*t⁻¹ ≠ 0 := by positivity
  dsimp only [c] at hden' ⊢
  field_simp
  <;> ring

/-- The independent and collective special cases, including both exact
finite-time formulas and their stated long-time equivalents. -/
theorem variational_uniform_independent_collective (hn : 0 < n) (γ : ℝ) (hγ : 0 < γ) :
    (∀ t : ℝ, 0 < t →
      variational t γ (1 : Correlation n) 1 = 4*(n:ℝ)^2*t^2/(1+4*n*γ*t)) ∧
    (Filter.Tendsto (fun t : ℝ => variational t γ (1 : Correlation n) 1/((n:ℝ)*t/γ))
      Filter.atTop (𝓝 1)) ∧
    (∀ t : ℝ, 0 < t →
      variational t γ (Matrix.vecMulVec 1 1 : Correlation n) 1 = 4*(n:ℝ)^2*t^2/(1+4*(n:ℝ)^2*γ*t)) ∧
    (Filter.Tendsto (fun t : ℝ => variational t γ (Matrix.vecMulVec 1 1 : Correlation n) 1/(t/γ))
      Filter.atTop (𝓝 1)) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hI : (1 : Correlation n).PosSemidef := Matrix.PosSemidef.one
  have hi : (1 : Correlation n).mulVec 1 = fun _ => (1:ℝ) := Matrix.one_mulVec _
  have hC : (Matrix.vecMulVec 1 1 : Correlation n).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star (1 : Vec n)
  have hc : (Matrix.vecMulVec 1 1 : Correlation n).mulVec 1 = fun _ => (n:ℝ) := by
    ext i
    simp [Matrix.mulVec,dotProduct,Matrix.vecMulVec_apply]
  refine ⟨fun t ht => ?_,?_,fun t ht => ?_,?_⟩
  · rw [variational_constant_row_sum hn t γ 1 ht hγ.le _ hI hi]
    ring
  · simpa using variational_uniform_row_sum_ratio hn γ 1 hγ one_pos _ hI hi
  · rw [variational_constant_row_sum hn t γ n ht hγ.le _ hC hc]
    ring
  · have h := variational_uniform_row_sum_ratio hn γ n hγ hn' _ hC hc
    have he (t : ℝ) : (n:ℝ)*t/(γ*n) = t/γ := by field_simp
    simpa only [he] using h

/-- Uniform comparison with the minimum of the two branches in the
constant-row-sum formula. -/
private theorem rowSum_harmonic_bounds (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    min x y / 2 ≤ (4*x*y)/(y+4*x) ∧ (4*x*y)/(y+4*x) ≤ 4*min x y := by
  have hp : 0 < y+4*x := by positivity
  constructor
  · apply (le_div_iff₀ hp).2
    have h1 := mul_le_mul_of_nonneg_right (min_le_left x y) hy.le
    have h2 := mul_le_mul_of_nonneg_right (min_le_right x y) hx.le
    nlinarith
  · apply (div_le_iff₀ hp).2
    rcases le_total x y with h | h
    · rw [min_eq_left h]
      nlinarith [sq_nonneg x]
    · rw [min_eq_right h]
      nlinarith [sq_nonneg y, mul_nonneg hx.le hy.le]

/-- The critical scaling in Proposition 1, with uniform constants for
all positive interrogation times. A two-sided estimate of the row
sum at a dimension gives the displayed estimate at that dimension. -/
theorem variational_uniform_critical_bounds (hn : 0 < n) (t γ lam β a b : ℝ)
    (ht : 0 < t) (hγ : 0 < γ) (ha : 0 < a) (hb : 0 < b)
    (σ : Correlation n) (hσ : σ.PosSemidef) (hrow : σ.mulVec (1 : Vec n) = fun _ => lam)
    (hlo : a*(n:ℝ)^(-β) ≤ lam) (hup : lam ≤ b*(n:ℝ)^(-β)) :
    let B := min ((n:ℝ)^2*t^2) (t/γ*(n:ℝ)^(1+β))
    min 1 b⁻¹/2*B ≤ variational t γ σ (1 : Vec n) ∧
      variational t γ σ (1 : Vec n) ≤ 4*max 1 a⁻¹*B := by
  dsimp only
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hnp : 0 < (n:ℝ)^(-β) := Real.rpow_pos_of_pos hn' _
  have hlam : 0 < lam := (mul_pos ha hnp).trans_le hlo
  let x := (n:ℝ)^2*t^2
  let y := (n:ℝ)*t/(γ*lam)
  let q := t/γ*(n:ℝ)^(1+β)
  let s := (n:ℝ)^(-β)
  have hx : 0 < x := by dsimp only [x]; positivity
  have hy : 0 < y := by dsimp only [y]; positivity
  have hq : 0 < q := by dsimp only [q]; positivity
  have hs : 0 < s := hnp
  have hqs : q*s = (n:ℝ)*t/γ := by
    dsimp only [q,s]
    rw [mul_assoc,← Real.rpow_add hn',show 1+β+(-β) = 1 by ring,Real.rpow_one]
    ring
  have hyq : y*lam = q*s := by
    rw [hqs]
    dsimp only [y]
    field_simp
  have hl : b⁻¹*q ≤ y := by
    apply (inv_mul_le_iff₀ hb).2
    apply le_of_mul_le_mul_right _ hs
    calc q*s = y*lam := hyq.symm
         _ ≤ y*(b*s) := mul_le_mul_of_nonneg_left hup hy.le
         _ = b*y*s := by ring
  have hu : y ≤ a⁻¹*q := by
    apply (le_inv_mul_iff₀ ha).2
    apply le_of_mul_le_mul_right _ hs
    calc a*y*s = y*(a*s) := by ring
         _ ≤ y*lam := mul_le_mul_of_nonneg_left hlo hy.le
         _ = q*s := hyq
  have hF : variational t γ σ (1 : Vec n) = (4*x*y)/(y+4*x) := by
    rw [variational_constant_row_sum hn t γ lam ht hγ.le σ hσ hrow]
    have hnz : 1+4*γ*lam*t*n ≠ 0 := by positivity
    have hnz' : y+4*x ≠ 0 := by positivity
    dsimp only [x,y] at hnz' ⊢
    field_simp
  have hl' : min 1 b⁻¹*min x q ≤ min x y := by
    rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ min 1 b⁻¹)]
    apply min_le_min
    · simpa only [one_mul] using mul_le_mul_of_nonneg_right (min_le_left (1:ℝ) b⁻¹) hx.le
    · exact (mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) b⁻¹) hq.le).trans hl
  have hu' : min x y ≤ max 1 a⁻¹*min x q := by
    rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ max 1 a⁻¹)]
    apply min_le_min
    · simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) a⁻¹) hx.le
    · exact hu.trans (mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) a⁻¹) hq.le)
  change min 1 b⁻¹/2*min x q ≤ _ ∧ _ ≤ 4*max 1 a⁻¹*min x q
  rw [hF]
  obtain ⟨h1,h2⟩ := rowSum_harmonic_bounds x y hx hy
  constructor <;> nlinarith

/-- An eventual two-sided critical spectral rate yields a two-sided
variational rate uniformly over every positive interrogation time.
The constants depend only on the two constants in the spectral rate. -/
theorem variational_uniform_critical_rate
    (σ : (m : ℕ) → Correlation m) (lam : ℕ → ℝ) (γ β a b : ℝ)
    (hγ : 0 < γ) (ha : 0 < a) (hb : 0 < b)
    (hPSD : ∀ m, (σ m).PosSemidef)
    (hrow : ∀ m, (σ m).mulVec (1 : Vec m) = fun _ => lam m)
    (hscale : ∀ᶠ m : ℕ in Filter.atTop, a*(m:ℝ)^(-β) ≤ lam m ∧ lam m ≤ b*(m:ℝ)^(-β)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ m : ℕ in Filter.atTop,
      ∀ t : ℝ, 0 < t →
      let B := min ((m:ℝ)^2*t^2) (t/γ*(m:ℝ)^(1+β))
      c*B ≤ variational t γ (σ m) 1 ∧ variational t γ (σ m) 1 ≤ C*B := by
  refine ⟨min 1 b⁻¹/2,4*max 1 a⁻¹,by positivity,by positivity,?_⟩
  filter_upwards [hscale,Filter.eventually_ge_atTop (1:ℕ)] with m hm hm'
  intro t ht
  exact variational_uniform_critical_bounds (by omega) t γ (lam m) β a b ht hγ ha hb
    (σ m) (hPSD m) (hrow m) hm.1 hm.2


/-- The physical block covariance on the numbered probe coordinates. -/
def localizedFinCovariance (m : ℕ) : Correlation (2+m) :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (localizedBlockCovariance m)

/-- The numbered physical block covariance is positive semidefinite. -/
theorem localizedFinCovariance_posSemidef (m : ℕ) : (localizedFinCovariance m).PosSemidef :=
  (localizedBlockCovariance_posSemidef m).submatrix finSumFinEquiv.symm

private theorem localizedFinCovariance_forms (m : ℕ) (w : Vec (2+m)) :
    let x : LocalizedBits m → ℝ := w ∘ finSumFinEquiv
    signal 1 w = x (Sum.inl 0)+x (Sum.inl 1)+(∑ i, x (Sum.inr i)) ∧
    noise (localizedFinCovariance m) w = (x (Sum.inl 0)-x (Sum.inl 1))^2+(∑ i, x (Sum.inr i))^2 := by
  dsimp only
  let e : LocalizedBits m ≃ Fin (2+m) := finSumFinEquiv
  let M := localizedBlockCovariance m
  let x := w ∘ e
  have h := localizedBlockCovariance_forms x
  constructor
  · change (1 : Vec (2+m)) ⬝ᵥ w = _
    have he : (1 : Vec (2+m)) ⬝ᵥ w = (1 : LocalizedBits m → ℝ) ⬝ᵥ x :=
      (comp_equiv_dotProduct_comp_equiv (1 : Vec (2+m)) w e).symm
    exact he.trans h.1
  · change w ⬝ᵥ (M.submatrix e.symm e.symm).mulVec w = _
    rw [Matrix.submatrix_mulVec_equiv,dotProduct_comp_equiv_symm]
    exact h.2

set_option maxHeartbeats 1000000 in
/-- The localized covariance in Proposition 1 attains the exact stated
value at the explicit pair plus fractional tail optimizer. -/
theorem localized_variational_exact (m : ℕ) (hm : 0 < m) (t γ : ℝ) (ht : 0 < t) (hγ : 0 < γ)
    (hscale : 1 ≤ 8*γ*t*m) :
    let w : Vec (2+m) := (Sum.elim (fun _ : Fin 2 => (1:ℝ))
      (fun _ : Fin m => (8*γ*t*m)⁻¹)) ∘ finSumFinEquiv.symm
    inBox w ∧ numerator t 1 w/(1+scaledNoise t γ (localizedFinCovariance m) w)=16*t^2+t/γ ∧
    variational t γ (localizedFinCovariance m) 1=16*t^2+t/γ ∧
    ∀ i : Fin m, 0 < w (finSumFinEquiv (Sum.inr i)) ∧
      (1 < 8*γ*t*m → w (finSumFinEquiv (Sum.inr i)) < 1) := by
  dsimp only
  let e : LocalizedBits m ≃ Fin (2+m) := finSumFinEquiv
  let c : ℝ := (8*γ*t*m)⁻¹
  let y₀ : ℝ := (8*γ*t)⁻¹
  let u : LocalizedBits m → ℝ := Sum.elim (fun _ : Fin 2 => (1:ℝ)) (fun _ : Fin m => c)
  let w := u ∘ e.symm
  have hc : 0 ≤ c ∧ c ≤ 1 := ⟨by dsimp only [c]; positivity,inv_le_one_of_one_le₀ hscale⟩
  have hw : inBox w := by
    intro i
    change |u (e.symm i)| ≤ 1
    obtain i | i := e.symm i
    · norm_num [u]
    · simpa [u,abs_of_nonneg hc.1] using hc.2
  have hy₀ : (∑ i : Fin m, u (Sum.inr i)) = y₀ := by
    have hm' : (m:ℝ) ≠ 0 := by positivity
    simp only [u,Sum.elim_inr,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,c,y₀]
    field_simp
  have hu : w ∘ e=u := by funext i; simp [w]
  have hS := localizedFinCovariance_forms m w
  change (signal 1 w = (w ∘ e) (Sum.inl 0)+(w ∘ e) (Sum.inl 1)+∑ i, (w ∘ e) (Sum.inr i)) ∧
    noise (localizedFinCovariance m) w = ((w ∘ e) (Sum.inl 0)-(w ∘ e) (Sum.inl 1))^2 +
      (∑ i, (w ∘ e) (Sum.inr i))^2 at hS
  rw [hu,hy₀] at hS
  have he : numerator t 1 w/(1+scaledNoise t γ (localizedFinCovariance m) w)=16*t^2+t/γ := by
    rw [numerator,scaledNoise,hS.1,hS.2]
    simp only [u,Sum.elim_inl,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,show (1:ℝ)+1=2 by norm_num]
    unfold y₀
    field_simp
    <;> ring
  refine ⟨hw,he,?_,?_⟩
  swap
  · intro i
    change 0 < w (e (Sum.inr i)) ∧ (1 < 8*γ*t*m → w (e (Sum.inr i)) < 1)
    simp only [w,Function.comp_apply,Equiv.symm_apply_apply,u,Sum.elim_inr]
    exact ⟨by dsimp only [c]; positivity, inv_lt_one_of_one_lt₀⟩
  apply IsGreatest.csSup_eq
  refine ⟨⟨w,hw,he.symm⟩,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  let x := v ∘ e
  let y := ∑ i : Fin m, x (Sum.inr i)
  have hxy (i : LocalizedBits m) : |x i| ≤ 1 := hv (e i)
  have hs := localizedFinCovariance_forms m v
  change signal 1 v = x (Sum.inl 0)+x (Sum.inl 1)+y ∧
    noise (localizedFinCovariance m) v = (x (Sum.inl 0)-x (Sum.inl 1))^2+y^2 at hs
  have hsignal : |signal 1 v| ≤ 2+|y| := by
    rw [hs.1]
    have hp : |x (Sum.inl 0)+x (Sum.inl 1)| ≤ 2 := by
      calc
        _ ≤ |x (Sum.inl 0)|+|x (Sum.inl 1)| := abs_add_le _ _
        _ ≤ 2 := by linarith [hxy (Sum.inl 0),hxy (Sum.inl 1)]
    exact (abs_add_le _ _).trans (add_le_add_left hp _)
  have hy : |y| ≤ m := by
    exact (Finset.abs_sum_le_sum_abs _ _).trans (by
      simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hxy (Sum.inr i)))
  have hnoise : y^2 ≤ noise (localizedFinCovariance m) v := by
    rw [hs.2]
    linarith [sq_nonneg (x (Sum.inl 0)-x (Sum.inl 1))]
  have hsq : (signal 1 v)^2 ≤ (2+|y|)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (signal 1 v)) hsignal 2
  have hpos : 0 < 1+4*γ*t*y^2 := by positivity
  have hden : 1+4*γ*t*y^2 ≤ 1+scaledNoise t γ (localizedFinCovariance m) v := by
    exact add_le_add_right (mul_le_mul_of_nonneg_left hnoise (by positivity : 0 ≤ 4*γ*t)) _
  have hbound := (localized_block_scalar t γ m ht hγ hscale).2
    (show 4*t^2*(2+|y|)^2/(1+4*γ*t*|y|^2) ∈ _ from
      ⟨|y|,⟨by linarith [abs_nonneg y],hy⟩,rfl⟩)
  rw [sq_abs] at hbound
  calc
    _ ≤ numerator t 1 v/(1+4*γ*t*y^2) := div_le_div_of_nonneg_left (by unfold numerator; positivity) hpos hden
    _ ≤ 4*t^2*(2+|y|)^2/(1+4*γ*t*y^2) := by
      apply div_le_div_of_nonneg_right _ hpos.le
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    _ ≤ _ := hbound

/-- The actual matrix inverse in the spectral surrogate of the localized
regime grows at least as the paper's `8 N t²` lower bound. -/
theorem localized_spectralSurrogate_lower (m : ℕ) (t γ : ℝ) (ht : 0 < t) (hγ : 0 < γ) :
    let d := ((2+m:ℕ):ℝ)
    let A := (4*γ) • localizedFinCovariance m + (d*t)⁻¹ • (1 : Correlation (2+m))
    8*d*t^2 ≤ 4*t*((1 : Vec (2+m)) ⬝ᵥ A⁻¹.mulVec 1) := by
  dsimp only
  let d := ((2+m:ℕ):ℝ)
  have ha : 0 < (d*t)⁻¹ := by dsimp only [d]; positivity
  have hh := localizedBlockCovariance_inverse_form m (d*t)⁻¹ (4*γ) ha (by positivity)
  let e : LocalizedBits m ≃ Fin (2+m) := finSumFinEquiv
  let A := (4*γ) • localizedBlockCovariance m + (d*t)⁻¹ • (1 : Matrix (LocalizedBits m) (LocalizedBits m) ℝ)
  have hA : (4*γ) • localizedFinCovariance m + (d*t)⁻¹ • (1 : Correlation (2+m)) =
      Matrix.reindex e e A := by
    ext i j
    simp [localizedFinCovariance,A,e,Matrix.reindex_apply,Matrix.one_apply]
  rw [hA,Matrix.inv_reindex]
  change _ ≤ 4*t*((1 : Vec (2+m)) ⬝ᵥ (A⁻¹.submatrix e.symm e.symm).mulVec 1)
  rw [Matrix.submatrix_mulVec_equiv,dotProduct_comp_equiv_symm]
  change _ ≤ 4*t*((1 : LocalizedBits m → ℝ) ⬝ᵥ A⁻¹.mulVec 1)
  dsimp only [A]
  rw [hh,div_inv_eq_mul]
  have hRest : 0 ≤ (m:ℝ)/((4*γ)*(m:ℝ)+(d*t)⁻¹) := by positivity
  nlinarith [mul_nonneg ht.le hRest]

section SpinDual

open ContinuousLinearMap Metric
open scoped Matrix

variable {K : Type*} [Fintype K]

private theorem noise_factor_eq {K : Type*} [Fintype K] (A : Matrix (Fin n) K ℝ) (w : Vec n) :
    noise (A * Aᵀ) w = ∑ k, (∑ i, A i k * w i)^2 := by
  simp only [noise, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  calc
    _ = ∑ i, ∑ k, ∑ j, w i * (A i k * A j k * w j) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ k, ∑ i, ∑ j, w i * (A i k * A j k * w j) := by rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [pow_two, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring

private theorem inBox_iff_norm_le (w : Vec n) : inBox w ↔ ‖w‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  simp only [inBox, Real.norm_eq_abs]

private theorem square_of_signed_support
    (Y : Set (Vec n)) (hK : IsCompact Y) (hzero : 0 ∈ Y)
    (hsymm : ∀ x ∈ Y, -x ∈ Y) (g : Vec n →L[ℝ] ℝ) :
    (sSup (g '' Y))^2 = sSup ((fun x => (g x)^2) '' Y) := by
  obtain ⟨x,hx,hmax⟩ := hK.exists_isMaxOn ⟨0,hzero⟩ g.continuous.continuousOn
  have hgreat : IsGreatest (g '' Y) (g x) :=
    ⟨⟨x,hx,rfl⟩, by rintro _ ⟨y,hy,rfl⟩; exact hmax hy⟩
  rw [hgreat.csSup_eq]
  symm
  apply IsGreatest.csSup_eq
  refine ⟨⟨x,hx,rfl⟩, ?_⟩
  rintro _ ⟨y,hy,rfl⟩
  have hpos : g y ≤ g x := hmax hy
  have hneg : g (-y) ≤ g x := hmax (hsymm y hy)
  rw [map_neg] at hneg
  change (g y)^2 ≤ (g x)^2
  rw [← sq_abs (g y)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 ⟨by linarith, hpos⟩) 2

private theorem compact_max_graph (T : Vec n →L[ℝ] EuclideanSpace ℝ K) :
    IsCompact {w | ‖w‖ ≤ 1 ∧ ‖T w‖ ≤ 1} := by
  have h : IsClosed {w | ‖T w‖ ≤ 1} := isClosed_le T.continuous.norm continuous_const
  convert (isCompact_closedBall (0 : Vec n) 1).inter_right h using 1
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_inter_iff, mem_closedBall_zero_iff]

private theorem compact_euclidean_graph (T : Vec n →L[ℝ] EuclideanSpace ℝ K) :
    IsCompact {w | ‖w‖^2 + ‖T w‖^2 ≤ 1} := by
  have h : IsClosed {w | ‖w‖^2 + ‖T w‖^2 ≤ 1} :=
    isClosed_le ((continuous_norm.pow 2).add (T.continuous.norm.pow 2)) continuous_const
  apply (isCompact_closedBall (0 : Vec n) 1).of_isClosed_subset h
  intro x hx
  apply mem_closedBall_zero_iff.2
  change ‖x‖^2 + ‖T x‖^2 ≤ 1 at hx
  nlinarith [sq_nonneg ‖T x‖, norm_nonneg x]

set_option maxHeartbeats 1100000 in
private theorem spinAdaptiveGraph_support_eq (t γ : ℝ) (ht : 0 ≤ t) (hγ : 0 ≤ γ)
    (A : Matrix (Fin n) K ℝ) (g : Vec n) :
    (sSup {r | ∃ w : Vec n, ‖w‖ ≤ 1 ∧ ‖spinGraphMap t γ A w‖ ≤ 1 ∧
       r = 2*t*(∑ i, g i * w i)})^2 = adaptive t γ (A * Aᵀ) g := by
  let T := spinGraphMap t γ A
  let f := spinDotFunctional (fun i => 2*t*g i)
  let Y := {w | ‖w‖ ≤ 1 ∧ ‖T w‖ ≤ 1}
  have hY : IsCompact Y := compact_max_graph T
  have hz : (0 : Vec n) ∈ Y := by simp [Y]
  have hsym (x) (h : x ∈ Y) : -x ∈ Y := by
    simpa only [Y, Set.mem_setOf_eq, norm_neg, map_neg] using h
  have ho (w : Vec n) : f w = 2*t*(∑ i, g i * w i) := by
    unfold f
    rw [spinDotFunctional_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro _ _
    ring
  have hSet : {r | ∃ w : Vec n, ‖w‖ ≤ 1 ∧ ‖T w‖ ≤ 1 ∧ r = 2*t*(∑ i, g i * w i)} = f '' Y := by
    ext r
    constructor
    · rintro ⟨w,h₁,h₂,rfl⟩
      exact ⟨w, ⟨h₁,h₂⟩, ho w⟩
    · rintro ⟨w,⟨h₁,h₂⟩,rfl⟩
      exact ⟨w,h₁,h₂,ho w⟩
  rw [hSet]
  rw [square_of_signed_support Y hY hz hsym f]
  unfold adaptive
  apply congrArg sSup
  ext r
  have hn (w : Vec n) : ‖T w‖^2 = scaledNoise t γ (A * Aᵀ) w := by
    rw [scaledNoise, noise_factor_eq]
    exact spinGraphMap_norm_sq t γ ht hγ A w
  have hfn (w : Vec n) : (f w)^2 = numerator t g w := by
    rw [ho, numerator, signal, dotProduct]
    ring
  have he (w : Vec n) : ‖T w‖ ≤ 1 ↔ scaledNoise t γ (A * Aᵀ) w ≤ 1 := by
    rw [← hn]
    simpa only [one_pow] using (sq_le_sq₀ (norm_nonneg (T w)) (zero_le_one : (0 : ℝ) ≤ 1)).symm
  constructor
  · rintro ⟨w,⟨h₁,h₂⟩,rfl⟩
    exact ⟨w,(inBox_iff_norm_le w).2 h₁,(he w).1 h₂,hfn w⟩
  · rintro ⟨w,h₁,h₂,rfl⟩
    exact ⟨w,⟨(inBox_iff_norm_le w).1 h₁,(he w).2 h₂⟩,hfn w⟩

/-- The adaptive objective in Theorem 1(a) is the attained minimum of
the paper's Gaussian gauge objective. -/
theorem adaptive_spinDual_isLeast (t γ : ℝ) (ht : 0 < t) (hγ : 0 ≤ γ)
    (A : Matrix (Fin n) K ℝ) (g : Vec n) :
    IsLeast (Set.range (fun α : K → ℝ =>
      (Real.sqrt t * Real.sqrt (∑ k, (α k)^2) +
        2*t * ∑ i, |g i - Real.sqrt γ * ∑ k, A i k * α k|)^2)) (adaptive t γ (A * Aᵀ) g) := by
  obtain ⟨α,hα,hmin⟩ := spinAdaptiveGraph_dual_attained t γ ht hγ A g
  rw [← spinAdaptiveGraph_support_eq t γ ht.le hγ A g]
  constructor
  · exact ⟨α, congrArg (fun x : ℝ => x^2) hα⟩
  · rintro _ ⟨β,rfl⟩
    have h := hmin β
    rw [← hα] at h ⊢
    exact pow_le_pow_left₀ (by positivity) h 2

set_option maxHeartbeats 1300000 in
private theorem spinParallelGraph_support_eq (t γ : ℝ) (ht : 0 ≤ t) (hγ : 0 ≤ γ)
    (A : Matrix (Fin n) K ℝ) (g : Vec n) :
    (sSup {r | ∃ w : Vec n, ‖w‖^2 + ‖spinGraphMap t γ A w‖^2 ≤ 1 ∧
       r = 2*t*(∑ i, g i * w i)})^2 = variational t γ (A * Aᵀ) g := by
  let T := spinGraphMap t γ A
  let f := spinDotFunctional (fun i => 2*t*g i)
  let Y : Set (Vec n) := {w | ‖w‖^2 + ‖T w‖^2 ≤ 1}
  let q := scaledNoise t γ (A * Aᵀ)
  let Z := {r | ∃ w : Vec n, inBox w ∧ r = numerator t g w / (1+q w)}
  have hn (w : Vec n) : ‖T w‖^2 = q w := by
    dsimp only [q]
    rw [scaledNoise, noise_factor_eq]
    exact spinGraphMap_norm_sq t γ ht hγ A w
  have hq (w : Vec n) : 0 ≤ q w := by rw [← hn]; positivity
  have hqsc (w : Vec n) (r : ℝ) : q (r • w) = r^2 * q w := smul_scaledNoise _ _ _ _ _
  have hY : IsCompact Y := compact_euclidean_graph T
  have hz : (0 : Vec n) ∈ Y := by simp [Y]
  have hsym (x) (h : x ∈ Y) : -x ∈ Y := by
    simpa only [Y, Set.mem_setOf_eq, norm_neg, map_neg] using h
  have ho (w : Vec n) : f w = 2*t*(∑ i, g i * w i) := by
    unfold f
    rw [spinDotFunctional_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro _ _
    ring
  have hf (w : Vec n) : (f w)^2 = numerator t g w := by
    rw [ho, numerator, signal, dotProduct]
    ring
  have hSet : {r | ∃ w : Vec n, ‖w‖^2 + ‖T w‖^2 ≤ 1 ∧ r = 2*t*(∑ i, g i * w i)} = f '' Y := by
    ext r
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨w,hw,ho w⟩
    · rintro ⟨w,hw,rfl⟩
      exact ⟨w,hw,ho w⟩
  rw [hSet]
  rw [square_of_signed_support Y hY hz hsym f]
  change sSup ((fun x => (f x)^2) '' Y) = sSup Z
  have hZ₀ : 0 ∈ Z := ⟨0, by intro i; simp, by simp [numerator,signal]⟩
  have hZ : BddAbove Z := by
    refine ⟨4*t^2*(∑ i, |g i|)^2, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact (div_le_self (numerator_nonneg t g x) (by linarith [hq x])).trans (numerator_le t g x hx)
  have hB : BddAbove ((fun x => (f x)^2) '' Y) := (hY.image (f.continuous.pow 2)).bddAbove
  apply le_antisymm
  · apply csSup_le ((show Y.Nonempty from ⟨0,hz⟩).image _)
    rintro _ ⟨x,hx,rfl⟩
    by_cases h0 : x = 0
    · subst x
      simpa using le_csSup hZ hZ₀
    have hr : 0 < ‖x‖ := norm_pos_iff.2 h0
    let w := ‖x‖⁻¹ • x
    have hw : inBox w := by
      rw [inBox_iff_norm_le]
      simp only [w,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (norm_nonneg x)]
      rw [inv_mul_cancel₀ hr.ne']
    have hv : ‖x‖^2+q x ≤ 1 := by simpa only [Y,Set.mem_setOf_eq,hn] using hx
    have hpos : 0 < ‖x‖^2+q x := add_pos_of_pos_of_nonneg (pow_pos hr 2) (hq x)
    calc
      _ = numerator t g x := hf x
      _ ≤ numerator t g x / (‖x‖^2+q x) := by
        apply le_div_iff₀ hpos |>.2
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hv (numerator_nonneg t g x)
      _ = numerator t g w / (1+q w) := by
        dsimp only [w]
        rw [smul_numerator,hqsc]
        field_simp [hr.ne', hpos.ne']
        <;> ring
      _ ≤ _ := le_csSup hZ ⟨w,hw,rfl⟩
  · apply csSup_le ⟨0,hZ₀⟩
    rintro _ ⟨w,hw,rfl⟩
    let v := (Real.sqrt (1+q w))⁻¹ • w
    have hc : 0 < Real.sqrt (1+q w) := Real.sqrt_pos.2 (by linarith [hq w])
    have hcs : ((Real.sqrt (1+q w))⁻¹)^2 = (1+q w)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (by linarith [hq w])]
    have hv : v ∈ Y := by
      change ‖v‖^2+‖T v‖^2 ≤ 1
      rw [hn]
      dsimp only [v]
      rw [hqsc, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg hc.le, mul_pow, hcs, ← mul_add]
      have hh := (sq_le_sq₀ (norm_nonneg w) (zero_le_one : (0:ℝ) ≤ 1)).2 ((inBox_iff_norm_le w).1 hw)
      have he : ‖w‖^2+q w ≤ 1+q w := by simpa only [one_pow] using (add_le_add hh (le_refl (q w)))
      calc
        _ ≤ (1+q w)⁻¹ * (1+q w) :=
          mul_le_mul_of_nonneg_left he (inv_nonneg.2 (by linarith [hq w]))
        _ = _ := inv_mul_cancel₀ (by linarith [hq w])

    have hv' : numerator t g w / (1+q w) = (f v)^2 := by
      rw [hf]
      dsimp only [v]
      rw [smul_numerator,hcs]
      ring
    rw [hv']
    exact le_csSup hB ⟨v,hv,rfl⟩

/-- The variational objective in Theorem 1(a) is the attained minimum of
the squared single-interrogation Gaussian gauge objective. -/
theorem variational_spinDual_isLeast (t γ : ℝ) (ht : 0 < t) (hγ : 0 ≤ γ)
    (A : Matrix (Fin n) K ℝ) (g : Vec n) :
    IsLeast (Set.range (fun α : K → ℝ =>
      t * (∑ k, (α k)^2) + 4*t^2 * (∑ i, |g i - Real.sqrt γ * ∑ k, A i k * α k|)^2))
      (variational t γ (A * Aᵀ) g) := by
  obtain ⟨α,hα,hmin⟩ := spinParallelGraph_dual_attained t γ ht hγ A g
  rw [← spinParallelGraph_support_eq t γ ht.le hγ A g]
  have hn (β : K → ℝ) :
      0 ≤ t * (∑ k, (β k)^2) + 4*t^2 * (∑ i, |g i - Real.sqrt γ * ∑ k, A i k * β k|)^2 := by positivity
  constructor
  · exact ⟨α, by rw [← hα, Real.sq_sqrt (hn α)]⟩
  · rintro _ ⟨β,rfl⟩
    have hb := pow_le_pow_left₀ (Real.sqrt_nonneg
      (t * (∑ k, (α k)^2) + 4*t^2 * (∑ i, |g i - Real.sqrt γ * ∑ k, A i k * α k|)^2))
      (hα.le.trans (hmin β)) 2
    convert hb using 1
    · rw [← hα]
    · exact (Real.sq_sqrt (hn β)).symm

/-- Unconditional adaptive box upper bound for every finite protocol in
the spatial dephasing model. -/
theorem spinGaussianAdaptive_information_le_box {d a : ℕ} {K : Type} [Fintype K]
    (e : Fin d ≃ (Fin n → Bool)) (t γ ω₀ : ℝ) (ht : 0 < t) (hγ : 0 ≤ γ)
    (A : Matrix (Fin n) K ℝ) (g : Vec n) (m : ℕ) (hm : 0 < m)
    (C : ℕ → InfoTheory.QuantumChannel (a*d) (a*d)) (ρ : InfoTheory.DensityMatrix (a*d)) :
    let output := fun ω => diagonalControlledOutput (spinGaussianSignal e g)
      (spinGaussianJumps e γ A) ω (t/m) C ρ m
    ∃ B, (∀ i j, HasDerivAt (fun ω => output ω i j) (B i j) ω₀) ∧
      (∃ L, IsSLD (output ω₀) B L) ∧
      ∀ L, IsSLD (output ω₀) B L → sldInformation (output ω₀) L ≤ adaptive t γ (A*Aᵀ) g := by
  obtain ⟨α, hα⟩ := (adaptive_spinDual_isLeast t γ ht hγ A g).1
  have hs : Real.sqrt (t * ∑ k, (α k)^2) =
      Real.sqrt t * Real.sqrt (∑ k, (α k)^2) := Real.sqrt_mul ht.le _
  have hq := spinGaussianAdaptive_information_le e g γ A α t ω₀ ht.le m hm C ρ
  dsimp only at hα
  simpa only [spinGaussianShift, hs, hα] using hq

/-- Unconditional single-interrogation box bound for every mixed input
and retained finite noiseless ancilla. -/
theorem spinGaussianSingleInterrogation_information_le_box {d a : ℕ} {K : Type} [Fintype K]
    (e : Fin d ≃ (Fin n → Bool)) (t γ ω₀ : ℝ) (ht : 0 < t) (hγ : 0 ≤ γ)
    (A : Matrix (Fin n) K ℝ) (g : Vec n) (ρ : InfoTheory.DensityMatrix (a*d)) :
    let output := fun ω => diagonalDephasingWithAncilla (spinGaussianSignal e g)
      (spinGaussianJumps e γ A) ω t ρ.mat
    ∃ B, (∀ i j, HasDerivAt (fun ω => output ω i j) (B i j) ω₀) ∧
      (∃ L, IsSLD (output ω₀) B L) ∧
      ∀ L, IsSLD (output ω₀) B L → sldInformation (output ω₀) L ≤
        variational t γ (A*Aᵀ) g := by
  obtain ⟨α,hα⟩ := (variational_spinDual_isLeast t γ ht hγ A g).1
  have hq := spinGaussianSingleInterrogation_information_le e g γ A α t ω₀ ht.le ρ
  dsimp only at hα
  simpa only [spinGaussianShift, hα] using hq


/-- The optimum adaptive information of the same finite physical
protocols used in the dephasing estimates. -/
noncomputable def spinGaussianAdaptiveInformation {d : ℕ} {K : Type} [Fintype K]
    (e : Fin d ≃ (Fin n → Bool)) (t γ ω : ℝ) (A : Matrix (Fin n) K ℝ) (g : Vec n) : ℝ :=
  sSup (dephasingAdaptiveInformationValues (spinGaussianSignal e g) (spinGaussianJumps e γ A) ω t)

/-- The operational supremum has the unconditional adaptive box bound. -/
theorem spinGaussianAdaptiveInformation_le {d : ℕ} {K : Type} [Fintype K]
    (e : Fin d ≃ (Fin n → Bool)) (t γ ω : ℝ) (ht : 0 < t) (hγ : 0 ≤ γ)
    (A : Matrix (Fin n) K ℝ) (g : Vec n) :
    spinGaussianAdaptiveInformation e t γ ω A g ≤ adaptive t γ (A*Aᵀ) g := by
  classical
  unfold spinGaussianAdaptiveInformation
  by_cases hne : (dephasingAdaptiveInformationValues (spinGaussianSignal e g) (spinGaussianJumps e γ A) ω t).Nonempty
  · apply csSup_le hne
    intro v hv
    obtain ⟨a,m,hm,C,ρ,B,L,_,hB,hL,rfl⟩ := hv
    obtain ⟨B',hB',_,hle⟩ := spinGaussianAdaptive_information_le_box e t γ ω ht hγ A g m hm C ρ
    have hsame : B' = B := by
      ext i j
      exact (hB' i j).unique (hB i j)
    subst B'
    exact hle L hL
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    obtain ⟨α,hα⟩ := (adaptive_spinDual_isLeast t γ ht hγ A g).1
    dsimp only at hα
    rw [← hα]
    positivity

private def spinMirror {d : ℕ} (e : Fin d ≃ (Fin n → Bool)) : Fin d ≃ Fin d :=
  { toFun := fun s => e.symm (fun i => !(e s i))
    invFun := fun s => e.symm (fun i => !(e s i))
    left_inv := by intro s; simp
    right_inv := by intro s; simp }

private theorem spinMirror_signal {d : ℕ} (e : Fin d ≃ (Fin n → Bool)) (g : Vec n) (s : Fin d) :
    spinGaussianSignal e g (spinMirror e s) = -spinGaussianSignal e g s := by
  simp only [spinGaussianSignal, spinLinear, spinMirror, Equiv.coe_fn_mk, Equiv.apply_symm_apply,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases e s i <;> simp

/-- The manuscript's single-block Ramsey lower bound at arbitrary box
weight, with access to the same operational optimum as the converse. -/
theorem spinGaussianAdaptiveInformation_ramsey {d : ℕ} {K : Type} [Fintype K]
    (e : Fin d ≃ (Fin n → Bool)) (t γ ω : ℝ) (ht : 0 < t) (hγ : 0 ≤ γ)
    (A : Matrix (Fin n) K ℝ) (g w : Vec n) (hw : inBox w) :
    numerator t g w * Real.exp (-scaledNoise t γ (A*Aᵀ) w) ≤
      spinGaussianAdaptiveInformation e t γ ω A g := by
  have h := reflectionPhysicalRamsey_le_adaptiveSup (spinMirror e) (spinProductProbe e w)
    (spinProductProbe_norm e w hw) (spinGaussianSignal e g) (spinGaussianJumps e γ A)
    (spinMirror_signal e g) (fun k => spinMirror_signal e (fun i => Real.sqrt γ * A i k)) ω t ht
  dsimp only at h
  rw [spinProductProbe_projectedSignal e w g hw] at h
  simp only [spinProductProbe_projectedJump e w γ A hw, mul_pow, Real.sq_sqrt hγ, ← Finset.mul_sum] at h
  unfold numerator signal scaledNoise spinGaussianAdaptiveInformation
  rw [noise_factor_eq]
  rw [dotProduct]
  convert h using 1 <;> ring_nf



/-- Every positive integer block count gives the exact sequential Ramsey
lower bound relative to the same operational optimum. -/
theorem spinGaussianAdaptiveInformation_ramseyBlocks {d : ℕ} {K : Type} [Fintype K]
    (e : Fin d ≃ (Fin n → Bool)) (t γ ω : ℝ) (ht : 0 < t) (hγ : 0 ≤ γ)
    (A : Matrix (Fin n) K ℝ) (g w : Vec n) (hw : inBox w) (b : ℕ) (hb : 0 < b) :
    (numerator t g w / b) * Real.exp (-scaledNoise t γ (A*Aᵀ) w / b) ≤
      spinGaussianAdaptiveInformation e t γ ω A g := by
  have hd : 0 < d := Nat.zero_lt_of_lt (e.symm fun _ => false).isLt
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hs := spinGaussianAdaptiveInformation_ramsey e (t/b) γ ω (div_pos ht hb') hγ A g w hw
  have htimes := dephasingAdaptiveInformation_sup_mul_le (spinGaussianSignal e g)
    (spinGaussianJumps e γ A) ω t ht.le hd b hb
  have hscaled := mul_le_mul_of_nonneg_left hs hb'.le
  have hpre : (b:ℝ)*numerator (t/b) g w = numerator t g w / b := by
    unfold numerator
    field_simp <;> ring
  have hexp : -scaledNoise (t/b) γ (A*Aᵀ) w = -scaledNoise t γ (A*Aᵀ) w / b := by
    unfold scaledNoise
    ring
  rw [← hpre,← hexp, mul_assoc]
  exact hscaled.trans htimes


/-- The scaled variational objective is attained by a box weight for
all nonnegative dephasing rates and positive interrogation times. -/
theorem spinVariational_exists_maximizer {K : Type} [Fintype K]
    (t γ : ℝ) (ht : 0 < t) (hγ : 0 ≤ γ) (A : Matrix (Fin n) K ℝ) (g : Vec n) :
    ∃ w, inBox w ∧ variational t γ (A*Aᵀ) g = numerator t g w/(1+scaledNoise t γ (A*Aᵀ) w) := by
  let Q : Set (Vec n) := Metric.closedBall 0 1
  let f (w : Vec n) := numerator t g w/(1+scaledNoise t γ (A*Aᵀ) w)
  have hQ : IsCompact Q := isCompact_closedBall _ _
  have hnonempty : Q.Nonempty := ⟨0,Metric.mem_closedBall_self zero_le_one⟩
  have he (w : Vec n) : w ∈ Q ↔ inBox w := by
    rw [inBox_iff_norm_le]
    exact mem_closedBall_zero_iff
  have hnum : Continuous (fun w : Vec n => numerator t g w) := by
    simp only [numerator,signal,dotProduct]
    fun_prop
  have hden : Continuous (fun w : Vec n => 1+scaledNoise t γ (A*Aᵀ) w) := by
    simp only [scaledNoise,noise_factor_eq]
    fun_prop
  have hcont : Continuous f := hnum.div hden (fun w => by
    change (1+scaledNoise t γ (A*Aᵀ) w : ℝ) ≠ 0
    rw [scaledNoise,noise_factor_eq]
    positivity)
  obtain ⟨w,hw,hmax⟩ := hQ.exists_isMaxOn hnonempty hcont.continuousOn
  refine ⟨w,(he w).1 hw,?_⟩
  apply IsGreatest.csSup_eq
  refine ⟨⟨w,(he w).1 hw,rfl⟩,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact hmax ((he z).2 hz)

/-- The operational adaptive information has the universal e⁻¹ lower
bound with the exact scaled box objective. -/
theorem spinGaussianAdaptiveInformation_ge_variational {d : ℕ} {K : Type} [Fintype K]
    (e : Fin d ≃ (Fin n → Bool)) (t γ ω : ℝ) (ht : 0 < t) (hγ : 0 ≤ γ)
    (A : Matrix (Fin n) K ℝ) (g : Vec n) :
    Real.exp (-1) * variational t γ (A*Aᵀ) g ≤ spinGaussianAdaptiveInformation e t γ ω A g := by
  have he := Real.exp_pos (-1)
  unfold variational
  rw [mul_comm (Real.exp (-1)), ← le_div_iff₀ he]
  have hzero : (0:ℝ) ∈ {r | ∃ w : Vec n, inBox w ∧
      r = numerator t g w/(1+scaledNoise t γ (A*Aᵀ) w)} :=
    ⟨0,by intro i; simp,by simp [numerator,signal]⟩
  apply csSup_le ⟨0,hzero⟩
  rintro _ ⟨w,hw,rfl⟩
  apply (le_div_iff₀ he).2
  rw [mul_comm _ (Real.exp (-1))]
  let Γ := γ * noise (A*Aᵀ) w
  have hΓ : 0 ≤ Γ := by dsimp only [Γ]; rw [noise_factor_eq]; positivity
  let x := scaledNoise t γ (A*Aᵀ) w
  have hx : x = 4*Γ*t := by simp only [x,Γ,scaledNoise]; ring
  let b := ramseyBlockCount x
  have hb : 0 < b := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hl := spinGaussianAdaptiveInformation_ramseyBlocks e t γ ω ht hγ A g w hw b hb
  have hr := ramseyBlockCount_information_lower_bound t (signal g w) Γ ht.le hΓ
  dsimp only at hr
  rw [← hx] at hr
  refine le_trans ?_ hl
  unfold numerator
  convert hr using 1 <;> ring

/-- The original unscaled box functional from Theorem 1. -/
noncomputable def unscaledVariational (t γ : ℝ) (σ : Correlation n) (g : Vec n) : ℝ :=
  sSup {r | ∃ w : Vec n, inBox w ∧ r = t^2*signal g w^2/(1+γ*t*noise σ w)}

/-- The exact pointwise comparison of the unscaled and scaled
objectives, then their maximized values. -/
theorem unscaledVariational_sandwich (t γ : ℝ) (σ : Correlation n) (g : Vec n)
    (ht : 0 < t) (hγ : 0 ≤ γ) (hσ : σ.PosSemidef) :
    unscaledVariational t γ σ g ≤ variational t γ σ g ∧
      variational t γ σ g ≤ 4*unscaledVariational t γ σ g := by
  let X := {r | ∃ w : Vec n, inBox w ∧ r = t^2*signal g w^2/(1+γ*t*noise σ w)}
  let Y := {r | ∃ w : Vec n, inBox w ∧ r = numerator t g w/(1+scaledNoise t γ σ w)}
  have hx : (0:ℝ) ∈ X := ⟨0,by intro i; simp,by simp [signal]⟩
  have hy : (0:ℝ) ∈ Y := ⟨0,by intro i; simp,by simp [signal,numerator]⟩
  have hz (w : Vec n) : 0 ≤ γ*t*noise σ w := by
    have h := scaledNoise_nonneg t γ σ w ht.le hγ hσ
    unfold scaledNoise at h
    nlinarith
  have hcomparison (w : Vec n) :
      t^2*signal g w^2/(1+γ*t*noise σ w) ≤ numerator t g w/(1+scaledNoise t γ σ w) ∧
        numerator t g w/(1+scaledNoise t γ σ w) ≤ 4*(t^2*signal g w^2/(1+γ*t*noise σ w)) := by
    let x := γ*t*noise σ w
    let u := t^2*signal g w^2
    have hX : 0 ≤ x := hz w
    have hu : 0 ≤ u := by positivity
    have hD₁ : 0 < 1+x := by positivity
    have hD₂ : 0 < 1+4*x := by positivity
    have hn : numerator t g w = 4*u := by unfold numerator u; ring
    have hnoise : scaledNoise t γ σ w = 4*x := by unfold scaledNoise x; ring
    rw [hn,hnoise]
    change u/(1+x) ≤ 4*u/(1+4*x) ∧ 4*u/(1+4*x) ≤ 4*(u/(1+x))
    constructor
    · apply (div_le_div_iff₀ hD₁ hD₂).2
      nlinarith
    · rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_left (by positivity) hD₁ (by linarith)
  have hY : BddAbove Y := by
    refine ⟨4*t^2*(∑ i, |g i|)^2,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    exact (div_le_self (numerator_nonneg t g w)
      (by linarith [scaledNoise_nonneg t γ σ w ht.le hγ hσ])).trans (numerator_le t g w hw)
  have hX : BddAbove X := by
    obtain ⟨c,hc⟩ := hY
    refine ⟨c,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    exact (hcomparison w).1.trans (hc ⟨w,hw,rfl⟩)
  constructor
  · apply csSup_le ⟨_,hx⟩
    rintro _ ⟨w,hw,rfl⟩
    exact (hcomparison w).1.trans (le_csSup hY ⟨w,hw,rfl⟩)
  · apply csSup_le ⟨_,hy⟩
    rintro _ ⟨w,hw,rfl⟩
    exact (hcomparison w).2.trans (mul_le_mul_of_nonneg_left (le_csSup hX ⟨w,hw,rfl⟩) (by norm_num))

/-- Unscaled single-ancilla sandwich in Theorem 1(b). -/
theorem spinGaussianAdaptiveInformation_unscaled_bounds {d : ℕ} {K : Type} [Fintype K]
    (e : Fin d ≃ (Fin n → Bool)) (t γ ω : ℝ) (ht : 0 < t) (hγ : 0 ≤ γ)
    (A : Matrix (Fin n) K ℝ) (g : Vec n) :
    Real.exp (-1) * unscaledVariational t γ (A*Aᵀ) g ≤ spinGaussianAdaptiveInformation e t γ ω A g ∧
      spinGaussianAdaptiveInformation e t γ ω A g ≤ 8*unscaledVariational t γ (A*Aᵀ) g := by
  have hσ : (A*Aᵀ).PosSemidef := by
    have he : Aᴴ = Aᵀ := by ext i j; simp [Matrix.conjTranspose_apply]
    simpa only [he] using Matrix.posSemidef_self_mul_conjTranspose A
  have hcomp := unscaledVariational_sandwich t γ (A*Aᵀ) g ht hγ hσ
  constructor
  · exact (mul_le_mul_of_nonneg_left hcomp.1 (Real.exp_pos _).le).trans
      (spinGaussianAdaptiveInformation_ge_variational e t γ ω ht hγ A g)
  · refine (spinGaussianAdaptiveInformation_le e t γ ω ht hγ A g).trans
      ((variational_sandwich t γ _ g ht hγ hσ).2.trans ?_)
    have hh := mul_le_mul_of_nonneg_left hcomp.2 (show (0:ℝ) ≤ 2 by norm_num)
    linarith

/-- The raised-cosine branch at every width stated in the manuscript. -/
theorem spinGaussianAdaptiveInformation_squeezed {d : ℕ} {K : Type} [Fintype K]
    (e : Fin d ≃ (Fin n → Bool)) (t γ ω : ℝ) (ht : 0 < t) (hγ : 0 ≤ γ)
    (A : Matrix (Fin n) K ℝ) (g w : Vec n) (hw : inBox w) (L : ℕ) (hL : 2 ≤ L) :
    numerator t g w * (Real.cos (raisedCosineAngle L)^2 /
      (4*raisedCosineVariance L+scaledNoise t γ (A*Aᵀ) w)) ≤
      spinGaussianAdaptiveInformation e t γ ω A g := by
  have H := raisedCosineSqueezed_le_adaptiveSup (spinMirror e) (spinProductProbe e w)
    (spinProductProbe_norm e w hw) (spinGaussianSignal e g) (spinGaussianJumps e γ A)
    (spinMirror_signal e g) (fun k => spinMirror_signal e (fun i => Real.sqrt γ * A i k)) ω t ht L hL
  dsimp only at H
  rw [spinProductProbe_projectedSignal e w g hw] at H
  simp only [spinProductProbe_projectedJump e w γ A hw,mul_pow,Real.sq_sqrt hγ,← Finset.mul_sum] at H
  unfold numerator signal scaledNoise spinGaussianAdaptiveInformation
  rw [dotProduct,noise_factor_eq]
  convert H using 1 <;> ring

/-- The two operationally achievable branches in the exact combined
lower bound of Theorem 1(c). -/
theorem spinGaussianAdaptiveInformation_squeezed_and_ramsey {d : ℕ} {K : Type} [Fintype K]
    (e : Fin d ≃ (Fin n → Bool)) (t γ ω : ℝ) (ht : 0 < t) (hγ : 0 ≤ γ)
    (A : Matrix (Fin n) K ℝ) (g w : Vec n) (hw : inBox w) :
    let x := scaledNoise t γ (A*Aᵀ) w
    numerator t g w * max
      (sSup {v : ℝ | ∃ b : ℕ, 0 < b ∧ v = Real.exp (-x/b)/b})
      (sSup {v : ℝ | ∃ L : ℕ, 2 ≤ L ∧ v = Real.cos (raisedCosineAngle L)^2 /
        (4*raisedCosineVariance L+x)}) ≤ spinGaussianAdaptiveInformation e t γ ω A g := by
  dsimp only
  let x := scaledNoise t γ (A*Aᵀ) w
  let c := numerator t g w
  change c * max _ _ ≤ _
  by_cases hc : c=0
  · rw [hc,zero_mul]
    have H := spinGaussianAdaptiveInformation_ramsey e t γ ω ht hγ A g w hw
    simpa only [show numerator t g w = 0 from hc,zero_mul] using H
  have hcp : 0 < c := lt_of_le_of_ne (numerator_nonneg t g w) (Ne.symm hc)
  rw [mul_comm c,← le_div_iff₀ hcp]
  apply max_le
  · have h₁ : (Real.exp (-x)/1) ∈ {v : ℝ | ∃ b : ℕ, 0 < b ∧ v = Real.exp (-x/b)/b} :=
      ⟨1,Nat.one_pos,by norm_num⟩
    apply csSup_le ⟨_,h₁⟩
    rintro _ ⟨b,hb,rfl⟩
    apply (le_div_iff₀ hcp).2
    convert spinGaussianAdaptiveInformation_ramseyBlocks e t γ ω ht hγ A g w hw b hb using 1 <;> ring
  · have h₂ : (Real.cos (raisedCosineAngle 2)^2/(4*raisedCosineVariance 2+x)) ∈
        {v : ℝ | ∃ L : ℕ, 2 ≤ L ∧ v = Real.cos (raisedCosineAngle L)^2/(4*raisedCosineVariance L+x)} :=
      ⟨2,le_rfl,rfl⟩
    apply csSup_le ⟨_,h₂⟩
    rintro _ ⟨L,hL,rfl⟩
    apply (le_div_iff₀ hcp).2
    rw [mul_comm]
    exact spinGaussianAdaptiveInformation_squeezed e t γ ω ht hγ A g w hw L hL

private theorem spinVariational_weight_le {K : Type} [Fintype K]
    (t γ : ℝ) (ht : 0 < t) (hγ : 0 ≤ γ) (A : Matrix (Fin n) K ℝ) (g w : Vec n) (hw : inBox w) :
    numerator t g w/(1+scaledNoise t γ (A*Aᵀ) w) ≤ variational t γ (A*Aᵀ) g := by
  unfold variational
  refine le_csSup ?_ ?_
  swap
  · exact ⟨w,hw,rfl⟩
  refine ⟨4*t^2*(∑ i, |g i|)^2,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  have hn : 0 ≤ scaledNoise t γ (A*Aᵀ) z := by
    rw [scaledNoise,noise_factor_eq]
    positivity
  exact (div_le_self (numerator_nonneg t g z) (by linarith)).trans (numerator_le t g z hz)

private theorem dephasingFactor_norm_eq_noise {K : Type} [Fintype K]
    (A : Matrix (Fin n) K ℝ) (w : Vec n) : ‖dephasingFactor A w‖^2 = noise (A*Aᵀ) w := by
  rw [noise_factor_eq]
  simp only [EuclideanSpace.norm_sq_eq,dephasingFactor_apply,Real.norm_eq_abs,sq_abs]

/-- The long-time QFI ratio in Theorem 1(c), in both Gram range cases. -/
theorem spinGaussianAdaptiveInformation_long_time {d : ℕ} {K : Type} [Fintype K]
    (e : Fin d ≃ (Fin n → Bool)) (γ ω : ℝ) (hγ : 0 < γ)
    (A : Matrix (Fin n) K ℝ) (g : Vec n) (hg : g ≠ 0) :
    Filter.Tendsto (fun t => spinGaussianAdaptiveInformation e t γ ω A g /
      variational t γ (A*Aᵀ) g) Filter.atTop (nhds 1) := by
  classical
  let F := fun t => spinGaussianAdaptiveInformation e t γ ω A g
  let V := fun t => variational t γ (A*Aᵀ) g
  have hσ : (A*Aᵀ).PosSemidef := by
    have he : Aᴴ = Aᵀ := by ext i j; simp [Matrix.conjTranspose_apply]
    simpa only [he] using Matrix.posSemidef_self_mul_conjTranspose A
  have hVle (t : ℝ) (ht : 0 < t) : V t ≤ adaptive t γ (A*Aᵀ) g :=
    (variational_sandwich t γ _ g ht hγ.le hσ).1
  have hFle (t : ℝ) (ht : 0 < t) : F t ≤ adaptive t γ (A*Aᵀ) g :=
    spinGaussianAdaptiveInformation_le e t γ ω ht hγ.le A g
  have hsig (w : Vec n) : signal g w = spinDotFunctional g w := by simp [signal,dotProduct]
  by_cases hgR : ∃ v : EuclideanSpace ℝ K, dephasingFactorTranspose A v = g
  · obtain ⟨w,α,hw,hT,hancel,hgauge⟩ := dephasingRangeBoxGauge γ hγ A g hg hgR
    have hwb := (inBox_iff_norm_le w).2 hw
    let a := ‖α‖^2
    let Γ := γ*noise (A*Aᵀ) w
    have ha : 0 < a := by
      have hne : α ≠ 0 := by
        intro hz
        apply hg
        ext i
        simpa [hz,dephasingFactorTranspose] using hancel i
      dsimp only [a]
      positivity
    have hΓ : 0 < Γ := by
      dsimp only [Γ]
      rw [← dephasingFactor_norm_eq_noise]
      positivity
    have hΩ : (signal g w)^2 = Γ*a := by
      rw [hsig,hgauge]
      simp only [Γ,a,dephasingFactor_norm_eq_noise]
    have haEq : ∑ k, (α k)^2 = a := by
      simp only [a,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]
    have hbound (t : ℝ) (ht : 0 < t) : adaptive t γ (A*Aᵀ) g ≤ a*t := by
      have H := (adaptive_spinDual_isLeast t γ ht hγ.le A g).2
        (Set.mem_range_self (fun k => α k))
      simp only [dephasingFactorTranspose] at hancel
      simp only [hancel,abs_zero,Finset.sum_const_zero,mul_zero,add_zero,haEq] at H
      rw [mul_pow,Real.sq_sqrt ht.le,Real.sq_sqrt ha.le,mul_comm] at H
      exact H
    apply dephasingRange_ratio_tendsto F V a Γ ha hΓ
    intro t ht
    have hnum : numerator t g w = a*t*(4*Γ*t) := by rw [numerator,hΩ]; ring
    have hnoise : scaledNoise t γ (A*Aᵀ) w = 4*Γ*t := by unfold scaledNoise Γ; ring
    refine ⟨?_,(hVle t ht).trans (hbound t ht),(hFle t ht).trans (hbound t ht),?_⟩
    · have H := spinVariational_weight_le t γ ht hγ.le A g w hwb
      rw [hnum,hnoise] at H
      convert H using 1 <;> ring
    · intro L hL
      have H := spinGaussianAdaptiveInformation_squeezed e t γ ω ht hγ.le A g w hwb L hL
      rw [hnum,hnoise] at H
      convert H using 1 <;> ring
  · obtain ⟨w,α,hw,hT,hgauge,_⟩ := dephasingNullBoxGauge γ hγ A g
    have hwb := (inBox_iff_norm_le w).2 hw
    let lam := spinDotFunctional g w
    let κ := Real.sqrt (∑ k, (α k)^2)
    have hlam : 0 < lam := by
      by_contra! hnonpos
      apply hgR
      let v : EuclideanSpace ℝ K := WithLp.toLp 2 fun k => Real.sqrt γ*α k
      refine ⟨v,?_⟩
      ext i
      have H := Finset.single_le_sum (f := fun j => |g j-Real.sqrt γ*∑ k, A j k*α k|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ i)
      rw [hgauge] at H
      have hzero := abs_eq_zero.mp (le_antisymm (H.trans hnonpos) (abs_nonneg _))
      change (∑ k, A i k * (Real.sqrt γ * α k)) = g i
      have hsum : (∑ k, A i k * (Real.sqrt γ * α k)) = Real.sqrt γ * ∑ k, A i k * α k := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      exact hsum.trans (sub_eq_zero.mp hzero).symm
    have hnoise (t : ℝ) : scaledNoise t γ (A*Aᵀ) w = 0 := by
      rw [scaledNoise,← dephasingFactor_norm_eq_noise,hT,norm_zero]
      ring
    have hnum (t : ℝ) : numerator t g w = (2*t*lam)^2 := by rw [numerator,hsig]; dsimp [lam]; ring
    have hbound (t : ℝ) (ht : 0 < t) : adaptive t γ (A*Aᵀ) g ≤ (Real.sqrt t*κ+2*t*lam)^2 := by
      have H := (adaptive_spinDual_isLeast t γ ht hγ.le A g).2 (Set.mem_range_self α)
      rw [hgauge] at H
      exact H
    apply dephasingNull_ratio_tendsto F V lam κ hlam (Real.sqrt_nonneg _)
    intro t ht
    refine ⟨?_,?_,(hFle t ht).trans (hbound t ht),(hVle t ht).trans (hbound t ht)⟩
    · simpa only [hnoise,hnum,neg_zero,Real.exp_zero,mul_one] using
        spinGaussianAdaptiveInformation_ramsey e t γ ω ht hγ.le A g w hwb
    · simpa only [hnoise,hnum,add_zero,div_one] using
        spinVariational_weight_le t γ ht hγ.le A g w hwb

/-- Single-interrogation information, maximized over arbitrary mixed
probe–ancilla inputs and finite retained noiseless ancilla dimensions. -/
noncomputable def spinGaussianParallelInformation {d : ℕ} {K : Type} [Fintype K]
    (e : Fin d ≃ (Fin n → Bool)) (t γ ω : ℝ) (A : Matrix (Fin n) K ℝ) (g : Vec n) : ℝ :=
  sSup {v : ℝ | ∃ (a : ℕ) (ρ : InfoTheory.DensityMatrix (a*d)) (B L : Matrix (Fin (a*d)) (Fin (a*d)) ℂ),
    let output := fun s => diagonalDephasingWithAncilla (spinGaussianSignal e g) (spinGaussianJumps e γ A) s t ρ.mat
    (∀ i j, HasDerivAt (fun s => output s i j) (B i j) ω) ∧
      IsSLD (output ω) B L ∧ v = sldInformation (output ω) L}

/-- The exact variational box upper bound on the operational parallel
optimum with one physical interaction and no controls. -/
theorem spinGaussianParallelInformation_le {d : ℕ} {K : Type} [Fintype K]
    (e : Fin d ≃ (Fin n → Bool)) (t γ ω : ℝ) (ht : 0 < t) (hγ : 0 ≤ γ)
    (A : Matrix (Fin n) K ℝ) (g : Vec n) :
    spinGaussianParallelInformation e t γ ω A g ≤ variational t γ (A*Aᵀ) g := by
  unfold spinGaussianParallelInformation
  let Y := {v : ℝ | ∃ (a : ℕ) (ρ : InfoTheory.DensityMatrix (a*d))
      (B L : Matrix (Fin (a*d)) (Fin (a*d)) ℂ),
    let output := fun s => diagonalDephasingWithAncilla (spinGaussianSignal e g) (spinGaussianJumps e γ A) s t ρ.mat
    (∀ i j, HasDerivAt (fun s => output s i j) (B i j) ω) ∧
      IsSLD (output ω) B L ∧ v = sldInformation (output ω) L}
  change sSup Y ≤ _
  by_cases hne : Y.Nonempty
  · apply csSup_le hne
    rintro _ ⟨a,ρ,B,L,hB,hL,rfl⟩
    obtain ⟨B',hB',_,hb⟩ := spinGaussianSingleInterrogation_information_le_box e t γ ω ht hγ A g ρ
    have he : B'=B := by
      ext i j
      exact (hB' i j).unique (hB i j)
    subst B'
    exact hb L hL
  · rw [Set.not_nonempty_iff_eq_empty.mp hne,Real.sSup_empty]
    have H := spinVariational_weight_le t γ ht hγ A g 0 (by intro i; simp)
    simpa [numerator,signal] using H


/-- At fixed noise and nonzero signal the operational ratio tends to
one from positive interrogation times. -/
theorem spinGaussianAdaptiveInformation_short_time {d : ℕ} {K : Type} [Fintype K]
    (e : Fin d ≃ (Fin n → Bool)) (γ ω : ℝ) (hγ : 0 ≤ γ)
    (A : Matrix (Fin n) K ℝ) (g : Vec n) (hg : g ≠ 0) :
    Filter.Tendsto (fun t => spinGaussianAdaptiveInformation e t γ ω A g /
      variational t γ (A*Aᵀ) g) (nhdsWithin 0 (Set.Ioi (0:ℝ))) (nhds 1) := by
  let w : Vec n := fun i => if 0 ≤ g i then 1 else -1
  let S := ∑ i, |g i|
  let Γ := γ * noise (A*Aᵀ) w
  have hS : 0 < S := by
    by_contra! h
    apply hg
    funext i
    have hle := Finset.single_le_sum (f := fun j => |g j|) (fun j _ => abs_nonneg (g j))
      (Finset.mem_univ i)
    exact abs_eq_zero.mp (le_antisymm (hle.trans h) (abs_nonneg _))
  have hw : inBox w := by
    intro i
    by_cases hi : 0 ≤ g i <;> simp [w,hi]
  have hws : signal g w = S := by
    unfold signal dotProduct S
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 0 ≤ g i
    · simp [w,hi,abs_of_nonneg hi]
    · simp [w,hi,abs_of_neg (lt_of_not_ge hi)]
  have hΓ : 0 ≤ Γ := by
    dsimp only [Γ]
    rw [noise_factor_eq]
    positivity
  have htime : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi (0:ℝ)), 0 < t :=
    self_mem_nhdsWithin
  have he : Filter.Tendsto (fun t : ℝ => Real.exp (-4*Γ*t))
      (nhdsWithin 0 (Set.Ioi (0:ℝ))) (nhds 1) := by
    have hc : Continuous (fun t : ℝ => Real.exp (-4*Γ*t)) := by fun_prop
    have hh : ContinuousWithinAt (fun t : ℝ => Real.exp (-4*Γ*t)) (Set.Ioi 0) 0 :=
      hc.continuousAt.continuousWithinAt
    simpa only [ContinuousWithinAt, mul_zero, Real.exp_zero] using hh
  have hf : Filter.Tendsto (fun t : ℝ => 1+4*Γ*t)
      (nhdsWithin 0 (Set.Ioi (0:ℝ))) (nhds 1) := by
    have hc : Continuous (fun t : ℝ => 1+4*Γ*t) := by fun_prop
    have hh : ContinuousWithinAt (fun t : ℝ => 1+4*Γ*t) (Set.Ioi 0) 0 :=
      hc.continuousAt.continuousWithinAt
    simpa only [ContinuousWithinAt, mul_zero, add_zero] using hh
  have hbounds (t : ℝ) (ht : 0 < t) :
      4*t^2*S^2 / (1+4*Γ*t) ≤ variational t γ (A*Aᵀ) g ∧
      variational t γ (A*Aᵀ) g ≤ 4*t^2*S^2 := by
    let V := {r | ∃ z : Vec n, inBox z ∧ r = numerator t g z / (1+scaledNoise t γ (A*Aᵀ) z)}
    have hpos (z : Vec n) : 0 ≤ scaledNoise t γ (A*Aᵀ) z := by
      rw [scaledNoise,noise_factor_eq]
      positivity
    have hle : ∀ r ∈ V, r ≤ 4*t^2*S^2 := by
      rintro r ⟨z,hz,rfl⟩
      exact (div_le_self (numerator_nonneg t g z) (by linarith [hpos z])).trans (numerator_le t g z hz)
    have hmem : 4*t^2*S^2 / (1+4*Γ*t) ∈ V := by
      refine ⟨w,hw,?_⟩
      rw [numerator,hws,scaledNoise]
      dsimp only [Γ]
      ring
    exact ⟨le_csSup ⟨_,hle⟩ hmem,csSup_le ⟨_,hmem⟩ hle⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' he hf
  · filter_upwards [htime] with t ht
    obtain ⟨hlo,hhi⟩ := hbounds t ht
    have hD : 0 < 1+4*Γ*t := by positivity
    have hV : 0 < variational t γ (A*Aᵀ) g := (div_pos (by positivity) hD).trans_le hlo
    apply (le_div_iff₀ hV).2
    have hram := spinGaussianAdaptiveInformation_ramsey e t γ ω ht hγ A g w hw
    rw [numerator,hws,scaledNoise] at hram
    have hX : -4*Γ*t = -(4*γ*t*noise (A*Aᵀ) w) := by dsimp only [Γ]; ring
    rw [hX]
    calc
      _ ≤ Real.exp (-(4*γ*t*noise (A*Aᵀ) w)) * (4*t^2*S^2) :=
        mul_le_mul_of_nonneg_left hhi (Real.exp_pos _).le
      _ ≤ _ := by simpa only [mul_comm (Real.exp _)] using hram
  · filter_upwards [htime] with t ht
    obtain ⟨hlo,_⟩ := hbounds t ht
    have hD : 0 < 1+4*Γ*t := by positivity
    have hV : 0 < variational t γ (A*Aᵀ) g := (div_pos (by positivity) hD).trans_le hlo
    apply (div_le_iff₀ hV).2
    have hupper := spinGaussianAdaptiveInformation_le e t γ ω ht hγ A g
    have hdual := (adaptive_spinDual_isLeast t γ ht hγ A g).2 (Set.mem_range_self (0 : K → ℝ))
    simp only [Pi.zero_apply, zero_pow (by decide : (2:ℕ) ≠ 0), Finset.sum_const_zero,
      Real.sqrt_zero, mul_zero, zero_mul, sub_zero, zero_add] at hdual
    calc
      _ ≤ 4*t^2*S^2 := hupper.trans (by convert hdual using 1 <;> ring)
      _ ≤ _ := by simpa only [mul_comm (1+4*Γ*t)] using (div_le_iff₀ hD).1 hlo

/-- The full commuting Hermitian gauge value has the exact adaptive
box-constrained optimum, including complex shifts and Hermitian mixing. -/
theorem spinGaussian_fullGauge_infimum_eq_box {d : ℕ} {K : Type} [Fintype K]
    (e : Fin d ≃ (Fin n → Bool)) (t γ : ℝ) (ht : 0 < t) (hγ : 0 ≤ γ)
    (A : Matrix (Fin n) K ℝ) (g : Vec n) :
    sInf {r : ℝ | ∃ (h₀ : ℝ) (α : K → ℂ) (η : Matrix K K ℂ),
      η.IsHermitian ∧ r = fullDiagonalGaugeObjective t (spinGaussianSignal e g)
        (spinGaussianJumps e γ A) h₀ α η} = adaptive t γ (A*Aᵀ) g := by
  let flip := fun s => e.symm (fun i => !(e s i))
  letI : Nonempty (Fin d) := ⟨e.symm (fun _ => false)⟩
  have hflip (v : Vec n) (s : Fin d) :
      spinGaussianSignal e v (flip s) = -spinGaussianSignal e v s := by
    simp only [spinGaussianSignal, spinLinear, flip, Equiv.apply_symm_apply, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases e s i <;> simp
  have hj (k : K) (s : Fin d) :
      spinGaussianJumps e γ A k (flip s) = -spinGaussianJumps e γ A k s :=
    hflip (fun i => Real.sqrt γ * A i k) s
  rw [diagonalGauge_infimum_eq t ht.le _ _ flip (hflip g) hj]
  have he (α : K → ℝ) :
      reducedDiagonalGaugeObjective t (spinGaussianSignal e g) (spinGaussianJumps e γ A) α =
        (Real.sqrt t * Real.sqrt (∑ k, (α k)^2) +
          2*t * ∑ i, |g i - Real.sqrt γ * ∑ k, A i k * α k|)^2 := by
    unfold reducedDiagonalGaugeObjective
    rw [Real.sqrt_mul ht.le]
    change _ = _
    have hn := norm_shiftedSpinGaussianSignal e g γ A α
    unfold shiftedSignalOperator spinGaussianShift at hn
    rw [hn]
  rw [funext he]
  exact (adaptive_spinDual_isLeast t γ ht hγ A g).csInf_eq

open scoped Matrix.Norms.L2Operator in
/-- The exact attained distance in Theorem 2(a), for every choice of
real covariance factors and nonnegative physical rates. -/
theorem threePauli_spinLindblad_distance_isLeast
    {KX KY KZ : Type*} [Fintype KX] [Fintype KY] [Fintype KZ]
    (X : Matrix (Fin n) KX ℝ) (Y : Matrix (Fin n) KY ℝ) (Z : Matrix (Fin n) KZ ℝ)
    (γX γY γZ : ℝ) (hX : 0 ≤ γX) (hY : 0 ≤ γY) (hZ : 0 ≤ γZ) (g : Vec n) :
    IsLeast {r : ℝ | ∃ S : LogicalOperator n, S ∈ pauliLindbladSpan
      (physicalPauliJumps (Real.sqrt γX • X) (Real.sqrt γY • Y) (Real.sqrt γZ • Z)) ∧
      S.IsHermitian ∧ r = ‖spinPauliJump .z g - S‖}
      (lambdaBox (γZ • (Z*Zᵀ)) ((γX*γY) • Matrix.hadamard (X*Xᵀ) (Y*Yᵀ)) g) := by
  have H := pauliLindbladDistance_isLeast (Real.sqrt γX • X) (Real.sqrt γY • Y) (Real.sqrt γZ • Z) g
  simpa only [lambdaBox,pauliOddColumns_scaled_zero_iff X Y Z γX γY γZ hX hY hZ,
    inBox_iff_norm_le,signal,dotProduct,spinDotFunctional_apply,and_assoc] using H

open scoped Matrix.Norms.L2Operator in
/-- Every real PSD covariance triple in Theorem 2(a) has finite physical
jump factors that attain the claimed Schur–Hadamard LP distance. -/
theorem threePauli_covarianceLindblad_distance_isLeast
    (σX σY σZ : Correlation n) (hσX : σX.PosSemidef) (hσY : σY.PosSemidef) (hσZ : σZ.PosSemidef)
    (γX γY γZ : ℝ) (hX : 0 ≤ γX) (hY : 0 ≤ γY) (hZ : 0 ≤ γZ) (g : Vec n) :
    ∃ X Y Z : Correlation n, σX = X*Xᵀ ∧ σY = Y*Yᵀ ∧ σZ = Z*Zᵀ ∧
      IsLeast {r : ℝ | ∃ S : LogicalOperator n, S ∈ pauliLindbladSpan
        (physicalPauliJumps (Real.sqrt γX • X) (Real.sqrt γY • Y) (Real.sqrt γZ • Z)) ∧
        S.IsHermitian ∧ r = ‖spinPauliJump .z g - S‖}
        (lambdaBox (γZ • σZ) ((γX*γY) • Matrix.hadamard σX σY) g) := by
  obtain ⟨X,rfl⟩ := realCovariance_has_factor σX hσX
  obtain ⟨Y,rfl⟩ := realCovariance_has_factor σY hσY
  obtain ⟨Z,rfl⟩ := realCovariance_has_factor σZ hσZ
  exact ⟨X,Y,Z,rfl,rfl,rfl,threePauli_spinLindblad_distance_isLeast X Y Z γX γY γZ hX hY hZ g⟩

private theorem threePauliAmplitude_eq_lambdaBox
    {KX KY KZ : Type*} [Fintype KX] [Fintype KY] [Fintype KZ]
    (X : Matrix (Fin n) KX ℝ) (Y : Matrix (Fin n) KY ℝ) (Z : Matrix (Fin n) KZ ℝ)
    (γX γY γZ : ℝ) (hX : 0 ≤ γX) (hY : 0 ≤ γY) (hZ : 0 ≤ γZ) (g : Vec n) :
    pauliHeisenbergAmplitude (Real.sqrt γX • X) (Real.sqrt γY • Y) (Real.sqrt γZ • Z) g =
      lambdaBox (γZ • (Z*Zᵀ)) ((γX*γY) • Matrix.hadamard (X*Xᵀ) (Y*Yᵀ)) g := by
  simp only [pauliHeisenbergAmplitude,lambdaBox,pauliOddColumns_scaled_zero_iff X Y Z γX γY γZ hX hY hZ,
    inBox_iff_norm_le,signal,dotProduct,spinDotFunctional_apply,and_assoc]

open scoped Matrix.Norms.L2Operator in
/-- Exact finite-time lower bound, long-time coefficient, and linear
bound at zero amplitude in Theorem 2(b), with the physical rates and
both covariance constraints of the paper. The statements hold for
every real covariance factorization. -/
theorem threePauli_spin_adaptive_heisenberg
    {KX KY KZ : Type*} [Fintype KX] [Fintype KY] [Fintype KZ]
    (X : Matrix (Fin n) KX ℝ) (Y : Matrix (Fin n) KY ℝ) (Z : Matrix (Fin n) KZ ℝ)
    (γX γY γZ : ℝ) (hX : 0 ≤ γX) (hY : 0 ≤ γY) (hZ : 0 ≤ γZ) (g : Vec n) :
    let amplitude := lambdaBox (γZ • (Z*Zᵀ)) ((γX*γY) • Matrix.hadamard (X*Xᵀ) (Y*Yᵀ)) g
    let J := physicalPauliJumps (Real.sqrt γX • X) (Real.sqrt γY • Y) (Real.sqrt γZ • Z)
    let F := fun ω t => sSup (lindbladAdaptiveInformationValues (spinPauliJump .z g) J ω t)
    (∀ ω t, 0 < t → 4*amplitude^2*t^2 ≤ F ω t) ∧
    (∀ ω, Filter.Tendsto (fun t => F ω t / t^2) Filter.atTop (𝓝 (4*amplitude^2))) ∧
    (amplitude = 0 → ∃ c : ℝ, 0 ≤ c ∧ ∀ ω t, 0 < t → F ω t ≤ c*t) := by
  have hamplitude := threePauliAmplitude_eq_lambdaBox X Y Z γX γY γZ hX hY hZ g
  dsimp only
  rw [← hamplitude]
  refine ⟨fun ω t ht => pauliHeisenberg_lower_adaptiveSup _ _ _ g ω t ht.le,
    fun ω => pauliAdaptiveInformation_tendsto_heisenberg _ _ _ g ω,?_⟩
  intro h
  obtain ⟨c,hc,hu⟩ := pauliAdaptiveInformation_sql_of_zero_amplitude _ _ _ g h
  exact ⟨c,hc,fun ω t ht => hu ω t ht.le⟩

open scoped Matrix.Norms.L2Operator in
/-- Theorem 2(b) for every PSD covariance triple, including zero
noise rates and singular or zero covariances. -/
theorem threePauli_covariance_adaptive_heisenberg
    (σX σY σZ : Correlation n) (hσX : σX.PosSemidef) (hσY : σY.PosSemidef) (hσZ : σZ.PosSemidef)
    (γX γY γZ : ℝ) (hX : 0 ≤ γX) (hY : 0 ≤ γY) (hZ : 0 ≤ γZ) (g : Vec n) :
    ∃ X Y Z : Correlation n, σX=X*Xᵀ ∧ σY=Y*Yᵀ ∧ σZ=Z*Zᵀ ∧
    let amplitude := lambdaBox (γZ • σZ) ((γX*γY) • Matrix.hadamard σX σY) g
    let J := physicalPauliJumps (Real.sqrt γX • X) (Real.sqrt γY • Y) (Real.sqrt γZ • Z)
    let F := fun ω t => sSup (lindbladAdaptiveInformationValues (spinPauliJump .z g) J ω t)
    (∀ ω t, 0 < t → 4*amplitude^2*t^2 ≤ F ω t) ∧
    (∀ ω, Filter.Tendsto (fun t => F ω t / t^2) Filter.atTop (𝓝 (4*amplitude^2))) ∧
    (amplitude = 0 → ∃ c : ℝ, 0 ≤ c ∧ ∀ ω t, 0 < t → F ω t ≤ c*t) := by
  obtain ⟨X,rfl⟩ := realCovariance_has_factor σX hσX
  obtain ⟨Y,rfl⟩ := realCovariance_has_factor σY hσY
  obtain ⟨Z,rfl⟩ := realCovariance_has_factor σZ hσZ
  exact ⟨X,Y,Z,rfl,rfl,rfl,threePauli_spin_adaptive_heisenberg X Y Z γX γY γZ hX hY hZ g⟩

private theorem threePauliHybridValues_eq_covariance
    {KX KY KZ : Type*} [Fintype KX] [Fintype KY] [Fintype KZ]
    (X : Matrix (Fin n) KX ℝ) (Y : Matrix (Fin n) KY ℝ) (Z : Matrix (Fin n) KZ ℝ)
    (γX γY γZ : ℝ) (hX : 0 ≤ γX) (hY : 0 ≤ γY) (hZ : 0 ≤ γZ) (g : Vec n) (t : ℝ) :
    pauliHybridValues (Real.sqrt γX • X) (Real.sqrt γY • Y) (Real.sqrt γZ • Z) g t =
      {v | ∃ w : Vec n, inBox w ∧ ((γX*γY) • Matrix.hadamard (X*Xᵀ) (Y*Yᵀ)).mulVec w=0 ∧
        v=4*t^2*(signal g w)^2/(1+4*γZ*t*noise (Z*Zᵀ) w)} := by
  let U := Real.sqrt γX • X
  let V := Real.sqrt γY • Y
  let A := Real.sqrt γZ • Z
  have hW (w : Vec n) : dephasingFactor (pauliMixedColumns U V) w=0 ↔
      ((γX*γY) • Matrix.hadamard (X*Xᵀ) (Y*Yᵀ)).mulVec w=0 := by
    rw [pauliMixed_scaled_kernel_iff_overlaps X Y γX γY hX hY w]
    constructor
    · intro h k l
      have hh := congrArg (fun v : EuclideanSpace ℝ (KX × KY) => v (k,l)) h
      simpa [pauliMixedColumns,U,V,Matrix.smul_apply,smul_eq_mul] using hh
    · intro h
      ext ⟨k,l⟩
      change dephasingFactor (pauliMixedColumns U V) w (k,l) = 0
      simpa [pauliMixedColumns,U,V,Matrix.smul_apply,smul_eq_mul] using h k l
  have hA : A*Aᵀ=γZ • (Z*Zᵀ) := by
    unfold A
    rw [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← pow_two,Real.sq_sqrt hZ]
  have hQ (w : Vec n) : pauliHybridObjective A g t w=
      4*t^2*(signal g w)^2/(1+4*γZ*t*noise (Z*Zᵀ) w) := by
    rw [pauliHybridObjective,← noise_factor_eq A w,hA,noise,Matrix.smul_mulVec,dotProduct_smul]
    simp only [signal,dotProduct,noise,smul_eq_mul]
    congr 1 <;> ring
  ext v
  simp only [pauliHybridValues,Set.mem_setOf_eq,← inBox_iff_norm_le,hW,hQ,U,V,A]

open scoped Matrix.Norms.L2Operator in
/-- The finite-time hybrid estimate of Theorem 2(c) in the paper's
unscaled physical covariance and noise-rate normalization. -/
theorem threePauli_spin_adaptive_hybrid
    {KX KY KZ : Type*} [Fintype KX] [Fintype KY] [Fintype KZ]
    (X : Matrix (Fin n) KX ℝ) (Y : Matrix (Fin n) KY ℝ) (Z : Matrix (Fin n) KZ ℝ)
    (γX γY γZ : ℝ) (hX : 0 ≤ γX) (hY : 0 ≤ γY) (hZ : 0 ≤ γZ) (g : Vec n) (ω t : ℝ) (ht : 0 < t) :
    let J := physicalPauliJumps (Real.sqrt γX • X) (Real.sqrt γY • Y) (Real.sqrt γZ • Z)
    let F := sSup (lindbladAdaptiveInformationValues (spinPauliJump .z g) J ω t)
    let S := {v | ∃ w : Vec n, inBox w ∧ ((γX*γY) • Matrix.hadamard (X*Xᵀ) (Y*Yᵀ)).mulVec w=0 ∧
      v=4*t^2*(signal g w)^2/(1+4*γZ*t*noise (Z*Zᵀ) w)}
    IsGreatest S (sSup S) ∧ Real.exp (-1)*sSup S ≤ F := by
  have he := threePauliHybridValues_eq_covariance X Y Z γX γY γZ hX hY hZ g t
  dsimp only
  rw [← he]
  exact ⟨pauliHybridValues_isGreatest _ _ _ _ t ht.le,pauliHybrid_lower_adaptiveSup _ _ _ g ω t ht.le⟩

private theorem lambdaBox_transverse_pos_scale (A : Correlation n) (g : Vec n) (c : ℝ) (hc : c ≠ 0) :
    lambdaBox 0 (c • A) g = lambdaBox 0 A g := by
  simp only [lambdaBox,Matrix.smul_mulVec,smul_eq_zero,hc,false_or]

open scoped Matrix.Norms.L2Operator in
/-- Corollary 1's positive normalized Heisenberg criterion for all
sequences of two-axis factors and positive physical noise rates. -/
theorem twoPauli_corollary_liminf_iff (X Y : (n : ℕ) → Correlation n)
    (γX γY : ℝ) (hX : 0 < γX) (hY : 0 < γY) (ω : ℝ) :
    let F (n : ℕ) (t : ℝ) := sSup (lindbladAdaptiveInformationValues (spinPauliJump .z (1 : Vec n))
      (physicalPauliJumps (Real.sqrt γX • X n) (Real.sqrt γY • Y n) (0 : Correlation n)) ω t)
    0 < Filter.liminf (fun n : ℕ => Filter.liminf (fun t : ℝ => F n t / ((n:ℝ)^2*t^2)) Filter.atTop) Filter.atTop ↔
      0 < Filter.liminf (fun n : ℕ => lambdaBox 0 (Matrix.hadamard (X n*(X n)ᵀ) (Y n*(Y n)ᵀ)) (1 : Vec n)/(n:ℝ)) Filter.atTop := by
  have h (m : ℕ) : pauliHeisenbergAmplitude (Real.sqrt γX • X m) (Real.sqrt γY • Y m)
      (0 : Correlation m) 1 = lambdaBox 0 (Matrix.hadamard (X m*(X m)ᵀ) (Y m*(Y m)ᵀ)) 1 := by
    have hh := threePauliAmplitude_eq_lambdaBox (X m) (Y m) (0 : Correlation m)
      γX γY 0 hX.le hY.le le_rfl 1
    simpa [lambdaBox_transverse_pos_scale _ _ _ (mul_ne_zero hX.ne' hY.ne')] using hh
  simpa only [h] using pauliAdaptiveInformation_normalized_liminf_pos_iff
    (fun m => Real.sqrt γX • X m) (fun m => Real.sqrt γY • Y m) (fun m => (0 : Correlation m)) ω

open scoped Matrix.Norms.L2Operator in
/-- The physical covariance version of the normalized Heisenberg
criterion, for arbitrary PSD covariance sequences. -/
theorem twoPauli_covariance_corollary_liminf_iff
    (σX σY : (n : ℕ) → Correlation n) (hσX : ∀ n, (σX n).PosSemidef) (hσY : ∀ n, (σY n).PosSemidef)
    (γX γY : ℝ) (hX : 0 < γX) (hY : 0 < γY) (ω : ℝ) :
    ∃ X Y : (n : ℕ) → Correlation n, (∀ n, σX n=X n*(X n)ᵀ) ∧ (∀ n, σY n=Y n*(Y n)ᵀ) ∧
    let F (n : ℕ) (t : ℝ) := sSup (lindbladAdaptiveInformationValues (spinPauliJump .z (1 : Vec n))
      (physicalPauliJumps (Real.sqrt γX • X n) (Real.sqrt γY • Y n) (0 : Correlation n)) ω t)
    (0 < Filter.liminf (fun n : ℕ => Filter.liminf (fun t : ℝ => F n t / ((n:ℝ)^2*t^2)) Filter.atTop) Filter.atTop ↔
      0 < Filter.liminf (fun n : ℕ => lambdaBox 0 (Matrix.hadamard (σX n) (σY n)) (1 : Vec n)/(n:ℝ)) Filter.atTop) := by
  choose X hXf using fun n => realCovariance_has_factor (σX n) (hσX n)
  choose Y hYf using fun n => realCovariance_has_factor (σY n) (hσY n)
  refine ⟨X,Y,hXf,hYf,?_⟩
  simpa only [hXf,hYf] using twoPauli_corollary_liminf_iff X Y γX γY hX hY ω

private def staggeredXFactor (m : ℕ) : Matrix (Fin (2*m)) Unit ℝ := fun _ _ => 1
private def staggeredYFactor (m : ℕ) : Matrix (Fin (2*m)) Unit ℝ := fun i _ => staggered m i

open scoped Matrix.Norms.L2Operator in
/-- The staggered GHZ code with fast syndrome recovery attains exactly
the noiseless physical adaptive QFI, without a retained ancilla. -/
theorem staggered_ghz_exact_adaptiveInformation (m : ℕ) (hm : 2 ≤ m)
    (γX γY : ℝ) (ω t : ℝ) (ht : 0 ≤ t) :
    let X := Real.sqrt γX • staggeredXFactor m
    let Y := Real.sqrt γY • staggeredYFactor m
    let Z : Matrix (Fin (2*m)) Unit ℝ := 0
    sSup (lindbladAdaptiveInformationValues (spinPauliJump .z (1 : Vec (2*m))) (physicalPauliJumps X Y Z) ω t) =
      4*((2*m:ℕ):ℝ)^2*t^2 := by
  dsimp only
  let X := Real.sqrt γX • staggeredXFactor m
  let Y := Real.sqrt γY • staggeredYFactor m
  let Z : Matrix (Fin (2*m)) Unit ℝ := 0
  let H := spinPauliJump .z (1 : Vec (2*m))
  let J := physicalPauliJumps X Y Z
  have hxy (k l : Unit) : ∑ i, X i k*Y i l*(1 : Vec (2*m)) i = 0 := by
    change (∑ i, (Real.sqrt γX*1)*(Real.sqrt γY*staggered m i)*(1:ℝ))=0
    simp only [mul_one,← mul_assoc,← Finset.mul_sum,sum_staggered,mul_zero]
  have hLower := pauliBareRamsey_lower_adaptiveSup X Y Z 1 1
    (by intro i; simp) (by omega) hxy ω t ht
  have hNorm : ‖H‖ = ((2*m:ℕ):ℝ) := by simp [H,pauliLinear_diag_norm]
  have hUpper := lindbladAdaptiveInformationSup_gauged_le H (spinPauliJump_isHermitian .z _) J
    0 0 0 (by simp [Matrix.IsHermitian]) ω t ht
  dsimp only at hLower hUpper
  apply le_antisymm
  · have hBound : sSup (lindbladAdaptiveInformationValues H J ω t) ≤
        4*(t*((2*m:ℕ):ℝ))^2 := by
      simpa [lindbladGaugeNoise,lindbladGaugeTerm,hNorm] using hUpper
    convert hBound using 1
    ring
  · simpa [Z] using hLower

open scoped Matrix.Norms.L2Operator in
/-- The single-probe HNLS condition fails wherever both transverse
local noise rates are positive. -/
theorem localTransversePauli_has_longitudinal_in_span {n : ℕ} (i : Fin n)
    (γX γY : ℝ) (hX : 0 < γX) (hY : 0 < γY) :
    let J : Bool → LogicalOperator n := fun b => if b then (Real.sqrt γY:ℂ) • spinPauli .y i
      else (Real.sqrt γX:ℂ) • spinPauli .x i
    spinPauli .z i ∈ pauliLindbladSpan J := by
  dsimp only
  let p : ℂ := Real.sqrt γX
  let q : ℂ := Real.sqrt γY
  let J : Bool → LogicalOperator n := fun b => if b then q • spinPauli .y i else p • spinPauli .x i
  let U := pauliLindbladSpan J
  change _ ∈ U
  have hprod (b c : Bool) : J b*J c ∈ U := Submodule.subset_span (Or.inr ⟨(b,c),rfl⟩)
  have hs := U.sub_mem (hprod false true) (hprod true false)
  have hc : J false*J true-J true*J false = (p*q*(2*Complex.I)) • spinPauli .z i := by
    change (p • spinPauli .x i)*(q • spinPauli .y i)-(q • spinPauli .y i)*(p • spinPauli .x i)=_
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      mul_comm q p,← smul_sub,spinPauli_xy_commutator,if_pos rfl,smul_smul]
  rw [hc] at hs
  have hp : p ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hX).ne'
  have hq : q ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hY).ne'
  have hz : p*q*(2*Complex.I) ≠ 0 := mul_ne_zero (mul_ne_zero hp hq) (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  have h := U.smul_mem ((p*q*(2*Complex.I))⁻¹) hs
  rwa [smul_smul,inv_mul_cancel₀ hz,one_smul] at h

/-- The X covariance in the spiky example is positive semidefinite,
has unit diagonal, and leaves the Y covariance unchanged in the
Schur–Hadamard product. -/
theorem spiky_covariance_pair {m : ℕ} (hm : 0 < m) :
    let X : Correlation (m+1) := Matrix.vecMulVec 1 1
    X.PosSemidef ∧ (∀ i, X i i = 1) ∧ (spikyCovariance m).PosSemidef ∧
      (∀ i, spikyCovariance m i i = 1) ∧ Matrix.hadamard X (spikyCovariance m) = spikyCovariance m := by
  dsimp only
  have hX : (Matrix.vecMulVec (1 : Vec (m+1)) 1).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star (1 : Vec (m+1))
  exact ⟨hX,fun i => by simp [Matrix.vecMulVec_apply],
    (spikyCovariance_posSemidef_unitDiagonal hm).1,
    (spikyCovariance_posSemidef_unitDiagonal hm).2,by ext i j; simp [Matrix.hadamard,Matrix.vecMulVec_apply]⟩


/-- The normalized projection onto the actual Schur–Hadamard kernel
has the coefficient in Proposition 2(a). -/
theorem spiky_schurHadamard_projection {m : ℕ} (hm : 0 < m) :
    let M := Matrix.hadamard (Matrix.vecMulVec 1 1) (spikyCovariance m)
    ‖(Matrix.toEuclideanLin M).ker.starProjection (WithLp.toLp 2 (1 : Vec (m+1)))‖^2/((m:ℝ)+1) =
      (m:ℝ)*(1+Real.sqrt (2*m-1))^2/(((m:ℝ)+1)*(3*m-1)) := by
  dsimp only
  rw [(spiky_covariance_pair hm).2.2.2.2]
  exact spikyCovariance_normalized_projection_sq hm

/-- The exact physical Schur–Hadamard amplitude of the spiky covariance
pair in Proposition 2. -/
theorem spiky_lambdaBox {m : ℕ} (hm : 0 < m) :
    lambdaBox 0 (Matrix.hadamard (Matrix.vecMulVec 1 1) (spikyCovariance m)) (1 : Vec (m+1)) =
      1+Real.sqrt (2*m-1) := by
  rw [(spiky_covariance_pair hm).2.2.2.2]
  apply IsGreatest.csSup_eq
  simpa [lambdaBox,inBox,signal,dotProduct,Matrix.zero_mulVec] using spikyCovariance_box_isGreatest hm

open scoped Matrix.Norms.L2Operator in
set_option maxHeartbeats 1000000 in
/-- Proposition 2(b) gives the exact long-time coefficient for every
positive choice of transverse rates, every physical covariance
factorization, and every real operating frequency. -/
theorem spiky_adaptiveHeisenberg_limit {m : ℕ} (hm : 0 < m)
    {KX KY : Type*} [Fintype KX] [Fintype KY]
    (X : Matrix (Fin (m+1)) KX ℝ) (Y : Matrix (Fin (m+1)) KY ℝ)
    (hX : X*Xᵀ = Matrix.vecMulVec 1 1) (hY : Y*Yᵀ = spikyCovariance m)
    (γX γY : ℝ) (hγX : 0 < γX) (hγY : 0 < γY) (ω : ℝ) :
    let F (t : ℝ) := sSup (lindbladAdaptiveInformationValues (spinPauliJump .z (1 : Vec (m+1)))
      (physicalPauliJumps (Real.sqrt γX • X) (Real.sqrt γY • Y) (0 : Correlation (m+1))) ω t)
    Filter.Tendsto (fun t => F t/t^2) Filter.atTop (𝓝 (4*(1+Real.sqrt (2*m-1))^2)) := by
  have h := (threePauli_spin_adaptive_heisenberg X Y (0 : Correlation (m+1))
    γX γY 0 hγX.le hγY.le le_rfl 1).2.1 ω
  dsimp only at h ⊢
  have ha : lambdaBox ((0 : ℝ) • ((0 : Correlation (m+1))*((0 : Correlation (m+1))ᵀ)))
      ((γX*γY) • Matrix.hadamard (X*Xᵀ) (Y*Yᵀ)) 1 = 1+Real.sqrt (2*m-1) := by
    rw [hX,hY,zero_smul,lambdaBox_transverse_pos_scale _ _ _ (mul_ne_zero hγX.ne' hγY.ne'),
      spiky_lambdaBox hm]
  rw [ha] at h
  simpa only [Real.sqrt_zero,zero_smul] using h

end SpinDual

end InfoTheory.PaperProofs.CorrelatedQuantumMetrology

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.variational_uniform_kernel,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.variational_uniform_row_sum_ratio,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.variational_uniform_independent_collective,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.variational_uniform_critical_bounds,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.variational_uniform_critical_rate,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.localizedFinCovariance_posSemidef,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.localized_variational_exact,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.localized_spectralSurrogate_lower,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.localizedBlockCovariance_posSemidef,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.localizedBlockCovariance_forms,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.localizedBlockCovariance_inverse_form,

      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.spiky_covariance_pair,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.spiky_schurHadamard_projection,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.spiky_lambdaBox,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.spiky_adaptiveHeisenberg_limit,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.spikyCovariance_normalized_projection_sq,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.spikyNormalizedProjection_tendsto,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.spikyAmplitude_isTheta_sqrt,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.spikyHeisenberg_coefficient_asymptotic,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.spikyHeisenberg_coefficient_rates,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.spikyHeisenberg_normalized_tendsto_zero,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.spikyCovariance_posSemidef_unitDiagonal,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.spikyCovariance_kernel_iff,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.spikyCovariance_box_isGreatest,

      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.twoPauli_covariance_corollary_liminf_iff,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.pauliLinear_diag_norm,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.normalizedAmplitude_liminf_pos_iff,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.pauliHeisenbergAmplitude_uniform_bounds,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.pauliAdaptiveInformation_normalized_liminf_pos_iff,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.pauliBareRamsey_lower_adaptiveSup,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.twoPauli_corollary_liminf_iff,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.staggered_ghz_exact_adaptiveInformation,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.localTransversePauli_has_longitudinal_in_span,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.lindbladEulerControlledOutput_gauged_information_le,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.lindbladLinearControlledEvolution_gauged_information_le,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.lindbladAdaptiveInformationSup_gauged_le,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.numberedRecoveryOutput_eq_lindbladControlledOutput,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.pauliRamsey_lower_adaptiveSup_of_bddAbove,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.pauliHeisenbergAmplitude_adaptiveLower_of_bddAbove,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.pauliRamsey_lower_adaptiveSup,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.pauliHeisenberg_lower_adaptiveSup,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.pauliAdaptiveInformation_le_distance_gauge,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.pauliAdaptiveInformation_tendsto_heisenberg,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.pauliAdaptiveInformation_sql_of_zero_amplitude,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.pauliAxisCovarianceDissipator_factor,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.pauli_covariance_master_equation,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.pauliLongitudinal_rate_eq_covariance,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.pauliHybridValues_isGreatest,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.pauliHybrid_lower_adaptiveSup,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.threePauli_spin_adaptive_heisenberg,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.threePauli_covariance_adaptive_heisenberg,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.threePauli_spin_adaptive_hybrid,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.withNoiselessAncillaHom_apply,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.norm_withNoiselessAncilla_le,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.norm_matrix_reindex_eq,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.matrixLindbladEvolution_reindex,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.numberedLindbladEvolution_eq_reindexed,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.lindbladControlledOutput_eq_linear,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.lindbladAdaptiveInformationValues_bddAbove,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.numberedRecoveryRamseyReadout_tendsto,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.pauliRamsey_lower_of_physical_output_bounds,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.lindbladEulerGaugeMatrix_isHermitian,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.lindbladEulerGaugedDerivative_eq_row,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.lindbladEulerGaugedDerivative_gram,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.lindbladEulerGaugedDerivative_connection,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.lindbladEulerGaugeScaledAlpha_tendsto,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.lindbladEulerGaugeScaledBeta_tendsto,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.eulerGaugeUnitary_self,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.eulerGaugeUnitary_unitary,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.eulerGaugeUnitary_hasDerivAt,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.lindbladEulerGaugedKraus_self,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.lindbladEulerGaugedKraus_complete,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.lindbladEulerGaugedKraus_apply,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.lindbladEulerGaugedKraus_hasDerivAt,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.lindbladAdaptiveInformationValues,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.lindbladControlledOutput_differentiableAt,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.numberedLindbladEulerChannel_apply,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.numberedLindbladEvolution_properties,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.lindbladControlledDensity_mat,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.pauliLindbladSpan_has_Hermitian_gauge,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.spinProductWeight_eq_indicator_of_saturated,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.ancillaFreePauliCode_compression_eq_tagged,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.ancillaFreePauliCode_has_recovery,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.numberedRecoveryOutput_readout,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.matrixLindbladEvolution_differentiableAt_frequency,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.numberedRecoveryOutput_differentiableAt,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.matrixSuperoperator_exp_entry,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.logicalDephasingEvolution_apply,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.logicalDephasingEvolution_ramsey,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.logicalDephasingEvolution_ramsey_hasDerivAt,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.matrixLindbladianCLM_apply,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.matrixLindbladianCLM_affine,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.matrixLindbladEvolution_zero,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.matrixLindbladEvolution_hasDerivAt_time,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.matrixSandwichCLM_apply,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.quantumChannelCLM_apply,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.matrixReindexCLM_apply,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.pullbackQubitDecoder_apply,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.matrixOperatorCompression_apply,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.logicalDephasingCLM_apply,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.recoveredPhysicalStep_tendsto,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.productPurificationCode_recoveredPhysicalStep_tendsto,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.syndromeSupport_mul,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.syndromeRemainder_mul,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.syndromeDecoderKraus_complete,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.syndromeCompletionKraus_mul,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.syndromeDecoder_apply_basis,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.syndromeDecoder_conjTranspose,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.syndromeDecoder_apply_right_code,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.syndromeDecoder_apply_left_code,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.syndromeDecoder_apply_expanded,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.mixLeakage_gram,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.mixLeakage_unmix,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.mixLeakage_zero_of_gram_diagonal,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.normalizedLeakage_gram,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.leakageGram_diagonalize,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.leakageSyndromeFrame_isometries,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.normalizedLeakage_reconstruct,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.indexedKrausChannel_apply,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.syndromeRecoveryChannel_apply,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.syndromeDecoder_commutator,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.syndromeDecoder_dissipator,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.matrixDissipator_scalar_unit,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.matrixDissipator_real_smul,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.exists_syndromeDecoder_logicalDephasing,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.productPurificationCode_has_recovery,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.spinProductWeight_saturated_agree,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.spinProductWeight_neg,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.spinPauli_isHermitian,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.spinPauliJump_isHermitian,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.spinPauliJump_transverse_diag,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.pauliWitness_jump_mul_zero_of_mixed,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.pauliMixed_scaled_kernel_iff_overlaps,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.boxPurification_partialTrace,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.reflectedBoxPurification_partialTrace,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.productPurification_ancillary_qubits,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.productPurificationCode_compression,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.productPurificationCode_isometry,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.pauliBoxWitness_eq_expectation_diff,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.productPurificationCode_compression_scalar,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.productPurificationCode_pauli_pair_compression,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.appendPurifyingIdentity_mul,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.appendPurifyingIdentity_conjTranspose,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.productPurificationCode_longitudinal_compression,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.productPurificationCode_transverse_compression,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.productPurificationCode_pauli_adjoint_pair_compression,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.codeLeakage_gram,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.productPurificationCode_pauli_compression,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.productPurificationCode_leakage_gram,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.productPurificationCode_leakage_gram_posSemidef,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.pauliSupportAtMost_mul,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.spinPauliJump_support,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.ancillaFreePauliCode_offdiag,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.ancillaFreePauliCode_isometry,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.threePauli_spinLindblad_distance_isLeast,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.threePauli_covarianceLindblad_distance_isLeast,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.spinPauli_z,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.oddSpinDiagonal_pauli,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.oddSpinDiagonal_pauli_mul,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.spinPauli_xy_commutator,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.oddSpinDiagonal_pauliJump,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.oddSpinDiagonal_pauliJump_mul,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.spinPauliJump_xy_commutator,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.spinPauliJump_z_eq_diagonal,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.pauliLindbladDistance_isLeast,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.pauliMixedColumns_gram,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.pauliOddColumns_zero_iff,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.realCovariance_has_factor,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.pauliOddColumns_scaled_zero_iff,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.spinPauli_x,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.spinPauli_y,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.oddSpinDiagonal_one,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.spinGaussianAdaptiveInformation_squeezed,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.spinGaussianAdaptiveInformation_squeezed_and_ramsey,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.spinGaussianAdaptiveInformation_long_time,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.spinGaussianParallelInformation_le,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.raisedCosineSqueezed_le_adaptiveSup,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.dephasingFactor_pairing,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.dephasingNullBoxGauge,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.dephasingRangeBoxGauge,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.dephasingNull_ratio_tendsto,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.dephasingRange_ratio_tendsto,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.squeezedMemory_spin_le_adaptiveSup,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.raisedCosineMemoryAmplitude_norm,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.raisedCosineMemoryIsometryMatrix_conjTranspose_mul,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.raisedCosineMemoryStateVector_norm,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.raisedCosineMemoryState_posSemidef,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.raisedCosineMemoryState_trace,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.logicalJy_mul_raisedCosineMemoryIsometryMatrix,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.trace_raisedCosineMemoryState_pull,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.raisedCosineMemoryState_Jy_moment,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.raisedCosineMemoryState_Jy_second_moment,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.raisedCosineMemoryState_Jy_variance_eq,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.raisedCosineVariance_pos,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.raisedCosineMemoryState_X_edges,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.raisedCosineMemoryState_X_normalized,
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
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.constraintDual_attained,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.constraintDual_attained_support,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.realDual_maxProduct_norm,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.realDual_euclideanProduct_norm,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.maxProduct_graphDual_attained,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.euclideanProduct_graphDual_attained,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.spinDotFunctional_norm,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.spinGraphMap_norm_sq,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.spinAdaptiveGraph_dual_attained,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.spinParallelGraph_dual_attained,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.adaptive_spinDual_isLeast,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.variational_spinDual_isLeast,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.kraus_density_path_hasDerivAt,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.diagonalDephasingWithAncilla_apply,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.recoveredCoherence_hasDerivAt_frequency,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.taggedDecoderChannel_apply,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.taggedEncoderChannel_apply,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.decodedTagMatrix_encoded,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.taggedDecoderChannel_apply_encoded,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.recoveredLimitRamsey_information,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.ramseyState_hasDerivAt,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.recoveredRamsey_state_and_tangent_limit,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.recoveredRamsey_lower_of_uniform_bound,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.diagonalDephasingDensityWithAncilla_mat,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.reflectionLogicalDensityStep_mat,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.reflectionLogicalDensityStep_iterate_ramsey,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.reflectionLogicalRamsey_lower_of_uniform_info_bound,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.reflectionPhysicalRamseyPath_decoded,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.reflectionPhysicalRamseyPath_hasDerivAt,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.reflectionPhysicalRamseyPath_mat,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.reflectionPhysicalRamsey_lower_of_uniform_info_bound,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.reflectionPhysicalRamseyPath_eq_controlledOutput,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.reflectionPhysicalRamsey_le_adaptiveSup,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.spinGaussianAdaptiveInformation_le,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.spinGaussianAdaptiveInformation_ramsey,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.dephasingAdaptiveInformationValues_bddAbove,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.diagonalDephasingWithAncilla_reindex,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.exists_serial_dephasing_schedule,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.dephasingAdaptiveInformationValues_mul_mem,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.dephasingAdaptiveInformationValues_nonempty,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.dephasingAdaptiveInformation_sup_mul_le,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.spinGaussianAdaptiveInformation_ramseyBlocks,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.spinVariational_exists_maximizer,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.ramseyBlocks_exists_maximizer,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.spinGaussianAdaptiveInformation_ge_variational,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.unscaledVariational_sandwich,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.spinGaussianAdaptiveInformation_unscaled_bounds,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.spinGaussianAdaptiveInformation_short_time,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.raisedCosine_sum_sq,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.raisedCosine_neighbor_sum,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.raisedCosineVariance_lt,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.sldObjective_le_of_pointwise_limit,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.sld_objective_scale,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.controlledDensity_mat,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.logicalTagIndex_apply,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.logicalSelectedProduct_tag,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.runReflectionMemorySlot_apply_logical,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.runReflectionMemorySlots_apply,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.reflectionMemorySchedule_apply_logical,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.finiteMemorySlotFactor_tendsto,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.finiteProtectedMemoryMatrix_tendsto,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.limitProtectedMemoryMatrix_eq_logical,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.squeezedMemoryObjective_le_adaptiveSup,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.logicalJx_mulVec_dicke_up,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.logicalDicke_upward_X_overlap,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.logicalDicke_upward_X_ladder,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.logicalDicke_X_overlap_zero,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.logicalJx_isHermitian,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.logicalDicke_downward_X_ladder,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.controlledMatrix_eq,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.controlledMatrix_congr,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.controlledMatrix_append,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.reflectionEntangledMemoryStep_block,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.reflectionEntangledMemoryStep_apply,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.reflectionEntangledMemoryStep_iterate_apply,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.reflectionMemoryRecovery_iterate_encoded,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.changeReflectionMemorySlot_apply,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.reflectionMemorySchedule_final,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.reflectionMemorySchedule_decoded,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.logicalPauliY_mul_YAxisRotation,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.logicalPauliX_mul_YAxisRotation,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.logicalJy_mul_YAxisRotation,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.normalizedDickeTransition_eq,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.normalizedDickeTransition_tendsto,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.raisedCosineDickeMean_tendsto,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.reflectionRecoveryCode_norm,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.reflectionRecoveryDecoder_isometry',
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.logicalPauliY_mul_self,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.logicalMemoryDecay_trace_PauliY,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.logicalMemoryDecay_trace_PauliY_PauliY,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.logicalMemoryDecay_trace_Jy,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.logicalMemoryDecay_trace,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.logicalMemoryDecay_trace_Jy_sq,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.logicalMemoryFrequencyPath_hasDerivAt,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.logicalMemoryFrequencyTangent_trace_Jy,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.logicalMemoryFrequencyPath_trace_Jy_hasDerivAt,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.logicalJy_isHermitian,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.logicalMemory_spin_information_lower,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.squeezedMemory_variance_increment_limit,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.logicalYAxisRotation_conjTranspose_mul,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.logicalDickeShell_card,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.logicalDickeVector_overlap,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.reindexFixedChannel_apply,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.controlWithSpectators_apply_product,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.controlWithSpectators_apply_blocks,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.physicalControlWithSpectators_apply_product,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.diagonalDephasingWithAncilla_apply_product,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.composeFixedChannel_apply,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.permutationFixedChannel_apply,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.isSLD_physical_reindex,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.sldInformation_physical_reindex,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.repeatedPhysicalInformation,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.repeatedPhysicalMatrix_hasDerivAt,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.spinGaussianAdaptive_information_le_box,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.spinGaussianSingleInterrogation_information_le_box,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.spinGaussian_fullGauge_infimum_eq_box,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.weightedPair_recoveryPairRate,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.recoveredCoherence_hasDerivAt_zero,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.scalar_recovery_power_limit,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.recoveredCoherence_power_limit,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.recoveredCoherence_derivative_power_limit,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.taggedRecoveryKraus_tracePreserving,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.taggedRecoveryControl_apply,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.decodedTagMatrix_diag,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.recoveryCodeReflection_unitary,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.reflectionRecovery_decoded_offdiag,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.reflectionLogicalStep_diag,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.reflectionRecoveryControl_apply_encoded,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.reflectionLogicalStep_iterate_offdiag,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.reflectionRecoveryControl_iterate_encoded,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.sum_spinProductWeight,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.spinProductProbe_norm,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.spinProductProbe_projectedSignal,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.spinProductProbe_projectedJump,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.fullDiagonalGauge_dominates_reduced,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.reducedDiagonalGauge_realized,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.diagonalGauge_infimum_eq,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.variational_sandwich,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.threePauli_zero_iff_annihilates,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.lambdaBox_zero_iff_in_column_sum,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.localized_block_scalar,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.variational_constant_row_sum,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.staggered_corollary_matrices,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.sld_information_le_of_pointwise_limit,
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
