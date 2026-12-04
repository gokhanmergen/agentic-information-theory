import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SLDMeasurement
import InfoTheory.Bridge.Quantum
import Mathlib.Analysis.Calculus.Deriv.Star

open InfoTheory Matrix
open scoped Matrix ComplexOrder BigOperators Topology

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

/-- The trace adjoint of the fixed finite Kraus channel. -/
def krausAdjoint {d e : ℕ} (N : QuantumChannel d e) (B : Matrix (Fin e) (Fin e) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ∑ a : Fin N.numKraus, (N.kraus a)ᴴ * B * N.kraus a

theorem krausAdjoint_posSemidef {d e : ℕ} (N : QuantumChannel d e)
    {B : Matrix (Fin e) (Fin e) ℂ} (hB : B.PosSemidef) :
    (krausAdjoint N B).PosSemidef := by
  unfold krausAdjoint
  exact Matrix.posSemidef_sum _ fun a _ => hB.conjTranspose_mul_mul_same (N.kraus a)

theorem krausAdjoint_trace_duality {d e : ℕ} (N : QuantumChannel d e)
    (A : Matrix (Fin d) (Fin d) ℂ) (B : Matrix (Fin e) (Fin e) ℂ) :
    ((N.applyMat A)*B).trace = (A*(krausAdjoint N B)).trace := by
  unfold QuantumChannel.applyMat krausAdjoint
  rw [Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (N.kraus a)]
  simp only [Matrix.mul_assoc]

/-- Pulling a finite POVM back through the channel preserves positivity and
the sum of effects. It preserves every outcome probability and tangent. -/
theorem finite_povm_kraus_pullback {d e : ℕ} {K : Type*} [Fintype K]
    (N : QuantumChannel d e) (P : K → Matrix (Fin e) (Fin e) ℂ)
    (hP : ∀ i, (P i).PosSemidef) (hsum : ∑ i, P i = 1) :
    (∀ i, (krausAdjoint N (P i)).PosSemidef) ∧
    (∑ i, krausAdjoint N (P i)) = 1 ∧
    ∀ (A : Matrix (Fin d) (Fin d) ℂ) i,
      ((N.applyMat A)*P i).trace = (A*krausAdjoint N (P i)).trace := by
  refine ⟨fun i => krausAdjoint_posSemidef N (hP i), ?_, fun A i => krausAdjoint_trace_duality N A (P i)⟩
  unfold krausAdjoint
  rw [Finset.sum_comm]
  calc
    _ = ∑ a : Fin N.numKraus, (N.kraus a)ᴴ * (∑ i, P i) * N.kraus a := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mul_sum, Matrix.sum_mul]
    _ = 1 := by
      rw [hsum]
      simpa only [Matrix.mul_one] using N.tracePreserving

theorem finite_measurement_information_kraus_pullback {d e : ℕ} {K : Type*} [Fintype K]
    (N : QuantumChannel d e) (P : K → Matrix (Fin e) (Fin e) ℂ)
    (ρ A : Matrix (Fin d) (Fin d) ℂ) :
    finiteMeasurementInformation (N.applyMat ρ) (N.applyMat A) P =
      finiteMeasurementInformation ρ A (fun i => krausAdjoint N (P i)) := by
  simp only [finiteMeasurementInformation, krausAdjoint_trace_duality]

/-- The measurement characterization gives SLD information data processing
for a fixed finite CPTP map on the state and its tangent. -/
theorem sld_information_le_of_kraus {d e : ℕ} (N : QuantumChannel d e)
    {ρ A L : Matrix (Fin d) (Fin d) ℂ} {M : Matrix (Fin e) (Fin e) ℂ}
    (hρ : ρ.PosSemidef) (hL : IsSLD ρ A L) (hM : IsSLD (N.applyMat ρ) (N.applyMat A) M) :
    sldInformation (N.applyMat ρ) M ≤ sldInformation ρ L := by
  obtain ⟨P,hP,hsum,hatt⟩ := exists_finite_measurement_information_eq_sld hM
  obtain ⟨hP',hsum',_⟩ := finite_povm_kraus_pullback N P hP hsum
  rw [← hatt, finite_measurement_information_kraus_pullback]
  exact finite_measurement_information_le_sld hρ hL _ hP' hsum'

/-- A fixed Kraus channel applies the same finite linear map to each
entrywise tangent of a density path. -/
theorem kraus_density_path_hasDerivAt {d e : ℕ} (N : QuantumChannel d e)
    (ρ : ℝ → DensityMatrix d) (t : ℝ) (A : Matrix (Fin d) (Fin d) ℂ)
    (hA : ∀ i j, HasDerivAt (fun s => (ρ s).mat i j) (A i j) t) (i j : Fin e) :
    HasDerivAt (fun s => (N.applyMat (ρ s).mat) i j) (N.applyMat A i j) t := by
  simp only [QuantumChannel.applyMat, Matrix.sum_apply, Matrix.mul_apply]
  apply HasDerivAt.fun_sum
  intro a _
  apply HasDerivAt.fun_sum
  intro l _
  apply HasDerivAt.mul_const
  apply HasDerivAt.fun_sum
  intro k _
  exact (hA k l).const_mul _

/-- A fixed Kraus channel maps the tangent of a two-sided differentiable
density path to the output tangent. SLDs exist on both sides, and their
information obeys data processing. -/
theorem sld_information_le_of_kraus_density_path {d e : ℕ} (N : QuantumChannel d e)
    (ρ : ℝ → DensityMatrix d) (t : ℝ) (A : Matrix (Fin d) (Fin d) ℂ)
    (hA : ∀ i j, HasDerivAt (fun s => (ρ s).mat i j) (A i j) t) :
    ∃ L M, IsSLD (ρ t).mat A L ∧
      IsSLD (N.applyMat (ρ t).mat) (N.applyMat A) M ∧
      sldInformation (N.applyMat (ρ t).mat) M ≤ sldInformation (ρ t).mat L := by
  let σ (s : ℝ) := InfoTheory.Bridge.applyDensity N (ρ s)
  have hσ : ∀ i j, HasDerivAt (fun s => (σ s).mat i j) (N.applyMat A i j) t :=
    kraus_density_path_hasDerivAt N ρ t A hA
  obtain ⟨L,hL⟩ := exists_sld_of_density_derivative ρ t hA
  obtain ⟨M,hM⟩ := exists_sld_of_density_derivative σ t hσ
  exact ⟨L,M,hL,hM,sld_information_le_of_kraus N (ρ t).posSemidef hL hM⟩

section PureState

variable {ι : Type*} [Fintype ι]

/-- Rank-one matrix |u⟩⟨v| in the computational basis. -/
def pureOuter (u v : ι → ℂ) : Matrix ι ι ℂ := Matrix.vecMulVec u (star v)

private theorem pureOuter_mul (u v w x : ι → ℂ) :
    pureOuter u v * pureOuter w x = (star v ⬝ᵥ w) • pureOuter u x := by
  unfold pureOuter
  rw [Matrix.vecMulVec_mul_vecMulVec]
  ext i j
  simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  ring

omit [Fintype ι] in
private theorem pureOuter_adjoint (u v : ι → ℂ) : (pureOuter u v)ᴴ = pureOuter v u := by
  ext i j
  simp [pureOuter, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, star_mul', mul_comm]

/-- Exact pure-state SLD formula for a normalized state vector and its tangent.
In Braunstein and Caves, Phys. Rev. Lett. 72(22), 1994, Eq. (4) and the
pure-state paragraph after Eq. (28), this is the squared norm of the
perpendicular derivative times four. Subtracting the squared overlap
implements the orthogonal projection in any phase convention. -/
theorem pure_state_sld_information (v w : ι → ℂ)
    (hv : star v ⬝ᵥ v = 1) (ht : (star v ⬝ᵥ w).re = 0) :
    let ρ := pureOuter v v
    let A := pureOuter w v + pureOuter v w
    let L := (2 : ℂ) • A
    IsSLD ρ A L ∧ sldInformation ρ L =
      4*((star w ⬝ᵥ w).re - Complex.normSq (star v ⬝ᵥ w)) := by
  dsimp only
  let ρ := pureOuter v v
  let T := pureOuter w v
  let S := pureOuter v w
  let A := T+S
  let g := star v ⬝ᵥ w
  let h := star w ⬝ᵥ v
  let n := star w ⬝ᵥ w
  have hh : h = star g := star_dotProduct _ _
  have hgh : g+h = 0 := by
    rw [hh, Complex.star_def]
    apply Complex.ext <;> simp [g, ht]
  have har : A*ρ = T+h • ρ := by
    dsimp only [A,ρ,T,S,h]
    simp only [Matrix.add_mul, pureOuter_mul, hv, one_smul]
  have hra : ρ*A = g • ρ+S := by
    dsimp only [A,ρ,T,S,g]
    simp only [Matrix.mul_add, pureOuter_mul, hv, one_smul]
  have haHerm : A.IsHermitian := by
    change (T+S)ᴴ = T+S
    simp only [Matrix.conjTranspose_add, T, S, pureOuter_adjoint, add_comm]
  have hanticom : ρ*A + A*ρ = A := by
    rw [hra,har]
    change (g • ρ+S) + (T+h • ρ) = T+S
    calc
      _ = (g+h) • ρ+(T+S) := by rw [add_smul]; abel
      _ = _ := by simp [hgh]
  have hSS : S*A = n • ρ+h • S := by
    dsimp only [S,A,T,ρ,n,h]
    simp only [Matrix.mul_add, pureOuter_mul]
  have hAA : (ρ*A)*A = (g^2+n) • ρ := by
    rw [hra, Matrix.add_mul, Matrix.smul_mul, hra, hSS,
      smul_add, smul_smul, ← pow_two]
    calc
      _ = (g^2+n) • ρ+(g+h) • S := by rw [add_smul, add_smul]; abel
      _ = _ := by simp [hgh]
  have htrace : ρ.trace = 1 := by
    simpa [ρ,pureOuter,Matrix.trace_vecMulVec,dotProduct_comm] using hv
  have hgsq : g*g = -(Complex.normSq g : ℂ) := by
    have hneg : star g = -g := by rw [← hh]; exact eq_neg_of_add_eq_zero_right hgh
    calc
      g*g = -(g*star g) := by rw [hneg, mul_neg, neg_neg]
      _ = _ := by rw [Complex.star_def, Complex.mul_conj]
  have hL : IsSLD ρ A ((2:ℂ) • A) := by
    refine ⟨?_,?_⟩
    · change (((2:ℂ) • A)ᴴ) = (2:ℂ) • A
      simp [Matrix.conjTranspose_smul, haHerm.eq]
    · rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, hanticom, smul_smul]
      norm_num
  have hprod : ρ * (((2:ℂ) • A) * ((2:ℂ) • A)) =
      (4:ℂ) • ((g^2+n) • ρ) := by
    rw [Matrix.smul_mul, Matrix.mul_smul A, smul_smul, Matrix.mul_smul ρ,
      ← Matrix.mul_assoc, hAA]
    norm_num
  refine ⟨hL,?_⟩
  change (ρ * (((2:ℂ) • A) * ((2:ℂ) • A))).trace.re =
    4*(n.re - Complex.normSq g)
  rw [hprod, Matrix.trace_smul, Matrix.trace_smul, htrace, pow_two, hgsq]
  simp [Complex.mul_re, Complex.add_re]
  ring

/-- The rank-one density derivative and pure-state QFI for an entrywise
differentiable state vector normalized in a neighborhood of the operating
point. The phase need not be fixed. -/
theorem pure_state_path_sld_information (ψ : ℝ → ι → ℂ) (t : ℝ) (w : ι → ℂ)
    (hψ : ∀ i, HasDerivAt (fun s => ψ s i) (w i) t)
    (hn : ∀ᶠ s in 𝓝 t, star (ψ s) ⬝ᵥ ψ s = 1) :
    let ρ := pureOuter (ψ t) (ψ t)
    let A := pureOuter w (ψ t) + pureOuter (ψ t) w
    let L := (2 : ℂ) • A
    (∀ i j, HasDerivAt (fun s => pureOuter (ψ s) (ψ s) i j) (A i j) t) ∧
      IsSLD ρ A L ∧
      sldInformation ρ L = 4*((star w ⬝ᵥ w).re - Complex.normSq (star (ψ t) ⬝ᵥ w)) := by
  dsimp only
  have hnorm : HasDerivAt (fun s => star (ψ s) ⬝ᵥ ψ s)
      (star w ⬝ᵥ ψ t + star (ψ t) ⬝ᵥ w) t := by
    simp only [dotProduct, Pi.star_apply, ← Finset.sum_add_distrib]
    exact HasDerivAt.fun_sum fun i _ => (hψ i).star.fun_mul (hψ i)
  have hconst : HasDerivAt (fun _ : ℝ => (1:ℂ)) 0 t := hasDerivAt_const t 1
  have hz := hnorm.unique (hconst.congr_of_eventuallyEq hn)
  have hr := congrArg Complex.re hz
  have hconj : star w ⬝ᵥ ψ t = star (star (ψ t) ⬝ᵥ w) := star_dotProduct _ _
  have ht : (star (ψ t) ⬝ᵥ w).re = 0 := by
    rw [hconj] at hr
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re] at hr
    linarith
  refine ⟨fun i j => ?_, pure_state_sld_information (ψ t) w hn.self_of_nhds ht⟩
  simpa only [pureOuter, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.add_apply] using
    (hψ i).fun_mul (hψ j).star

end PureState

end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
