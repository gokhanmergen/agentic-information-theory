import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.LindbladEulerGaugeGram
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.PauliLogicalRamsey

/-! The infinitesimal gauge is induced by an actual unitary rotation of
a normalized finite Kraus family. The physical channel stays the same
at every parameter. -/

open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {S K E : Type*} [Fintype S] [DecidableEq S] [Fintype K] [Fintype E] [DecidableEq E]

private def rotateKraus (U : Matrix E E ℂ) (A : E → Matrix S S ℂ) (j : E) : Matrix S S ℂ :=
  ∑ k, U j k • A k

private theorem unitary_column_sum (U : Matrix E E ℂ) (hU : Uᴴ*U=1) (k l : E) :
    (∑ j, star (U j k)*U j l) = if k=l then 1 else 0 := by
  have h := congrArg (fun X : Matrix E E ℂ => X k l) hU
  simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply] using h

private theorem rotateKraus_complete (U : Matrix E E ℂ) (hU : Uᴴ*U=1)
    (A : E → Matrix S S ℂ) :
    (∑ j, (rotateKraus U A j)ᴴ * rotateKraus U A j) = ∑ j, (A j)ᴴ*A j := by
  simp only [rotateKraus,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,Matrix.sum_mul,
    Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  have h (l : E) : (∑ j, U j k * star (U j l)) = if l=k then 1 else 0 := by
    convert unitary_column_sum U hU l k using 1
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
  simp only [← Finset.sum_smul]
  simp only [h,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,if_true]

private theorem rotateKraus_apply (U : Matrix E E ℂ) (hU : Uᴴ*U=1)
    (A : E → Matrix S S ℂ) (x : Matrix S S ℂ) :
    (∑ j, rotateKraus U A j*x*(rotateKraus U A j)ᴴ) = ∑ j, A j*x*(A j)ᴴ := by
  simp only [rotateKraus,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,Matrix.sum_mul,
    Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  have h (l : E) : (∑ j, star (U j k) * U j l) = if k=l then 1 else 0 :=
    unitary_column_sum U hU k l
  simp only [← Finset.sum_smul]
  simp only [h,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,if_true]

/-- The actual gauge unitary is the identity at the operating
frequency. -/
def eulerGaugeUnitary (G : Matrix E E ℂ) (ω w : ℝ) : Matrix E E ℂ :=
  NormedSpace.exp ((w-ω) • (Complex.I • G))

@[simp] theorem eulerGaugeUnitary_self (G : Matrix E E ℂ) (ω : ℝ) : eulerGaugeUnitary G ω ω = 1 := by
  simp [eulerGaugeUnitary]

/-- The unitary implementing the frequency-dependent Euler gauge. -/
theorem eulerGaugeUnitary_unitary (G : Matrix E E ℂ) (hG : G.IsHermitian) (ω w : ℝ) :
    (eulerGaugeUnitary G ω w)ᴴ * eulerGaugeUnitary G ω w=1 := by
  have h : eulerGaugeUnitary G ω w = lindbladStepSignalUnitary G (ω-w) 1 := by
    unfold eulerGaugeUnitary lindbladStepSignalUnitary
    congr 1
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ),RCLike.ofReal_eq_complex_ofReal,smul_smul]
    congr 1
    push_cast
    ring
  rw [h]
  exact lindbladStepSignalUnitary_unitary G hG _ _

/-- The actual derivative of the environment gauge at the operating
frequency has exactly the prescribed Hermitian generator. -/
theorem eulerGaugeUnitary_hasDerivAt (G : Matrix E E ℂ) (ω : ℝ) :
    HasDerivAt (eulerGaugeUnitary G ω) (Complex.I • G) ω := by
  have h := hasDerivAt_exp_smul_const (Complex.I • G) (ω-ω)
  have hD : NormedSpace.exp ((ω-ω) • (Complex.I • G)) * (Complex.I • G) = Complex.I • G := by simp
  exact (h.congr_deriv hD).comp_sub_const ω ω

/-- A frequency family of normalized Kraus operators for the physical
Euler step, in the chosen infinitesimal gauge. -/
def lindbladEulerGaugedKraus (H : Matrix S S ℂ) (J : K → Matrix S S ℂ)
    (h₀ : ℝ) (a : K → ℂ) (η : Matrix K K ℂ) (ω δ w : ℝ) : Option K → Matrix S S ℂ :=
  open Classical in
  rotateKraus (eulerGaugeUnitary (lindbladEulerGaugeMatrix h₀ a η δ) ω w)
    (lindbladEulerKraus H J w δ)

@[simp] theorem lindbladEulerGaugedKraus_self (H : Matrix S S ℂ) (J : K → Matrix S S ℂ)
    (h₀ : ℝ) (a : K → ℂ) (η : Matrix K K ℂ) (ω δ : ℝ) (k : Option K) :
    lindbladEulerGaugedKraus H J h₀ a η ω δ ω k = lindbladEulerKraus H J ω δ k := by
  classical
  simp [lindbladEulerGaugedKraus,rotateKraus,Matrix.one_apply,ite_smul]

/-- The gauged Kraus operators still sum to an exact trace-preserving
identity for every frequency. -/
theorem lindbladEulerGaugedKraus_complete (H : Matrix S S ℂ) (hH : H.IsHermitian)
    (J : K → Matrix S S ℂ) (h₀ : ℝ) (a : K → ℂ) (η : Matrix K K ℂ) (hη : η.IsHermitian)
    (ω δ w : ℝ) (hδ : 0 ≤ δ) :
    let A := lindbladEulerGaugedKraus H J h₀ a η ω δ w
    (∑ j, (A j)ᴴ*A j)=1 := by
  classical
  dsimp only [lindbladEulerGaugedKraus]
  rw [rotateKraus_complete _ (eulerGaugeUnitary_unitary _ (lindbladEulerGaugeMatrix_isHermitian h₀ a η hη δ) _ _)]
  exact lindbladEulerKraus_complete H hH J w δ hδ

/-- A change of Kraus gauge leaves the physical Euler channel
exactly unchanged at every frequency. -/
theorem lindbladEulerGaugedKraus_apply (H : Matrix S S ℂ) (J : K → Matrix S S ℂ)
    (h₀ : ℝ) (a : K → ℂ) (η : Matrix K K ℂ) (hη : η.IsHermitian)
    (ω δ w : ℝ) (hδ : 0 ≤ δ) (x : Matrix S S ℂ) :
    let A := lindbladEulerGaugedKraus H J h₀ a η ω δ w
    (∑ j, A j*x*(A j)ᴴ) = lindbladEulerStep H J w δ x := by
  classical
  dsimp only [lindbladEulerGaugedKraus]
  rw [rotateKraus_apply _ (eulerGaugeUnitary_unitary _ (lindbladEulerGaugeMatrix_isHermitian h₀ a η hη δ) _ _)]
  exact (lindbladEulerStep_apply_kraus H J w δ hδ x).symm

/-- The gauged derivative is the actual frequency derivative of the
unitarily rotated and exactly normalized physical Kraus family. -/
theorem lindbladEulerGaugedKraus_hasDerivAt (H : Matrix S S ℂ) (J : K → Matrix S S ℂ)
    (h₀ : ℝ) (a : K → ℂ) (η : Matrix K K ℂ) (ω δ : ℝ) (k : Option K) :
    HasDerivAt (fun w => lindbladEulerGaugedKraus H J h₀ a η ω δ w k)
      (lindbladEulerGaugedDerivative H J h₀ a η ω δ k) ω := by
  classical
  let G := lindbladEulerGaugeMatrix h₀ a η δ
  let U := eulerGaugeUnitary G ω
  let L := fun w => lindbladEulerKraus H J w δ
  let D (l : Option K) := L ω l * ((-Complex.I*(δ:ℂ)) • H)
  have hk (l : Option K) : HasDerivAt (fun w => U w k l • L w l)
      ((U ω k l) • D l + ((Complex.I • G) k l) • L ω l) ω := by
    have hU := (matrixEntryCLM k l).hasFDerivAt.comp_hasDerivAt ω (eulerGaugeUnitary_hasDerivAt G ω)
    exact hU.smul (lindbladEulerKraus_hasDerivAt_frequency H J ω δ l)
  have h := HasDerivAt.sum (u := Finset.univ) (fun l _ => hk l)
  have he : (∑ l, (U ω k l • D l + (Complex.I • G) k l • L ω l)) =
      lindbladEulerGaugedDerivative H J h₀ a η ω δ k := by
    simp only [Finset.sum_add_distrib,U,eulerGaugeUnitary_self,Matrix.one_apply,ite_smul,
      one_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,if_true,Matrix.smul_apply,smul_eq_mul,
      ← smul_smul,← Finset.smul_sum,lindbladEulerGaugedDerivative,L,G,D,add_comm]
  have hf : (∑ l, fun w => U w k l • L w l) =
      fun w => lindbladEulerGaugedKraus H J h₀ a η ω δ w k := by
    funext w
    simp only [Finset.sum_apply,lindbladEulerGaugedKraus,rotateKraus,U,L,G]
  rw [← hf]
  exact h.congr_deriv he

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
