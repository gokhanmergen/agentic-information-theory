import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SLD
import Mathlib.LinearAlgebra.Matrix.Notation

open scoped Matrix ComplexOrder

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

/-- Qubit density-matrix expression of a Ramsey readout with complex visibility `z`. -/
noncomputable def ramseyState (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1 / 2, z / 2; (star z) / 2, 1 / 2]

/-- The tangent when the coherence rotates with real angular velocity `ν`. -/
noncomputable def ramseyTangent (z : ℂ) (ν : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, Complex.I * (ν : ℂ) * z / 2; star (Complex.I * (ν : ℂ) * z) / 2, 0]

private noncomputable def ramseySLD (z : ℂ) (ν : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, Complex.I * (ν : ℂ) * z; star (Complex.I * (ν : ℂ) * z), 0]

set_option maxHeartbeats 950000 in
/-- For rotating coherence at constant visibility the SLD information is the square
of the angular velocity times the squared visibility. In the dephasing application,
the visibility is the real decay factor and the angular velocity is the signal phase
separation times interrogation time. The formula includes zero and unit visibility. -/
theorem ramsey_sld_information (z : ℂ) (ν : ℝ) :
    ∃ L, IsSLD (ramseyState z) (ramseyTangent z ν) L ∧
      sldInformation (ramseyState z) L = ν ^ 2 * Complex.normSq z := by
  let L := ramseySLD z ν
  refine ⟨L, ⟨?_, ?_⟩, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L, ramseySLD, Matrix.conjTranspose_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [L, ramseySLD, ramseyState, ramseyTangent, Matrix.mul_apply,
        Fin.sum_univ_two, Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.div_re,
        Complex.div_im, Complex.normSq_apply] <;> ring
  · simp [L, sldInformation, Matrix.trace, Matrix.diag, ramseySLD, ramseyState,
      Matrix.mul_apply, Fin.sum_univ_two, Complex.star_def, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply]
    ring

end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
