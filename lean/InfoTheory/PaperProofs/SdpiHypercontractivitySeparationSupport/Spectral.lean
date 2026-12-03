import InfoTheory.PaperProofs.SdpiHypercontractivitySeparationSupport.Circulant
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.Notation

open InfoTheory NormedSpace
open scoped ENNReal

namespace InfoTheory.PaperProofs.SdpiHypercontractivitySeparation

noncomputable section

/-- The channel matrix with row index equal to input and column index equal to output. -/
def circMatrix : Matrix (Fin 4) (Fin 4) ℝ := Wcirc.trans

/-- Columns are the four eigenvectors printed in the paper. -/
def circBasis : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 1, 0, 1; 1, 0, 1, -1; 1, -1, 0, 1; 1, 0, -1, -1]

private def circBasisInv : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1/4, 1/4, 1/4, 1/4; 1/2, 0, -1/2, 0; 0, 1/2, 0, -1/2; 1/4, -1/4, 1/4, -1/4]

/-- The four printed eigenvectors form a basis. -/
def circEigenbasis : (Matrix (Fin 4) (Fin 4) ℝ)ˣ where
  val := circBasis
  inv := circBasisInv
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [circBasis, circBasisInv, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [circBasis, circBasisInv, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]

/-- Theorem 1(1), exact spectrum with multiplicity. -/
theorem circulant_diagonalization :
    circMatrix = (↑circEigenbasis : Matrix (Fin 4) (Fin 4) ℝ) *
      Matrix.diagonal (![1, 1/4, 1/4, 1/7] : Fin 4 → ℝ) * (↑(circEigenbasis⁻¹) : Matrix (Fin 4) (Fin 4) ℝ) := by
  change circMatrix =
    circBasis * Matrix.diagonal (![1, 1/4, 1/4, 1/7] : Fin 4 → ℝ) * circBasisInv
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [circMatrix, Wcirc, circBasis, circBasisInv, Matrix.mul_apply,
      Fin.sum_univ_four, Matrix.diagonal, Matrix.vecHead, Matrix.vecTail]

/-- The reversible generator in Theorem 1(1), with the diagonal set by conservation of mass. -/
def circGenerator : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
  if i = j then -(2 * Real.log 4 + Real.log 7) / 4
  else if i + 2 = j then (2 * Real.log 4 - Real.log 7) / 4
  else Real.log 7 / 4

private lemma log_antipodal : 2 * Real.log 4 - Real.log 7 = Real.log (16 / 7) := by
  rw [Real.log_div (by norm_num) (by norm_num)]
  rw [show (16 : ℝ) = 4^2 by norm_num, Real.log_pow]
  norm_num

/-- Theorem 1(1), Markov embedding. A symmetric matrix with zero row sums and
positive off-diagonal entries is a reversible Markov generator at uniform input. -/
theorem circulant_embedding :
    circMatrix = NormedSpace.exp circGenerator ∧
      (∀ i, ∑ j, circGenerator i j = 0) ∧
      (∀ i j, i ≠ j → 0 < circGenerator i j) ∧
      (∀ i j, circGenerator i j = circGenerator j i) := by
  let d : Fin 4 → ℝ := ![0, -Real.log 4, -Real.log 4, -Real.log 7]
  have hG : circGenerator =
      (↑circEigenbasis : Matrix (Fin 4) (Fin 4) ℝ) * Matrix.diagonal d * (↑(circEigenbasis⁻¹) : Matrix (Fin 4) (Fin 4) ℝ) := by
    change circGenerator = circBasis * Matrix.diagonal d * circBasisInv
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [circGenerator, d, circBasis, circBasisInv, Matrix.mul_apply,
        Fin.sum_univ_four, Matrix.diagonal, Matrix.vecHead, Matrix.vecTail] <;> ring
  have hd : NormedSpace.exp d = (![1, 1/4, 1/4, 1/7] : Fin 4 → ℝ) := by
    rw [Pi.exp_def, ← Real.exp_eq_exp_ℝ]
    funext i
    fin_cases i <;> norm_num [d, Real.exp_neg, Real.exp_log]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hG, Matrix.exp_units_conj, Matrix.exp_diagonal, hd]
    exact circulant_diagonalization
  · intro i
    fin_cases i <;> rw [Fin.sum_univ_four] <;> norm_num [circGenerator] <;> ring
  · intro i j hij
    simp only [circGenerator, if_neg hij]
    split_ifs
    · rw [log_antipodal]
      exact div_pos (Real.log_pos (by norm_num)) (by norm_num)
    · exact div_pos (Real.log_pos (by norm_num)) (by norm_num)
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [circGenerator]

private def evenInput : ProbDist (Fin 4) where
  pmf := ![1/2, 0, 1/2, 0]
  nonneg := by intro i; fin_cases i <;> norm_num
  sum_one := by rw [Fin.sum_univ_four]; norm_num

private def pointZero : ProbDist (Fin 4) where
  pmf := ![1, 0, 0, 0]
  nonneg := by intro i; fin_cases i <;> norm_num
  sum_one := by rw [Fin.sum_univ_four]; norm_num

/-- Theorem 1(2), the exact chi-square witness on the even-parity face. The
reference law is the uniform law on {0,2}, and the test law is the endpoint 0. -/
theorem even_face_chi_square_witness :
    ∃ P Q : ProbDist (Fin 4), AbsCont P Q ∧
      chiSqDivergence P Q = 1 ∧
      chiSqDivergence (Wcirc.joint P).snd (Wcirc.joint Q).snd = 7 / 64 := by
  refine ⟨pointZero, evenInput, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [evenInput, pointZero]
  · norm_num [chiSqDivergence, Fin.sum_univ_four, evenInput, pointZero]
  · norm_num [chiSqDivergence, ProbDist.snd, DMC.joint, Fin.sum_univ_four,
      evenInput, pointZero, Wcirc]


/-- The channel-level chi-square coefficient, allowing every reference input,
including boundary inputs. The extended-real supremum retains the usual
order on nonnegative ratios. -/
def channelChiSq {X Y : Type*} [Fintype X] [Fintype Y] (W : DMC X Y) : ℝ≥0∞ :=
  sSup {v : ℝ≥0∞ | ∃ P Q : ProbDist X, AbsCont P Q ∧ 0 < chiSqDivergence P Q ∧
    v = ENNReal.ofReal (chiSqDivergence (W.joint P).snd (W.joint Q).snd / chiSqDivergence P Q)}

/-- Theorem 1(2), the channel-level lower bound. -/
theorem circulant_channel_chiSq_lower :
    ENNReal.ofReal (7 / 64) ≤ channelChiSq Wcirc := by
  obtain ⟨P, Q, hPQ, hIn, hOut⟩ := even_face_chi_square_witness
  refine le_sSup ⟨P, Q, hPQ, ?_, ?_⟩
  · rw [hIn]
    exact zero_lt_one
  · rw [hIn, hOut, div_one]


end

end InfoTheory.PaperProofs.SdpiHypercontractivitySeparation
