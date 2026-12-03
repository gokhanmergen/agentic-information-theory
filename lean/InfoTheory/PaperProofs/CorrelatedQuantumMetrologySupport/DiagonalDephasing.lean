import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Matrix
open scoped BigOperators

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {S K : Type*} [Fintype K]

/-- The generator multiplier on a matrix unit for the commuting
Hamiltonian and Hermitian diagonal noise jumps in Theorem 1. -/
def diagonalDephasingGenerator (h : S → ℝ) (J : K → S → ℝ)
    (ω : ℝ) (s s' : S) : ℂ :=
  -Complex.I*(ω : ℂ)*((h s-h s' : ℝ) : ℂ) -
    (1/2 : ℂ)*((∑ k, (J k s-J k s')^2 : ℝ) : ℂ)

/-- The matrix Lindblad generator for a real diagonal Hamiltonian and
Hermitian diagonal jumps. -/
def diagonalLindblad [Fintype S] [DecidableEq S] (h : S → ℝ) (J : K → S → ℝ)
    (ω : ℝ) (ρ : Matrix S S ℂ) : Matrix S S ℂ :=
  let H := diagonal fun s => (h s : ℂ)
  (-Complex.I*(ω : ℂ)) • (H*ρ-ρ*H) +
    ∑ k, let L := diagonal fun s => (J k s : ℂ)
         L*ρ*L - (1/2 : ℂ) • ((L*L)*ρ+ρ*(L*L))

theorem diagonalLindblad_apply [Fintype S] [DecidableEq S] (h : S → ℝ) (J : K → S → ℝ)
    (ω : ℝ) (ρ : Matrix S S ℂ) (i j : S) :
    diagonalLindblad h J ω ρ i j = diagonalDephasingGenerator h J ω i j * ρ i j := by
  simp only [diagonalLindblad, diagonalDephasingGenerator, Matrix.add_apply,
    Matrix.smul_apply, Matrix.sub_apply, Matrix.sum_apply, diagonal_mul_diagonal,
    diagonal_mul, mul_diagonal, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_sum,
    Complex.ofReal_pow]
  rw [sub_mul, Finset.mul_sum, Finset.sum_mul]
  have hnoise :
      (∑ k, ((J k i : ℂ)*ρ i j*(J k j : ℂ) -
        1/2*((J k i : ℂ)*(J k i : ℂ)*ρ i j + ρ i j*((J k j : ℂ)*(J k j : ℂ))))) =
      -(∑ k, 1/2*((J k i : ℂ)-(J k j : ℂ))^2*ρ i j) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hnoise]
  ring

/-- Exact diagonal dephasing step on all matrix entries. -/
def diagonalDephasingStep (h : S → ℝ) (J : K → S → ℝ)
    (ω t : ℝ) (ρ : Matrix S S ℂ) : Matrix S S ℂ :=
  fun s s' => Complex.exp ((t : ℂ)*diagonalDephasingGenerator h J ω s s') * ρ s s'

theorem diagonalDephasingStep_zero (h : S → ℝ) (J : K → S → ℝ)
    (ω : ℝ) (ρ : Matrix S S ℂ) :
    diagonalDephasingStep h J ω 0 ρ = ρ := by
  ext i j
  simp [diagonalDephasingStep]

theorem diagonalDephasingStep_add (h : S → ℝ) (J : K → S → ℝ)
    (ω t u : ℝ) (ρ : Matrix S S ℂ) :
    diagonalDephasingStep h J ω (t+u) ρ =
      diagonalDephasingStep h J ω t (diagonalDephasingStep h J ω u ρ) := by
  ext i j
  simp only [diagonalDephasingStep, Complex.ofReal_add, add_mul, Complex.exp_add, mul_assoc]

/-- Differentiation of the exact step gives the matrix Lindblad equation
at every time. -/
theorem diagonalDephasingStep_hasDerivAt [Fintype S] [DecidableEq S]
    (h : S → ℝ) (J : K → S → ℝ) (ω t : ℝ) (ρ : Matrix S S ℂ) (i j : S) :
    HasDerivAt (fun u : ℝ => diagonalDephasingStep h J ω u ρ i j)
      (diagonalLindblad h J ω (diagonalDephasingStep h J ω t ρ) i j) t := by
  let a := diagonalDephasingGenerator h J ω i j
  have hlin : HasDerivAt (fun z : ℂ => z*a) a (t : ℂ) := by
    simpa using (hasDerivAt_id (t : ℂ)).mul_const a
  have hh := (((Complex.hasDerivAt_exp ((t : ℂ)*a)).comp (t : ℂ) hlin).mul_const
    (ρ i j)).comp_ofReal
  rw [diagonalLindblad_apply]
  unfold diagonalDephasingStep
  convert hh using 1
  dsimp [a]
  ring

/-- The commuting channel has no time-discretization error at any
positive number of equal uncontrolled steps. -/
theorem diagonalDephasingStep_equal_subdivision (h : S → ℝ) (J : K → S → ℝ)
    (ω t : ℝ) (n : ℕ) (hn : 0 < n) (ρ : Matrix S S ℂ) :
    (diagonalDephasingStep h J ω (t/n))^[n] ρ = diagonalDephasingStep h J ω t ρ := by
  have hiter (k : ℕ) : (diagonalDephasingStep h J ω (t/n))^[k] ρ =
      diagonalDephasingStep h J ω ((k : ℝ)*(t/n)) ρ := by
    induction k with
    | zero => simp [diagonalDephasingStep_zero]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Nat.cast_succ,
        show ((k : ℝ)+1)*(t/n) = t/n + (k : ℝ)*(t/n) by ring,
        diagonalDephasingStep_add]
  rw [hiter]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [show (n : ℝ)*(t/n) = t by field_simp]

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
