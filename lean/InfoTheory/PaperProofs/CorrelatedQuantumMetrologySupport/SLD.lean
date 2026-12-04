import InfoTheory.Core.Quantum
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.NoncommRing

/-! Finite-dimensional symmetric logarithmic derivatives and the SLD quadratic form.
The definition in the manuscript uses the density matrix and its first derivative at
one parameter value. The algebra below therefore takes these two matrices as inputs. -/

open scoped Matrix ComplexOrder Kronecker

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The anticommutator equation defining the SLD in Braunstein and Caves,
Phys. Rev. Lett. 72 (1994), pp. 3441–3442, equations (15) and (22).
The equation makes sense without assuming nonsingularity. -/
def IsSLD (ρ A L : Matrix ι ι ℂ) : Prop :=
  L.IsHermitian ∧ A = (1 / 2 : ℂ) • (ρ * L + L * ρ)

/-- The real trace form used in the definition of quantum Fisher information. -/
noncomputable def sldInformation (ρ L : Matrix ι ι ℂ) : ℝ :=
  (ρ * (L * L)).trace.re

/-- The real variational objective associated with the SLD equation. -/
noncomputable def sldObjective (ρ A X : Matrix ι ι ℂ) : ℝ :=
  2 * (A * X).trace.re - sldInformation ρ X

private theorem traceRe_square_nonneg {ρ X : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) (hX : X.IsHermitian) : 0 ≤ sldInformation ρ X := by
  have h := (hρ.conjTranspose_mul_mul_same X).trace_nonneg
  rw [hX.eq, Matrix.mul_assoc X ρ X, Matrix.trace_mul_comm X (ρ * X), Matrix.mul_assoc] at h
  exact (Complex.le_def.mp h).1

/-- Every SLD yields the same optimum. The exact remainder is the nonnegative
quadratic form evaluated at the difference between the test and the SLD. -/
theorem sld_objective_gap {ρ A L X : Matrix ι ι ℂ} (hL : IsSLD ρ A L) :
    sldInformation ρ L - sldObjective ρ A X = sldInformation ρ (X - L) := by
  unfold sldInformation sldObjective
  rw [hL.2, Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add]
  have hcycle : (L * ρ * X).trace = (ρ * (X * L)).trace := by
    rw [Matrix.mul_assoc L ρ X, Matrix.trace_mul_comm L (ρ * X), Matrix.mul_assoc]
  rw [hcycle]
  have hexpand : ρ * ((X - L) * (X - L)) =
      (ρ * (X * X) - ρ * (X * L)) - ρ * (L * X) + ρ * (L * L) := by
    noncomm_ring
  rw [hexpand]
  have hh : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [hh]
  simp only [sldInformation, Matrix.trace_add, Matrix.trace_sub, Matrix.mul_assoc,
    smul_eq_mul, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  ring

/-- The SLD trace is attained as the maximum over all Hermitian tests. -/
theorem sld_variational {ρ A L : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hL : IsSLD ρ A L) :
    IsGreatest {v : ℝ | ∃ X : Matrix ι ι ℂ, X.IsHermitian ∧ v = sldObjective ρ A X}
      (sldInformation ρ L) := by
  refine ⟨⟨L, hL.1, ?_⟩, ?_⟩
  · simpa [sldInformation] using sub_eq_zero.mp (by
      simpa [sldInformation] using sld_objective_gap (X := L) hL)
  · rintro v ⟨X, hX, rfl⟩
    have h := traceRe_square_nonneg hρ (hX.sub hL.1)
    rw [← sld_objective_gap hL] at h
    exact sub_nonneg.mp h

/-- SLD representatives yield the same QFI even at singular states. -/
theorem sld_information_unique {ρ A L M : Matrix ι ι ℂ} (hρ : ρ.PosSemidef)
    (hL : IsSLD ρ A L) (hM : IsSLD ρ A M) :
    sldInformation ρ L = sldInformation ρ M :=
  (sld_variational hρ hL).unique (sld_variational hρ hM)


private theorem sld_objective_mix (ρ σ A B X : Matrix ι ι ℂ) (a b : ℝ) :
    sldObjective ((a : ℂ) • ρ + (b : ℂ) • σ)
      ((a : ℂ) • A + (b : ℂ) • B) X =
      a * sldObjective ρ A X + b * sldObjective σ B X := by
  simp only [sldObjective, sldInformation, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, zero_mul, sub_zero]
  ring

/-- QFI is jointly convex in the state and its tangent under a mixture with constant
nonnegative weights. Each Hermitian SLD may be any representative. -/
theorem sld_information_convex {ρ σ A B L M N : Matrix ι ι ℂ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hL : IsSLD ρ A L) (hM : IsSLD σ B M)
    (hN : IsSLD ((a : ℂ) • ρ + (b : ℂ) • σ) ((a : ℂ) • A + (b : ℂ) • B) N) :
    sldInformation ((a : ℂ) • ρ + (b : ℂ) • σ) N ≤
      a * sldInformation ρ L + b * sldInformation σ M := by
  have hn := sld_objective_gap (X := N) hN
  simp only [sub_self, Matrix.zero_mul, Matrix.mul_zero, Matrix.trace_zero,
    Complex.zero_re, sldInformation] at hn
  change sldInformation _ N - sldObjective _ _ N = 0 at hn
  rw [sub_eq_zero.mp hn, sld_objective_mix]
  exact add_le_add
    (mul_le_mul_of_nonneg_left ((sld_variational hρ hL).2 ⟨N, hN.1, rfl⟩) ha)
    (mul_le_mul_of_nonneg_left ((sld_variational hσ hM).2 ⟨N, hN.1, rfl⟩) hb)

/-- Evaluation of the variational objective on a real-scaled observable. -/
theorem sld_objective_scale (ρ A X : Matrix ι ι ℂ) (c : ℝ) :
    sldObjective ρ A ((c : ℂ) • X) =
      2 * c * (A * X).trace.re - c ^ 2 * sldInformation ρ X := by
  simp only [sldObjective, sldInformation, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul,
    sub_zero]
  ring

/-- Error propagation: if the Hermitian observable is centered and has positive
variance, its squared linear response divided by its variance is at most QFI.
Centering does not affect the response for a trace-zero tangent. -/
theorem sld_error_propagation_centered {ρ A L O : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) (hL : IsSLD ρ A L) (hO : O.IsHermitian)
    (hvar : 0 < sldInformation ρ O) :
    (A * O).trace.re ^ 2 / sldInformation ρ O ≤ sldInformation ρ L := by
  let c := (A * O).trace.re / sldInformation ρ O
  have hHerm : (((c : ℂ) • O)).IsHermitian := by
    change (((c : ℂ) • O))ᴴ = (c : ℂ) • O
    simp [Matrix.conjTranspose_smul, hO.eq]
  have h := (sld_variational hρ hL).2 ⟨(c : ℂ) • O, hHerm, rfl⟩
  rw [sld_objective_scale] at h
  have heq : 2 * c * (A * O).trace.re - c ^ 2 * sldInformation ρ O =
      (A * O).trace.re ^ 2 / sldInformation ρ O := by
    dsimp [c]
    field_simp
    <;> ring
  rwa [← heq]


/-- The manuscript's error-propagation inequality for every Hermitian observable
of positive variance, with the tangent's zero trace from normalization. -/
theorem sld_error_propagation {n : ℕ} (ρ : InfoTheory.DensityMatrix n)
    {A L O : Matrix (Fin n) (Fin n) ℂ} (hA : A.trace = 0)
    (hL : IsSLD ρ.mat A L) (hO : O.IsHermitian)
    (hvar : 0 < sldInformation ρ.mat O - (ρ.mat * O).trace.re ^ 2) :
    (A * O).trace.re ^ 2 / (sldInformation ρ.mat O - (ρ.mat * O).trace.re ^ 2) ≤
      sldInformation ρ.mat L := by
  let c := (ρ.mat * O).trace.re
  let X := O - (c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)
  have hX : X.IsHermitian := by
    change (O - (c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ = X
    simp [X, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hO.eq]
  have hresponse : (A * X).trace.re = (A * O).trace.re := by
    simp [X, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, hA]
  have hvar' : sldInformation ρ.mat X = sldInformation ρ.mat O - c ^ 2 := by
    simp only [sldInformation, X, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re,
      smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul,
      sub_zero, ρ.trace_one, Complex.one_re]
    dsimp [c]
    ring
  have h := sld_error_propagation_centered ρ.posSemidef hL hX (hvar'.symm ▸ hvar)
  rwa [hresponse, hvar'] at h

end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
