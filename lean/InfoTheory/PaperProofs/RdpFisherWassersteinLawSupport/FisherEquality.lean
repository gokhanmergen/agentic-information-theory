import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith

open MeasureTheory
open scoped BigOperators ENNReal

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]

noncomputable def precisionApply (A : Matrix ι ι ℝ) (x : Ω → ι → ℝ)
    (i : ι) (ω : Ω) : ℝ := ∑ j, A i j * x ω j

private theorem precisionApply_memLp (μ : Measure Ω) (A : Matrix ι ι ℝ)
    (x : Ω → ι → ℝ) (hx : ∀ i, MemLp (fun ω => x ω i) 2 μ) (i : ι) :
    MemLp (precisionApply A x i) 2 μ := by
  apply memLp_finsetSum Finset.univ (f := fun j ω => A i j * x ω j)
  intro j hj
  exact (hx j).const_smul (A i j)

private theorem integral_mul_precisionApply (μ : Measure Ω) (A : Matrix ι ι ℝ)
    (x : Ω → ι → ℝ) (hx : ∀ i, MemLp (fun ω => x ω i) 2 μ)
    (f : Ω → ℝ) (hf : MemLp f 2 μ) (i : ι) :
    (∫ ω, f ω * precisionApply A x i ω ∂μ) =
      ∑ j, A i j * (∫ ω, f ω * x ω j ∂μ) := by
  have h : (fun ω => f ω * precisionApply A x i ω) =
      fun ω => ∑ j, A i j * (f ω * x ω j) := by
    funext ω
    rw [precisionApply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [h, integral_finsetSum Finset.univ (f := fun j ω => A i j * (f ω * x ω j))
    (fun j _ => (hf.integrable_mul (hx j)).const_mul _)]
  simp_rw [integral_const_mul]

/-- The integrated square in the proof of Corollary 1, with both signs and the
precision trace fixed by the covariance and the score's mixed integration-by-parts
moments. The second conclusion is exactly the almost-sure linear-score equality
condition. The assumptions specify the actual second and mixed moments. -/
theorem fisher_trace_square (μ : Measure Ω) (A C : Matrix ι ι ℝ)
    (x s : Ω → ι → ℝ)
    (hx : ∀ i, MemLp (fun ω => x ω i) 2 μ)
    (hs : ∀ i, MemLp (fun ω => s ω i) 2 μ)
    (hcov : ∀ i j, (∫ ω, x ω i * x ω j ∂μ) = C i j)
    (hAC : A * C = 1)
    (hmix : ∀ i j, (∫ ω, s ω i * x ω j ∂μ) = -(1 : Matrix ι ι ℝ) i j) :
    (∑ i, ∫ ω, (s ω i + precisionApply A x i ω) ^ 2 ∂μ) =
        (∑ i, ∫ ω, s ω i ^ 2 ∂μ) - A.trace ∧
    A.trace ≤ (∑ i, ∫ ω, s ω i ^ 2 ∂μ) ∧
    (A.trace = (∑ i, ∫ ω, s ω i ^ 2 ∂μ) ↔
      ∀ᵐ ω ∂μ, ∀ i, s ω i = -precisionApply A x i ω) := by
  let z := precisionApply A x
  have hz : ∀ i, MemLp (z i) 2 μ := precisionApply_memLp μ A x hx
  have hzx (i j : ι) : (∫ ω, z i ω * x ω j ∂μ) = (1 : Matrix ι ι ℝ) i j := by
    simp_rw [mul_comm (z i _)]
    rw [integral_mul_precisionApply μ A x hx _ (hx j)]
    simp_rw [mul_comm (x _ j), hcov]
    have he := congrArg (fun M : Matrix ι ι ℝ => M i j) hAC
    simpa [Matrix.mul_apply] using he
  have hzz (i : ι) : (∫ ω, z i ω ^ 2 ∂μ) = A i i := by
    simp_rw [pow_two]
    rw [integral_mul_precisionApply μ A x hx _ (hz i)]
    simp [hzx, Matrix.one_apply]
  have hsz (i : ι) : (∫ ω, s ω i * z i ω ∂μ) = -A i i := by
    rw [integral_mul_precisionApply μ A x hx _ (hs i)]
    simp [hmix, Matrix.one_apply]
  have hLp (i : ι) : MemLp (fun ω => s ω i + z i ω) 2 μ := (hs i).add (hz i)
  have hEq (i : ι) : (∫ ω, (s ω i + z i ω) ^ 2 ∂μ) =
      (∫ ω, s ω i ^ 2 ∂μ) - A i i := by
    have hring : (fun ω => (s ω i + z i ω) ^ 2) =
        (fun ω => s ω i ^ 2 + 2 * (s ω i * z i ω) + z i ω ^ 2) := by ext ω; ring
    rw [hring, integral_add, integral_add, integral_const_mul, hsz, hzz]
    · ring
    · exact (hs i).integrable_sq
    · exact ((hs i).integrable_mul (hz i)).const_mul _
    · exact (hs i).integrable_sq.add (((hs i).integrable_mul (hz i)).const_mul _)
    · exact (hz i).integrable_sq
  have hsquare : (∑ i, ∫ ω, (s ω i + z i ω) ^ 2 ∂μ) =
      (∑ i, ∫ ω, s ω i ^ 2 ∂μ) - A.trace := by
    simp_rw [hEq, Finset.sum_sub_distrib, Matrix.trace, Matrix.diag]
  have hNonneg (i : ι) : 0 ≤ ∫ ω, (s ω i + z i ω) ^ 2 ∂μ :=
    integral_nonneg (fun ω => sq_nonneg _)
  refine ⟨hsquare, ?_, ?_⟩
  · have hn := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => hNonneg i)
    rw [hsquare] at hn
    exact sub_nonneg.mp hn
  constructor
  · intro h
    have hzero : (∑ i, ∫ ω, (s ω i + z i ω) ^ 2 ∂μ) = 0 := by rwa [hsquare, ← h, sub_self]
    apply Filter.eventually_all.mpr
    intro i
    have hi : (∫ ω, (s ω i + z i ω) ^ 2 ∂μ) = 0 := by
      have := Finset.single_le_sum (fun j _ => hNonneg j) (Finset.mem_univ i)
      exact le_antisymm (hzero ▸ this) (hNonneg i)
    have hae := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (s ω i + z i ω))
      (hLp i).integrable_sq).mp hi
    filter_upwards [hae] with ω hω
    have ht : (s ω i + z i ω) ^ 2 = 0 := hω
    have := eq_zero_of_pow_eq_zero ht
    linarith
  · intro ha
    have hz' (i : ι) : (∫ ω, (s ω i + z i ω) ^ 2 ∂μ) = 0 := by
      have h' : (fun ω => (s ω i + z i ω) ^ 2) =ᵐ[μ] (0 : Ω → ℝ) := by
        filter_upwards [ha] with ω hω
        simp [z, hω i]
      rw [integral_congr_ae h']; simp
    simp only [hz', Finset.sum_const_zero] at hsquare
    linarith

end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
