import InfoTheory.PaperProofs.TrifferentFourierLPSupport.Rank
import InfoTheory.PaperProofs.TrifferentFourierLPSupport.Profile
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Matrix.Hermitian

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.TrifferentFourierLP

/-- The ternary Hamming ball about zero. -/
def hammingBall (n r : ℕ) : Finset (Word n) := univ.filter (fun x => weight x ≤ r)

/-- The binomial bound on the ball, via the normalization of a product law.
Bounding the probability of the whole ball at once removes the factor `n + 1`. -/
theorem hamming_ball_card_le {n r : ℕ} {b : ℝ} (hb : 0 < b) (hb' : b ≤ 2 / 3)
    (hr : (r : ℝ) ≤ b * n) :
    ((hammingBall n r).card : ℝ) ≤ (3 : ℝ) ^ ((n : ℝ) * ternaryEntropy b) := by
  classical
  let p (x : ZMod 3) := if x = 0 then 1 - b else b / 2
  let mass (x : Word n) := ∏ i, p (x i)
  have h₀ : 0 < 1 - b := by linarith
  have h₂ : 0 < b / 2 := by positivity
  have hsum : ∑ x : Word n, mass x = 1 := by
    rw [← Fintype.prod_sum]
    have ht : (∑ a : ZMod 3, p a) = 1 := by
      rw [show (univ : Finset (ZMod 3)) = {0, 1, 2} by decide]
      simp only [sum_insert (show (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3)) by decide),
        sum_insert (show (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3)) by decide), sum_singleton]
      simp [p, show (2 : ZMod 3) ≠ 0 by decide]
    simp [ht]
  have hmass (x : Word n) : mass x = (1 - b) ^ n * ((b / 2) / (1 - b)) ^ weight x := by
    have he (i : Fin n) : p (x i) = (1 - b) *
        (if x i ≠ 0 then (b / 2) / (1 - b) else 1) := by
      by_cases h : x i = 0
      · simp [p, h]
      · simp only [p, h, ite_false, not_false_eq_true, ite_true]
        rw [if_pos h]
        field_simp
    simp only [mass, he, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
      ← prod_filter, weight, wordSupport]
  have hmin (x : Word n) (hx : x ∈ hammingBall n r) :
      (3 : ℝ) ^ (-(n : ℝ) * ternaryEntropy b) ≤ mass x := by
    have wx : (weight x : ℝ) ≤ b * n := (Nat.cast_le.mpr (mem_filter.mp hx).2).trans hr
    rw [hmass, ← Real.rpow_natCast (1 - b), ← Real.rpow_natCast ((b / 2) / (1 - b))]
    have hl : (3 : ℝ) ^ (-(n : ℝ) * ternaryEntropy b) =
        (1 - b) ^ (n : ℝ) * ((b / 2) / (1 - b)) ^ (b * n) := by
      rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos h₀,
        Real.rpow_def_of_pos (div_pos h₂ h₀), ← Real.exp_add, Real.log_div h₂.ne' h₀.ne']
      congr 1
      unfold ternaryEntropy
      field_simp [Real.log_ne_zero_of_pos_of_ne_one (by norm_num : (0 : ℝ) < 3) (by norm_num)]
      ring
    rw [hl]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge (div_pos h₂ h₀)
        ((div_le_one h₀).mpr (by linarith)) wx) (Real.rpow_nonneg h₀.le _)
  have hcard : (hammingBall n r).card * (3 : ℝ) ^ (-(n : ℝ) * ternaryEntropy b) ≤ 1 := by
    calc
      _ = ∑ _ ∈ hammingBall n r, (3 : ℝ) ^ (-(n : ℝ) * ternaryEntropy b) := by
        simp [nsmul_eq_mul]
      _ ≤ ∑ x ∈ hammingBall n r, mass x := sum_le_sum hmin
      _ ≤ 1 := hsum ▸ sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ =>
        prod_nonneg fun i _ => by unfold p; split_ifs <;> positivity)
  rw [neg_mul, Real.rpow_neg (by norm_num), ← div_eq_mul_inv,
    div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _), one_mul] at hcard
  exact hcard

section Rayleigh

open scoped InnerProductSpace Matrix
open Metric

/-- A nonnegative symmetric matrix admits a nonnegative unit eigenvector whose
eigenvalue bounds the Rayleigh form of every unit test vector. -/
theorem nonnegative_rayleigh_maximizer {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (hA : A.IsSymm) (hn : ∀ i j, 0 ≤ A i j) :
    ∃ eigenvalue : ℝ, ∃ v : EuclideanSpace ℝ ι, ‖v‖ = 1 ∧ (∀ i, 0 ≤ v i) ∧
      (∀ i, (A *ᵥ (fun j => v j)) i = eigenvalue * v i) ∧
      ∀ w : EuclideanSpace ℝ ι, ‖w‖ = 1 →
        (∑ i, ∑ j, A i j * w j * w i) ≤ eigenvalue := by
  classical
  let B := (Matrix.toEuclideanLin A).toContinuousLinearMap
  have hB : IsSelfAdjoint B := by
    exact (Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.isHermitian_iff_isSymm.mpr hA)).toSelfAdjoint.prop
  have hform (v : EuclideanSpace ℝ ι) :
      B.reApplyInnerSelf v = ∑ i, ∑ j, A i j * v j * v i := by
    simp [ContinuousLinearMap.reApplyInnerSelf_apply, PiLp.inner_apply, B, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hcont : Continuous B.reApplyInnerSelf := B.reApplyInnerSelf_continuous
  obtain ⟨w, hw, hmax⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ ι) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hcont.continuousOn
  have hwn : ‖w‖ = 1 := by simpa using hw
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i => |w i|)
  have hvn : ‖v‖ = 1 := by
    have he : ‖v‖ ^ 2 = ‖w‖ ^ 2 := by simp [EuclideanSpace.real_norm_sq_eq, v, sq_abs]
    nlinarith [norm_nonneg v]
  have hvw : B.reApplyInnerSelf w ≤ B.reApplyInnerSelf v := by
    rw [hform, hform]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    have h := mul_le_mul_of_nonneg_left (le_abs_self (w j * w i)) (hn i j)
    rwa [abs_mul, ← mul_assoc, ← mul_assoc] at h
  have hv : IsMaxOn B.reApplyInnerSelf (sphere 0 ‖v‖) v := by
    rw [hvn]
    exact fun y hy => (hmax hy).trans hvw
  have he := hB.eq_smul_self_of_isLocalExtrOn_real (Or.inr hv.isLocalMaxOn)
  let eigenvalue := B.reApplyInnerSelf v
  have heigenvalue : B.rayleighQuotient v = eigenvalue := by simp [ContinuousLinearMap.rayleighQuotient, hvn, eigenvalue]
  refine ⟨eigenvalue, v, hvn, fun _ => abs_nonneg _, ?_, ?_⟩
  · intro i
    have hi := congrArg (fun z : EuclideanSpace ℝ ι => z i) he
    simpa [heigenvalue, B, Matrix.toLpLin_apply] using hi
  · intro w h
    rw [← hform]
    apply hv
    simpa [hvn, h]

end Rayleigh

end InfoTheory.PaperProofs.TrifferentFourierLP
