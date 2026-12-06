import InfoTheory.PaperProofs.ShearerGibbsStabilitySupport.ProductLaw
import InfoTheory.Known.Entropy

/-! Quadratic bounds and the weak-correlation limit for binary entropy. -/

open scoped BigOperators Topology
open InfoTheory.Bridge
open Filter Set

namespace InfoTheory.PaperProofs.ShearerGibbsStability

/-- The information of two fair spins of correlation `t`, in bits. -/
noncomputable def binaryPairDeficit (t : ℝ) : ℝ :=
  1 - binaryEntropy ((1 - t) / 2)

private theorem binaryPairDeficit_log (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
    Real.log 2 * binaryPairDeficit t =
      ((1 - t) * Real.log (1 - t) + (1 + t) * Real.log (1 + t)) / 2 := by
  have h₁ : 0 < 1 - t := sub_pos.mpr ht.2
  have h₂ : 0 < 1 + t := by linarith [ht.1]
  have hp : 0 < (1 - t) / 2 := by positivity
  have hq : 0 < 1 - (1 - t) / 2 := by linarith
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  unfold binaryPairDeficit binaryEntropy negPLogP log2
  rw [ite_eq_right hp.not_ge, ite_eq_right hq.not_ge, show 1 - (1 - t) / 2 = (1 + t) / 2 by ring,
    Real.log_div h₁.ne' (by norm_num), Real.log_div h₂.ne' (by norm_num)]
  field_simp
  ring

/-- Pinsker lower bound and chi-squared upper bound for binary correlation.
The middle quantity is in nats. -/
theorem binaryPairDeficit_bounds (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
    t ^ 2 / 2 ≤ Real.log 2 * binaryPairDeficit t ∧
      Real.log 2 * binaryPairDeficit t ≤ t ^ 2 := by
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have h₁ : 0 < 1 - t := sub_pos.mpr ht.2
  have h₂ : 0 < 1 + t := by linarith [ht.1]
  let p := (1 - t) / 2
  have hp₀ : 0 ≤ p := by dsimp [p]; positivity
  have hp₁ : p ≤ 1 := by dsimp [p]; linarith [ht.1]
  let P := ProbDist.bernoulli p hp₀ hp₁
  let Q := ProbDist.uniform (α := Bool)
  have hQ (a : Bool) : Q.pmf a = 1 / 2 := rfl
  have hac : AbsCont P Q := absCont_of_pos P Q (fun a => by rw [hQ]; norm_num)
  have hKL : klDivergence P Q = binaryPairDeficit t := by
    rw [kl_eq_log_sub _ _ hac]
    have hhalf : log2 (1 / 2 : ℝ) = -1 := by
      unfold log2
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub, neg_div, div_self hlog]
    simp only [hQ, hhalf, mul_neg, mul_one, Finset.sum_neg_distrib, P.sum_one]
    unfold binaryPairDeficit
    rw [show shannonEntropy P = binaryEntropy p from Known.shannonEntropy_bernoulli _ _ _]
    ring
  have hTV : tvDistance P Q = |t| / 2 := by
    unfold tvDistance
    simp only [Fintype.sum_bool, hQ, P, ProbDist.bernoulli, Bool.false_eq_true, ite_false,
      ite_true]
    rw [show 1 - p - 1 / 2 = t / 2 by dsimp [p]; ring,
      show p - 1 / 2 = -(t / 2) by dsimp [p]; ring, abs_neg, abs_div]
    norm_num
    ring
  refine ⟨?_, ?_⟩
  · have h := pinsker_inequality P Q hac
    rw [hTV, hKL, div_pow, sq_abs] at h
    linarith only [h]
  · rw [binaryPairDeficit_log t ht]
    have hA := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h₁) h₁.le
    have hB := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h₂) h₂.le
    nlinarith only [hA, hB]

/-- The correction term in the normalized cost is between zero and `2t²`. -/
theorem binaryPairDeficit_correction (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 ≤ binaryPairDeficit (t ^ 2) / binaryPairDeficit t ∧
      binaryPairDeficit (t ^ 2) / binaryPairDeficit t ≤ 2 * t ^ 2 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₁ : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
  have h₂ : t ^ 2 ∈ Ioo (-1 : ℝ) 1 := by
    refine ⟨by nlinarith [sq_nonneg t], ?_⟩
    have h := mul_lt_mul_of_pos_left ht.2 ht.1
    nlinarith [ht.2]
  have ha := binaryPairDeficit_bounds t h₁
  have hb := binaryPairDeficit_bounds (t ^ 2) h₂
  have hp : 0 < binaryPairDeficit t := by
    apply pos_of_mul_pos_right _ hlog.le
    exact (div_pos (sq_pos_of_pos ht.1) (by norm_num)).trans_le ha.1
  have hq : 0 ≤ binaryPairDeficit (t ^ 2) :=
    nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ (t ^ 2) ^ 2 / 2).trans hb.1) hlog
  refine ⟨div_nonneg hq hp.le, (div_le_iff₀ hp).mpr ?_⟩
  apply (mul_le_mul_iff_right₀ hlog).mp
  have h := mul_le_mul_of_nonneg_left ha.1 (by positivity : 0 ≤ 2 * t ^ 2)
  nlinarith only [h, hb.2]

/-- Normalized binary sweep cost tends to two at weak positive correlation. -/
theorem binaryPairDeficit_sweep_limit :
    Tendsto (fun t : ℝ => (2 * binaryPairDeficit t - binaryPairDeficit (t ^ 2)) / binaryPairDeficit t)
      (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 2) := by
  have he : ∀ᶠ t in 𝓝[Ioo (0 : ℝ) 1] 0, t ∈ Ioo (0 : ℝ) 1 := self_mem_nhdsWithin
  have hlim : Tendsto (fun t : ℝ => 2 * t ^ 2) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 0) := by
    have h : Continuous (fun t : ℝ => 2 * t ^ 2) := by fun_prop
    have hw : ContinuousWithinAt (fun t : ℝ => 2 * t ^ 2) (Ioo 0 1) 0 :=
      h.continuousAt.continuousWithinAt
    simpa using hw.tendsto
  have hzero : Tendsto (fun t : ℝ => binaryPairDeficit (t ^ 2) / binaryPairDeficit t)
      (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 0) :=
    squeeze_zero' (he.mono fun t ht => (binaryPairDeficit_correction t ht).1)
      (he.mono fun t ht => (binaryPairDeficit_correction t ht).2) hlim
  have hsub := (tendsto_const_nhds (x := (2 : ℝ))).sub hzero
  simp only [sub_zero] at hsub
  apply hsub.congr'
  filter_upwards [he] with t ht
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
  have hp : 0 < binaryPairDeficit t := by
    apply pos_of_mul_pos_right _ hlog.le
    exact (div_pos (sq_pos_of_pos ht.1) (by norm_num)).trans_le (binaryPairDeficit_bounds t hr).1
  field_simp

end InfoTheory.PaperProofs.ShearerGibbsStability
