import InfoTheory.Problems.UniversalLossyRedundancy
import InfoTheory.Bridge.RateDistortion
import InfoTheory.Known.Entropy
import Lean.Util.CollectAxioms

/-!
# Backward Hamming channel and the regular rate-distortion formula

An exact relative-entropy decomposition separates the penalty for changing
the backward channel from the penalty for not using the full distortion budget.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.UniversalLossyRedundancySupport

open InfoTheory
open InfoTheory.Problems.UniversalLossyRedundancy (hammingDist interiorClass)
open InfoTheory.Bridge (expectedDist klDivergence_nonneg klDivergence_eq_zero_iff
  rateDistortion_le_mutualInfo mutualInfo_nonneg mutualInfo_eq_zero_iff_indep)
open InfoTheory.Known (negPLogP_eq_negMulLog klDivergence_self)

variable {m : ℕ} {D : ℝ}

private theorem probDist_eq_pmf {α : Type*} [Fintype α] {P Q : ProbDist α}
    (h : P.pmf = Q.pmf) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

private theorem sum_hamming_ite (y : Fin m) (a b : ℝ) :
    (∑ x : Fin m, if x = y then a else b) = a + ((m : ℝ) - 1) * b := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ y)]
  have hs : (∑ x ∈ (Finset.univ : Finset (Fin m)).erase y, if x = y then a else b) =
      ∑ _x ∈ (Finset.univ : Finset (Fin m)).erase y, b := by
    refine Finset.sum_congr rfl fun x hx => ?_
    simp [(Finset.mem_erase.mp hx).1]
  rw [hs, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ y)]
  simp only [ite_true, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Nat.cast_sub (by have := y.isLt; omega : 1 ≤ m), Nat.cast_one]
  ring

private theorem alphabet_sub_one_pos (hm : 2 ≤ m) : 0 < (m : ℝ) - 1 := by
  have : (2 : ℝ) ≤ m := by exact_mod_cast hm
  linarith

/-- The backward channel probability of a source letter conditional on a reproduction letter. -/
noncomputable def backwardHammingProb (m : ℕ) (D : ℝ) (x y : Fin m) : ℝ :=
  if x = y then 1-D else D/((m : ℝ)-1)

theorem backwardHammingProb_pos (hm : 2 ≤ m) (hD : 0 < D) (hD₁ : D < 1)
    (x y : Fin m) : 0 < backwardHammingProb m D x y := by
  unfold backwardHammingProb
  split_ifs
  · exact sub_pos.mpr hD₁
  · exact div_pos hD (alphabet_sub_one_pos hm)

theorem backwardHammingProb_sum (hm : 2 ≤ m) (D : ℝ) (y : Fin m) :
    ∑ x : Fin m, backwardHammingProb m D x y = 1 := by
  unfold backwardHammingProb
  rw [sum_hamming_ite]
  field_simp [(alphabet_sub_one_pos hm).ne']
  ring

/-- The joint law (q(y)W_D(xmid y)) with prescribed reproduction marginal. -/
noncomputable def backwardHammingJoint (hm : 2 ≤ m) (hD : 0 < D) (hD₁ : D < 1)
    (Q : ProbDist (Fin m)) : ProbDist (Fin m × Fin m) where
  pmf z := Q.pmf z.2 * backwardHammingProb m D z.1 z.2
  nonneg z := mul_nonneg (Q.nonneg z.2) (backwardHammingProb_pos hm hD hD₁ z.1 z.2).le
  sum_one := by
    rw [Fintype.sum_prod_type_right]
    simp_rw [← Finset.mul_sum, backwardHammingProb_sum hm, mul_one]
    exact Q.sum_one

theorem probDist_le_snd (J : ProbDist (Fin m × Fin m)) (x y : Fin m) :
    J.pmf (x,y) ≤ J.snd.pmf y :=
  Finset.single_le_sum (f := fun x => J.pmf (x,y)) (fun x _ => J.nonneg (x,y))
    (Finset.mem_univ x)

theorem backwardHammingJoint_snd (hm : 2 ≤ m) (hD : 0 < D) (hD₁ : D < 1)
    (Q : ProbDist (Fin m)) :
    (backwardHammingJoint hm hD hD₁ Q).snd = Q := by
  apply probDist_eq_pmf
  funext y
  change ∑ x : Fin m, Q.pmf y * backwardHammingProb m D x y = Q.pmf y
  rw [← Finset.mul_sum, backwardHammingProb_sum hm, mul_one]

theorem backwardHammingJoint_fst_pmf (hm : 2 ≤ m) (hD : 0 < D) (hD₁ : D < 1)
    (Q : ProbDist (Fin m)) (x : Fin m) :
    (backwardHammingJoint hm hD hD₁ Q).fst.pmf x =
      D/((m : ℝ)-1) + (1-(m : ℝ)*(D/((m : ℝ)-1))) * Q.pmf x := by
  let b := D/((m : ℝ)-1)
  have hb : ((m : ℝ)-1)*b = D := by
    dsimp [b]
    field_simp [(alphabet_sub_one_pos hm).ne']
  change ∑ y : Fin m, Q.pmf y * backwardHammingProb m D x y =
    b + (1-(m : ℝ)*b) * Q.pmf x
  have hpoint (y : Fin m) : Q.pmf y * backwardHammingProb m D x y =
      Q.pmf y * b + (if y = x then (1-(m : ℝ)*b) * Q.pmf y else 0) := by
    by_cases h : y = x
    · subst y
      simp [backwardHammingProb]
      linear_combination Q.pmf x * hb
    · simp [backwardHammingProb, Ne.symm h, h, b]
  simp_rw [hpoint, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, Q.sum_one, one_mul]
  simp

/-- The backward channel always uses the full distortion budget. -/
theorem backwardHammingJoint_dist (hm : 2 ≤ m) (hD : 0 < D) (hD₁ : D < 1)
    (Q : ProbDist (Fin m)) :
    expectedDist (backwardHammingJoint hm hD hD₁ Q) (hammingDist m) = D := by
  unfold expectedDist
  rw [Fintype.sum_prod_type_right]
  have hpoint (x y : Fin m) :
      (backwardHammingJoint hm hD hD₁ Q).pmf (x,y) * (hammingDist m).dist x y =
        Q.pmf y * (if x = y then 0 else D/((m : ℝ)-1)) := by
    by_cases h : x = y <;> simp [backwardHammingJoint, backwardHammingProb, Problems.UniversalLossyRedundancy.hammingDist, h]
  simp_rw [hpoint, ← Finset.mul_sum, sum_hamming_ite, zero_add]
  have hb : ((m : ℝ)-1)*(D/((m : ℝ)-1)) = D := by
    field_simp [(alphabet_sub_one_pos hm).ne']
  rw [hb, ← Finset.sum_mul, Q.sum_one, one_mul]

theorem backwardHammingJoint_absCont (hm : 2 ≤ m) (hD : 0 < D) (hD₁ : D < 1)
    (J : ProbDist (Fin m × Fin m)) :
    AbsCont J (backwardHammingJoint hm hD hD₁ J.snd) := by
  rintro ⟨x,y⟩ h
  change J.snd.pmf y * backwardHammingProb m D x y = 0 at h
  have hw := backwardHammingProb_pos hm hD hD₁ x y
  have hy := (mul_eq_zero.mp h).resolve_right hw.ne'
  exact le_antisymm ((probDist_le_snd J x y).trans_eq hy) (J.nonneg (x,y))

private theorem sum_log_snd_weight (J : ProbDist (Fin m × Fin m)) :
    (∑ z : Fin m × Fin m, J.pmf z * log2 (J.snd.pmf z.2)) = -shannonEntropy J.snd := by
  rw [Fintype.sum_prod_type_right]
  simp_rw [← Finset.sum_mul]
  change (∑ y : Fin m, J.snd.pmf y * log2 (J.snd.pmf y)) = -shannonEntropy J.snd
  unfold shannonEntropy
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun y _ => by
    rw [negPLogP_eq_negMulLog (J.snd.nonneg y)]
    unfold Real.negMulLog log2
    ring

private theorem sum_log_backwardWeight (J : ProbDist (Fin m × Fin m)) :
    (∑ z : Fin m × Fin m, J.pmf z * log2 (backwardHammingProb m D z.1 z.2)) =
      log2 (1-D) + expectedDist J (hammingDist m) * (log2 (D/((m : ℝ)-1)) - log2 (1-D)) := by
  have hpoint (z : Fin m × Fin m) :
      J.pmf z * log2 (backwardHammingProb m D z.1 z.2) =
      J.pmf z * log2 (1-D) +
        (J.pmf z * (hammingDist m).dist z.1 z.2) *
          (log2 (D/((m : ℝ)-1)) - log2 (1-D)) := by
    by_cases h : z.1 = z.2
    · simp [backwardHammingProb, Problems.UniversalLossyRedundancy.hammingDist, h]
    · simp only [backwardHammingProb, Problems.UniversalLossyRedundancy.hammingDist,
        h, ite_false, mul_one]
      ring
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, J.sum_one, one_mul]
  rfl

private theorem kl_backwardHammingJoint_expand (hm : 2 ≤ m) (hD : 0 < D) (hD₁ : D < 1)
    (J : ProbDist (Fin m × Fin m)) :
    klDivergence J (backwardHammingJoint hm hD hD₁ J.snd) =
      -shannonEntropy J + shannonEntropy J.snd -
        (log2 (1-D) + expectedDist J (hammingDist m) *
          (log2 (D/((m : ℝ)-1)) - log2 (1-D))) := by
  have hpoint (z : Fin m × Fin m) :
      (if J.pmf z ≤ 0 then 0 else J.pmf z *
          log2 (J.pmf z / (backwardHammingJoint hm hD hD₁ J.snd).pmf z)) =
      -negPLogP (J.pmf z) - J.pmf z * log2 (J.snd.pmf z.2) -
        J.pmf z * log2 (backwardHammingProb m D z.1 z.2) := by
    by_cases hz : J.pmf z = 0
    · simp [hz, negPLogP]
    · have hp : 0 < J.pmf z := lt_of_le_of_ne (J.nonneg z) (Ne.symm hz)
      have hs : 0 < J.snd.pmf z.2 := hp.trans_le (probDist_le_snd J z.1 z.2)
      have hw := backwardHammingProb_pos hm hD hD₁ z.1 z.2
      rw [ite_eq_right (not_le.mpr hp), negPLogP_eq_negMulLog hp.le]
      simp only [backwardHammingJoint, log2, Real.negMulLog, Real.log_div hz (mul_ne_zero hs.ne' hw.ne'),
        Real.log_mul hs.ne' hw.ne']
      ring
  unfold klDivergence
  simp_rw [hpoint, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [sum_log_snd_weight, sum_log_backwardWeight]
  unfold shannonEntropy
  ring

/-- The Shannon lower bound gap is exactly a KL penalty and a distortion slack term.
The identity holds for all joint laws, including those with zero reproduction masses. -/
theorem mutualInfo_hamming_decomposition (hm : 2 ≤ m) (hD : 0 < D) (hD₁ : D < 1)
    (J : ProbDist (Fin m × Fin m)) :
    mutualInfo J =
      shannonEntropy J.fst - (binaryEntropy D + D*log2 ((m : ℝ)-1)) +
      klDivergence J (backwardHammingJoint hm hD hD₁ J.snd) +
      (D - expectedDist J (hammingDist m))*log2 ((1-D)/(D/((m : ℝ)-1))) := by
  have hb := (div_pos hD (alphabet_sub_one_pos hm)).ne'
  have hdiag := (sub_pos.mpr hD₁).ne'
  have hbLog : log2 (D/((m : ℝ)-1)) = log2 D - log2 ((m : ℝ)-1) := by
    unfold log2
    rw [Real.log_div hD.ne' (alphabet_sub_one_pos hm).ne', sub_div]
  have hrho : log2 ((1-D)/(D/((m : ℝ)-1))) =
      log2 (1-D) - log2 (D/((m : ℝ)-1)) := by
    unfold log2
    rw [Real.log_div hdiag hb, sub_div]
  rw [kl_backwardHammingJoint_expand, hrho, hbLog]
  unfold mutualInfo binaryEntropy
  rw [negPLogP_eq_negMulLog hD.le, negPLogP_eq_negMulLog (sub_nonneg.mpr hD₁.le)]
  unfold Real.negMulLog log2
  ring

private theorem distortion_one_lt {m : ℕ} {D : ℝ} (hm : 2 ≤ m)
    (hD : D < 1-1/(m : ℝ)) : D < 1 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  linarith [one_div_pos.mpr hm']

private theorem backward_scale_pos (hm : 2 ≤ m) (hD : D < 1-1/(m : ℝ)) :
    0 < 1-(m : ℝ)*(D/((m : ℝ)-1)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have ha : D*(m : ℝ) < (m : ℝ)-1 := by
    have h := (lt_sub_iff_add_lt.mp hD)
    have h' := mul_lt_mul_of_pos_right h hm'
    have he : (1/(m : ℝ))*(m : ℝ) = 1 := by field_simp
    rw [add_mul, he, one_mul] at h'
    linarith
  rw [sub_pos, ← mul_div_assoc, div_lt_one (alphabet_sub_one_pos hm), mul_comm]
  exact ha

/-- The unique candidate reproduction law in the range of the backward channel. -/
noncomputable def backwardHammingOutput (hm : 2 ≤ m) (hD : D < 1-1/(m : ℝ))
    (P : ProbDist (Fin m)) (hP : ∀ x, D/((m : ℝ)-1) ≤ P.pmf x) : ProbDist (Fin m) where
  pmf x := (P.pmf x-D/((m : ℝ)-1)) / (1-(m : ℝ)*(D/((m : ℝ)-1)))
  nonneg x := div_nonneg (sub_nonneg.mpr (hP x)) (backward_scale_pos hm hD).le
  sum_one := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, P.sum_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact div_self (backward_scale_pos hm hD).ne'

/-- The test-channel law that attains the regular Hamming rate-distortion value. -/
noncomputable def optimalBackwardHammingJoint (hm : 2 ≤ m) (hD₀ : 0 < D)
    (hD₁ : D < 1-1/(m : ℝ)) (P : ProbDist (Fin m))
    (hP : ∀ x, D/((m : ℝ)-1) ≤ P.pmf x) : ProbDist (Fin m × Fin m) :=
  backwardHammingJoint hm hD₀ (distortion_one_lt hm hD₁) (backwardHammingOutput hm hD₁ P hP)

theorem optimalBackwardHammingJoint_fst (hm : 2 ≤ m) (hD₀ : 0 < D)
    (hD₁ : D < 1-1/(m : ℝ)) (P : ProbDist (Fin m))
    (hP : ∀ x, D/((m : ℝ)-1) ≤ P.pmf x) :
    (optimalBackwardHammingJoint hm hD₀ hD₁ P hP).fst = P := by
  apply probDist_eq_pmf
  funext x
  rw [optimalBackwardHammingJoint, backwardHammingJoint_fst_pmf]
  simp only [backwardHammingOutput]
  rw [mul_comm (1-(m : ℝ)*(D/((m : ℝ)-1))),
    div_mul_cancel₀ _ (backward_scale_pos hm hD₁).ne']
  ring

private theorem hamming_log_ratio_pos (hm : 2 ≤ m) (hD₀ : 0 < D)
    (hD₁ : D < 1-1/(m : ℝ)) :
    0 < log2 ((1-D)/(D/((m : ℝ)-1))) := by
  have hb : 0 < D/((m : ℝ)-1) := div_pos hD₀ (alphabet_sub_one_pos hm)
  have hs := backward_scale_pos hm hD₁
  have hsub : ((m : ℝ)-1) * (D/((m : ℝ)-1)) = D := by
    field_simp [(alphabet_sub_one_pos hm).ne']
  unfold log2
  apply div_pos (Real.log_pos ((lt_div_iff₀ hb).mpr ?_)) (Real.log_pos one_lt_two)
  nlinarith only [hs, hsub]

theorem optimalBackwardHammingJoint_mutualInfo (hm : 2 ≤ m) (hD₀ : 0 < D)
    (hD₁ : D < 1-1/(m : ℝ)) (P : ProbDist (Fin m))
    (hP : ∀ x, D/((m : ℝ)-1) ≤ P.pmf x) :
    mutualInfo (optimalBackwardHammingJoint hm hD₀ hD₁ P hP) =
      shannonEntropy P - (binaryEntropy D + D*log2 ((m : ℝ)-1)) := by
  let Q := backwardHammingOutput hm hD₁ P hP
  let J := backwardHammingJoint hm hD₀ (distortion_one_lt hm hD₁) Q
  change mutualInfo J = _
  rw [mutualInfo_hamming_decomposition hm hD₀ (distortion_one_lt hm hD₁)]
  have hfst := optimalBackwardHammingJoint_fst hm hD₀ hD₁ P hP
  change J.fst = P at hfst
  have hsnd : J.snd = Q := backwardHammingJoint_snd hm hD₀ _ Q
  have hd : expectedDist J (hammingDist m) = D := backwardHammingJoint_dist hm hD₀ _ Q
  rw [hfst, hsnd, hd]
  change _ + klDivergence J J + _ = _
  rw [klDivergence_self, sub_self, zero_mul, add_zero, add_zero]

/-- The frozen Hamming rate-distortion function on the region where the
backward symmetric channel has a nonnegative reproduction law. -/
theorem rateDistortion_hamming_regular (hm : 2 ≤ m) (hD₀ : 0 < D)
    (hD₁ : D < 1-1/(m : ℝ)) (P : ProbDist (Fin m))
    (hP : ∀ x, D/((m : ℝ)-1) ≤ P.pmf x) :
    rateDistortion P (hammingDist m) D =
      shannonEntropy P - (binaryEntropy D + D*log2 ((m : ℝ)-1)) := by
  let J := optimalBackwardHammingJoint hm hD₀ hD₁ P hP
  have hfst := optimalBackwardHammingJoint_fst hm hD₀ hD₁ P hP
  have hd : expectedDist J (hammingDist m) = D :=
    backwardHammingJoint_dist hm hD₀ _ (backwardHammingOutput hm hD₁ P hP)
  have hinfo := optimalBackwardHammingJoint_mutualInfo hm hD₀ hD₁ P hP
  refine le_antisymm ((rateDistortion_le_mutualInfo hfst hd.le).trans_eq hinfo) ?_
  unfold rateDistortion
  refine le_csInf ⟨mutualInfo J, J, hfst, hd.le, rfl⟩ ?_
  rintro r ⟨K, hk, hdist, rfl⟩
  change expectedDist K (hammingDist m) ≤ D at hdist
  have hD' := distortion_one_lt hm hD₁
  have hkl := klDivergence_nonneg K (backwardHammingJoint hm hD₀ hD' K.snd)
    (backwardHammingJoint_absCont hm hD₀ hD' K)
  have hslack := mul_nonneg (sub_nonneg.mpr hdist) (hamming_log_ratio_pos hm hD₀ hD₁).le
  rw [mutualInfo_hamming_decomposition hm hD₀ hD' K, hk]
  linarith

/-- The prescribed backward Hamming law attains the frozen infimum. -/
theorem optimalBackwardHammingJoint_attains (hm : 2 ≤ m) (hD₀ : 0 < D)
    (hD₁ : D < 1-1/(m : ℝ)) (P : ProbDist (Fin m))
    (hP : ∀ x, D/((m : ℝ)-1) ≤ P.pmf x) :
    let J := optimalBackwardHammingJoint hm hD₀ hD₁ P hP
    J.fst = P ∧ expectedDist J (hammingDist m) = D ∧
      mutualInfo J = rateDistortion P (hammingDist m) D := by
  exact ⟨optimalBackwardHammingJoint_fst hm hD₀ hD₁ P hP,
    backwardHammingJoint_dist hm hD₀ _ (backwardHammingOutput hm hD₁ P hP),
    (optimalBackwardHammingJoint_mutualInfo hm hD₀ hD₁ P hP).trans
      (rateDistortion_hamming_regular hm hD₀ hD₁ P hP).symm⟩

/-- Any feasible attaining joint law is the backward Hamming law above. -/
theorem optimalBackwardHammingJoint_unique (hm : 2 ≤ m) (hD₀ : 0 < D)
    (hD₁ : D < 1-1/(m : ℝ)) (P : ProbDist (Fin m))
    (hP : ∀ x, D/((m : ℝ)-1) ≤ P.pmf x) {J : ProbDist (Fin m × Fin m)}
    (hfst : J.fst = P) (hd : expectedDist J (hammingDist m) ≤ D)
    (hopt : mutualInfo J = rateDistortion P (hammingDist m) D) :
    J = optimalBackwardHammingJoint hm hD₀ hD₁ P hP := by
  have hD' := distortion_one_lt hm hD₁
  have hgap := mutualInfo_hamming_decomposition hm hD₀ hD' J
  have hac := backwardHammingJoint_absCont hm hD₀ hD' J
  have hslack := mul_nonneg (sub_nonneg.mpr hd) (hamming_log_ratio_pos hm hD₀ hD₁).le
  rw [hfst, hopt, rateDistortion_hamming_regular hm hD₀ hD₁ P hP] at hgap
  have hKL : klDivergence J (backwardHammingJoint hm hD₀ hD' J.snd) = 0 :=
    le_antisymm (by linarith only [hgap, hslack]) (klDivergence_nonneg _ _ hac)
  have heq := (klDivergence_eq_zero_iff _ _ hac).mp hKL
  have hout : J.snd = backwardHammingOutput hm hD₁ P hP := by
    apply probDist_eq_pmf
    funext x
    have h := congrArg (fun K : ProbDist (Fin m × Fin m) => K.fst.pmf x) heq
    change J.fst.pmf x = (backwardHammingJoint hm hD₀ hD' J.snd).fst.pmf x at h
    rw [hfst, backwardHammingJoint_fst_pmf] at h
    change J.snd.pmf x = (P.pmf x-D/((m : ℝ)-1)) / (1-(m : ℝ)*(D/((m : ℝ)-1)))
    apply (eq_div_iff (backward_scale_pos hm hD₁).ne').2
    linarith only [h, mul_comm (J.snd.pmf x) (1-(m : ℝ)*(D/((m : ℝ)-1)))]
  exact heq.trans (congrArg (backwardHammingJoint hm hD₀ hD') hout)

/-- On the frozen source class, the regular Hamming formula applies. -/
theorem rateDistortion_hamming_interior (hm : 2 ≤ m) (hD₀ : 0 < D)
    (hD₁ : D < 1-1/(m : ℝ)) {δ : ℝ} (hδ : 0 ≤ δ)
    {P : ProbDist (Fin m)} (hP : P ∈ interiorClass m D δ) :
    rateDistortion P (hammingDist m) D =
      shannonEntropy P - (binaryEntropy D + D*log2 ((m : ℝ)-1)) := by
  apply rateDistortion_hamming_regular hm hD₀ hD₁ P
  intro x
  exact (le_add_of_nonneg_right hδ).trans (hP x)

/-- Strict regularity gives positive mass to every reconstruction letter and
strictly positive rate-distortion. -/
theorem rateDistortion_hamming_interior_pos (hm : 2 ≤ m) (hD₀ : 0 < D)
    (hD₁ : D < 1-1/(m : ℝ)) {δ : ℝ} (hδ : 0 < δ)
    {P : ProbDist (Fin m)} (hP : P ∈ interiorClass m D δ) :
    0 < rateDistortion P (hammingDist m) D := by
  have hp (x : Fin m) : D/((m : ℝ)-1) < P.pmf x := by
    have hx := hP x
    linarith only [hx, hδ]
  let Q := backwardHammingOutput hm hD₁ P (fun x => (hp x).le)
  have hQ (x : Fin m) : 0 < Q.pmf x :=
    div_pos (sub_pos.mpr (hp x)) (backward_scale_pos hm hD₁)
  let J := optimalBackwardHammingJoint hm hD₀ hD₁ P (fun x => (hp x).le)
  obtain ⟨hfst, _, hinfo⟩ := optimalBackwardHammingJoint_attains hm hD₀ hD₁ P
    (fun x => (hp x).le)
  have hsnd : J.snd = Q := backwardHammingJoint_snd hm hD₀ _ Q
  rw [← hinfo]
  refine lt_of_le_of_ne (mutualInfo_nonneg J) (Ne.symm ?_)
  intro hz
  have hindep := (mutualInfo_eq_zero_iff_indep J).mp hz
  have heq (x y : Fin m) : backwardHammingProb m D x y = P.pmf x := by
    have h := congrArg (fun K : ProbDist (Fin m × Fin m) => K.pmf (x,y)) hindep
    change Q.pmf y * backwardHammingProb m D x y = J.fst.pmf x * J.snd.pmf y at h
    rw [hfst, hsnd, mul_comm (P.pmf x)] at h
    exact mul_left_cancel₀ (hQ y).ne' h
  let x : Fin m := ⟨0, by omega⟩
  let y : Fin m := ⟨1, by omega⟩
  have hxy : x ≠ y := by
    intro h
    have h' := congrArg Fin.val h
    norm_num [x,y] at h'
  have hdiag := (heq x x).trans (heq x y).symm
  simp only [backwardHammingProb, hxy, ite_false, ite_true] at hdiag
  have hscale := backward_scale_pos hm hD₁
  have hprod : ((m : ℝ)-1)*(D/((m : ℝ)-1)) = D := by
    field_simp [(alphabet_sub_one_pos hm).ne']
  nlinarith only [hdiag, hscale, hprod]

run_cmd do
  for decl in [`mutualInfo_hamming_decomposition, `optimalBackwardHammingJoint_attains,
    `optimalBackwardHammingJoint_unique, `rateDistortion_hamming_regular,
    `rateDistortion_hamming_interior, `rateDistortion_hamming_interior_pos] do
    let axioms ← Lean.collectAxioms decl
    unless axioms.all (fun a => [`propext, `Classical.choice, `Quot.sound].contains a) do
      throwError "Nonstandard axioms in {decl}: {axioms}"

end InfoTheory.Solutions.UniversalLossyRedundancySupport
