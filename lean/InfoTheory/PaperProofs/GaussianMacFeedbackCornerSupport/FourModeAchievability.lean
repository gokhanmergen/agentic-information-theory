import InfoTheory.Bridge.GaussianConverse
import InfoTheory.PaperProofs.GaussianMacFeedbackCornerSupport.CornerAlgebra
import InfoTheory.Problems.GaussianMacFeedbackLinearOptimality
import Mathlib.Analysis.Complex.Basic

/-! The four-mode linear encoder, its real-channel representation and information recursion. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace InfoTheory.PaperProofs.GaussianMacFeedbackCorner

open InfoTheory InfoTheory.Bridge InfoTheory.Problems.GaussianMacFeedbackLinearOptimality

noncomputable section

abbrev Mode := Fin 4
abbrev Sender := Fin 3

def owner (p : Mode) : Sender := ![0, 0, 1, 2] p

def fourModes (β γ : ℝ) : Mode → ℂ := ![(β : ℂ), -(β : ℂ), Complex.I*γ, -Complex.I*γ]

theorem fourModes_unstable {β γ : ℝ} (hβ : 1 < β) (hγ : 1 < γ) (p : Mode) :
    1 < ‖fourModes β γ p‖ := by
  fin_cases p <;> simp [fourModes, abs_of_pos (zero_lt_one.trans hβ),
    abs_of_pos (zero_lt_one.trans hγ), hβ, hγ]

def precision {d : Type*} (modes : d → ℂ) (p q : d) : ℂ :=
  (star (modes p) * modes q - 1)⁻¹

private theorem mode_product_ne_one {d : Type*} {modes : d → ℂ}
    (hmodes : ∀ p, 1 < ‖modes p‖) (p q : d) :
    star (modes p) * modes q ≠ 1 := by
  intro h
  have he := congrArg norm h
  rw [norm_mul, norm_star, norm_one] at he
  nlinarith [mul_pos (sub_pos.mpr (hmodes p)) (sub_pos.mpr (hmodes q)), hmodes p, hmodes q]

theorem stein_precision {d : Type*} {modes : d → ℂ} (hmodes : ∀ p, 1 < ‖modes p‖) (p q : d) :
    star (modes p) * precision modes p q * modes q = precision modes p q + 1 := by
  have h : star (modes p) * modes q - 1 ≠ 0 := sub_ne_zero.mpr (mode_product_ne_one hmodes p q)
  unfold precision
  rw [mul_right_comm, ← sub_add_cancel (star (modes p) * modes q) (1 : ℂ)]
  have he := mul_inv_cancel₀ h
  linear_combination he

/-- Entrywise information recursion in diagonal modal coordinates. -/
def informationStep {d : Type*} (modes : d → ℂ) (L : d → d → ℂ) (p q : d) : ℂ :=
  (star (modes p))⁻¹ * (L p q+1) * (modes q)⁻¹

theorem informationStep_precision {d : Type*} {modes : d → ℂ} (hmodes : ∀ p, 1 < ‖modes p‖) :
    informationStep modes (precision modes) = precision modes := by
  funext p q
  have hp : modes p ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans (hmodes p))
  have hq : modes q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans (hmodes q))
  have hp' : star (modes p) ≠ 0 := by simpa using hp
  unfold informationStep
  rw [← stein_precision hmodes p q]
  field_simp

def information {d : Type*} (modes : d → ℂ) (L : d → d → ℂ) : ℕ → d → d → ℂ
  | 0 => L
  | k+1 => informationStep modes (information modes L k)

theorem information_closed {d : Type*} {modes : d → ℂ} (hmodes : ∀ p, 1 < ‖modes p‖)
    (L : d → d → ℂ) (k : ℕ) (p q : d) :
    information modes L k p q =
      precision modes p q + ((star (modes p))⁻¹)^k*(L p q-precision modes p q)*((modes q)⁻¹)^k := by
  induction k with
  | zero => simp [information]
  | succ k ih =>
    have he := congrFun (congrFun (informationStep_precision hmodes) p) q
    unfold informationStep at he
    simp only [information, informationStep, ih, pow_succ]
    linear_combination he

theorem information_tendsto {d : Type*} {modes : d → ℂ} (hmodes : ∀ p, 1 < ‖modes p‖)
    (L : d → d → ℂ) (p q : d) :
    Filter.Tendsto (fun k => information modes L k p q) Filter.atTop
      (𝓝 (precision modes p q)) := by
  have hp : ‖(star (modes p))⁻¹‖ < 1 := by
    rw [norm_inv, norm_star]
    exact inv_lt_one_of_one_lt₀ (hmodes p)
  have hq : ‖(modes q)⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ (hmodes q)
  simp_rw [information_closed hmodes]
  simpa only [zero_mul, mul_zero, add_zero] using tendsto_const_nhds.add
    (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp).mul tendsto_const_nhds).mul
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq))

def quadCoord (i : Fin 2) (z : ℂ) : ℝ := ![z.re, z.im] i
def quadUnit (i : Fin 2) : ℂ := ![1, Complex.I] i

def pairOutput {k : ℕ} (y : Fin (k*2) → ℝ) (t : Fin k) : ℂ :=
  ⟨y (finProdFinEquiv (t,0)), y (finProdFinEquiv (t,1))⟩

@[simp] theorem quadCoord_pairOutput {k : ℕ} (y : Fin (k*2) → ℝ) (t : Fin k) (r : Fin 2) :
    quadCoord r (pairOutput y t) = y (finProdFinEquiv (t,r)) := by
  fin_cases r <;> rfl

private theorem pairOrder {k : ℕ} (t s : Fin k) (a b : Fin 2) (h : s < t) :
    finProdFinEquiv (s,b) < finProdFinEquiv (t,a) := by
  change b.val+2*s.val < a.val+2*t.val
  have hs : s.val < t.val := h
  have hb := b.isLt
  omega

private def modesOwned (j : Sender) : Finset Mode :=
  Finset.univ.filter (fun p => owner p = j)

def modalGain (modes g : Mode → ℂ) (j : Sender) (lag : ℕ) : ℂ :=
  ∑ p ∈ modesOwned j, (modes p)^lag * g p

/-- The feedback matrix has zero coefficients for both quadratures of the current pair. -/
def fourModeFeedback {k : ℕ} (modes g : Mode → ℂ) (j : Sender) (i l : Fin (k*2)) : ℝ :=
  let ti := finProdFinEquiv.symm i
  let tl := finProdFinEquiv.symm l
  if tl.1 < ti.1 then
    -quadCoord ti.2 (modalGain modes g j (ti.1.val-tl.1.val-1) * quadUnit tl.2)
  else 0

theorem fourModeFeedback_strict {k : ℕ} (modes g : Mode → ℂ) (j : Sender)
    (i l : Fin (k*2)) (h : i ≤ l) :
    fourModeFeedback modes g j i l = 0 := by
  dsimp only [fourModeFeedback]
  split
  · rename_i hh
    have hl := pairOrder _ _ (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm l).2 hh
    simp only [Prod.mk.eta, Equiv.apply_symm_apply] at hl
    exact (not_lt_of_ge h hl).elim
  · rfl

def fourModeSignal {k : ℕ} {M : Sender → ℕ} (modes : Mode → ℂ)
    (seed : (j : Sender) → Fin (M j) → Mode → ℂ)
    (j : Sender) (m : Fin (M j)) (i : Fin (k*2)) : ℝ :=
  let ti := finProdFinEquiv.symm i
  quadCoord ti.2 (∑ p ∈ modesOwned j, (modes p)^ti.1.val*seed j m p)

/-- Deterministic linear-feedback code on two real uses per modal step, with an arbitrary
measurable decoding rule. The encoder uses the own message and the completed output pairs. -/
def fourModeCode {k : ℕ} {M : Sender → ℕ} (modes g : Mode → ℂ)
    (seed : (j : Sender) → Fin (M j) → Mode → ℂ)
    (dec : (j : Sender) → (Fin (k*2) → ℝ) → Fin (M j))
    (hdec : ∀ j, Measurable (dec j)) : MacFeedbackCode 3 (k*2) M where
  enc j i m y := fourModeSignal modes seed j m i + ∑ l, fourModeFeedback modes g j i l * y l
  causal j i m y y' h := by
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : l < i
    · rw [h l hl]
    · rw [fourModeFeedback_strict _ _ _ _ _ (le_of_not_gt hl), zero_mul, zero_mul]
  measurable_enc j i m := by
    refine measurable_const.add ?_
    exact Finset.measurable_sum Finset.univ (fun l _ =>
      measurable_const.mul (measurable_pi_apply l))
  dec := dec
  measurable_dec := hdec

theorem fourModeCode_linear {k : ℕ} {M : Sender → ℕ} (modes g : Mode → ℂ)
    (seed : (j : Sender) → Fin (M j) → Mode → ℂ)
    (dec : (j : Sender) → (Fin (k*2) → ℝ) → Fin (M j)) (hdec : ∀ j, Measurable (dec j)) :
    (fourModeCode modes g seed dec hdec).IsLinear :=
  ⟨fourModeSignal modes seed, fourModeFeedback modes g, fourModeFeedback_strict modes g, fun _ _ _ _ => rfl⟩

/-- The four-mode precision in the sum-and-difference basis. The integer change of
basis avoids a square root of two by including its factor in the normalization. -/
def modalChange : Matrix Mode Mode ℂ :=
  !![1,1,0,0; 1,-1,0,0; 0,0,1,1; 0,0,1,-1]

abbrev precisionMatrix (modes : Mode → ℂ) : Matrix Mode Mode ℂ :=
  Matrix.of (precision modes)

def modalPrecision (β γ : ℝ) : Matrix Mode Mode ℂ :=
  fun p q => precision (fourModes β γ) p q

def modalBlockPrecision (β γ : ℝ) : Matrix Mode Mode ℂ :=
  let B := β^2
  let G := γ^2
  let z := 2*β*γ/(1+B*G)
  !![⟨2/(B^2-1),0⟩,0,⟨-2/(1+B*G),0⟩,0;
      0,⟨2*B/(B^2-1),0⟩,0,⟨0,-z⟩;
      ⟨-2/(1+B*G),0⟩,0,⟨2/(G^2-1),0⟩,0;
      0,⟨0,z⟩,0,⟨2*G/(G^2-1),0⟩]

def modalBlockCovariance (β γ : ℝ) : Matrix Mode Mode ℂ :=
  let B := β^2
  let G := γ^2
  let a := power₁ B G/2
  let b := (G^2-1)*scale B G^2/2
  let q := off₁₂ B G
  let z := q/(β*γ)
  !![⟨a,0⟩,0,⟨q,0⟩,0;
      0,⟨a/B,0⟩,0,⟨0,z⟩;
      ⟨q,0⟩,0,⟨b,0⟩,0;
      0,⟨0,-z⟩,0,⟨b/G,0⟩]

def modalCovariance (β γ : ℝ) : Matrix Mode Mode ℂ :=
  (1/2 : ℂ) • (modalChange * modalBlockCovariance β γ * modalChange)

private theorem modalChange_sq : modalChange * modalChange = (2 : ℂ) • 1 := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> norm_num [modalChange, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]

set_option maxHeartbeats 1000000 in
theorem modalBlockDiagonal {β γ : ℝ} (hβ : 1 < β) (hγ : 1 < γ) :
    (1/2 : ℂ) • (modalChange * modalPrecision β γ * modalChange) = modalBlockPrecision β γ := by
  have hβ₁ : β^2-1 ≠ 0 := by nlinarith [sq_nonneg (β-1)]
  have hγ₁ : γ^2-1 ≠ 0 := by nlinarith [sq_nonneg (γ-1)]
  have hβ₂ : β^2+1 ≠ 0 := by positivity
  have hγ₂ : γ^2+1 ≠ 0 := by positivity
  have hnβ : -1-β^2 ≠ 0 := by nlinarith [sq_nonneg β]
  have hnγ : -1-γ^2 ≠ 0 := by nlinarith [sq_nonneg γ]
  have hβ₄ : β^4-1 ≠ 0 := by
    have hsq : 0 < β^2-1 := by nlinarith [sq_nonneg (β-1)]
    exact (show 0 < β^4-1 by nlinarith [mul_pos hsq (show 0 < β^2+1 by positivity)]).ne'
  have hβ₄' : -1+β^4 ≠ 0 := by simpa [sub_eq_add_neg, add_comm] using hβ₄
  have hγ₄ : γ^4-1 ≠ 0 := by
    have hsq : 0 < γ^2-1 := by nlinarith [sq_nonneg (γ-1)]
    exact (show 0 < γ^4-1 by nlinarith [mul_pos hsq (show 0 < γ^2+1 by positivity)]).ne'
  have hγ₄' : -1+γ^4 ≠ 0 := by simpa [sub_eq_add_neg, add_comm] using hγ₄
  have hBG : 1+β^2*γ^2 ≠ 0 := by positivity
  have hBG' : β^2*γ^2+1 ≠ 0 := by positivity
  ext p q : 1
  fin_cases p <;> fin_cases q <;> apply Complex.ext <;>
    simp [modalChange, modalPrecision, precision, fourModes, modalBlockPrecision,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.sub_re, Complex.sub_im,
      Complex.inv_re, Complex.inv_im, Complex.normSq_apply, Complex.star_def,
      Matrix.smul_apply, pow_mul] <;>
    field_simp <;> ring_nf <;> field_simp <;> ring

set_option maxHeartbeats 1000000 in
theorem modalBlockInverse {β γ : ℝ} (hβ : 1 < β) (hγ : 1 < γ) :
    modalBlockPrecision β γ * modalBlockCovariance β γ = 1 := by
  have hβ₀ : β ≠ 0 := by positivity
  have hγ₀ : γ ≠ 0 := by positivity
  have hβ₄ : β^4-1 ≠ 0 := by
    have hsq : 0 < β^2-1 := by nlinarith [sq_nonneg (β-1)]
    exact (show 0 < β^4-1 by nlinarith [mul_pos hsq (show 0 < β^2+1 by positivity)]).ne'
  have hβ₄' : -1+β^4 ≠ 0 := by simpa [sub_eq_add_neg, add_comm] using hβ₄
  have hγ₄ : γ^4-1 ≠ 0 := by
    have hsq : 0 < γ^2-1 := by nlinarith [sq_nonneg (γ-1)]
    exact (show 0 < γ^4-1 by nlinarith [mul_pos hsq (show 0 < γ^2+1 by positivity)]).ne'
  have hγ₄' : -1+γ^4 ≠ 0 := by simpa [sub_eq_add_neg, add_comm] using hγ₄
  have hBG : 1+β^2*γ^2 ≠ 0 := by positivity
  have hsum : β^2+γ^2 ≠ 0 := by positivity
  ext p q : 1
  fin_cases p <;> fin_cases q <;> apply Complex.ext <;>
    simp [modalBlockPrecision, modalBlockCovariance, power₁, scale, off₁₂,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, pow_mul] <;>
    field_simp <;> ring_nf <;> field_simp <;> ring

private def userMoment (K : Matrix Mode Mode ℂ) (j l : Sender) : ℂ :=
  ∑ p ∈ modesOwned j, ∑ q ∈ modesOwned l, K p q

private theorem modesOwned_zero : modesOwned 0 = {0,1} := by
  ext i; fin_cases i <;> decide

private theorem modesOwned_one : modesOwned 1 = {2} := by
  ext i; fin_cases i <;> decide

private theorem modesOwned_two : modesOwned 2 = {3} := by
  ext i; fin_cases i <;> decide

set_option maxHeartbeats 1000000 in
theorem modalUserMoment {β γ : ℝ} (hγ : 1 < γ) (j l : Sender) :
    userMoment (modalCovariance β γ) j l = (covariance (β^2) (γ^2) j l : ℂ) := by
  have hγ₀ : γ ≠ 0 := by positivity
  fin_cases j <;> fin_cases l <;> apply Complex.ext <;>
    simp [userMoment, modesOwned_zero, modesOwned_one, modesOwned_two, modalCovariance, modalChange, modalBlockCovariance,
      covariance, power₁, power₂, secondFactor, off₂₃, Matrix.mul_apply,
      Matrix.smul_apply, Fin.sum_univ_succ, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Matrix.vecMul, dotProduct, ← Complex.ofReal_pow, ← Complex.ofReal_div,
      ← Complex.ofReal_mul, ← Complex.ofReal_sub] <;> field_simp <;> ring

theorem modalPrecision_mul_covariance {β γ : ℝ} (hβ : 1 < β) (hγ : 1 < γ) :
    modalPrecision β γ * modalCovariance β γ = 1 := by
  have hc := modalChange_sq
  have ht := modalBlockDiagonal hβ hγ
  have hi := modalBlockInverse hβ hγ
  have he : modalPrecision β γ =
      (1/2 : ℂ) • (modalChange * modalBlockPrecision β γ * modalChange) := by
    rw [← ht, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    symm
    calc
      _ = ((1 : ℂ)/2*(1/2)) •
          ((modalChange*modalChange)*modalPrecision β γ*(modalChange*modalChange)) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hc, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
          smul_smul, smul_smul]
        norm_num
  rw [he, modalCovariance, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  calc
    _ = ((1/2 : ℂ)*(1/2)) •
        (modalChange*modalBlockPrecision β γ*(modalChange*modalChange)*modalBlockCovariance β γ*
          modalChange) := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [hc, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul, smul_smul]
      rw [Matrix.mul_assoc _ (modalBlockPrecision β γ), hi, Matrix.mul_one, hc, smul_smul]
      norm_num

def updateGain (modes : Mode → ℂ) (K : Matrix Mode Mode ℂ) (p : Mode) : ℂ :=
  ∑ q, K p q * (star (modes q))⁻¹

def stableState (d : ℂ) (a : ℂ) (noise : ℕ → ℂ) : ℕ → ℂ
  | 0 => a
  | k+1 => d * (stableState d a noise k - noise k)

/-- Uniform pathwise control of the contracted state on a bounded noise event. -/
theorem stableState_norm_le {d a : ℂ} {C : ℝ} (hd : ‖d‖ < 1) (hC : 0 ≤ C)
    (noise : ℕ → ℂ) (k : ℕ) (hf : ∀ i < k, ‖noise i‖ ≤ C) :
    ‖stableState d a noise k‖ ≤ ‖a‖ + C/(1-‖d‖) := by
  induction k with
  | zero =>
    exact le_add_of_nonneg_right (div_nonneg hC (sub_nonneg.mpr hd.le))
  | succ k ih =>
    have ht := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have hn := hf k (Nat.lt_succ_self k)
    have hnon : 0 ≤ ‖d‖ := norm_nonneg _
    have hplus := mul_le_mul_of_nonneg_left (add_le_add ht hn) hnon
    have hmul : (1-‖d‖) * (C/(1-‖d‖)) = C := by
      field_simp [sub_ne_zero.mpr hd.ne']
    have hleft := mul_nonneg (sub_nonneg.mpr hd.le) (norm_nonneg a)
    have hright := mul_nonneg (sub_nonneg.mpr hd.le) hC
    simp only [stableState, norm_mul]
    exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hnon).trans (by nlinarith only [hplus, hmul, hleft, hright])

/-- Output of the modal update before applying the channel. -/
def modalState (modes gain seed : Mode → ℂ) (out : ℕ → ℂ) : ℕ → Mode → ℂ
  | 0, p => seed p
  | k+1, p => modes p * modalState modes gain seed out k p - gain p * out k

theorem modalState_closed (modes gain seed : Mode → ℂ) (out : ℕ → ℂ) (k : ℕ) (p : Mode) :
    modalState modes gain seed out k p =
      (modes p)^k * seed p -
        ∑ t ∈ Finset.range k, (modes p)^(k-t-1) * gain p * out t := by
  induction k with
  | zero => simp [modalState]
  | succ k ih =>
    simp only [modalState, ih, pow_succ, Finset.sum_range_succ, Nat.add_sub_cancel_left,
      Nat.sub_self, pow_zero, one_mul]
    rw [mul_sub, Finset.mul_sum]
    have e : ∑ j ∈ Finset.range k, modes p * (modes p ^ (k-j-1)*gain p*out j) =
        ∑ j ∈ Finset.range k, modes p ^ (k+1-j-1)*gain p*out j := by
      apply Finset.sum_congr rfl
      intro t ht
      have hh : t < k := Finset.mem_range.mp ht
      rw [show k+1-t-1 = (k-t-1)+1 by omega, pow_succ]
      ring
    rw [e]
    ring

/-- The natural estimate of the initial seed from the completed modal outputs. -/
def modalEstimate (modes gain : Mode → ℂ) (out : ℕ → ℂ) (k : ℕ) (p : Mode) : ℂ :=
  ∑ t ∈ Finset.range k, (modes p)⁻¹^(t+1) * gain p * out t

theorem modalEstimate_residual (modes gain seed : Mode → ℂ) (out : ℕ → ℂ) (k : ℕ)
    (p : Mode) (hp : modes p ≠ 0) :
    seed p - modalEstimate modes gain out k p =
      (modes p)⁻¹^k * modalState modes gain seed out k p := by
  rw [modalState_closed, mul_sub, Finset.mul_sum]
  have e : (modes p)⁻¹^k * ((modes p)^k * seed p) = seed p := by
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hp, one_pow, one_mul]
  rw [e, modalEstimate]
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  have hl := Finset.mem_range.mp ht
  have ee : (modes p)⁻¹^k * (modes p)^(k-t-1) = (modes p)⁻¹^(t+1) := by
    nth_rewrite 1 [show k = (t+1)+(k-t-1) by omega]
    rw [pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ hp, one_pow, mul_one]
  linear_combination -(gain p*out t)*ee


/-- Closed-loop state when the complex modal system is driven by additive noise. -/
def closedLoopState (modes gain seed : Mode → ℂ) (noise : ℕ → ℂ) : ℕ → Mode → ℂ
  | 0 => seed
  | t+1 => fun p =>
    modes p * closedLoopState modes gain seed noise t p -
      gain p * ((∑ q, closedLoopState modes gain seed noise t q) + noise t)

def closedLoopOutput (modes gain seed : Mode → ℂ) (noise : ℕ → ℂ) (t : ℕ) : ℂ :=
  (∑ p, closedLoopState modes gain seed noise t p) + noise t

theorem closedLoopState_eq_modalState (modes gain seed : Mode → ℂ) (noise : ℕ → ℂ) (t : ℕ) :
    closedLoopState modes gain seed noise t =
      modalState modes gain seed (closedLoopOutput modes gain seed noise) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext p
    simp only [closedLoopState, modalState, closedLoopOutput, ← ih]

private theorem precision_gain (modes : Mode → ℂ) (K : Matrix Mode Mode ℂ)
    (hinv : precisionMatrix modes * K = 1) (p : Mode) :
    (∑ q, precision modes p q * updateGain modes K q) = (star (modes p))⁻¹ := by
  let d : Mode → ℂ := fun q => (star (modes q))⁻¹
  have h := congrFun (congrArg (fun X : Matrix Mode Mode ℂ => X.mulVec d) hinv) p
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec] at h
  exact h

/-- In precision coordinates the closed loop is the product of scalar contractive
recursions. The gain used here is fixed and independent of messages and blocklength. -/
theorem closedLoopState_stable (modes : Mode → ℂ) (K : Matrix Mode Mode ℂ)
    (hmodes : ∀ p, 1 < ‖modes p‖)
    (hinv : precisionMatrix modes * K = 1)
    (seed : Mode → ℂ) (noise : ℕ → ℂ) (t : ℕ) (p : Mode) :
    (∑ q, precision modes p q * closedLoopState modes (updateGain modes K) seed noise t q) =
      stableState (star (modes p))⁻¹ (∑ q, precision modes p q * seed q) noise t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let x := closedLoopState modes (updateGain modes K) seed noise t
    let d := (star (modes p))⁻¹
    have hn : star (modes p) ≠ 0 := by
      exact norm_pos_iff.mp (by rw [norm_star]; exact zero_lt_one.trans (hmodes p))
    have hs (q : Mode) : precision modes p q * modes q = d * (precision modes p q + 1) := by
      change _ = (star (modes p))⁻¹ * _
      rw [← stein_precision hmodes p q, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
    unfold closedLoopState stableState
    change (∑ q, precision modes p q * (modes q * x q -
      updateGain modes K q * ((∑ l, x l)+noise t))) = _
    simp only [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, hs, mul_assoc d,
      ← Finset.mul_sum, add_mul, one_mul, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [precision_gain modes K hinv p, ← ih]
    change d*((∑ q, precision modes p q*x q) + ∑ q, x q) - d*((∑ q, x q)+noise t) =
      d*(∑ q, precision modes p q*x q)-d*noise t
    ring

/-- Recover the modal state from the stable coordinates via the stationary covariance. -/
theorem closedLoopState_from_stable (modes : Mode → ℂ) (K : Matrix Mode Mode ℂ)
    (hmodes : ∀ p, 1 < ‖modes p‖)
    (hinv : precisionMatrix modes * K = 1)
    (seed : Mode → ℂ) (noise : ℕ → ℂ) (t : ℕ) (p : Mode) :
    closedLoopState modes (updateGain modes K) seed noise t p =
      ∑ q, K p q * stableState (star (modes q))⁻¹ (∑ r, precision modes q r*seed r) noise t := by
  let M : Matrix Mode Mode ℂ := fun p q => precision modes p q
  have hKM : K*M = 1 := mul_eq_one_comm.mp hinv
  simp_rw [← closedLoopState_stable modes K hmodes hinv seed noise t]
  change _ = (K.mulVec (M.mulVec (closedLoopState modes (updateGain modes K) seed noise t))) p
  rw [Matrix.mulVec_mulVec, hKM, Matrix.one_mulVec]

theorem modalEstimate_closedLoop_bound (modes : Mode → ℂ) (K : Matrix Mode Mode ℂ)
    (hmodes : ∀ p, 1 < ‖modes p‖)
    (hinv : precisionMatrix modes * K = 1)
    (seed : Mode → ℂ) (noise : ℕ → ℂ) (t : ℕ) (p : Mode)
    {C : ℝ} (hC : 0 ≤ C) (hnoise : ∀ i < t, ‖noise i‖ ≤ C) :
    ‖seed p - modalEstimate modes (updateGain modes K)
        (closedLoopOutput modes (updateGain modes K) seed noise) t p‖ ≤
      ‖modes p‖⁻¹^t * (∑ q, ‖K p q‖ *
        (‖∑ r, precision modes q r * seed r‖ + C / (1-‖modes q‖⁻¹))) := by
  have hp := norm_pos_iff.mp (zero_lt_one.trans (hmodes p))
  rw [modalEstimate_residual _ _ _ _ _ _ hp, ← closedLoopState_eq_modalState]
  rw [norm_mul, norm_pow, norm_inv]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [closedLoopState_from_stable modes K hmodes hinv]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hd : ‖(star (modes q))⁻¹‖ < 1 := by
    rw [norm_inv, norm_star]
    exact inv_lt_one_of_one_lt₀ (hmodes q)
  simpa only [norm_inv, norm_star] using
    stableState_norm_le hd hC noise t hnoise


/-- Extend the completed real output pairs by zero beyond the block. -/
def pairedStream {k : ℕ} (y : Fin (k*2) → ℝ) (t : ℕ) : ℂ :=
  if h : t < k then pairOutput y ⟨t,h⟩ else 0

private theorem quadCoord_sum {ι : Type*} (r : Fin 2) (s : Finset ι) (f : ι → ℂ) :
    quadCoord r (∑ i ∈ s, f i) = ∑ i ∈ s, quadCoord r (f i) := by
  fin_cases r
  · exact map_sum Complex.reAddGroupHom f s
  · exact map_sum Complex.imAddGroupHom f s

private theorem quadCoord_sub (r : Fin 2) (z w : ℂ) :
    quadCoord r (z - w) = quadCoord r z - quadCoord r w := by
  fin_cases r <;> rfl

private theorem quadratures_add {k : ℕ} (y : Fin (k*2) → ℝ) (s : Fin k) :
    ∑ a, quadUnit a * (y (finProdFinEquiv (s,a)) : ℂ) = pairOutput y s := by
  apply Complex.ext <;> simp [quadUnit, pairOutput, Fin.sum_univ_two]

private theorem sum_fin_lt {k : ℕ} (t : Fin k) (f : ℕ → ℂ) :
    (∑ s : Fin k, if s < t then f s.val else 0) = ∑ u ∈ Finset.range t.val, f u := by
  rw [Finset.sum_fin_eq_sum_range]
  have eq : (∑ s ∈ Finset.range k, if h : s < k then if (⟨s,h⟩ : Fin k) < t then f s else 0 else 0) =
      ∑ s ∈ Finset.range k, if s < t.val then f s else 0 :=
    Finset.sum_congr rfl fun s hs => by simp [Finset.mem_range.mp hs, Fin.lt_def]
  rw [eq, ← Finset.sum_filter]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

private theorem fourModeFeedback_eval {k : ℕ} (modes gain : Mode → ℂ) (j : Sender)
    (t : Fin k) (r : Fin 2) (y : Fin (k*2) → ℝ) :
    (∑ l, fourModeFeedback modes gain j (finProdFinEquiv (t,r)) l * y l) =
      -quadCoord r (∑ u ∈ Finset.range t.val,
        modalGain modes gain j (t.val-u-1) * pairedStream y u) := by
  let v (s : Fin k) : ℂ := modalGain modes gain j (t.val-s.val-1)
  have hswap : (∑ l, fourModeFeedback modes gain j (finProdFinEquiv (t,r)) l * y l) =
      ∑ s : Fin k, ∑ a : Fin 2, (if s < t then -quadCoord r (v s * quadUnit a)*y
        (finProdFinEquiv (s,a)) else 0) := by
    let F (l : Fin k × Fin 2) : ℝ :=
      if l.1 < t then -quadCoord r (v l.1 * quadUnit l.2)*y (finProdFinEquiv l) else 0
    rw [← Fintype.sum_prod_type F]
    refine Fintype.sum_equiv finProdFinEquiv _ _ (fun l => ?_) |> Eq.symm
    by_cases hx : l.1 < t <;> simp [F, fourModeFeedback, v, hx]
  rw [hswap]
  have hr (s : Fin k) :
      (∑ a : Fin 2, if s < t then -quadCoord r (v s * quadUnit a)*y
        (finProdFinEquiv (s,a)) else 0) =
        -quadCoord r (if s < t then v s * pairOutput y s else 0) := by
    by_cases hs : s < t
    · simp only [hs, ite_eq_left, neg_mul, Finset.sum_neg_distrib]
      congr 1
      rw [← quadratures_add y s, Finset.mul_sum, quadCoord_sum]
      apply Finset.sum_congr rfl
      intro a _
      fin_cases r <;> simp [quadCoord, Complex.mul_re, Complex.mul_im] <;> ring
    · fin_cases r <;> simp [hs, quadCoord]
  simp_rw [hr, Finset.sum_neg_distrib, ← quadCoord_sum]
  congr 1
  let f (s : ℕ) := modalGain modes gain j (t.val-s-1) * pairedStream y s
  rw [← sum_fin_lt t f]
  apply congrArg (quadCoord r)
  exact Finset.sum_congr rfl fun s _ => by simp [f, v, pairedStream, s.isLt]

/-- The real encoder at each quadrature is exactly the sender's sum of the modal state. -/
theorem fourModeCode_enc_eq_modalState {k : ℕ} {M : Sender → ℕ}
    (modes gain : Mode → ℂ) (seed : (j : Sender) → Fin (M j) → Mode → ℂ)
    (dec : (j : Sender) → (Fin (k*2) → ℝ) → Fin (M j)) (hdec : ∀ j, Measurable (dec j))
    (j : Sender) (m : Fin (M j)) (t : Fin k) (r : Fin 2) (y : Fin (k*2) → ℝ) :
    (fourModeCode modes gain seed dec hdec).enc j (finProdFinEquiv (t,r)) m y =
      quadCoord r (∑ p ∈ modesOwned j, modalState modes gain (seed j m) (pairedStream y) t.val p) := by
  simp only [fourModeCode, fourModeSignal, Equiv.symm_apply_apply,
    fourModeFeedback_eval, ← sub_eq_add_neg, ← quadCoord_sub, modalState_closed,
    Finset.sum_sub_distrib]
  congr 2
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  simp [modalGain, Finset.sum_mul]

/-- Simultaneous Chebyshev control of a real AWGN block, valid at every blocklength. -/
theorem coordinate_noise_excess (n : ℕ) {N C : ℝ} (hN : 0 ≤ N) (hC : 0 < C) :
    awgnNoise n N {z | ∃ i : Fin n, C < |z i|} ≤
      (n : ℝ≥0∞) * ENNReal.ofReal (N/C^2) := by
  have hi (i : Fin n) :
      awgnNoise n N {z : Fin n → ℝ | C < |z i|} ≤ ENNReal.ofReal (N/C^2) := by
    let μ := gaussianReal 0 N.toNNReal
    have h : MeasurePreserving (fun z : Fin n → ℝ => z i) (awgnNoise n N) μ :=
      measurePreserving_eval (fun _ => μ) i
    have hm : MeasurableSet {z : ℝ | C < |z|} := measurableSet_lt measurable_const (by fun_prop)
    change (awgnNoise n N) ((fun z : Fin n → ℝ => z i) ⁻¹' {z : ℝ | C < |z|}) ≤ _
    rw [h.measure_preimage hm.nullMeasurableSet]
    have hc := meas_ge_le_variance_div_sq (μ := μ) (X := fun z : ℝ => z)
      (memLp_id_gaussianReal 2) hC
    rw [integral_id_gaussianReal, variance_fun_id_gaussianReal, Real.coe_toNNReal _ hN] at hc
    simp only [sub_zero] at hc
    refine (measure_mono ?_).trans hc
    intro z hz
    exact (show C < |z| from hz).le
  have hset : {z : Fin n → ℝ | ∃ i : Fin n, C < |z i|} =
      ⋃ i : Fin n, {z : Fin n → ℝ | C < |z i|} := by ext z; simp
  rw [hset]
  refine (measure_iUnion_le _).trans ?_
  rw [tsum_fintype]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)


def modeDecay (modes : Mode → ℂ) (p : Mode) : ℂ := (star (modes p))⁻¹

theorem modeDecay_contracts {modes : Mode → ℂ} (hmodes : ∀ p, 1 < ‖modes p‖) (p : Mode) :
    ‖modeDecay modes p‖ < 1 := by
  rw [modeDecay, norm_inv, norm_star]
  exact inv_lt_one_of_one_lt₀ (hmodes p)

theorem stableState_closed (d a : ℂ) (noise : ℕ → ℂ) (t : ℕ) :
    stableState d a noise t =
      d^t * a - ∑ u ∈ Finset.range t, d^(t-u) * noise u := by
  induction t with
  | zero => simp [stableState]
  | succ t ih =>
    rw [stableState, ih, mul_sub, mul_sub, Finset.mul_sum, Finset.sum_range_succ]
    have e : (∑ u ∈ Finset.range t, d * (d^(t-u)*noise u)) =
        ∑ u ∈ Finset.range t, d^(t+1-u)*noise u := by
      apply Finset.sum_congr rfl
      intro u hu
      have ht := Finset.mem_range.mp hu
      rw [show t+1-u = (t-u)+1 by omega, pow_succ]
      ring
    rw [e, pow_succ, show t+1-t = 1 by omega, pow_one]
    ring

private theorem precision_geometric (modes : Mode → ℂ) (hmodes : ∀ p, 1 < ‖modes p‖)
    (p q : Mode) :
    HasSum (fun t : ℕ => modeDecay modes p ^ (t+1)*star (modeDecay modes q ^ (t+1)))
      (precision modes p q) := by
  let d := modeDecay modes p*star (modeDecay modes q)
  have hd : ‖d‖ < 1 := by
    change ‖modeDecay modes p * star (modeDecay modes q)‖ < 1
    rw [norm_mul, norm_star]
    exact mul_lt_one_of_nonneg_of_lt_one_right (modeDecay_contracts hmodes p).le (norm_nonneg _)
      (modeDecay_contracts hmodes q)
  have he := (hasSum_geometric_of_norm_lt_one hd).mul_left d
  have hv : d*(1-d)⁻¹ = precision modes p q := by
    let z := star (modes p)*modes q
    have hz : z ≠ 0 := by
      have hp : modes p ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans (hmodes p))
      exact mul_ne_zero (by simpa using hp)
        (norm_pos_iff.mp (zero_lt_one.trans (hmodes q)))
    have hh : z-1 ≠ 0 := sub_ne_zero.mpr (mode_product_ne_one hmodes p q)
    have hdz : d = z⁻¹ := by
      change (star (modes p))⁻¹ * star ((star (modes q))⁻¹) =
        (star (modes p)*modes q)⁻¹
      rw [star_inv₀, star_star, mul_inv]
    have hid : 1-z⁻¹ ≠ 0 := by
      intro h
      have h' : d = 1 := by rw [hdz]; linear_combination -h
      rw [h', norm_one] at hd
      exact (lt_irrefl _ hd)
    rw [hdz]
    change z⁻¹*(1-z⁻¹)⁻¹ = (z-1)⁻¹
    field_simp [hz, hh, hid]
  rw [hv] at he
  convert he using 1
  funext t
  rw [star_pow, ← mul_pow]
  exact pow_succ' d t

/-- The modal impulse-response energy is the quadratic form of the steady precision.
In particular, the contribution of a finite noise history is bounded by that form. -/
theorem modal_impulse_energy (modes : Mode → ℂ) (hmodes : ∀ p, 1 < ‖modes p‖)
    (a : Mode → ℂ) :
    HasSum (fun t : ℕ => ‖∑ p, a p * modeDecay modes p ^ (t+1)‖^2)
      (∑ p, ∑ q, a p * precision modes p q * star (a q)).re := by
  have h (p q : Mode) :=
    ((precision_geometric modes hmodes p q).mul_left (a p)).mul_right (star (a q))
  have he := hasSum_sum (s := Finset.univ) (fun p _ =>
    hasSum_sum (s := Finset.univ) (fun q _ => h p q))
  have hr := Complex.reCLM.hasSum he
  convert hr using 1
  funext t
  change ‖∑ p, a p * modeDecay modes p ^ (t+1)‖^2 = Complex.re _
  have hprod : ((∑ p, a p*modeDecay modes p^(t+1)) *
      star (∑ q, a q*modeDecay modes q^(t+1))) =
      ∑ p, ∑ q, (a p * (modeDecay modes p^(t+1)*star (modeDecay modes q^(t+1)))) *
        star (a q) := by
    rw [star_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, star_mul]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    ring
  rw [← hprod, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  rfl

private theorem precisionMatrix_hermitian (modes : Mode → ℂ) :
    (precisionMatrix modes).conjTranspose = precisionMatrix modes := by
  ext p q : 1
  change star (precision modes q p) = precision modes p q
  simp only [precision, star_inv₀, star_sub, star_mul, star_star, star_one, mul_comm (modes q)]

private theorem inversePrecision_hermitian {modes : Mode → ℂ} {K : Matrix Mode Mode ℂ}
    (hinv : precisionMatrix modes * K = 1) : K.conjTranspose = K := by
  have hh := congrArg Matrix.conjTranspose hinv
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_one, precisionMatrix_hermitian] at hh
  calc
    _ = K.conjTranspose*(precisionMatrix modes*K) := by rw [hinv, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, hh, Matrix.one_mul]

/-- With the exact inverse precision, the stationary noise energy in each sender row
equals the diagonal entry of the rational covariance. -/
theorem fourMode_stationary_energy {β γ : ℝ} (hβ : 1 < β) (hγ : 1 < γ) (j : Sender) :
    HasSum (fun t : ℕ => ‖∑ q, (∑ p ∈ modesOwned j, modalCovariance β γ p q) *
        modeDecay (fourModes β γ) q ^ (t+1)‖^2)
      (covariance (β^2) (γ^2) j j) := by
  let K := modalCovariance β γ
  let modes := fourModes β γ
  let M := precisionMatrix modes
  let a (q : Mode) := ∑ p ∈ modesOwned j, K p q
  have hinv : M*K = 1 := modalPrecision_mul_covariance hβ hγ
  have hKM : K*M = 1 := mul_eq_one_comm.mp hinv
  have hh := inversePrecision_hermitian hinv
  have h := modal_impulse_energy modes (fourModes_unstable hβ hγ) a
  have hstar (r : Mode) : star (a r) = ∑ p ∈ modesOwned j, K r p := by
    have e (p : Mode) : star (K p r) = K r p :=
      congrFun (congrFun hh r) p
    simp only [a, star_sum, e]
  have hmat : (∑ q, ∑ r, a q * precision modes q r * star (a r)) = userMoment K j j := by
    let f (q r x y : Mode) := (K x q*precision modes q r)*K r y
    calc
      _ = ∑ q, ∑ r, ∑ x ∈ modesOwned j, ∑ y ∈ modesOwned j, f q r x y := by
        apply Finset.sum_congr rfl
        intro q _
        apply Finset.sum_congr rfl
        intro r _
        rw [hstar]
        change (∑ x ∈ modesOwned j, K x q)*precision modes q r*(∑ y ∈ modesOwned j,K r y) = _
        simp only [Finset.sum_mul, Finset.mul_sum, f]
        exact Finset.sum_comm
      _ = ∑ q, ∑ x ∈ modesOwned j, ∑ r, ∑ y ∈ modesOwned j, f q r x y :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x ∈ modesOwned j, ∑ q, ∑ r, ∑ y ∈ modesOwned j, f q r x y := Finset.sum_comm
      _ = ∑ x ∈ modesOwned j, ∑ q, ∑ y ∈ modesOwned j, ∑ r, f q r x y :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x ∈ modesOwned j, ∑ y ∈ modesOwned j, ∑ q, ∑ r, f q r x y :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x ∈ modesOwned j, ∑ y ∈ modesOwned j, (K*M*K) x y := by
        rw [Matrix.mul_assoc]
        simp only [Matrix.mul_apply, Finset.mul_sum, f, M, precisionMatrix, Matrix.of_apply, mul_assoc]
      _ = _ := by simp [hKM, userMoment]
  have he := congrArg Complex.re (modalUserMoment (β := β) hγ j j)
  change (userMoment K j j).re = _ at he
  change _ = Complex.re (↑(covariance (β^2) (γ^2) j j) : ℂ) at he
  rw [Complex.ofReal_re] at he
  rw [hmat, he] at h
  exact h


private theorem modalState_congr (modes gain seed : Mode → ℂ) (a b : ℕ → ℂ) (t : ℕ)
    (ht : ∀ u < t, a u = b u) : modalState modes gain seed a t = modalState modes gain seed b t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext p
    simp only [modalState, ih (fun u hu => ht u (Nat.lt_succ_of_lt hu)), ht t (Nat.lt_succ_self _)]

private theorem modalState_seed_eq (modes gain seed seed' : Mode → ℂ) (out : ℕ → ℂ)
    (p : Mode) (h : seed p = seed' p) (t : ℕ) :
    modalState modes gain seed out t p = modalState modes gain seed' out t p := by
  simp only [modalState_closed, h]

/-- The realized real code output is the realification of the noisy closed-loop state. -/
theorem fourModeCode_output_eq_closedLoop {k : ℕ} {M : Sender → ℕ}
    (modes g : Mode → ℂ) (seed : (j : Sender) → Fin (M j) → Mode → ℂ)
    (dec : (j : Sender) → (Fin (k*2) → ℝ) → Fin (M j)) (hdec : ∀ j, Measurable (dec j))
    (m : (j : Sender) → Fin (M j)) (z : Fin (k*2) → ℝ) (t : Fin k) :
    pairOutput ((fourModeCode modes g seed dec hdec).output m z) t =
      closedLoopOutput modes g (fun p => seed (owner p) (m (owner p)) p) (pairedStream z) t.val := by
  let C := fourModeCode modes g seed dec hdec
  let a (p : Mode) := seed (owner p) (m (owner p)) p
  let v := closedLoopOutput modes g a (pairedStream z)
  let y (i : Fin (k*2)) := quadCoord (finProdFinEquiv.symm i).2 (v (finProdFinEquiv.symm i).1.val)
  have hy (u : ℕ) (hu : u < k) : pairedStream y u = v u := by
    simp only [pairedStream, dif_pos hu, pairOutput, y, Equiv.symm_apply_apply]
    apply Complex.ext <;> rfl
  have hC : IsStrictlyCausal (fun i y => ∑ j, C.enc j i (m j) y) :=
    fun i y y' hh => Finset.sum_congr rfl fun j _ => C.causal j i (m j) y y' hh
  have he : y = C.output m z := by
    apply causalOutput_unique hC z
    intro i
    obtain ⟨⟨u,r⟩, rfl⟩ := finProdFinEquiv.surjective i
    change y (finProdFinEquiv (u,r)) = (∑ j, C.enc j (finProdFinEquiv (u,r)) (m j) y)+z _
    simp only [y, Equiv.symm_apply_apply, C, fourModeCode_enc_eq_modalState, ← quadCoord_sum]
    change quadCoord r (v u.val) =
      quadCoord r (∑ j, ∑ p ∈ modesOwned j, modalState modes g (seed j (m j)) (pairedStream y) u.val p) +
        z (finProdFinEquiv (u,r))
    have hseed (j : Sender) :
        (∑ p ∈ modesOwned j, modalState modes g (seed j (m j)) (pairedStream y) u.val p) =
          ∑ p ∈ modesOwned j, closedLoopState modes g a (pairedStream z) u.val p := by
      apply Finset.sum_congr rfl
      intro p hp
      have hj : owner p = j := (Finset.mem_filter.mp hp).2
      rw [modalState_seed_eq modes g _ a _ p (by subst j; rfl)]
      rw [modalState_congr modes g a _ v u.val (fun u' hu' => hy u' (hu'.trans u.isLt))]
      rw [closedLoopState_eq_modalState]
    simp_rw [hseed]
    have hsum : (∑ j, ∑ p ∈ modesOwned j, closedLoopState modes g a (pairedStream z) u.val p) =
        ∑ p, closedLoopState modes g a (pairedStream z) u.val p :=
      Fintype.sum_fiberwise owner _
    rw [hsum, ← quadCoord_pairOutput z u]
    have hw : v u.val = (∑ p, closedLoopState modes g a (pairedStream z) u.val p) +
        pairOutput z u := by simp [v, closedLoopOutput, pairedStream, u.isLt]
    rw [hw]
    fin_cases r <;> rfl
  rw [← he]
  simpa only [pairedStream, dif_pos t.isLt, Fin.eta] using hy t.val t.isLt


/-- Exact second moment of a real affine combination of independent AWGN coordinates. -/
theorem awgn_affine_sq {n : ℕ} {N : ℝ} (hN : 0 ≤ N) (c : ℝ) (b : Fin n → ℝ)
    (s : Finset (Fin n)) :
    Integrable (fun z : Fin n → ℝ => (c+∑ i ∈ s, b i*z i)^2) (awgnNoise n N) ∧
      (∫ z : Fin n → ℝ, (c+∑ i ∈ s, b i*z i)^2 ∂awgnNoise n N) =
        c^2+N*∑ i ∈ s, b i^2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let f (z : Fin n → ℝ) := c+∑ k ∈ s, b k*z k
    have hf : Measurable f := by
      refine measurable_const.add (Finset.measurable_sum _ (fun k _ => ?_))
      exact measurable_const.mul (measurable_pi_apply k)
    have hi_indep (z z' : Fin n → ℝ) (h : ∀ k ≠ i, z k = z' k) : f z = f z' := by
      unfold f
      rw [Finset.sum_congr rfl (fun k hk => by rw [h k (fun hh => hi (hh ▸ hk))])]
    have hx := integral_mul_coord_eq_zero_of_indep_coord i f hf hi_indep ih.1
    have hc := (integrable_sq_coord_awgnNoise N i).const_mul ((b i)^2)
    have hd := hx.1.const_mul (2*b i)
    have e (z : Fin n → ℝ) :
        (c+∑ k ∈ insert i s, b k*z k)^2 =
          (f z)^2+(2*b i)*(f z*z i)+(b i)^2*(z i)^2 := by
      rw [Finset.sum_insert hi]
      dsimp [f]
      ring
    simp_rw [e]
    refine ⟨(ih.1.add hd).add hc, ?_⟩
    have hfs : Integrable (fun z => f z^2) (awgnNoise n N) := ih.1
    have hsum : Integrable (fun z : Fin n → ℝ => f z^2+(2*b i)*(f z*z i)) (awgnNoise n N) :=
      hfs.add hd
    rw [integral_add hsum hc, integral_add hfs hd,
      integral_const_mul, integral_const_mul, hx.2, integral_sq_coord_awgnNoise hN]
    dsimp only [f]
    rw [ih.2,
      Finset.sum_insert hi]
    ring


/-- The two real quadratures of a complex affine response contribute the same
coefficient energy, one copy for each real use. -/
theorem awgn_pair_affine_sq {k : ℕ} {N : ℝ} (hN : 0 ≤ N) (r : Fin 2)
    (c : ℂ) (b : Fin k → ℂ) :
    let x := fun z : Fin (k*2) → ℝ => quadCoord r (c+∑ u, b u*pairOutput z u)
    Integrable (fun z => (x z)^2) (awgnNoise (k*2) N) ∧
      (∫ z, x z^2 ∂awgnNoise (k*2) N) = (quadCoord r c)^2+N*∑ u, ‖b u‖^2 := by
  let A (i : Fin (k*2)) : ℝ :=
    quadCoord r (b (finProdFinEquiv.symm i).1*quadUnit (finProdFinEquiv.symm i).2)
  have he (z : Fin (k*2) → ℝ) :
      quadCoord r (c+∑ u, b u*pairOutput z u) = quadCoord r c + ∑ i, A i*z i := by
    have hAdd (x y : ℂ) : quadCoord r (x+y) = quadCoord r x+quadCoord r y := by
      fin_cases r <;> rfl
    rw [hAdd, quadCoord_sum]
    congr 1
    calc
      _ = ∑ u : Fin k, ∑ a : Fin 2, A (finProdFinEquiv (u,a))*z (finProdFinEquiv (u,a)) := by
        apply Finset.sum_congr rfl
        intro u _
        rw [← quadratures_add z u, Finset.mul_sum, quadCoord_sum]
        apply Finset.sum_congr rfl
        intro a _
        simp only [A, Equiv.symm_apply_apply, mul_assoc]
        fin_cases r <;> simp [quadCoord, Complex.mul_re, Complex.mul_im] <;> ring
      _ = _ := by
        rw [← Fintype.sum_prod_type (fun ua : Fin k × Fin 2 => A (finProdFinEquiv ua)*z (finProdFinEquiv ua))]
        exact Fintype.sum_equiv finProdFinEquiv _ _ (fun _ => rfl)
  have hs : (∑ i, (A i)^2) = ∑ u, ‖b u‖^2 := by
    calc
      _ = ∑ u : Fin k, ∑ a : Fin 2, A (finProdFinEquiv (u,a))^2 := by
        rw [← Fintype.sum_prod_type (fun ua : Fin k × Fin 2 => A (finProdFinEquiv ua)^2)]
        exact (Fintype.sum_equiv finProdFinEquiv _ _ (fun _ => rfl)).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro u _
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [A, Equiv.symm_apply_apply]
        fin_cases r <;> simp [quadUnit, quadCoord, Fin.sum_univ_two] <;> ring
  dsimp only
  simp_rw [he]
  rw [← hs]
  exact awgn_affine_sq hN (quadCoord r c) A Finset.univ

set_option maxHeartbeats 1500000 in
/-- User row of a finite closed-loop response, with the deterministic transient
and the noise coefficients given explicitly. -/
theorem closedLoop_sender_affine (modes : Mode → ℂ) (K : Matrix Mode Mode ℂ)
    (hmodes : ∀ p, 1 < ‖modes p‖) (hinv : precisionMatrix modes*K = 1)
    (seed : Mode → ℂ) (noise : ℕ → ℂ) (j : Sender) (t : ℕ) :
    (∑ p ∈ modesOwned j, closedLoopState modes (updateGain modes K) seed noise t p) =
      (∑ p ∈ modesOwned j, ∑ q, K p q * (modeDecay modes q)^t *
        (∑ r, precision modes q r*seed r)) -
      ∑ u ∈ Finset.range t, (∑ q, (∑ p ∈ modesOwned j, K p q)*
        (modeDecay modes q)^(t-u))*noise u := by
  simp_rw [closedLoopState_from_stable modes K hmodes hinv, stableState_closed,
    mul_sub, Finset.sum_sub_distrib]
  refine congrArg₂ (· - ·) ?_ ?_
  · apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    unfold modeDecay
    ring
  · simp only [Finset.mul_sum, Finset.sum_mul]
    conv_lhs =>
      arg 2
      intro p
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_comm]
    simp only [modeDecay, mul_assoc]


section FiniteDecoder

variable {X I : Type*} [MeasurableSpace X] [Finite I]

noncomputable def capturedMessage (fallback : I) (capture : I → Set X) (x : X) : I := by
  classical
  exact if h : ∃ i, x ∈ capture i then Classical.choose h else fallback

theorem capturedMessage_eq (fallback : I) (capture : I → Set X)
    (hd : ∀ i j x, x ∈ capture i → x ∈ capture j → i = j)
    (i : I) {x : X} (hi : x ∈ capture i) : capturedMessage fallback capture x = i := by
  have h : ∃ k, x ∈ capture k := ⟨i,hi⟩
  rw [capturedMessage, dite_eq_left h]
  exact hd _ i x (Classical.choose_spec h) hi

theorem measurable_capturedMessage (fallback : I) (capture : I → Set X)
    (hm : ∀ i, MeasurableSet (capture i))
    (hd : ∀ i j x, x ∈ capture i → x ∈ capture j → i = j) [MeasurableSpace I] :
    Measurable (capturedMessage fallback capture) := by
  classical
  apply measurable_to_countable'
  intro i
  let s : Set X := ⋃ j, capture j
  have hms : MeasurableSet s := MeasurableSet.iUnion hm
  by_cases h : i = fallback
  · have he : capturedMessage fallback capture ⁻¹' {i} = capture i ∪ sᶜ := by
      ext x
      by_cases hx : x ∈ s
      · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union,
          Set.mem_compl_iff, hx, not_true_eq_false, or_false, capturedMessage_eq fallback capture hd j hj]
        exact ⟨fun hj' => hj' ▸ hj, fun hi => hd j i x hj hi⟩
      · have hno : ¬∃ j, x ∈ capture j := fun e => hx (Set.mem_iUnion.mpr e)
        simp [capturedMessage, hno, h, hx]
    rw [he]
    exact (hm i).union hms.compl
  · have he : capturedMessage fallback capture ⁻¹' {i} = capture i := by
      ext x
      by_cases hx : x ∈ s
      · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
        simp only [Set.mem_preimage, Set.mem_singleton_iff, capturedMessage_eq fallback capture hd j hj]
        exact ⟨fun hj' => hj' ▸ hj, fun hi => hd j i x hj hi⟩
      · have hno : ¬∃ j, x ∈ capture j := fun e => hx (Set.mem_iUnion.mpr e)
        simp [capturedMessage, hno, Ne.symm h, show x ∉ capture i from fun hi => hno ⟨i,hi⟩]
    rw [he]
    exact hm i

end FiniteDecoder

theorem measurable_modalEstimate {k : ℕ} (modes gain : Mode → ℂ) (p : Mode) :
    Measurable (fun y : Fin (k*2) → ℝ => modalEstimate modes gain (pairedStream y) k p) := by
  unfold modalEstimate
  apply Finset.measurable_sum
  intro u hu
  have hh := Finset.mem_range.mp hu
  simp only [pairedStream, dite_eq_left hh]
  apply measurable_const.mul
  change Measurable (fun y : Fin (k*2) → ℝ => Complex.equivRealProdCLM.symm
    (y (finProdFinEquiv ((⟨u,hh⟩ : Fin k),0)), y (finProdFinEquiv ((⟨u,hh⟩ : Fin k),1))))
  exact Complex.equivRealProdCLM.symm.continuous.measurable.comp
    ((measurable_pi_apply _).prodMk (measurable_pi_apply _))

private theorem pairedStream_norm_le {k : ℕ} (z : Fin (k*2) → ℝ) {C : ℝ}
    (hz : ∀ i, |z i| ≤ C) (u : ℕ) (hu : u < k) :
    ‖pairedStream z u‖ ≤ 2*C := by
  simp only [pairedStream, dite_eq_left hu]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by
    have ha := hz (finProdFinEquiv ((⟨u,hu⟩ : Fin k),0))
    have hb := hz (finProdFinEquiv ((⟨u,hu⟩ : Fin k),1))
    change |z (finProdFinEquiv ((⟨u,hu⟩ : Fin k),0))| +
      |z (finProdFinEquiv ((⟨u,hu⟩ : Fin k),1))| ≤ 2*C
    linarith only [ha,hb])

/-- The modal decoding error bound applies to the output of the actual finite real
feedback code, on the event that all real noise coordinates are bounded. -/
theorem fourModeCode_modal_error_bound {k : ℕ} {M : Sender → ℕ}
    (modes : Mode → ℂ) (K : Matrix Mode Mode ℂ)
    (hmodes : ∀ p, 1 < ‖modes p‖) (hinv : precisionMatrix modes*K = 1)
    (seed : (j : Sender) → Fin (M j) → Mode → ℂ)
    (dec : (j : Sender) → (Fin (k*2) → ℝ) → Fin (M j)) (hdec : ∀ j, Measurable (dec j))
    (m : (j : Sender) → Fin (M j)) (z : Fin (k*2) → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hz : ∀ i, |z i| ≤ C) (p : Mode) :
    let g := updateGain modes K
    let a := fun q => seed (owner q) (m (owner q)) q
    let y := (fourModeCode modes g seed dec hdec).output m z
    ‖a p-modalEstimate modes g (pairedStream y) k p‖ ≤
      ‖modes p‖⁻¹^k * (∑ q, ‖K p q‖ *
        (‖∑ r, precision modes q r*a r‖ + 2*C/(1-‖modes q‖⁻¹))) := by
  dsimp only
  let g := updateGain modes K
  let a (q : Mode) := seed (owner q) (m (owner q)) q
  let y := (fourModeCode modes g seed dec hdec).output m z
  let v := closedLoopOutput modes g a (pairedStream z)
  have hv (u : ℕ) (hu : u < k) : pairedStream y u = v u := by
    rw [pairedStream, dite_eq_left hu]
    exact fourModeCode_output_eq_closedLoop modes g seed dec hdec m z ⟨u,hu⟩
  have he : modalEstimate modes g (pairedStream y) k p = modalEstimate modes g v k p := by
    unfold modalEstimate
    exact Finset.sum_congr rfl fun u hu => by rw [hv u (Finset.mem_range.mp hu)]
  change ‖a p-modalEstimate modes g (pairedStream y) k p‖ ≤ _
  rw [he]
  exact modalEstimate_closedLoop_bound modes K hmodes hinv a (pairedStream z) k p
    (by positivity) (fun u hu => pairedStream_norm_le z hz u hu)


theorem fourModeCode_input_eq_closedLoop {k : ℕ} {M : Sender → ℕ}
    (modes g : Mode → ℂ) (seed : (j : Sender) → Fin (M j) → Mode → ℂ)
    (dec : (j : Sender) → (Fin (k*2) → ℝ) → Fin (M j)) (hdec : ∀ j, Measurable (dec j))
    (m : (j : Sender) → Fin (M j)) (z : Fin (k*2) → ℝ) (t : Fin k) (r : Fin 2) (j : Sender) :
    (fourModeCode modes g seed dec hdec).input j m z (finProdFinEquiv (t,r)) =
      quadCoord r (∑ p ∈ modesOwned j, closedLoopState modes g
        (fun p => seed (owner p) (m (owner p)) p) (pairedStream z) t.val p) := by
  let C := fourModeCode modes g seed dec hdec
  let a (p : Mode) := seed (owner p) (m (owner p)) p
  let v := closedLoopOutput modes g a (pairedStream z)
  unfold MacFeedbackCode.input
  rw [fourModeCode_enc_eq_modalState]
  apply congrArg (quadCoord r)
  apply Finset.sum_congr rfl
  intro p hp
  have hj : owner p = j := (Finset.mem_filter.mp hp).2
  rw [modalState_seed_eq modes g _ a _ p (by subst j; rfl)]
  rw [modalState_congr modes g a _ v t.val (fun u hu => ?_)]
  · rw [closedLoopState_eq_modalState]
  · have h := hu.trans t.isLt
    rw [pairedStream, dite_eq_left h]
    exact fourModeCode_output_eq_closedLoop modes g seed dec hdec m z ⟨u,h⟩

/-- The deterministic part of sender `j`'s stable state at pair `t`. -/
def senderTransient (modes : Mode → ℂ) (K : Matrix Mode Mode ℂ) (seed : Mode → ℂ)
    (j : Sender) (t : ℕ) : ℂ :=
  ∑ p ∈ modesOwned j, ∑ q, K p q * (modeDecay modes q)^t *
    (∑ r, precision modes q r*seed r)

def senderImpulse (modes : Mode → ℂ) (K : Matrix Mode Mode ℂ) (j : Sender) (d : ℕ) : ℂ :=
  ∑ q, (∑ p ∈ modesOwned j, K p q) * (modeDecay modes q)^d

/-- Each real use has expected energy bounded by the stationary budget plus
the square of its own deterministic transient, for every fixed message tuple. -/
theorem fourModeCode_use_energy {β γ N : ℝ} (hβ : 1 < β) (hγ : 1 < γ) (hN : 0 ≤ N)
    {k : ℕ} {M : Sender → ℕ}
    (seed : (j : Sender) → Fin (M j) → Mode → ℂ)
    (dec : (j : Sender) → (Fin (k*2) → ℝ) → Fin (M j)) (hdec : ∀ j, Measurable (dec j))
    (m : (j : Sender) → Fin (M j)) (t : Fin k) (r : Fin 2) (j : Sender) :
    let modes := fourModes β γ
    let K := modalCovariance β γ
    let C := fourModeCode modes (updateGain modes K) seed dec hdec
    let a := fun p => seed (owner p) (m (owner p)) p
    let f := fun z => (C.input j m z (finProdFinEquiv (t,r)))^2
    Integrable f (awgnNoise (k*2) N) ∧
      (∫ z, f z ∂awgnNoise (k*2) N) ≤
        (quadCoord r (senderTransient modes K a j t.val))^2+
          N*covariance (β^2) (γ^2) j j := by
  dsimp only
  let modes := fourModes β γ
  let K := modalCovariance β γ
  let C := fourModeCode modes (updateGain modes K) seed dec hdec
  let a (p : Mode) := seed (owner p) (m (owner p)) p
  let d := senderTransient modes K a j t.val
  let b (u : Fin k) : ℂ := if u < t then -senderImpulse modes K j (t.val-u.val) else 0
  have hM : precisionMatrix modes * K = 1 := modalPrecision_mul_covariance hβ hγ
  have hB (z : Fin (k*2) → ℝ) : C.input j m z (finProdFinEquiv (t,r)) =
      quadCoord r (d+∑ u, b u * pairOutput z u) := by
    rw [fourModeCode_input_eq_closedLoop, closedLoop_sender_affine modes K (fourModes_unstable hβ hγ) hM]
    apply congrArg (quadCoord r)
    change d - (∑ u ∈ Finset.range t.val,
      senderImpulse modes K j (t.val-u)*pairedStream z u) = _
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    rw [← sum_fin_lt t (fun u => -(senderImpulse modes K j (t.val-u)*pairedStream z u))]
    exact Finset.sum_congr rfl fun u _ => by
      by_cases hu : u < t <;> simp [b, hu, pairedStream, u.isLt]
  have hmoment := awgn_pair_affine_sq hN r d b
  have hsum : (∑ u, ‖b u‖^2) ≤ covariance (β^2) (γ^2) j j := by
    let f (l : ℕ) := ‖senderImpulse modes K j (l+1)‖^2
    have hf : HasSum f (covariance (β^2) (γ^2) j j) := fourMode_stationary_energy hβ hγ j
    have hEq : (∑ u, ‖b u‖^2) = ∑ l ∈ Finset.range t.val, f l := by
      rw [← Finset.sum_range_reflect f t.val, Finset.sum_fin_eq_sum_range]
      have hEq' : (∑ i ∈ Finset.range k, if h : i < k then ‖b ⟨i,h⟩‖^2 else 0) =
          ∑ i ∈ Finset.range k, if i < t.val then f (t.val-1-i) else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        have hh := Finset.mem_range.mp hi
        by_cases hs : i < t.val
        · have hst : (⟨i,hh⟩ : Fin k) < t := hs
          simp only [dite_eq_left hh, ite_eq_left hs, b, ite_eq_left hst, norm_neg, f]
          rw [show t.val-1-i+1 = t.val-i by omega]
        · have hst : ¬(⟨i,hh⟩ : Fin k) < t := hs
          simp only [dite_eq_left hh, ite_eq_right hs, b, ite_eq_right hst, norm_zero]
          norm_num
      rw [hEq', ← Finset.sum_filter]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hEq, ← hf.tsum_eq]
    exact hf.summable.sum_le_tsum _ fun _ _ => sq_nonneg _
  change Integrable (fun z => (C.input j m z (finProdFinEquiv (t,r)))^2) (awgnNoise (k*2) N) ∧
    (∫ z, (C.input j m z (finProdFinEquiv (t,r)))^2 ∂awgnNoise (k*2) N) ≤ _
  simp only [hB]
  exact ⟨hmoment.1, hmoment.2.le.trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hsum hN) _)⟩


def senderDimension (j : Sender) : ℕ := if j = 0 then 4 else 2

abbrev SeedCoordinates (j : Sender) := {p : Mode // p ∈ modesOwned j} × Fin 2

theorem seedCoordinates_card (j : Sender) : Fintype.card (SeedCoordinates j) = senderDimension j := by
  change Fintype.card (↥(modesOwned j) × Fin 2) = _
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
  fin_cases j <;> decide

/-- Use an initial segment of the square product grid when the prescribed message count
is smaller than the full grid. -/
def gridDigits {M L : ℕ} {j : Sender} (hM : M ≤ L^(senderDimension j)) :
    Fin M ↪ (SeedCoordinates j → Fin L) :=
  (Fin.castLEEmb hM).trans (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_fun, Fintype.card_fin, seedCoordinates_card])).symm.toEmbedding

def gridSeed {M L : ℕ} {j : Sender} (hM : M ≤ L^(senderDimension j))
    (m : Fin M) (p : Mode) : ℂ :=
  if h : p ∈ modesOwned j then
    ⟨(gridDigits hM m (⟨p,h⟩,0)).val/(L : ℝ),
      (gridDigits hM m (⟨p,h⟩,1)).val/(L : ℝ)⟩
  else 0

theorem gridSeed_norm {M L : ℕ} {j : Sender} (hL : 0 < L)
    (hM : M ≤ L^(senderDimension j)) (m : Fin M) (p : Mode) :
    ‖gridSeed hM m p‖ ≤ 2 := by
  have hl : (0 : ℝ) < L := by positivity
  by_cases h : p ∈ modesOwned j
  · rw [gridSeed, dite_eq_left h]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have hr (i : Fin 2) : |(gridDigits hM m (⟨p,h⟩,i)).val/(L : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (by positivity), div_le_one hl]
      exact_mod_cast (gridDigits hM m (⟨p,h⟩,i)).isLt.le
    change _ ≤ (2 : ℝ)
    exact (add_le_add (hr 0) (hr 1)).trans_eq (by norm_num)
  · simp [gridSeed, h]

private theorem gridCoord_separated {L : ℕ} (hL : 0 < L) {x y : Fin L} (hne : x ≠ y) :
    1/(L : ℝ) ≤ |(x.val : ℝ)/L-(y.val : ℝ)/L| := by
  have hl : (0 : ℝ) < L := by positivity
  rw [← sub_div, abs_div, abs_of_pos hl, div_le_div_iff_of_pos_right hl]
  have hne' : x.val ≠ y.val := fun e => hne (Fin.ext e)
  rcases lt_or_gt_of_ne hne' with h | h
  · have ha : (x.val : ℝ)+1 ≤ y.val := by exact_mod_cast Nat.succ_le_of_lt h
    rw [abs_of_nonpos (by linarith only [ha])]
    linarith only [ha]
  · have ha : (y.val : ℝ)+1 ≤ x.val := by exact_mod_cast Nat.succ_le_of_lt h
    rw [abs_of_nonneg (by linarith only [ha])]
    linarith only [ha]

theorem gridSeed_separated {M L : ℕ} {j : Sender} (hL : 0 < L)
    (hM : M ≤ L^(senderDimension j)) {m m' : Fin M} (hm : m ≠ m') :
    ∃ p ∈ modesOwned j, 1/(L : ℝ) ≤ ‖gridSeed hM m p-gridSeed hM m' p‖ := by
  have hd : gridDigits hM m ≠ gridDigits hM m' := fun h => hm ((gridDigits hM).injective h)
  have hh : ∃ q : SeedCoordinates j, gridDigits hM m q ≠ gridDigits hM m' q := by
    by_contra! h
    exact hd (funext h)
  obtain ⟨⟨⟨p,hp⟩,r⟩,hr⟩ := hh
  refine ⟨p,hp,?_⟩
  let z := gridSeed hM m p-gridSeed hM m' p
  have h := gridCoord_separated hL hr
  fin_cases r
  · exact (show 1/(L : ℝ) ≤ |z.re| by simpa [z, gridSeed, hp, Complex.sub_re] using h).trans
      (Complex.abs_re_le_norm _)
  · exact (show 1/(L : ℝ) ≤ |z.im| by simpa [z, gridSeed, hp, Complex.sub_im] using h).trans
      (Complex.abs_im_le_norm _)


section Padding

variable {K n : ℕ} {M : Fin K → ℕ}

private def prefixBlock (y : Fin (n+1) → ℝ) : Fin n → ℝ := fun i => y i.castSucc

private theorem measurable_prefixBlock : Measurable (prefixBlock (n := n)) :=
  measurable_pi_iff.mpr (fun i => measurable_pi_apply i.castSucc)

/-- Extend a feedback code by one silent final use. -/
def silenceLast (C : MacFeedbackCode K n M) : MacFeedbackCode K (n+1) M where
  enc j i m y := Fin.lastCases 0 (fun l => C.enc j l m (prefixBlock y)) i
  causal j i m y y' h := by
    induction i using Fin.lastCases with
    | last => simp only [Fin.lastCases_last]
    | cast i =>
      simp only [Fin.lastCases_castSucc]
      exact C.causal j i m _ _ (fun l hl => h l.castSucc (by simpa using hl))
  measurable_enc j i m := by
    induction i using Fin.lastCases with
    | last => simpa only [Fin.lastCases_last] using (measurable_const (a := (0 : ℝ)))
    | cast i =>
      simp only [Fin.lastCases_castSucc]
      exact (C.measurable_enc j i m).comp measurable_prefixBlock
  dec j y := C.dec j (prefixBlock y)
  measurable_dec j := (C.measurable_dec j).comp measurable_prefixBlock

theorem silenceLast_linear (C : MacFeedbackCode K n M) (hC : C.IsLinear) :
    (silenceLast C).IsLinear := by
  obtain ⟨w,B,hB,hw⟩ := hC
  refine ⟨fun j m => Fin.lastCases 0 (fun i => w j m i),
    fun j => Fin.lastCases (fun _ => 0) (fun i => Fin.lastCases 0 (B j i)), ?_, ?_⟩
  · intro j i l h
    induction i using Fin.lastCases with
    | last => simp only [Fin.lastCases_last]
    | cast i =>
      induction l using Fin.lastCases with
      | last => simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
      | cast l => simpa only [Fin.lastCases_castSucc] using hB j i l (by simpa using h)
  · intro j i m y
    induction i using Fin.lastCases with
    | last => simp [silenceLast]
    | cast i =>
      simp only [silenceLast, Fin.lastCases_castSucc, hw]
      rw [Fin.sum_univ_castSucc]
      simp [prefixBlock]

theorem silenceLast_output (C : MacFeedbackCode K n M)
    (m : (j : Fin K) → Fin (M j)) (z : Fin (n+1) → ℝ) :
    prefixBlock ((silenceLast C).output m z) = C.output m (prefixBlock z) := by
  let D := silenceLast C
  let v := C.output m (prefixBlock z)
  let y : Fin (n+1) → ℝ := Fin.lastCases (z (Fin.last n)) v
  have hy : prefixBlock y = v := by
    funext i
    simp [prefixBlock,y]
  have hD : IsStrictlyCausal (fun i o => ∑ j, D.enc j i (m j) o) :=
    fun i o o' h => Finset.sum_congr rfl fun j _ => D.causal j i (m j) o o' h
  have hC : IsStrictlyCausal (fun i o => ∑ j, C.enc j i (m j) o) :=
    fun i o o' h => Finset.sum_congr rfl fun j _ => C.causal j i (m j) o o' h
  have he : y = D.output m z := by
    apply causalOutput_unique hD z y
    intro i
    induction i using Fin.lastCases with
    | last => simp [y, D, silenceLast]
    | cast i =>
      have hstep : v i = (∑ j, C.enc j i (m j) v)+prefixBlock z i :=
        causalOutput_eq hC (prefixBlock z) i
      have hl : y i.castSucc = v i := by simp [y]
      rw [hl]
      change v i = (∑ j, Fin.lastCases 0 (fun l => C.enc j l (m j) (prefixBlock y)) i.castSucc)+_
      simp only [Fin.lastCases_castSucc, hy]
      exact hstep
  rw [← he]
  exact hy

private theorem awgn_prefix_preserving (N : ℝ) :
    MeasurePreserving (prefixBlock (n := n)) (awgnNoise (n+1) N) (awgnNoise n N) := by
  let μ := gaussianReal 0 N.toNNReal
  have h := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) (Fin.last n)
  have e : MeasurePreserving Prod.snd (μ.prod (awgnNoise n N)) (awgnNoise n N) :=
    measurePreserving_snd
  convert e.comp h using 1
  · funext z i
    change _ = z ((Fin.last n).succAbove i)
    rw [Fin.succAbove_last]
    rfl
  · rfl

theorem silenceLast_error (C : MacFeedbackCode K n M)
    (m : (j : Fin K) → Fin (M j)) (N : ℝ) :
    (silenceLast C).errorProb N m = C.errorProb N m := by
  unfold MacFeedbackCode.errorProb
  have hm : Measurable (C.output m) :=
    measurable_causalOutput (fun i => Finset.measurable_sum Finset.univ
      (fun j _ => C.measurable_enc j i (m j)))
  have hs : MeasurableSet {z | ∃ j, C.dec j (C.output m z) ≠ m j} := by
    have he : {z | ∃ j, C.dec j (C.output m z) ≠ m j} =
        ⋃ j, {z | C.dec j (C.output m z) ≠ m j} := by ext z; simp
    rw [he]
    exact MeasurableSet.iUnion (fun j =>
      (measurableSet_eq_fun ((C.measurable_dec j).comp hm) measurable_const).compl)
  rw [← (awgn_prefix_preserving N).measure_preimage hs.nullMeasurableSet]
  congr 1
  ext z
  change (∃ j, C.dec j (prefixBlock ((silenceLast C).output m z)) ≠ m j) ↔
    (∃ j, C.dec j (C.output m (prefixBlock z)) ≠ m j)
  rw [silenceLast_output]

theorem silenceLast_avgError (C : MacFeedbackCode K n M) (N : ℝ) :
    (silenceLast C).avgErrorProb N = C.avgErrorProb N := by
  unfold MacFeedbackCode.avgErrorProb
  simp_rw [silenceLast_error]

theorem silenceLast_energy (C : MacFeedbackCode K n M) (N : ℝ) (j : Fin K) :
    (silenceLast C).expectedEnergy N j = C.expectedEnergy N j := by
  unfold MacFeedbackCode.expectedEnergy
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  let f (z : Fin n → ℝ) := ENNReal.ofReal (∑ i, (C.input j m z i)^2)
  have hf : Measurable f := by
    apply Measurable.ennreal_ofReal
    apply Finset.measurable_sum
    intro i _
    exact ((C.measurable_enc j i (m j)).comp
      (measurable_causalOutput (fun i => Finset.measurable_sum _
        (fun j _ => C.measurable_enc j i (m j))))).pow_const 2
  have he (z : Fin (n+1) → ℝ) :
      (∑ i, ((silenceLast C).input j m z i)^2) = ∑ i, (C.input j m (prefixBlock z) i)^2 := by
    rw [Fin.sum_univ_castSucc]
    have e (i : Fin n) : (silenceLast C).input j m z i.castSucc = C.input j m (prefixBlock z) i := by
      change Fin.lastCases (motive := fun _ => ℝ) 0 (fun l => C.enc j l (m j) (prefixBlock ((silenceLast C).output m z)))
        i.castSucc = _
      rw [Fin.lastCases_castSucc, silenceLast_output]
      rfl
    have elast : (silenceLast C).input j m z (Fin.last n) = 0 := by
      simp [MacFeedbackCode.input, silenceLast]
    simp only [e, elast, zero_pow (by decide : 2 ≠ 0), add_zero]
  simp_rw [he]
  exact (awgn_prefix_preserving N).lintegral_comp hf

end Padding


private theorem bounded_transient (modes : Mode → ℂ) (K : Matrix Mode Mode ℂ)
    (hmodes : ∀ p, 1 < ‖modes p‖) (j : Sender) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ k (a : Mode → ℂ), (∀ p, ‖a p‖ ≤ 2) →
      (∑ t ∈ Finset.range k, ‖senderTransient modes K a j t‖^2) ≤ D := by
  obtain ⟨p,_,hp⟩ := Finset.exists_max_image (Finset.univ : Finset Mode)
    (fun p => ‖modeDecay modes p‖) Finset.univ_nonempty
  let ρ := ‖modeDecay modes p‖
  let A := ∑ p ∈ modesOwned j, ∑ q, ‖K p q‖ * (∑ r, ‖precision modes q r‖*2)
  have hρ : 0 ≤ ρ := norm_nonneg _
  have hρ' := modeDecay_contracts hmodes p
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hgeom : HasSum (fun t : ℕ => A^2 * (ρ^2)^t) (A^2*(1-ρ^2)⁻¹) :=
    (hasSum_geometric_of_norm_lt_one (show ‖ρ^2‖ < 1 by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_lt_one₀ hρ hρ' (by decide))).mul_left _
  have hR : 0 ≤ 1-ρ^2 := sub_nonneg.mpr (pow_le_one₀ hρ hρ'.le)
  refine ⟨A^2*(1-ρ^2)⁻¹, mul_nonneg (sq_nonneg A) (inv_nonneg.mpr hR), fun k a ha => ?_⟩
  rw [← hgeom.tsum_eq]
  refine le_trans (Finset.sum_le_sum (fun t _ => ?_))
    (hgeom.summable.sum_le_tsum _ (fun t _ => by positivity))
  have ht : ‖senderTransient modes K a j t‖ ≤ A*ρ^t := by
    unfold senderTransient
    refine (norm_sum_le _ _).trans ?_
    simp only [A, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro p _
    refine (norm_sum_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro q _
    simp only [norm_mul, norm_pow]
    have hq : ‖modeDecay modes q‖^t ≤ ρ^t :=
      pow_le_pow_left₀ (norm_nonneg _) (hp q (Finset.mem_univ q)) t
    have hw : ‖∑ r, precision modes q r*a r‖ ≤ ∑ r, ‖precision modes q r‖*2 := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (ha r) (norm_nonneg _)
    rw [mul_right_comm]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hw (norm_nonneg _)) hq
      (by positivity) (by positivity)
  rw [← pow_mul, Nat.mul_comm, pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ht 2

private theorem avg_le_of_pointwise {M : Sender → ℕ} (hM : ∀ j, 0 < M j)
    (f : ((j : Sender) → Fin (M j)) → ℝ≥0∞) {b : ℝ≥0∞} (hf : ∀ m, f m ≤ b) :
    (((∏ j, M j : ℕ) : ℝ≥0∞)⁻¹*∑ m, f m) ≤ b := by
  have hp : (∏ j, M j : ℕ) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => (hM j).ne')
  have h := Finset.sum_le_sum (s := Finset.univ) (fun m _ => hf m)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin, nsmul_eq_mul] at h
  refine le_trans (show _ ≤ (↑(∏ j, M j) : ℝ≥0∞)⁻¹ * (↑(∏ j, M j) * b) from by gcongr) ?_
  apply le_of_eq
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast hp) (ENNReal.natCast_ne_top _), one_mul]

/-- A single transient-energy constant works for every code with seeds in the
bounded box. It is independent of the blocklength and the number of messages. -/
theorem fourModeCode_block_energy {β γ N : ℝ} (hβ : 1 < β) (hγ : 1 < γ) (hN : 0 ≤ N) :
    ∃ D : Sender → ℝ, (∀ j, 0 ≤ D j) ∧ ∀ {k : ℕ} {M : Sender → ℕ} (hM : ∀ j, 0 < M j)
    (seed : (j : Sender) → Fin (M j) → Mode → ℂ) (hs : ∀ j m p, ‖seed j m p‖ ≤ 2)
    (dec : (j : Sender) → (Fin (k*2) → ℝ) → Fin (M j)) (hdec : ∀ j, Measurable (dec j))
    (j : Sender),
      (fourModeCode (fourModes β γ) (updateGain (fourModes β γ) (modalCovariance β γ))
        seed dec hdec).expectedEnergy N j ≤
        ENNReal.ofReal ((k*2 : ℕ)*N*covariance (β^2) (γ^2) j j+D j) := by
  let modes := fourModes β γ
  let K := modalCovariance β γ
  choose D hD htr using fun j => bounded_transient modes K (fourModes_unstable hβ hγ) j
  refine ⟨D,hD,?_⟩
  intro k M hM seed hs dec hdec j
  let C := fourModeCode modes (updateGain modes K) seed dec hdec
  change C.expectedEnergy N j ≤ _
  unfold MacFeedbackCode.expectedEnergy
  apply avg_le_of_pointwise hM
  intro m
  let a (p : Mode) := seed (owner p) (m (owner p)) p
  let f (i : Fin (k*2)) (z : Fin (k*2) → ℝ) := (C.input j m z i)^2
  have hint (i : Fin (k*2)) : Integrable (f i) (awgnNoise (k*2) N) := by
    obtain ⟨⟨t,r⟩,rfl⟩ := finProdFinEquiv.surjective i
    exact (fourModeCode_use_energy hβ hγ hN seed dec hdec m t r j).1
  change (∫⁻ z, ENNReal.ofReal (∑ i, f i z) ∂awgnNoise (k*2) N) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ (fun i _ => hint i))
    (ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
    integral_finsetSum _ (fun i _ => hint i)]
  apply ENNReal.ofReal_le_ofReal
  rw [← Fintype.sum_equiv finProdFinEquiv _ _
    (fun tr : Fin k × Fin 2 => (rfl : (∫ z, f (finProdFinEquiv tr) z ∂awgnNoise (k*2) N) = _)),
    Fintype.sum_prod_type]
  set V := N*covariance (β^2) (γ^2) j j
  have hbound (t : Fin k) :
      (∑ r : Fin 2, ∫ z, f (finProdFinEquiv (t,r)) z ∂awgnNoise (k*2) N) ≤
        ‖senderTransient modes K a j t.val‖^2 + 2*V := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun r _ =>
      (fourModeCode_use_energy hβ hγ hN seed dec hdec m t r j).2
    change _ ≤ ∑ r : Fin 2, ((quadCoord r (senderTransient modes K a j t.val))^2+V) at h
    rw [Finset.sum_add_distrib] at h
    rw [Complex.sq_norm, Complex.normSq_apply]
    simpa [f,C,modes,K,Fin.sum_univ_two, quadCoord, two_mul, pow_two, add_assoc, add_comm, add_left_comm] using h
  have he := Finset.sum_le_sum (s := Finset.univ) (fun t _ => hbound t)
  rw [Finset.sum_add_distrib] at he
  have hr := htr j k a (fun p => hs _ _ _)
  have eh : (∑ t : Fin k, ‖senderTransient modes K a j t.val‖^2) =
      ∑ t ∈ Finset.range k, ‖senderTransient modes K a j t‖^2 := by
    rw [Finset.sum_fin_eq_sum_range]
    exact Finset.sum_congr rfl fun t ht => by simp [Finset.mem_range.mp ht]
  simp only [eh, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at he
  push_cast
  dsimp [V] at he
  nlinarith only [he, hr]


section GridCode

variable {k : ℕ} {M L : Sender → ℕ}

private def gridCapture (modes g : Mode → ℂ)
    (hM : ∀ j, M j ≤ (L j)^(senderDimension j)) (j : Sender) (m : Fin (M j)) :
    Set (Fin (k*2) → ℝ) :=
  {y | ∀ p ∈ modesOwned j,
    ‖gridSeed (hM j) m p - modalEstimate modes g (pairedStream y) k p‖ < 1/(2*(L j : ℝ))}

private theorem gridCapture_measurable (modes g : Mode → ℂ)
    (hM : ∀ j, M j ≤ (L j)^(senderDimension j)) (j : Sender) (m : Fin (M j)) :
    MeasurableSet (gridCapture (k := k) modes g hM j m) := by
  simp only [gridCapture, Set.setOf_forall]
  exact MeasurableSet.iInter fun p => MeasurableSet.iInter fun _ =>
    measurableSet_lt ((measurable_const.sub (measurable_modalEstimate modes g p)).norm)
      measurable_const

private theorem gridCapture_unique (modes g : Mode → ℂ)
    (hL : ∀ j, 0 < L j) (hM : ∀ j, M j ≤ (L j)^(senderDimension j)) (j : Sender)
    (m m' : Fin (M j)) (y : Fin (k*2) → ℝ)
    (hm : y ∈ gridCapture modes g hM j m) (hm' : y ∈ gridCapture modes g hM j m') : m = m' := by
  by_contra h
  obtain ⟨p,hp,hd⟩ := gridSeed_separated (hL j) (hM j) h
  have hn := norm_sub_le (gridSeed (hM j) m p-modalEstimate modes g (pairedStream y) k p)
    (gridSeed (hM j) m' p-modalEstimate modes g (pairedStream y) k p)
  rw [sub_sub_sub_cancel_right] at hn
  have e : 1/(2*(L j : ℝ))+1/(2*(L j : ℝ)) = 1/(L j : ℝ) := by ring
  exact (not_lt_of_ge (hd.trans hn)) ((add_lt_add (hm p hp) (hm' p hp)).trans_eq e)

private def gridDecoder (modes g : Mode → ℂ) (hpos : ∀ j, 0 < M j)
    (hM : ∀ j, M j ≤ (L j)^(senderDimension j)) (j : Sender) (y : Fin (k*2) → ℝ) : Fin (M j) :=
  capturedMessage ⟨0,hpos j⟩ (gridCapture modes g hM j) y

private theorem measurable_gridDecoder (modes g : Mode → ℂ) (hpos : ∀ j, 0 < M j)
    (hL : ∀ j, 0 < L j) (hM : ∀ j, M j ≤ (L j)^(senderDimension j)) (j : Sender) :
    Measurable (gridDecoder (k := k) modes g hpos hM j) :=
  measurable_capturedMessage _ _ (gridCapture_measurable modes g hM j)
    (gridCapture_unique modes g hL hM j)

def gridFeedbackCode (modes : Mode → ℂ) (K : Matrix Mode Mode ℂ) (hpos : ∀ j, 0 < M j)
    (hL : ∀ j, 0 < L j) (hM : ∀ j, M j ≤ (L j)^(senderDimension j)) :
    MacFeedbackCode 3 (k*2) M :=
  let g := updateGain modes K
  fourModeCode modes g (fun j => gridSeed (hM j))
    (gridDecoder modes g hpos hM) (measurable_gridDecoder modes g hpos hL hM)

theorem gridFeedbackCode_linear (modes : Mode → ℂ) (K : Matrix Mode Mode ℂ)
    (hpos : ∀ j, 0 < M j) (hL : ∀ j, 0 < L j) (hM : ∀ j, M j ≤ (L j)^(senderDimension j)) :
    (gridFeedbackCode (k := k) modes K hpos hL hM).IsLinear :=
  fourModeCode_linear _ _ _ _ _

/-- A uniform affine bound on the size of the stable state gives an exact finite-code
reliability bound when the propagated error is smaller than half the grid spacing. -/
theorem gridFeedbackCode_error (modes : Mode → ℂ) (K : Matrix Mode Mode ℂ)
    (hmodes : ∀ p, 1 < ‖modes p‖) (hinv : precisionMatrix modes*K = 1)
    (hpos : ∀ j, 0 < M j) (hL : ∀ j, 0 < L j) (hM : ∀ j, M j ≤ (L j)^(senderDimension j))
    {N C : ℝ} (hN : 0 ≤ N) (hC : 0 < C)
    (hmargin : ∀ p, ‖modes p‖⁻¹^k * (∑ q, ‖K p q‖ *
      (∑ r, ‖precision modes q r‖*2 + 2*C/(1-‖modes q‖⁻¹))) <
        1/(2*(L (owner p) : ℝ))) :
    (gridFeedbackCode (k := k) modes K hpos hL hM).avgErrorProb N ≤
      (↑(k*2) : ℝ≥0∞)*ENNReal.ofReal (N/C^2) := by
  let code := gridFeedbackCode (k := k) modes K hpos hL hM
  let g := updateGain modes K
  have good (m : (j : Sender) → Fin (M j)) (z : Fin (k*2) → ℝ)
      (hz : ∀ i, |z i| ≤ C) (j : Sender) : code.dec j (code.output m z) = m j := by
    let y := code.output m z
    apply capturedMessage_eq ⟨0,hpos j⟩ (gridCapture modes g hM j)
      (gridCapture_unique modes g hL hM j)
    intro p hp
    have ho : owner p = j := (Finset.mem_filter.mp hp).2
    let a (q : Mode) := gridSeed (hM (owner q)) (m (owner q)) q
    have he := fourModeCode_modal_error_bound modes K hmodes hinv (fun j => gridSeed (hM j))
      (gridDecoder modes g hpos hM) (measurable_gridDecoder modes g hpos hL hM)
      m z hC.le hz p
    change ‖a p-modalEstimate modes g (pairedStream y) k p‖ ≤ _ at he
    have ha (q : Mode) : ‖∑ r, precision modes q r*a r‖ ≤ ∑ r, ‖precision modes q r‖*2 := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (gridSeed_norm (hL (owner r)) _ _ _) (norm_nonneg _)
    have hh := he.trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left
        (add_le_add_left (ha q) _) (norm_nonneg _)) (by positivity))
    have hw := hh.trans_lt (hmargin p)
    change ‖gridSeed (hM j) (m j) p-modalEstimate modes g (pairedStream y) k p‖ < _
    dsimp only [a] at hw
    rw [ho] at hw
    exact hw
  apply avg_le_of_pointwise hpos
  intro m
  refine (measure_mono ?_).trans (coordinate_noise_excess (k*2) hN hC)
  intro z hz
  by_contra h
  have hh (i : Fin (k*2)) : |z i| ≤ C := le_of_not_gt (fun hi => h ⟨i,hi⟩)
  exact (show ∃ j, code.dec j (code.output m z) ≠ m j from hz).elim
    (fun j hj => hj (good m z hh j))

end GridCode


private def levelCount (a : Sender → ℝ) (k : ℕ) (j : Sender) : ℕ := ⌈(a j)^k⌉₊

private theorem eventual_grid_margin (modes : Mode → ℂ) (K : Matrix Mode Mode ℂ)
    (hmodes : ∀ p, 1 < ‖modes p‖) (a : Sender → ℝ) (ha : ∀ j, 1 < a j)
    (hm : ∀ p, a (owner p) < ‖modes p‖) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ p, ‖modes p‖⁻¹^k * (∑ q, ‖K p q‖ *
      (∑ r, ‖precision modes q r‖*2 + 2*(k : ℝ)/(1-‖modes q‖⁻¹))) <
        1/(2*(levelCount a k (owner p) : ℝ)) := by
  apply Filter.eventually_all.mpr
  intro p
  let r := ‖modes p‖⁻¹*a (owner p)
  let A (q : Mode) := ∑ s, ‖precision modes q s‖*2
  let B (q : Mode) := 2/(1-‖modes q‖⁻¹)
  let D := ∑ q, ‖K p q‖*(A q+B q)
  have hr : 0 ≤ r := mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) ((zero_lt_one.trans (ha _)).le)
  have hr' : r < 1 := (inv_mul_lt_one₀ (zero_lt_one.trans (hmodes p))).mpr (hm p)
  have ht : Filter.Tendsto (fun k : ℕ => (4*D)*((k : ℝ)^1*r^k)) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_lt_one 1 hr hr').const_mul (4*D)
  have hev := ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [hev, Filter.eventually_ge_atTop (1 : ℕ)] with k hk hk1
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hl : 0 < (levelCount a k (owner p) : ℝ) :=
    lt_of_lt_of_le (pow_pos (zero_lt_one.trans (ha _)) _) (Nat.le_ceil _)
  have hlevel : (levelCount a k (owner p) : ℝ) ≤ 2*a (owner p)^k := by
    have he := Nat.ceil_lt_add_one (pow_nonneg ((zero_lt_one.trans (ha (owner p))).le) k)
    have hpow : 1 ≤ a (owner p)^k := one_le_pow₀ (ha _).le
    exact he.le.trans (by linarith)
  have hb (q : Mode) : 0 ≤ 1-‖modes q‖⁻¹ :=
    sub_nonneg.mpr (inv_lt_one_of_one_lt₀ (hmodes q)).le
  have hsum : (∑ q, ‖K p q‖*(A q+2*(k : ℝ)/(1-‖modes q‖⁻¹))) ≤ (k : ℝ)*D := by
    simp only [D, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q _
    rw [mul_left_comm (k : ℝ)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hA : 0 ≤ A q := by dsimp [A]; positivity
    have hh := mul_le_mul_of_nonneg_right hk' hA
    dsimp [B]
    linarith only [hh, (show 2*(k : ℝ)/(1-‖modes q‖⁻¹) =
      (k : ℝ)*(2/(1-‖modes q‖⁻¹)) by ring)]
  have hD : 0 ≤ D := by
    apply Finset.sum_nonneg
    intro q _
    refine mul_nonneg (norm_nonneg _) (add_nonneg ?_ (div_nonneg (by norm_num) (hb q)))
    exact Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (by norm_num))
  apply (lt_div_iff₀ (by positivity)).2
  calc
    _ ≤ (‖modes p‖⁻¹^k*((k : ℝ)*D))*(2*(2*a (owner p)^k)) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hsum (by positivity)
      · exact mul_le_mul_of_nonneg_left hlevel (by norm_num)
      · positivity
      · positivity
    _ = (4*D)*((k : ℝ)^1*r^k) := by rw [pow_one, show r^k = _ from mul_pow _ _ _]; ring
    _ < 1 := hk


def messageCount (R : Sender → ℝ) (n : ℕ) (j : Sender) : ℕ :=
  max 1 ⌊(2 : ℝ)^((n : ℝ)*R j)⌋₊

private theorem eventual_messageCount_le_levels (R a : Sender → ℝ) (hR : ∀ j, 0 ≤ R j)
    (ha : ∀ j, 1 < a j)
    (hgap : ∀ j, 2*R j*Real.log 2 < (senderDimension j : ℝ)*Real.log (a j)) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ j n, n ≤ k*2+1 →
      messageCount R n j ≤ (levelCount a k j)^(senderDimension j) := by
  apply Filter.eventually_all.mpr
  intro j
  let d := (senderDimension j : ℝ)*Real.log (a j)-2*R j*Real.log 2
  have hd : 0 < d := sub_pos.mpr (hgap j)
  obtain ⟨k₀,hk₀⟩ := exists_nat_ge (R j*Real.log 2/d)
  filter_upwards [Filter.eventually_ge_atTop k₀] with k hk n hn
  have hk' : R j*Real.log 2 ≤ (k : ℝ)*d :=
    (div_le_iff₀ hd).mp (hk₀.trans (Nat.cast_le.mpr hk))
  have hlog : Real.log 2 * ((n : ℝ)*R j) ≤
      Real.log (a j)*((k : ℝ)*(senderDimension j : ℝ)) := by
    have he : (n : ℝ) ≤ (k : ℝ)*2+1 := by exact_mod_cast hn
    have hf := mul_le_mul_of_nonneg_right he
      (mul_nonneg (hR j) (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)))
    dsimp [d] at hk'
    nlinarith only [hk',hf]
  have hpos : 0 < a j := zero_lt_one.trans (ha j)
  have he : (2 : ℝ)^((n : ℝ)*R j) ≤ ((a j)^k)^(senderDimension j) := by
    rw [← pow_mul, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : 0 < (2 : ℝ)),
      Real.rpow_def_of_pos hpos, Real.exp_le_exp]
    push_cast
    exact hlog
  have hc : (a j)^k ≤ (levelCount a k j : ℝ) := Nat.le_ceil _
  have hd' : 0 < levelCount a k j := by exact_mod_cast (pow_pos hpos k).trans_le hc
  unfold messageCount
  apply max_le
  · exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hd'.ne')
  · apply (Nat.cast_le (α := ℝ)).mp
    push_cast
    exact (Nat.floor_le (by positivity)).trans
      (he.trans (pow_le_pow_left₀ (pow_nonneg hpos.le _) hc _))

def senderModulus (β γ : ℝ) : Sender → ℝ := ![β,γ,γ]

theorem fourModes_norm {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (p : Mode) :
    ‖fourModes β γ p‖ = senderModulus β γ (owner p) := by
  fin_cases p <;> simp [fourModes, senderModulus, owner, abs_of_nonneg hβ, abs_of_nonneg hγ]

private theorem exists_grid_growth {β γ : ℝ} (hβ : 1 < β) (hγ : 1 < γ)
    (R : Sender → ℝ) (hR : ∀ j, 0 ≤ R j)
    (hgap : ∀ j, 2*R j*Real.log 2 <
      (senderDimension j : ℝ)*Real.log (senderModulus β γ j)) (j : Sender) :
    ∃ x : ℝ, 1 < x ∧ x < senderModulus β γ j ∧
      2*R j*Real.log 2 < (senderDimension j : ℝ)*Real.log x := by
  have hd : 0 < (senderDimension j : ℝ) := by unfold senderDimension; split <;> norm_num
  have hs : 0 < senderModulus β γ j := by
    fin_cases j <;> simp [senderModulus] <;> linarith
  let s := Real.exp (2*R j*Real.log 2/(senderDimension j : ℝ))
  have hs0 : 1 ≤ s := Real.one_le_exp_iff.mpr (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hR j)) (Real.log_nonneg (by norm_num))) hd.le)
  have hs1 : s < senderModulus β γ j := by
    rw [← Real.exp_log hs]
    exact Real.exp_lt_exp.mpr ((div_lt_iff₀ hd).mpr (by linarith only [hgap j]))
  obtain ⟨x,hx,hx'⟩ := exists_between hs1
  refine ⟨x,hs0.trans_lt hx,hx',?_⟩
  have hl := Real.strictMonoOn_log (Real.exp_pos _) (by linarith : 0 < x) hx
  change Real.log s < Real.log x at hl
  rw [show Real.log s = _ from Real.log_exp _] at hl
  exact (by simpa [mul_comm] using (div_lt_iff₀ hd).mp hl)

/-- Rate vectors strictly below all three modal rates are operationally achievable
whenever the rational stationary powers are strictly below the common budget. -/
theorem fourMode_strict_achievable {β γ N P : ℝ} (hβ : 1 < β) (hγ : 1 < γ) (hN : 0 < N)
    (hP : ∀ j, N*covariance (β^2) (γ^2) j j < P) (R : Sender → ℝ) (hR : ∀ j, 0 ≤ R j)
    (hgap : ∀ j, 2*R j*Real.log 2 <
      (senderDimension j : ℝ)*Real.log (senderModulus β γ j)) :
    IsMacFbAchievable 3 P N true R := by
  let modes := fourModes β γ
  let K := modalCovariance β γ
  have hu := fourModes_unstable hβ hγ
  have hinv : precisionMatrix modes*K = 1 := modalPrecision_mul_covariance hβ hγ
  choose a ha ha' haGap using exists_grid_growth hβ hγ R hR hgap
  have hag (p : Mode) : a (owner p) < ‖modes p‖ := by
    rw [fourModes_norm (by linarith : 0 ≤ β) (by linarith : 0 ≤ γ)]
    exact ha' _
  obtain ⟨D,_,hblock⟩ := fourModeCode_block_energy hβ hγ hN.le
  have hpow : ∀ᶠ k : ℕ in Filter.atTop, ∀ j,
      ((k*2 : ℕ) : ℝ)*N*covariance (β^2) (γ^2) j j+D j ≤ ((k*2 : ℕ) : ℝ)*P := by
    apply Filter.eventually_all.mpr
    intro j
    have hd : 0 < 2*(P-N*covariance (β^2) (γ^2) j j) := by linarith [hP j]
    obtain ⟨k₀,hk₀⟩ := exists_nat_ge (D j/(2*(P-N*covariance (β^2) (γ^2) j j)))
    filter_upwards [Filter.eventually_ge_atTop k₀] with k hk
    have he := (div_le_iff₀ hd).mp (hk₀.trans (Nat.cast_le.mpr hk))
    push_cast
    nlinarith only [he]
  refine ⟨hR,?_⟩
  intro δ hδ
  have herror : ∀ᶠ k : ℕ in Filter.atTop, (1 : ℕ) ≤ k ∧
      (↑(k*2) : ℝ≥0∞)*ENNReal.ofReal (N/(k : ℝ)^2) ≤ ENNReal.ofReal δ := by
    obtain ⟨k₀,hk₀⟩ := exists_nat_ge (2*N/δ)
    filter_upwards [Filter.eventually_ge_atTop (max 1 k₀)] with k hk
    have hk1 := (le_max_left 1 k₀).trans hk
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (zero_lt_one.trans_le hk1)
    have hp := (div_le_iff₀ hδ).mp (hk₀.trans (Nat.cast_le.mpr ((le_max_right 1 k₀).trans hk)))
    refine ⟨hk1,?_⟩
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have he : ((k*2 : ℕ) : ℝ)*(N/(k : ℝ)^2) = 2*N/(k : ℝ) := by
      push_cast
      field_simp [hkpos.ne']
    rw [he, div_le_iff₀ hkpos]
    linarith only [hp]
  obtain ⟨k₀,hk₀⟩ := Filter.eventually_atTop.mp
    ((eventual_messageCount_le_levels R a hR ha haGap).and
      ((eventual_grid_margin modes K hu a ha hag).and (hpow.and herror)))
  refine ⟨k₀*2,?_⟩
  intro n hn
  let k := n/2
  have hk : k₀ ≤ k := by omega
  have hn0 : k*2 ≤ n := by omega
  have hn1 : n ≤ k*2+1 := by omega
  let M := messageCount R n
  let L := levelCount a k
  have hMpos (j : Sender) : 0 < M j := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hLpos (j : Sender) : 0 < L j := by
    have h := (pow_pos (zero_lt_one.trans (ha j)) k).trans_le (Nat.le_ceil _)
    exact_mod_cast h
  obtain ⟨hcount,hmargin,hpower,hk1,herr⟩ := hk₀ k hk
  have hcount' : ∀ j, M j ≤ (L j)^(senderDimension j) := fun j => hcount j n hn1
  let G := gridFeedbackCode (k := k) modes K hMpos hLpos hcount'
  have hg : G.IsLinear := gridFeedbackCode_linear _ _ _ _ _
  have hp : G.SatisfiesPower N P := fun j =>
    (hblock hMpos (fun j => gridSeed (hcount' j))
      (fun j m p => gridSeed_norm (hLpos j) _ m p) _ _ j).trans (ENNReal.ofReal_le_ofReal (hpower j))
  have he : G.avgErrorProb N ≤ ENNReal.ofReal δ :=
    (gridFeedbackCode_error modes K hu hinv hMpos hLpos hcount' hN.le
      (by exact_mod_cast (zero_lt_one.trans_le hk1)) hmargin).trans herr
  change ∃ C : MacFeedbackCode 3 n M, (true = true → C.IsLinear) ∧
    C.SatisfiesPower N P ∧ C.avgErrorProb N ≤ ENNReal.ofReal δ
  rcases Nat.eq_or_lt_of_le hn0 with h|h
  · let Ok (n' : ℕ) := ∃ C : MacFeedbackCode 3 n' M,
      (true = true → C.IsLinear) ∧ C.SatisfiesPower N P ∧ C.avgErrorProb N ≤ ENNReal.ofReal δ
    exact Eq.mp (congrArg Ok h) (show Ok (k*2) from ⟨G,fun _ => hg,hp,he⟩)
  · have hn' : k*2+1 = n := by omega
    let Ok (n' : ℕ) := ∃ C : MacFeedbackCode 3 n' M,
      (true = true → C.IsLinear) ∧ C.SatisfiesPower N P ∧ C.avgErrorProb N ≤ ENNReal.ofReal δ
    apply Eq.mp (congrArg Ok hn')
    refine ⟨silenceLast G,fun _ => silenceLast_linear G hg,?_,?_⟩
    · intro j
      rw [silenceLast_energy]
      exact (hp j).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.le_succ (k*2)) (by
          have hv := power₁_pos (B := β^2) (G := γ^2) (by nlinarith [sq_nonneg (β-1)])
            (by nlinarith [sq_nonneg (γ-1)])
          have e : covariance (β^2) (γ^2) 0 0 = power₁ (β^2) (γ^2) := rfl
          exact le_of_lt ((mul_pos hN (e.symm ▸ hv)).trans (hP 0)))))
    · rwa [silenceLast_avgError]

/-- The same grid construction supports arbitrary smaller message counts. Its uniform
transient budget bounds both the block energy excess and each use's energy excess. -/
theorem fourMode_base_family {β γ N : ℝ} (hβ : 1 < β) (hγ : 1 < γ) (hN : 0 ≤ N)
    (R : Sender → ℝ) (hR : ∀ j, 0 ≤ R j)
    (hgap : ∀ j, 2*R j*Real.log 2 <
      (senderDimension j : ℝ)*Real.log (senderModulus β γ j)) :
    ∃ D : Sender → ℝ, (∀ j, 0 ≤ D j) ∧
      ∀ᶠ k : ℕ in Filter.atTop, ∀ M : Sender → ℕ,
        (∀ j, 0 < M j) → (∀ j, M j ≤ messageCount R (k*2+1) j) →
        ∃ C : MacFeedbackCode 3 (k*2) M, C.IsLinear ∧
          (∀ j, C.expectedEnergy N j ≤ ENNReal.ofReal ((k*2 : ℕ)*N*
            covariance (β^2) (γ^2) j j+D j)) ∧
          (∀ j m i, (∫ z, (C.input j m z i)^2 ∂awgnNoise (k*2) N) ≤
            N*covariance (β^2) (γ^2) j j+D j) ∧
          C.avgErrorProb N ≤ (↑(k*2) : ℝ≥0∞)*ENNReal.ofReal (N/(k : ℝ)^2) := by
  let modes := fourModes β γ
  let K := modalCovariance β γ
  have hu := fourModes_unstable hβ hγ
  have hinv : precisionMatrix modes*K = 1 := modalPrecision_mul_covariance hβ hγ
  choose a ha ha' haGap using exists_grid_growth hβ hγ R hR hgap
  have hag (p : Mode) : a (owner p) < ‖modes p‖ := by
    rw [fourModes_norm (by linarith : 0 ≤ β) (by linarith : 0 ≤ γ)]
    exact ha' _
  obtain ⟨D₁,hD₁,hblock⟩ := fourModeCode_block_energy hβ hγ hN
  choose D₂ hD₂ htr using fun j => bounded_transient modes K hu j
  refine ⟨fun j => D₁ j+D₂ j, fun j => add_nonneg (hD₁ j) (hD₂ j), ?_⟩
  filter_upwards [eventual_messageCount_le_levels R a hR ha haGap,
    eventual_grid_margin modes K hu a ha hag, Filter.eventually_ge_atTop (1 : ℕ)]
    with k hcount hmargin hk M hM hM'
  let L := levelCount a k
  have hL (j : Sender) : 0 < L j := by
    exact_mod_cast (pow_pos (zero_lt_one.trans (ha j)) k).trans_le (Nat.le_ceil _)
  have hfit (j : Sender) : M j ≤ (L j)^(senderDimension j) :=
    (hM' j).trans (hcount j _ le_rfl)
  let C := gridFeedbackCode (k := k) modes K hM hL hfit
  have hseed (j : Sender) (m : Fin (M j)) (p : Mode) : ‖gridSeed (hfit j) m p‖ ≤ 2 :=
    gridSeed_norm (hL j) _ _ _
  refine ⟨C, gridFeedbackCode_linear _ _ _ _ _, ?_, ?_,
    gridFeedbackCode_error modes K hu hinv hM hL hfit hN
      (by exact_mod_cast (zero_lt_one.trans_le hk)) hmargin⟩
  · intro j
    exact (hblock hM (fun j => gridSeed (hfit j)) hseed _ _ j).trans
      (ENNReal.ofReal_le_ofReal (by linarith [hD₂ j]))
  · intro j m i
    obtain ⟨⟨t,r⟩,rfl⟩ := finProdFinEquiv.surjective i
    let gain := updateGain modes K
    have he := (fourModeCode_use_energy hβ hγ hN (fun j => gridSeed (hfit j))
      (gridDecoder modes gain hM hfit) (measurable_gridDecoder modes gain hM hL hfit) m t r j).2
    apply he.trans
    let a (p : Mode) := gridSeed (hfit (owner p)) (m (owner p)) p
    let d := senderTransient modes K a j t.val
    have hd : ‖d‖^2 ≤ D₂ j := by
      refine (Finset.single_le_sum (f := fun u => ‖senderTransient modes K a j u‖^2)
        (fun u _ => sq_nonneg _) (Finset.mem_range.mpr t.isLt)).trans
        (htr j k a (fun p => hseed _ _ _))
    have hcoord : quadCoord r d ^ 2 ≤ ‖d‖^2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      fin_cases r <;> simp [quadCoord] <;> nlinarith [sq_nonneg d.re, sq_nonneg d.im]
    change quadCoord r d ^ 2 + N*covariance (β^2) (γ^2) j j ≤ _
    linarith [hcoord.trans hd, hD₁ j]

end

end InfoTheory.PaperProofs.GaussianMacFeedbackCorner
