import InfoTheory.PaperProofs.MrsGerberCyclicGroupsSupport.Quotient
import InfoTheory.PaperProofs.MrsGerberCyclicGroupsSupport.Characters

/-!
# The quantitative core of the lower bound in Theorem 2

For a subgroup `K ≤ G` of order `d ≥ 2` and laws `P, Q` that put mass `≥ 1 - d⁻⁴` on `K` and
whose conditional laws `p, q` on `K` (and `p * q`) are `ρ`-close to uniform, with
`H(P), H(Q) ≥ log₂ d - ε` and `C_ρ (2ε + m) ≤ 1/2` where `m = max(H(A), H(B))`:
`H(X + Y) ≥ log₂ d - C_ρ ε²`, `C_ρ = κ(d) ln 2 (1/2 + 2ρ/3)/(1/2 - 2ρ/3)²` → `c(d)` as `ρ → 0`.
This combines eqs. (cond-gap), (quot-lb), (mass-loss) and (conv-quad) of the paper.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Known

namespace InfoTheory.PaperProofs.MrsGerberCyclicGroups

noncomputable section

attribute [local instance] Classical.propDecidable

/-- The paper's constant `c(d)`: `ln 2` for odd `d`, `2 ln 2` for even `d`. -/
def cConst (d : ℕ) : ℝ := if Odd d then Real.log 2 else 2 * Real.log 2

/-- `C_ρ = κ(d) ln 2 (1/2 + 2ρ/3) / (1/2 - 2ρ/3)²`. -/
def coreConst (d : ℕ) (ρ : ℝ) : ℝ :=
  kappa d * Real.log 2 * (1 / 2 + 2 / 3 * ρ) / (1 / 2 - 2 / 3 * ρ) ^ 2

lemma coreConst_zero (d : ℕ) : coreConst d 0 = cConst d := by
  unfold coreConst cConst kappa; split_ifs <;> ring

lemma kappa_pos (d : ℕ) : 0 < kappa d := by unfold kappa; split_ifs <;> norm_num

lemma coreConst_nonneg (d : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 ≤ coreConst d ρ := by
  unfold coreConst
  have := kappa_pos d
  have hL := Real.log_pos one_lt_two
  positivity

lemma continuousAt_coreConst (d : ℕ) : ContinuousAt (coreConst d) 0 := by
  show ContinuousAt (fun ρ : ℝ => kappa d * Real.log 2 * (1 / 2 + 2 / 3 * ρ) /
    (1 / 2 - 2 / 3 * ρ) ^ 2) 0
  exact ContinuousAt.div (continuousAt_const.mul (continuousAt_const.add
    (continuousAt_const.mul continuousAt_id))) ((continuousAt_const.sub
    (continuousAt_const.mul continuousAt_id)).pow 2)
    (by show ((1 : ℝ) / 2 - 2 / 3 * 0) ^ 2 ≠ 0; norm_num)

/-- `4 α log₂ d ≤ -α log₂ α` for `0 ≤ α ≤ d⁻⁴`. -/
lemma four_mul_le_negPLogP {α d : ℝ} (hd : 1 ≤ d) (hα0 : 0 ≤ α) (hα : α ≤ d⁻¹ ^ 4) :
    4 * α * log2 d ≤ negPLogP α := by
  rcases hα0.eq_or_lt with rfl | hpos
  · simp [negPLogP]
  · have hdpos : 0 < d := by linarith
    have hlog : Real.log α ≤ -4 * Real.log d := by
      have := Real.log_le_log hpos hα
      rw [Real.log_pow, Real.log_inv] at this
      push_cast at this
      linarith
    unfold negPLogP log2
    rw [if_neg (not_le.mpr hpos)]
    have hL := Real.log_pos one_lt_two
    rw [div_eq_mul_inv, div_eq_mul_inv]
    have hLi : 0 < (Real.log 2)⁻¹ := inv_pos.mpr hL
    nlinarith [mul_le_mul_of_nonneg_left hlog hpos.le]

variable {G : Type*} [AddCommGroup G] [Fintype G]

set_option maxHeartbeats 1000000 in
theorem core_bound (K : AddSubgroup G) (P Q : ProbDist G) {ε ρ : ℝ}
    (hd : 2 ≤ Nat.card K)
    (hP : log2 (Nat.card K) - ε ≤ shannonEntropy P)
    (hQ : log2 (Nat.card K) - ε ≤ shannonEntropy Q)
    (hα : 1 - inMass K P ≤ ((Nat.card K : ℝ))⁻¹ ^ 4)
    (hβ : 1 - inMass K Q ≤ ((Nat.card K : ℝ))⁻¹ ^ 4)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 2)
    (hclose : ∀ (hPK : inMass K P ≠ 0) (hQK : inMass K Q ≠ 0) (k : K),
      |(Nat.card K : ℝ) * (restrictK K P hPK).pmf k - 1| ≤ ρ ∧
      |(Nat.card K : ℝ) * (restrictK K Q hQK).pmf k - 1| ≤ ρ ∧
      |(Nat.card K : ℝ) * (sumDist (restrictK K P hPK) (restrictK K Q hQK)).pmf k - 1| ≤ ρ)
    (hm : coreConst (Nat.card K) ρ * (2 * ε +
      max (shannonEntropy (P.map (QuotientAddGroup.mk : G → G ⧸ K)))
        (shannonEntropy (Q.map (QuotientAddGroup.mk : G → G ⧸ K)))) ≤ 1 / 2) :
    log2 (Nat.card K) - coreConst (Nat.card K) ρ * ε ^ 2 ≤ shannonEntropy (sumDist P Q) := by
  have hd1 : (2 : ℝ) ≤ ((Nat.card K : ℕ) : ℝ) := by exact_mod_cast hd
  set d : ℝ := ((Nat.card K : ℕ) : ℝ) with hd_def
  have hdpos : 0 < d := by linarith
  have hdinv : d⁻¹ ^ 4 ≤ 1 / 16 := by
    have : d⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ hdpos (by norm_num)]; linarith
    calc d⁻¹ ^ 4 ≤ (1 / 2) ^ 4 := pow_le_pow_left₀ (inv_nonneg.mpr hdpos.le) this 4
      _ = 1 / 16 := by norm_num
  have hwP : 0 < inMass K P := by linarith
  have hwQ : 0 < inMass K Q := by linarith
  have hPK : inMass K P ≠ 0 := hwP.ne'
  have hQK : inMass K Q ≠ 0 := hwQ.ne'
  have hwP1 : inMass K P ≤ 1 := inMass_le_one K P
  have hwQ1 : inMass K Q ≤ 1 := inMass_le_one K Q
  set wP := inMass K P
  set wQ := inMass K Q
  set pK := restrictK K P hPK
  set qK := restrictK K Q hQK
  set A := shannonEntropy (P.map (QuotientAddGroup.mk : G → G ⧸ K))
  set B := shannonEntropy (Q.map (QuotientAddGroup.mk : G → G ⧸ K))
  set m := max A B
  set C := coreConst (Nat.card K) ρ
  have hcardK : (Fintype.card K : ℝ) = d := by rw [hd_def, Nat.card_eq_fintype_card]
  have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcp := fun k => (hclose hPK hQK k).1
  have hcq := fun k => (hclose hPK hQK k).2.1
  have hcpq := fun k => (hclose hPK hQK k).2.2
  -- deficits on `K`
  set Dp := log2 d - shannonEntropy pK
  set Dq := log2 d - shannonEntropy qK
  set Dpq := log2 d - shannonEntropy (sumDist pK qK)
  have hK0 : Nonempty K := ⟨0⟩
  have hDp0 : 0 ≤ Dp := by
    have := shannonEntropy_le_log2_card pK; rw [hcardK] at this; simp only [Dp]; linarith
  have hDq0 : 0 ≤ Dq := by
    have := shannonEntropy_le_log2_card qK; rw [hcardK] at this; simp only [Dq]; linarith
  -- Lemma 7 for `p`, `q` and `p * q` on `K`
  have L7p := lemma7_aux pK (ρ := ρ) (fun k => by rw [hcardK]; exact (hcp k)) hρ
  have L7q := lemma7_aux qK (ρ := ρ) (fun k => by rw [hcardK]; exact (hcq k)) hρ
  have L7pq := lemma7_aux (sumDist pK qK) (ρ := ρ) (fun k => by rw [hcardK]; exact (hcpq k)) hρ
  simp only [hcardK] at L7p L7q L7pq
  set Ap := ∑ χ ∈ Finset.univ.erase (0 : AddChar K ℂ), ‖fourierCoeff pK.pmf χ‖ ^ 2
  set Bq := ∑ χ ∈ Finset.univ.erase (0 : AddChar K ℂ), ‖fourierCoeff qK.pmf χ‖ ^ 2
  set Cpq := ∑ χ ∈ Finset.univ.erase (0 : AddChar K ℂ), ‖fourierCoeff (sumDist pK qK).pmf χ‖ ^ 2
  have hAp0 : 0 ≤ Ap := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hBq0 : 0 ≤ Bq := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hconv : Cpq ≤ kappa (Nat.card K) * Ap * Bq := by
    have := conv_fourier_le pK qK; rwa [← Nat.card_eq_fintype_card] at this
  set a := 1 / 2 - 2 / 3 * ρ
  have ha : 1 / 6 ≤ a := by simp only [a]; linarith
  have hapos : 0 < a := by linarith
  have hAp : Ap ≤ Real.log 2 * Dp / a := by
    rw [le_div_iff₀ hapos]
    have := L7p.1
    rw [div_mul_eq_mul_div, div_le_iff₀ hL] at this
    linarith
  have hBq : Bq ≤ Real.log 2 * Dq / a := by
    rw [le_div_iff₀ hapos]
    have := L7q.1
    rw [div_mul_eq_mul_div, div_le_iff₀ hL] at this
    linarith
  have hκ := kappa_pos (Nat.card K)
  have hDpq : Dpq ≤ C * Dp * Dq := by
    have h1 := L7pq.2
    have hb : 0 ≤ (1 / 2 + 2 / 3 * ρ) / Real.log 2 := by positivity
    have h2 : Cpq ≤ kappa (Nat.card K) * (Real.log 2 * Dp / a) * (Real.log 2 * Dq / a) := by
      refine hconv.trans ?_
      have := mul_le_mul hAp hBq hBq0 (by positivity)
      nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 hb
    refine h1.trans (h3.trans (le_of_eq ?_))
    simp only [C, coreConst, a]
    field_simp
  -- (cond-gap)
  have hgapP : wP * Dp ≤ ε + m := by
    have := cond_gap K P hPK
    have hAm : A ≤ m := le_max_left _ _
    simp only [Dp]
    nlinarith
  have hgapQ : wQ * Dq ≤ ε + m := by
    have := cond_gap K Q hQK
    have hBm : B ≤ m := le_max_right _ _
    simp only [Dq]
    nlinarith
  -- (mass-loss)
  have hlogd : 0 ≤ log2 d := by
    unfold log2; exact div_nonneg (Real.log_nonneg (by linarith)) hL.le
  have hmassP : (1 - wP) * log2 d ≤ m / 4 := by
    have h1 := four_mul_le_negPLogP (d := d) (by linarith) (by linarith) hα
    have h2 : negPLogP (1 - wP) ≤ binaryEntropy (1 - wP) := by
      unfold binaryEntropy
      have := negPLogP_nonneg (p := 1 - (1 - wP)) (by linarith); linarith
    have h3 := binaryEntropy_le_quot K P
    have hAm : A ≤ m := le_max_left _ _
    linarith
  have hmassQ : (1 - wQ) * log2 d ≤ m / 4 := by
    have h1 := four_mul_le_negPLogP (d := d) (by linarith) (by linarith) hβ
    have h2 : negPLogP (1 - wQ) ≤ binaryEntropy (1 - wQ) := by
      unfold binaryEntropy
      have := negPLogP_nonneg (p := 1 - (1 - wQ)) (by linarith); linarith
    have h3 := binaryEntropy_le_quot K Q
    have hBm : B ≤ m := le_max_right _ _
    linarith
  -- (quot-lb)
  have hq := quot_lb K P Q hPK hQK
  have hm0 : 0 ≤ m := le_max_of_le_left (shannonEntropy_nonneg _)
  have hC0 : 0 ≤ C := coreConst_nonneg _ hρ0
  have hprod : (wP * Dp) * (wQ * Dq) ≤ (ε + m) ^ 2 := by
    have h0 : 0 ≤ wP * Dp := mul_nonneg hwP.le hDp0
    have h0' : 0 ≤ wQ * Dq := mul_nonneg hwQ.le hDq0
    rw [sq]; exact mul_le_mul hgapP hgapQ h0' (by linarith)
  have hmain : wP * wQ * Dpq ≤ C * (ε + m) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hDpq (mul_nonneg hwP.le hwQ.le)
    nlinarith
  have hmass : (1 - wP * wQ) * log2 d ≤ m / 2 := by nlinarith
  have hfinal : 0 ≤ m * (1 / 2 - C * (2 * ε + m)) := mul_nonneg hm0 (by linarith)
  simp only [Dpq] at hmain
  nlinarith

end

end InfoTheory.PaperProofs.MrsGerberCyclicGroups
