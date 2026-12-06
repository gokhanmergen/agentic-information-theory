import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.DyadicTiltRate
import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.EventRedundancy

/-! Rate of the parameter-free horizon mixture on every power-tail class. -/

namespace InfoTheory.PaperProofs.RenewalCtwRedundancy

open scoped ENNReal BigOperators

private theorem kl_le_of_exp_dominates {α : Type*} [Fintype α] (P Q : PMF α) (B : ℝ)
    (h : ∀ w, P w ≤ ENNReal.ofReal (Real.exp B) * Q w) :
    klDivergence (finiteLaw P) (finiteLaw Q) ≤ B / Real.log 2 := by
  have hden : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold klDivergence
  rw [← mul_one (B / Real.log 2), ← (finiteLaw P).sum_one, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w _
  by_cases hp : 0 < (finiteLaw P).pmf w
  · rw [ite_eq_right (not_le.mpr hp)]
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _)) (h w)
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos B).le] at hreal
    have hq : 0 < (Q w).toReal := by
      by_contra! hn
      have hz : (Q w).toReal = 0 := le_antisymm hn ENNReal.toReal_nonneg
      change 0 < (P w).toReal at hp
      rw [hz, mul_zero] at hreal
      linarith
    have hh := Real.log_le_log (div_pos hp hq) ((div_le_iff₀ hq).2 hreal)
    rw [Real.log_exp] at hh
    rw [mul_comm (B / Real.log 2)]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh hden.le) hp.le
  · have hz : (finiteLaw P).pmf w = 0 := le_antisymm (not_lt.mp hp) ((finiteLaw P).nonneg _)
    simp [hz]

private theorem exp_add_mass (a b : ℝ) :
    ENNReal.ofReal (Real.exp (a + b)) =
      ENNReal.ofReal (Real.exp a) * ENNReal.ofReal (Real.exp b) := by
  rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

private theorem exp_log_nat_mass {n : ℕ} (hn : 0 < n) :
    ENNReal.ofReal (Real.exp (Real.log n)) = (n : ℝ≥0∞) := by
  rw [Real.exp_log (by positivity), ENNReal.ofReal_natCast]

private noncomputable def componentExponent (j : ℕ) (k : Fin ((j + 1) ^ 2)) : ℝ :=
  1 + ((k.val + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)

private noncomputable def mixCost (j l : ℕ) : ℝ :=
  ((j : ℝ) + l + 3) * Real.log 2 + 2 * Real.log ((j + 1 : ℕ) : ℝ)

private theorem mix_weight (j l : ℕ) :
    ENNReal.ofReal (Real.exp (-mixCost j l)) =
      (2 : ℝ≥0∞)⁻¹ * (2⁻¹ : ℝ≥0∞) ^ (j + 1) *
      (((j + 1) ^ 2 : ℕ) : ℝ≥0∞)⁻¹ * (2⁻¹ : ℝ≥0∞) ^ (l + 1) := by
  have hj : 0 < ((j + 1 : ℕ) : ℝ) := by positivity
  have he : Real.exp (mixCost j l) = (2 : ℝ) ^ (j + l + 3) * ((j + 1 : ℕ) : ℝ) ^ 2 := by
    rw [mixCost, Real.exp_add, show (j : ℝ) + l + 3 = ((j + l + 3 : ℕ) : ℝ) by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hj]
  rw [Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _), he,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast,
    Nat.cast_pow, ENNReal.mul_inv (by left; positivity) (by left; finiteness), ENNReal.inv_pow]
  rw [show j + l + 3 = 1 + (j + 1) + (l + 1) by omega, pow_add, pow_add, pow_one]
  simp only [mul_comm, mul_left_comm, mul_assoc]

private theorem Q_mm_fair_redundancy {n : ℕ} (P : PMF (Word n)) :
    klDivergence (finiteLaw P) (finiteLaw (Q_mm n)) ≤ (n : ℝ) + 1 := by
  have he : ENNReal.ofReal (Real.exp (((n : ℝ) + 1) * Real.log 2)) =
      (2 : ℝ≥0∞) * ((2 ^ n : ℕ) : ℝ≥0∞) := by
    rw [add_mul, Real.exp_add, Real.exp_nat_mul, one_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat,
      Nat.cast_pow, Nat.cast_ofNat, mul_comm]
  have h (w : Word n) : P w ≤
      ENNReal.ofReal (Real.exp (((n : ℝ) + 1) * Real.log 2)) * Q_mm n w := by
    rw [he]
    have hm := mul_le_mul_of_nonneg_left (Q_mm_fair_mass n w)
      (show 0 ≤ (2 : ℝ≥0∞) * ((2 ^ n : ℕ) : ℝ≥0∞) from zero_le)
    have hf : ((2 ^ n : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (pow_ne_zero n (by decide : (2 : ℕ) ≠ 0))
    have htop : ((2 ^ n : ℕ) : ℝ≥0∞) ≠ ⊤ := by simp
    rw [show (2 : ℝ≥0∞) * ((2 ^ n : ℕ) : ℝ≥0∞) *
        ((2 : ℝ≥0∞)⁻¹ * ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹) =
      (2 * (2 : ℝ≥0∞)⁻¹) * (((2 ^ n : ℕ) : ℝ≥0∞) * ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹) by ac_rfl,
      ENNReal.mul_inv_cancel hf htop, ENNReal.mul_inv_cancel (by norm_num) (by simp), mul_one] at hm
    exact (P.coe_le_one w).trans hm
  have hh := kl_le_of_exp_dominates P (Q_mm n) _ h
  have he' : ((n : ℝ) + 1) * Real.log 2 / Real.log 2 = (n : ℝ) + 1 := by
    field_simp
  rwa [he'] at hh

private theorem Q_mm_component_redundancy {n j l : ℕ} (k : Fin ((j + 1) ^ 2))
    (horizon : n ≤ 2 ^ (j + 1)) (gap : PMF ℕ) (hμ : meanGap gap ≠ ⊤)
    (hβ : 1 < componentExponent j k)
    (htail : PowerTail (componentExponent j k) (2 ^ l) gap) :
    klDivergence (finiteLaw (renewalBlock gap hμ n)) (finiteLaw (Q_mm n)) ≤
      (horizonTiltCost (2 ^ (j + 1)) (componentExponent j k) (2 ^ l) +
        Real.log ((2 ^ (j + 1) : ℕ) : ℝ) + 1 + Real.log ((2 ^ (j + 1) + 1 : ℕ) : ℝ) +
        mixCost j l) / Real.log 2 := by
  let N := 2 ^ (j + 1)
  let r := componentExponent j k
  let Q := horizonRenewalCode N (by positivity : 0 < N) r (2 ^ l)
  let B := horizonTiltCost N r (2 ^ l) + Real.log N + 1
  let C := B + Real.log ((N + 1 : ℕ) : ℝ) + mixCost j l
  let E (x : ℝ) := ENNReal.ofReal (Real.exp x)
  apply kl_le_of_exp_dominates
  intro w
  have hh := horizonRenewalCode_domination (show 0 < N by positivity) gap hμ hβ
    (show (0 : ℝ) < 2 ^ l by positivity) htail
  have hf : renewalBlock gap hμ n w ≤ E (B + Real.log ((N + 1 : ℕ) : ℝ)) * extendHorizon Q n w := by
    change _ ≤ ENNReal.ofReal (Real.exp (B + Real.log ((N + 1 : ℕ) : ℝ))) * _
    rw [extendHorizon_prefix horizon, ← renewalBlock_prefixWord gap hμ horizon, exp_add_mass,
      exp_log_nat_mass (Nat.succ_pos _)]
    exact map_mass_le _ _ _ _ (fun x => by
      simpa only [B, Q, mul_comm] using hh x) w
  have hm : E (-mixCost j l) * extendHorizon Q n w ≤ Q_mm n w := by
    change ENNReal.ofReal (Real.exp (-mixCost j l)) * _ ≤ _
    rw [mix_weight]
    exact Q_mm_dominates_component n j l k w
  have he : E (mixCost j l) * E (-mixCost j l) = 1 := by
    change ENNReal.ofReal (Real.exp (mixCost j l)) * ENNReal.ofReal (Real.exp (-mixCost j l)) = _
    rw [← exp_add_mass, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one]
  change renewalBlock gap hμ n w ≤ E C * Q_mm n w
  calc
    _ ≤ E (B + Real.log ((N + 1 : ℕ) : ℝ)) * extendHorizon Q n w := hf
    _ = E C * (E (-mixCost j l) * extendHorizon Q n w) := by
      have h' : E C = E (B + Real.log ((N + 1 : ℕ) : ℝ)) * E (mixCost j l) := exp_add_mass _ _
      rw [h', ← mul_assoc, mul_assoc (E (B + Real.log ((N + 1 : ℕ) : ℝ))), he, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left hm zero_le

private theorem tiltRateConstant_pos {β : ℝ} (hβ : 1 < β) : 0 < tiltRateConstant β := by
  have h0 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have h1 : (2 : ℝ) ^ ((1 - β) / 2) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  unfold tiltRateConstant
  have hlog := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  positivity

private theorem tiltRateConstant_bound {β γ : ℝ} (hβ : 1 < β)
    (hl : (1 + β) / 2 ≤ γ) (hr : γ ≤ β) :
    tiltRateConstant γ ≤ tiltRateConstant β + tiltRateConstant ((1 + β) / 2) := by
  have hγ : 1 < γ := by linarith
  have h0 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have h1 : (2 : ℝ) ^ ((1 - (1 + β) / 2) / 2) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h2 : (2 : ℝ) ^ ((1 - β) / 2) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have he : (2 : ℝ) ^ ((1 - γ) / 2) ≤ (2 : ℝ) ^ ((1 - (1 + β) / 2) / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  unfold tiltRateConstant
  have hl' := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  have hleft : (1 + Real.log 2 + 2 * (1 + γ)) / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) ≤
      (1 + Real.log 2 + 2 * (1 + β)) / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) :=
    div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hright : 2 / (1 - (2 : ℝ) ^ ((1 - γ) / 2)) ≤
      2 / (1 - (2 : ℝ) ^ ((1 - (1 + β) / 2) / 2)) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  linarith only [hleft, hright, (show 0 ≤ 2 / (1 - (2 : ℝ) ^ ((1 - β) / 2)) by positivity),
    (show 0 ≤ (1 + Real.log 2 + 2 * (1 + (1 + β) / 2)) / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) by positivity)]

set_option maxHeartbeats 1000000 in
/-- The same probability assignment attains the expected minimax upper rate on
every power-tail class. -/
theorem minimax_renewal_upper {β C : ℝ} (hβ : 1 < β) (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∀ (gap : PMF ℕ) (h : PowerTail β C gap) (n : ℕ), 1 ≤ n →
      klDivergence (finiteLaw (renewalBlock gap (meanGap_ne_top hβ hC h) n)) (finiteLaw (Q_mm n)) ≤
        c * (n : ℝ) ^ (1 / (1 + β)) := by
  obtain ⟨l, hl⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  obtain ⟨J, hJ⟩ := exists_nat_gt (β - 1 + 2 / (β - 1))
  let N₀ : ℕ := 2 ^ J
  let A := max 1 ((2 : ℝ) ^ β * (2 : ℝ) ^ l)
  let B := tiltRateConstant β + tiltRateConstant ((1 + β) / 2)
  let F := ((l : ℝ) + 8) * Real.log 2 + 1
  have hlogden : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA : 1 ≤ A := le_max_left _ _
  have hApos : 0 < A := by linarith
  have hB : 0 < B := add_pos (tiltRateConstant_pos hβ) (tiltRateConstant_pos (by linarith))
  have hF : 0 < F := by dsimp [F]; positivity
  refine ⟨(4 * B * A + 5 * (1 + β) + F) / Real.log 2 + (N₀ : ℝ) + 1, by positivity, ?_⟩
  intro gap hg n hn
  let hμ := meanGap_ne_top hβ hC hg
  let X := (n : ℝ) ^ (1 / (1 + β))
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by linarith
  have hx : 1 ≤ X := Real.one_le_rpow (by linarith) (by positivity)
  have hXpos : 0 < X := by linarith
  by_cases hsmall : n < N₀
  · refine (Q_mm_fair_redundancy (renewalBlock gap hμ n)).trans ?_
    have hn' : (n : ℝ) < N₀ := by exact_mod_cast hsmall
    have hc : (N₀ : ℝ) + 1 ≤ (4 * B * A + 5 * (1 + β) + F) / Real.log 2 + (N₀ : ℝ) + 1 := by
      have h : 0 ≤ (4 * B * A + 5 * (1 + β) + F) / Real.log 2 := by positivity
      linarith
    change (n : ℝ) + 1 ≤ _ * X
    exact (by linarith : (n : ℝ) + 1 ≤ (N₀ : ℝ) + 1).trans (hc.trans
      (by nth_rw 1 [← mul_one ((4 * B * A + 5 * (1 + β) + F) / Real.log 2 + (N₀ : ℝ) + 1)]; gcongr))
  · let j := n.log2
    let N : ℕ := 2 ^ (j + 1)
    let d : ℝ := (j + 1 : ℕ)
    have hd : 0 < d := by dsimp [d]; positivity
    have hj : J ≤ j := (Nat.le_log2 (by omega)).2 (not_lt.mp hsmall)
    have hlo : n ≤ N := (Nat.log2_lt (by omega)).1 (Nat.lt_succ_self j) |>.le
    have hhi : N ≤ 2 * n := by
      have h := Nat.log2_self_le (show n ≠ 0 by omega)
      rw [show N = 2 * 2 ^ j by dsimp [N]; rw [pow_succ, mul_comm]]
      exact Nat.mul_le_mul_left _ h
    have hdJ : (J : ℝ) ≤ d := by
      dsimp [d]
      exact_mod_cast (show J ≤ j + 1 by omega)
    have hJ' : β - 1 + 2 / (β - 1) < d := hJ.trans_le hdJ
    have hβm : 0 < β - 1 := by linarith
    have hdp : 2 ≤ d * (β - 1) := by
      have hr : 2 / (β - 1) ≤ d := by linarith
      exact (div_le_iff₀ hβm).1 hr
    have hdu : d * (β - 1) ≤ d ^ 2 := by
      have hr : β - 1 ≤ d := by linarith [show 0 ≤ 2 / (β - 1) by positivity]
      simpa [pow_two, mul_comm] using (mul_le_mul_of_nonneg_left hr hd.le)
    let t := ⌊d * (β - 1)⌋₊
    have ht2 : 2 ≤ t := Nat.le_floor (by simpa using hdp)
    have ht : t ≤ (j + 1) ^ 2 := by
      have h := (Nat.floor_le (show 0 ≤ d * (β - 1) by positivity)).trans hdu
      dsimp [d] at h
      exact_mod_cast h
    let k : Fin ((j + 1) ^ 2) := ⟨t - 1, by omega⟩
    let γ := componentExponent j k
    have heγ : γ = 1 + (t : ℝ) / d := by
      dsimp [γ, componentExponent, d, k]
      rw [show t - 1 + 1 = t by omega]
    have hγhi : γ ≤ β := by
      rw [heγ]
      have h := Nat.floor_le (show 0 ≤ d * (β - 1) by positivity)
      have h' := (div_le_iff₀ hd).2 (show (t : ℝ) ≤ (β - 1) * d by simpa [t, mul_comm] using h)
      linarith
    have hγdiff : β - γ ≤ 1 / d := by
      have h := Nat.lt_floor_add_one (d * (β - 1))
      change d * (β - 1) < (t : ℝ) + 1 at h
      rw [heγ]
      apply (le_div_iff₀ hd).2
      field_simp
      nlinarith
    have hγlo : (1 + β) / 2 ≤ γ := by
      have h' : 1 / d ≤ (β - 1) / 2 := by
        apply (div_le_iff₀ hd).2
        linarith [show (β - 1) / 2 * d = d * (β - 1) / 2 by ring]
      linarith
    have hγ : 1 < γ := by linarith
    have htail : PowerTail γ (2 ^ l) gap := by
      intro a ha
      refine (hg a ha).trans (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul hl.le
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ha) (by linarith))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
    have hNat : (N : ℝ) = (2 : ℝ) ^ (j + 1) := by dsimp [N]; norm_cast
    have hln : Real.log N = d * Real.log 2 := by rw [hNat, Real.log_pow]
    have hNpos : 0 < (N : ℝ) := by rw [hNat]; positivity
    have hNd : d ≤ N := by
      have h (k : ℕ) : k ≤ 2 ^ k := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ]
          have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          omega
      dsimp [d, N]
      exact_mod_cast h (j + 1)
    have hdlog := Real.log_le_log hd hNd
    have hdiff : 1 / (1 + γ) - 1 / (1 + β) ≤ 1 / d := by
      have h' : 1 ≤ (1 + γ) * (1 + β) := by nlinarith
      calc
        _ = (β - γ) / ((1 + γ) * (1 + β)) := by field_simp; ring
        _ ≤ (β - γ) := by
          apply (div_le_iff₀ (show 0 < (1 + γ) * (1 + β) by positivity)).2
          exact le_mul_of_one_le_right (by linarith) h'
        _ ≤ _ := hγdiff
    have hNpower : (N : ℝ) ^ (1 / (1 + γ)) ≤ 4 * X := by
      have hsplit : (N : ℝ) ^ (1 / (1 + γ)) =
          (N : ℝ) ^ (1 / (1 + β)) * (N : ℝ) ^ (1 / (1 + γ) - 1 / (1 + β)) := by
        rw [← Real.rpow_add hNpos, add_sub_cancel]
      have hN1 : (1 : ℝ) ≤ N := by rw [hNat]; exact one_le_pow₀ (by norm_num)
      have hsecond : (N : ℝ) ^ (1 / (1 + γ) - 1 / (1 + β)) ≤ 2 := by
        refine (Real.rpow_le_rpow_of_exponent_le hN1 hdiff).trans_eq ?_
        rw [hNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have he : ((j + 1 : ℕ) : ℝ) * (1 / d) = 1 := by change d * (1 / d) = 1; field_simp
        rw [he, Real.rpow_one]
      have hfirst : (N : ℝ) ^ (1 / (1 + β)) ≤ 2 * X := by
        have hhi' : (N : ℝ) ≤ 2 * n := by exact_mod_cast hhi
        have h := Real.rpow_le_rpow hNpos.le hhi' (show 0 ≤ 1 / (1 + β) by positivity)
        rw [Real.mul_rpow (by norm_num) hnpos.le] at h
        refine h.trans (mul_le_mul_of_nonneg_right ?_ hXpos.le)
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
          (show (1 : ℝ) ≤ 2 by norm_num) (show 1 / (1 + β) ≤ 1 by
            apply (div_le_iff₀ (show 0 < 1 + β by positivity)).2; linarith)
      rw [hsplit]
      exact (mul_le_mul hfirst hsecond (by positivity) (by positivity)).trans_eq (by ring)
    have hAn : (max 1 ((2 : ℝ) ^ γ * (2 : ℝ) ^ l) * (N : ℝ)) ^ (1 / (1 + γ)) ≤ A * (4 * X) := by
      rw [Real.mul_rpow (le_of_lt (zero_lt_one.trans_le (le_max_left _ _))) hNpos.le]
      have he : max 1 ((2 : ℝ) ^ γ * (2 : ℝ) ^ l) ≤ A := by
        apply max_le_max_left
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) hγhi) (by positivity)
      have he' : (max 1 ((2 : ℝ) ^ γ * (2 : ℝ) ^ l)) ^ (1 / (1 + γ)) ≤ A := by
        refine (Real.rpow_le_rpow (by positivity) he (by positivity)).trans ?_
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hA
          (show 1 / (1 + γ) ≤ 1 by apply (div_le_iff₀ (by positivity)).2; linarith)
      exact mul_le_mul he' hNpower (by positivity) hApos.le
    have hcost : horizonTiltCost N γ (2 ^ l) ≤ 4 * B * A * X := by
      refine (horizonTiltCost_le (show 0 < N by positivity) hγ).trans ?_
      exact (mul_le_mul (tiltRateConstant_bound hβ hγlo hγhi) hAn (by positivity) hB.le).trans_eq (by ring)
    have hlnN : Real.log N ≤ Real.log n + Real.log 2 := by
      have hhi' : (N : ℝ) ≤ 2 * n := by exact_mod_cast hhi
      have h := Real.log_le_log hNpos hhi'
      rwa [Real.log_mul (by norm_num) hnpos.ne', add_comm] at h
    have hlnN' : Real.log ((N + 1 : ℕ) : ℝ) ≤ Real.log N + Real.log 2 := by
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
      have he : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
        push_cast
        linarith
      have h := Real.log_le_log (show 0 < ((N + 1 : ℕ) : ℝ) by positivity) he
      rw [Real.log_mul (by norm_num) hNpos.ne'] at h
      simpa only [add_comm (Real.log 2)] using h
    have hmix : mixCost j l ≤ 3 * Real.log N + ((l : ℝ) + 2) * Real.log 2 := by
      unfold mixCost
      rw [hln] at *
      push_cast at *
      dsimp [d] at *
      push_cast at *
      nlinarith
    have hlogX : Real.log n ≤ (1 + β) * X := by
      have h := Real.log_le_sub_one_of_pos hXpos
      change Real.log ((n : ℝ) ^ (1 / (1 + β))) ≤ X - 1 at h
      rw [Real.log_rpow hnpos, one_div, mul_comm, ← div_eq_mul_inv] at h
      have h' := (div_le_iff₀ (show 0 < 1 + β by positivity)).1 h
      nlinarith
    have hr := Q_mm_component_redundancy k hlo gap hμ hγ htail
    change _ ≤ _ * X
    refine hr.trans ?_
    have hs :
        horizonTiltCost N γ (2 ^ l) + Real.log N + 1 + Real.log ((N + 1 : ℕ) : ℝ) + mixCost j l ≤
          (4 * B * A + 5 * (1 + β) + F) * X := by
      have hf := mul_le_mul_of_nonneg_left hx hF.le
      dsimp [F] at hf ⊢
      nlinarith
    have hs' := div_le_div_of_nonneg_right hs hlogden.le
    exact hs'.trans (by
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) N₀]) hXpos.le)

end InfoTheory.PaperProofs.RenewalCtwRedundancy
