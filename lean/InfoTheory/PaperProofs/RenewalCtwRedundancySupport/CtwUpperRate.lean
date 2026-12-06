import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.TerminalExpectation
import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.EventRedundancy

/-! The uniform expected redundancy upper bound for exact Willems KT-CTW. -/

namespace InfoTheory.PaperProofs.RenewalCtwRedundancy

open scoped BigOperators ENNReal

private theorem log2_mono_on {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : log2 x ≤ log2 y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx h) (Real.log_pos (by norm_num)).le

private theorem log2_mul_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log2 (x * y) = log2 x + log2 y := by rw [log2, Real.log_mul hx.ne' hy.ne']; unfold log2; ring

private theorem log2_pow (x : ℝ) (n : ℕ) : log2 (x ^ n) = n * log2 x := by
  simp [log2, Real.log_pow, mul_div_assoc]

private theorem log2_two : log2 2 = 1 := by
  exact div_self (Real.log_pos (by norm_num)).ne'

/-- A finite expected redundancy bound using the terminal-one probability.
The terminal coin uses probability `1/n` of a renewal. -/
theorem ctw_redundancy_le_comb (gap : PMF ℕ) (hμ : meanGap gap ≠ ⊤) {n : ℕ}
    (hn : 2 ≤ n) (K : ℕ) :
    klDivergence (finiteLaw (renewalBlock gap hμ n)) (finiteLaw (ctwBlock n)) ≤
      (3 * K + 1 : ℝ) + ((K : ℝ) + 1) * log2 (leafFactor n)⁻¹ +
      (n : ℝ) * log2 (1 - (n : ℝ)⁻¹)⁻¹ +
      (n : ℝ) * (forwardDelay gap hμ K).toReal * log2 n := by
  classical
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by linarith
  have hq' : (n : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  let q : unitInterval := ⟨(n : ℝ)⁻¹, by positivity, hq'.le⟩
  have hqpos : 0 < (q : ℝ) := by dsimp [q]; positivity
  have hqone : (q : ℝ) < 1 := hq'
  let A : ℝ := (1 - (q : ℝ))⁻¹
  have hA : 0 < A := inv_pos.mpr (sub_pos.mpr hqone)
  let T := hazardComb gap q 0 K
  let P := finiteLaw (renewalBlock gap hμ n)
  let Q := finiteLaw (ctwBlock n)
  have hleaf : 0 < leafFactor n := by unfold leafFactor; positivity
  have hlogn : 0 ≤ log2 (n : ℝ) := div_nonneg (Real.log_nonneg (by linarith))
    (Real.log_pos (by norm_num)).le
  let overhead : ℝ := (3 * K + 1 : ℝ) + ((K : ℝ) + 1) * log2 (leafFactor n)⁻¹ + (n : ℝ) * log2 A
  have hword (w : Word n) (hp : 0 < P.pmf w) :
      log2 (P.pmf w / Q.pmf w) ≤ overhead + terminalHits K (List.ofFn w) * log2 n := by
    let u := List.ofFn w
    let v := paramWeight T (rows u)
    let b := terminalHits K u
    have hv : 0 ≤ v := paramWeight_nonneg T (rows u)
    have hQ : 0 < Q.pmf w := by
      change (0 : ℝ) < (finiteLaw (ctwBlock n)).pmf w
      rw [ctwBlock_finiteLaw]
      exact depthWeight_pos _ _
    have hN : u.length = n := List.length_ofFn
    have hkt := ctwWeight_ge_parameter_tree T u
    rw [hN, hazardComb_shape, comb_nodes, comb_leaves] at hkt
    change (2⁻¹ : ℝ) ^ (2 * K + 1) * leafFactor n ^ (K + 1) * v ≤ ctwWeight u at hkt
    have hmodel : v ≤ (2 : ℝ) ^ (2 * K + 1) * (leafFactor n)⁻¹ ^ (K + 1) * Q.pmf w := by
      have ht : 0 < (2 : ℝ)⁻¹ ^ (2 * K + 1) * leafFactor n ^ (K + 1) := by positivity
      have h : v ≤ ctwWeight u / ((2⁻¹ : ℝ) ^ (2 * K + 1) * leafFactor n ^ (K + 1)) :=
        (le_div_iff₀ ht).2 ((mul_comm v _).le.trans hkt)
      simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow, inv_inv] at h
      change v ≤ _ * (finiteLaw (ctwBlock n)).pmf w
      rw [ctwBlock_finiteLaw]
      simpa only [u, mul_comm, mul_left_comm, mul_assoc] using h
    have hrenew := wordMass_le_hazardComb gap hμ q hqpos hqone K u
    rw [wordMass_ofFn, hN] at hrenew
    have hr : P.pmf w ≤ (2 : ℝ) ^ min K n * A ^ n * (n : ℝ) ^ b * v := by
      have hfin : (2 : ℝ≥0∞) ^ min K n * ENNReal.ofReal (1 - (q : ℝ))⁻¹ ^ n *
          ENNReal.ofReal (q : ℝ)⁻¹ ^ terminalHits K u *
          ENNReal.ofReal (paramWeight (hazardComb gap q 0 K) (rows u)) ≠ ⊤ := by finiteness
      have h := ENNReal.toReal_mono hfin hrenew
      have hA' : 0 ≤ (1 - (q : ℝ))⁻¹ := hA.le
      have hv' : 0 ≤ paramWeight (hazardComb gap q 0 K) (rows u) := hv
      simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
        ENNReal.toReal_ofReal hA', ENNReal.toReal_ofReal hv', ENNReal.toReal_ofReal (inv_nonneg.mpr hqpos.le)] at h
      simpa only [P, finiteLaw, A, b, v, T, q, inv_inv] using h
    have hs : P.pmf w / Q.pmf w ≤ (2 : ℝ) ^ (3 * K + 1) *
        (leafFactor n)⁻¹ ^ (K + 1) * A ^ n * (n : ℝ) ^ b := by
      apply (div_le_iff₀ hQ).2
      calc
        _ ≤ (2 : ℝ) ^ K * A ^ n * (n : ℝ) ^ b * v :=
          hr.trans (by gcongr <;> first | norm_num | exact (show 0 ≤ v from paramWeight_nonneg T (rows u)))
        _ ≤ (2 : ℝ) ^ K * A ^ n * (n : ℝ) ^ b *
              ((2 : ℝ) ^ (2 * K + 1) * (leafFactor n)⁻¹ ^ (K + 1) * Q.pmf w) := by gcongr
        _ = _ := by rw [show 3 * K + 1 = K + (2 * K + 1) by omega, pow_add]; ring
    have hlogs := log2_mono_on (div_pos hp hQ) hs
    rw [log2_mul_pos (by positivity) (by positivity), log2_mul_pos (by positivity) (by positivity),
      log2_mul_pos (by positivity) (by positivity)] at hlogs
    simpa only [log2_pow, log2_two, mul_one, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
      Nat.cast_ofNat, overhead, b] using hlogs
  have hsum : ∑ w : Word n, (P.pmf w * (overhead + terminalHits K (List.ofFn w) * log2 n)) =
      overhead + (∑ w : Word n, P.pmf w * terminalHits K (List.ofFn w)) * log2 n := by
    simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, P.sum_one, one_mul]
  calc
    _ ≤ ∑ w : Word n, (P.pmf w * (overhead + terminalHits K (List.ofFn w) * log2 n)) := by
      unfold klDivergence
      apply Finset.sum_le_sum
      intro w _
      change (if P.pmf w ≤ 0 then 0 else P.pmf w * log2 (P.pmf w / Q.pmf w)) ≤ _
      by_cases hp : 0 < P.pmf w
      · rw [ite_eq_right (not_le.mpr hp)]
        exact mul_le_mul_of_nonneg_left (hword w hp) hp.le
      · have hz : P.pmf w = 0 := le_antisymm (not_lt.mp hp) (P.nonneg _)
        simp [hz]
    _ = _ := hsum
    _ ≤ _ := by
      have hterm := renewal_terminalHits_expectation gap hμ K n
      exact add_le_add_right (mul_le_mul_of_nonneg_right hterm hlogn) overhead

/-- Uniform upper rate across the stationary renewal power-tail ball. -/
theorem ctw_worst_case_upper {β C : ℝ} (hβ : 1 < β) (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∀ (gap : PMF ℕ) (h : PowerTail β C gap) (n : ℕ), 2 ≤ n →
      klDivergence (finiteLaw (renewalBlock gap (meanGap_ne_top hβ hC h) n)) (finiteLaw (ctwBlock n)) ≤
        c * (n : ℝ) ^ (1 / (1 + β)) * log2 n := by
  have hlogden : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨16 + 2 / Real.log 2 + C, by positivity, ?_⟩
  intro gap hg n hn
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by linarith
  let x := (n : ℝ) ^ (1 / (1 + β))
  let K := ⌈x⌉₊
  have hx : 1 ≤ x := Real.one_le_rpow (by linarith) (by positivity)
  have hxK : x ≤ K := Nat.le_ceil _
  have hK1 : 1 ≤ K := by exact_mod_cast hx.trans hxK
  have hK : (K : ℝ) ≤ 2 * x := by have := Nat.ceil_lt_add_one (zero_le_one.trans hx); linarith
  have hlogn : 1 ≤ log2 (n : ℝ) := log2_two ▸ log2_mono_on (by norm_num) hn2
  have hβpos : 0 < 1 + β := by linarith
  have hfd : (forwardDelay gap (meanGap_ne_top hβ hC hg) K).toReal ≤ C * (K : ℝ) ^ (-β) := by
    have hinv : (meanGap gap)⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr (meanGap_ge_one gap)
    have h := (mul_le_of_le_one_left' hinv : (meanGap gap)⁻¹ * gapTail gap K ≤ gapTail gap K)
    simpa only [forwardDelay_apply, ENNReal.toReal_ofReal (by positivity : 0 ≤ C * (K : ℝ) ^ (-β))]
      using (ENNReal.toReal_mono ENNReal.ofReal_ne_top (h.trans (hg K hK1)))
  have hfk : (n : ℝ) * (forwardDelay gap (meanGap_ne_top hβ hC hg) K).toReal ≤ C * x := by
    have hp : (K : ℝ) ^ (-β) ≤ x ^ (-β) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hxK (by linarith)
    have he : (n : ℝ) * x ^ (-β) = x := by
      unfold x
      rw [← Real.rpow_mul hnpos.le]
      nth_rw 1 [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hnpos]
      congr 1
      field_simp
      ring
    calc
      _ ≤ (n : ℝ) * (C * (K : ℝ) ^ (-β)) := mul_le_mul_of_nonneg_left hfd hnpos.le
      _ ≤ C * ((n : ℝ) * x ^ (-β)) := by rw [mul_left_comm]; gcongr
      _ = _ := by rw [he]
  have hleaf : log2 (leafFactor n)⁻¹ ≤ 3 * log2 n := by
    have hl : 0 < (leafFactor n)⁻¹ := by unfold leafFactor; positivity
    have hm : (leafFactor n)⁻¹ ≤ 4 * (n : ℝ) := by
      rw [leafFactor, inv_div]
      apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
      have h := mul_le_mul_of_nonneg_right Real.pi_le_four (show 0 ≤ (n : ℝ) + 1 by positivity)
      linarith
    have h := log2_mono_on hl hm
    rw [log2_mul_pos (by norm_num : (0 : ℝ) < 4) hnpos,
      show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, log2_pow, log2_two] at h
    linarith
  have hz : (n : ℝ) * log2 (1 - (n : ℝ)⁻¹)⁻¹ ≤ 2 / Real.log 2 := by
    have hpos : 0 < 1 - (n : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    have he : (1 - (n : ℝ)⁻¹)⁻¹ - 1 = (n : ℝ)⁻¹ / (1 - (n : ℝ)⁻¹) := by
      have hne : (n : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hnpos.ne', hpos.ne', hne]
      ring
    rw [he] at h
    have hninv : (n : ℝ)⁻¹ ≤ 1 / 2 := (inv_anti₀ (by norm_num) hn2).trans (by norm_num)
    have he' : (n : ℝ) * ((n : ℝ)⁻¹ / (1 - (n : ℝ)⁻¹)) ≤ 2 := by
      rw [← mul_div_assoc, mul_inv_cancel₀ hnpos.ne']
      apply (div_le_iff₀ hpos).2
      linarith
    unfold log2
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left h hnpos.le).trans he') hlogden.le
  refine (ctw_redundancy_le_comb gap (meanGap_ne_top hβ hC hg) hn K).trans ?_
  have h1 : (3 * K + 1 : ℝ) ≤ 7 * x * log2 n := by
    have h := mul_le_mul_of_nonneg_left hlogn (show 0 ≤ 7 * x by positivity)
    linarith
  have h2 : ((K : ℝ) + 1) * log2 (leafFactor n)⁻¹ ≤ 9 * x * log2 n := by
    calc
      _ ≤ (3 * x) * (3 * log2 n) :=
        mul_le_mul (by linarith) hleaf
          (div_nonneg (Real.log_nonneg (by
            rw [leafFactor, inv_div]
            apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
            nlinarith [Real.two_le_pi])) hlogden.le) (by positivity)
      _ = _ := by ring
  have h3 : (n : ℝ) * log2 (1 - (n : ℝ)⁻¹)⁻¹ ≤ (2 / Real.log 2) * x * log2 n :=
    hz.trans (by
      have hb := mul_le_mul (by exact hx) hlogn (by norm_num : (0 : ℝ) ≤ 1) (by positivity)
      simpa only [one_mul, mul_one, mul_assoc] using mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2 / Real.log 2))
  have h4 := mul_le_mul_of_nonneg_right hfk (show 0 ≤ log2 (n : ℝ) by linarith)
  change _ ≤ (16 + 2 / Real.log 2 + C) * x * log2 n
  nlinarith

end InfoTheory.PaperProofs.RenewalCtwRedundancy
