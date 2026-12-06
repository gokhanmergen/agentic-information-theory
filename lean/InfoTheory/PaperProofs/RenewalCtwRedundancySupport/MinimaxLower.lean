import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.PairedRenewal
import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.CtwLowerScaling

/-! Matching expected minimax renewal converse from the paired-gap family. -/

namespace InfoTheory.PaperProofs.RenewalCtwRedundancy

open MeasureTheory Filter
open scoped ENNReal BigOperators

private theorem pairedEvent_joint_mass {L n : ℕ} (P : Word L → PMF (Word n)) (m : ℕ)
    (p : ℝ) (hp : ∀ θ, p ≤ ((P θ).toMeasure {w | pairedEvent m (θ, w) = true}).toReal) :
    p ≤ ((parameterJoint (ProbDist.uniform (α := Word L)) (fun θ => finiteLaw (P θ))).map
      (pairedEvent m)).pmf true := by
  classical
  let W := ProbDist.uniform (α := Word L)
  have h (θ : Word L) :
      (∑ w : Word n, if pairedEvent m (θ, w) = true then (P θ w).toReal else 0) =
        ((P θ).toMeasure {w | pairedEvent m (θ, w) = true}).toReal := by
    have hf (w : Word n) :
        ({w | pairedEvent m (θ, w) = true} : Set (Word n)).indicator (P θ) w ≠ ⊤ := by
      rw [Set.indicator_apply]
      split
      · exact PMF.apply_ne_top _ _
      · simp
    rw [PMF.toMeasure_apply_fintype, ENNReal.toReal_sum (fun w _ => hf w)]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, apply_ite ENNReal.toReal, ENNReal.toReal_zero]
  calc
    _ = ∑ θ, W.pmf θ * p := by rw [← Finset.sum_mul, W.sum_one, one_mul]
    _ ≤ ∑ θ, W.pmf θ * ((P θ).toMeasure {w | pairedEvent m (θ, w) = true}).toReal :=
      Finset.sum_le_sum (fun θ _ => mul_le_mul_of_nonneg_left (hp θ) (W.nonneg _))
    _ = _ := by
      unfold ProbDist.map parameterJoint
      dsimp only
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro θ _
      rw [← h θ, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      norm_num [finiteLaw, W, mul_ite]

private theorem paired_minimax_finite {β C : ℝ} (hβ : 1 < β) (hC : 0 < C) {M : ℝ}
    (hM : 1 ≤ M) (hbound : ∀ gap : PMF ℕ, PowerTail β C gap → meanGap gap ≤ ENNReal.ofReal M)
    {L n : ℕ} (hL : 16 ≤ L) (hn : 4 ≤ n)
    (hsize : 64 * L ^ 2 ≤ n) (hbudget : (L : ℝ) / n ≤ C * (2 * (L : ℝ)) ^ (-β))
    (Q : PMF (Word n)) :
    ∃ gap : PMF ℕ, ∃ hμ : meanGap gap ≠ ⊤,
      PowerTail β C gap ∧
        (((16 * M)⁻¹ * ((L / 8 : ℕ) : ℝ) - 1 : ℝ) : EReal) ≤
          klDivergenceEReal (finiteLaw (renewalBlock gap hμ n)) (finiteLaw Q) := by
  have hLn : L ≤ n := by
    have hL' : L ≤ L ^ 2 := by nlinarith
    omega
  have hp : (L : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ ≤ 1 := by
    calc
      _ ≤ (n : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hLn) zero_le
      _ ≤ _ := ENNReal.mul_inv_le_one _
  let gaps (θ : Word L) := pairedGap θ (n : ℝ≥0∞)⁻¹ hp
  have hg (θ : Word L) : PowerTail β C (gaps θ) := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have he : ENNReal.ofReal ((n : ℝ)⁻¹) = (n : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos hn', ENNReal.ofReal_natCast]
    have hh (p : ℝ≥0∞) (hep : p = ENNReal.ofReal ((n : ℝ)⁻¹))
        (h : (L : ℝ≥0∞) * p ≤ 1) : PowerTail β C (pairedGap θ p h) := by
      subst p
      exact pairedGap_powerTail θ h (by linarith : 0 ≤ β) hC.le
        (by simpa only [div_eq_mul_inv] using hbudget)
    exact hh _ he.symm hp

  let hμ θ := meanGap_ne_top hβ hC (hg θ)
  let P (θ : Word L) := renewalBlock (gaps θ) (hμ θ) n
  let m := L / 8
  have hm : m ≤ L := Nat.div_le_self _ _
  have hmpos : 0 < m := by dsimp [m]; omega
  let p : ℝ := (16 * M)⁻¹
  let q : ℝ := ((2 : ℝ) ^ m)⁻¹
  have hp0 : 0 < p := by dsimp [p]; positivity
  have hq0 : 0 < q := by dsimp [q]; positivity
  have hq1 : q < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) hmpos.ne')
  have hP := pairedEvent_joint_mass P m p (fun θ => by
    have h := pairedEvent_source_mass θ (by omega) hn hp hsize (hμ θ)
    have hf := (ENNReal.toReal_mono (measure_ne_top _ _) h)
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by norm_num)] at hf
    refine le_trans ?_ hf
    have hpos : 0 < (meanGap (gaps θ)).toReal :=
      ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le (meanGap_ge_one _))) (hμ θ)
    have hle : (meanGap (gaps θ)).toReal ≤ M := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound _ (hg θ))
      simpa only [ENNReal.toReal_ofReal (by linarith : 0 ≤ M)] using h
    dsimp [p]
    simp only [mul_inv_rev, one_div]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hpos hle) (by norm_num))
  obtain ⟨θ, hθ⟩ := minimax_ge_prior_event (ProbDist.uniform (α := Word L))
    (fun θ => finiteLaw (P θ)) (finiteLaw Q) (pairedEvent m) hp0 hq0 hq1 hP
      (pairedEvent_independent_le hm (finiteLaw Q))
  refine ⟨gaps θ, hμ θ, hg θ, ?_⟩
  have he : -p * log2 q - 1 = p * (m : ℝ) - 1 := by
    unfold log2
    dsimp only [q]
    rw [Real.log_inv, Real.log_pow]
    field_simp
  rw [he] at hθ
  exact hθ

/-- The expected minimax lower rate on each stationary renewal power-tail ball.
Divergence is extended-valued so this includes every normalized coding law. -/
theorem minimax_renewal_lower {β C : ℝ} (hβ : 1 < β) (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ Q : PMF (Word n),
      ∃ gap : PMF ℕ, ∃ hμ : meanGap gap ≠ ⊤, PowerTail β C gap ∧
        ((c * (n : ℝ) ^ (1 / (1 + β)) : ℝ) : EReal) ≤
          klDivergenceEReal (finiteLaw (renewalBlock gap hμ n)) (finiteLaw Q) := by
  obtain ⟨M, hM, hbound⟩ := meanGap_uniform_bound hβ hC
  let p : ℝ := (16 * M)⁻¹
  let a : ℝ := 1 / (1 + β)
  let d : ℝ := min 1 ((C / (2 : ℝ) ^ β) ^ a)
  have hp : 0 < p := by dsimp [p]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hd : 0 < d := lt_min zero_lt_one (by positivity)
  have hd1 : d ≤ 1 := min_le_left _ _
  have hx : Tendsto (fun n : ℕ => (n : ℝ) ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  have hb : 0 < 1 - 2 * a := by
    dsimp [a]
    apply sub_pos.mpr
    rw [mul_one_div]
    apply (div_lt_iff₀ (by positivity)).2
    linarith
  have hy : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - 2 * a)) atTop atTop :=
    (tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop
  have hE₁ : ∀ᶠ n : ℕ in atTop, (32 + 64 / p) / d ≤ (n : ℝ) ^ a :=
    hx.eventually_ge_atTop _
  have hE₂ : ∀ᶠ n : ℕ in atTop, (64 : ℝ) ≤ (n : ℝ) ^ (1 - 2 * a) :=
    hy.eventually_ge_atTop _
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hE₁.and (hE₂.and (eventually_ge_atTop (4 : ℕ))))
  refine ⟨p * d / 64, by positivity, N₀, ?_⟩
  intro n hn Q
  obtain ⟨hL₁, hsize₁, hn₄⟩ := hN₀ n hn
  let X := (n : ℝ) ^ a
  let L := ⌊d * X⌋₊
  have hX : 0 < X := by dsimp [X]; positivity
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hLX : (L : ℝ) ≤ d * X := Nat.floor_le (by positivity)
  have hLX' : 32 + 64 / p ≤ d * X := by
    have h := (div_le_iff₀ hd).1 hL₁
    simpa only [X, mul_comm d] using h
  have hLXlo : d * X / 2 ≤ (L : ℝ) := by
    have h := Nat.lt_floor_add_one (d * X)
    change d * X < (L : ℝ) + 1 at h
    linarith [show 0 ≤ 64 / p by positivity]
  have hL : 16 ≤ L := by
    have h : (16 : ℝ) ≤ L := by linarith [show 0 ≤ 64 / p by positivity]
    exact_mod_cast h
  have hsize : 64 * L ^ 2 ≤ n := by
    have hS : (64 : ℝ) * (L : ℝ) ^ 2 ≤ n := by
      have hX2 : (64 : ℝ) * X ^ 2 ≤ n := by
        have hN : (n : ℝ) ^ (1 - 2 * a) * X ^ 2 = n := by
          dsimp [X]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le, ← Real.rpow_add hnpos]
          norm_num
          rw [show 1 - 2 * a + a * 2 = 1 by ring, Real.rpow_one]
        exact (mul_le_mul_of_nonneg_right hsize₁ (by positivity)).trans_eq hN
      exact (show (64 : ℝ) * (L : ℝ) ^ 2 ≤ 64 * X ^ 2 by
        have h : (L : ℝ) ≤ X := hLX.trans (by simpa using mul_le_mul_of_nonneg_right hd1 hX.le)
        gcongr).trans hX2
    exact_mod_cast hS
  have hbudget : (L : ℝ) / n ≤ C * (2 * (L : ℝ)) ^ (-β) := by
    have hLpos : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    have hdβ : d ^ (1 + β) ≤ C / (2 : ℝ) ^ β := by
      have h := Real.rpow_le_rpow hd.le (min_le_right (1 : ℝ) ((C / (2 : ℝ) ^ β) ^ a))
        (show 0 ≤ 1 + β by positivity)
      dsimp only [a] at h
      rw [one_div, Real.rpow_inv_rpow (by positivity) (by linarith : 1 + β ≠ 0)] at h
      exact h
    have hLexp : (L : ℝ) ^ (1 + β) ≤ C / (2 : ℝ) ^ β * n := by
      refine (Real.rpow_le_rpow hLpos.le hLX (by positivity)).trans ?_
      rw [Real.mul_rpow hd.le hX.le]
      have hXβ : X ^ (1 + β) = n := by
        dsimp [X, a]
        rw [one_div, Real.rpow_inv_rpow hnpos.le (by linarith : 1 + β ≠ 0)]
      rw [hXβ]
      exact mul_le_mul_of_nonneg_right hdβ hnpos.le
    rw [Real.rpow_neg (show 0 ≤ 2 * (L : ℝ) by positivity), ← div_eq_mul_inv]
    apply (div_le_div_iff₀ hnpos (Real.rpow_pos_of_pos (by positivity) _)).2
    have hpow : (L : ℝ) * (2 * (L : ℝ)) ^ β = (2 : ℝ) ^ β * (L : ℝ) ^ (1 + β) := by
      have he : (L : ℝ) * (L : ℝ) ^ β = (L : ℝ) ^ (1 + β) := by
        rw [Real.rpow_add hLpos, Real.rpow_one]
      rw [Real.mul_rpow (by norm_num) hLpos.le, ← mul_assoc, mul_comm (L : ℝ), mul_assoc, he]
    rw [hpow]
    have h := mul_le_mul_of_nonneg_left hLexp (show 0 ≤ (2 : ℝ) ^ β by positivity)
    have hpos : (2 : ℝ) ^ β ≠ 0 := by positivity
    rwa [show (2 : ℝ) ^ β * (C / (2 : ℝ) ^ β * n) = C * n by field_simp] at h

  obtain ⟨gap, hμ, hg, hkl⟩ := paired_minimax_finite hβ hC hM hbound hL hn₄ hsize hbudget Q
  refine ⟨gap, hμ, hg, ?_⟩
  have hm : (L : ℝ) / 16 ≤ ((L / 8 : ℕ) : ℝ) := by
    have h : L ≤ 16 * (L / 8) := by omega
    have hr : (L : ℝ) ≤ 16 * ((L / 8 : ℕ) : ℝ) := by exact_mod_cast h
    linarith
  have hmx : d * X / 32 ≤ ((L / 8 : ℕ) : ℝ) := by linarith
  have hmin : 2 ≤ p * (d * X / 32) := by
    have h : 64 / p ≤ d * X := by linarith
    have h' := (div_le_iff₀ hp).1 h
    linarith [show (d * X) * p = 32 * (p * (d * X / 32)) by ring]
  refine le_trans (b := (((16 * M)⁻¹ * ((L / 8 : ℕ) : ℝ) - 1 : ℝ) : EReal)) ?_ hkl
  apply EReal.coe_le_coe_iff.mpr
  change p * d / 64 * X ≤ p * ((L / 8 : ℕ) : ℝ) - 1
  have h := mul_le_mul_of_nonneg_left hmx hp.le
  linarith [show p * d / 64 * X = (p * (d * X / 32)) / 2 by ring]

end InfoTheory.PaperProofs.RenewalCtwRedundancy
