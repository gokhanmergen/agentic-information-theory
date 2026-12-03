import InfoTheory.Solutions.BayesPredictiveKlConsistencySupport.CouponHistory
import InfoTheory.Solutions.BayesPredictiveKlConsistencySupport.CouponSchedule
import InfoTheory.Solutions.BayesPredictiveKlConsistencySupport.Truth

open scoped BigOperators ENNReal
open Filter MeasureTheory

namespace InfoTheory.Solutions.BayesPredictiveKlConsistency

open InfoTheory.Problems.BayesPredictiveKlConsistency

private noncomputable def delta (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ (j + 1)

private theorem delta_pos (j : ℕ) : 0 < delta j :=
  pow_pos (by norm_num) _

private theorem delta_lt_one (j : ℕ) : delta j < 1 :=
  pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero _)

private theorem delta_antitone : Antitone delta := by
  intro i j hij
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_succ hij)

private theorem retained_tendsto : Tendsto (fun j => 1 - delta j) atTop (nhds 1) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) < 1)
  have hd : Tendsto delta atTop (nhds 0) := by
    change Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1)) atTop (nhds 0)
    simpa only [pow_succ, zero_mul] using h.mul_const (1 / 2 : ℝ)
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hd

private theorem couponTime : CouponTimeExists := fun K hK _ hb hb' =>
  exists_coupon_time K hK hb hb'

private noncomputable def stage (j : ℕ) :
    CouponStage j (delta j) (couponState couponTime delta delta_pos j) :=
  couponStageAt couponTime delta delta_pos j

private noncomputable def weight (j : ℕ) : ℝ :=
  (couponState couponTime delta delta_pos j).weight

private theorem weight_pos (j : ℕ) : 0 < weight j :=
  (couponState couponTime delta delta_pos j).weight_pos

private noncomputable def g (j : ℕ) : ℝ≥0∞ := ENNReal.ofReal (weight j)
private noncomputable def c (j : ℕ) : ℝ≥0∞ := g (j + 1)
private noncomputable def K (j : ℕ) : ℕ := (stage j).K
private noncomputable def eta (j : ℕ) : ℝ≥0∞ := ENNReal.ofReal (stage j).eta

private theorem K_pos (j : ℕ) : 0 < K j := (by decide : 0 < 2).trans_le (stage j).two_le_K

private theorem c_sum_le : (∑' i, c i) ≤ 1 := by
  change (∑' i, ENNReal.ofReal (weight (i + 1))) ≤ 1
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => (weight_pos (i + 1)).le)
    (couponState_summable_contamination couponTime delta delta_pos)]
  have h : (∑' i, weight (i + 1)) ≤ (1 : ℝ) :=
    couponState_tsum_contamination_le_one couponTime delta delta_pos
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal h

private theorem projected_budget (j : ℕ) :
    (∑' i, c i * ENNReal.ofReal (1 - delta i) ^ (stage j).n) +
      (∑' i, if j < i then g i else 0) ≤
    ENNReal.ofReal (Real.exp (-couponLoss j (stage j).atomMass)) * (g j / K j) := by
  let n := (stage j).n
  let t := couponLoss j (stage j).atomMass
  let q := ENNReal.ofReal (Real.exp (-(delta j) * n))
  have hsplit : (∑' i, c i * ENNReal.ofReal (1 - delta i)^n) ≤
      q + (∑' i, if j ≤ i then c i else 0) := by
    have hterms (i : ℕ) : c i * ENNReal.ofReal (1 - delta i)^n ≤
        c i * q + (if j ≤ i then c i else 0) := by
      by_cases hj : j ≤ i
      · rw [ite_eq_left hj]
        have hr : ENNReal.ofReal (1 - delta i) ≤ 1 :=
          ENNReal.ofReal_le_one.mpr (by linarith [delta_pos i])
        exact (mul_le_of_le_one_right' (pow_le_one' hr n)).trans le_add_self
      · rw [ite_eq_right hj, add_zero]
        have hr : ENNReal.ofReal (1 - delta i)^n ≤ q := by
          rw [← ENNReal.ofReal_pow (sub_nonneg.mpr (delta_lt_one i).le)]
          apply ENNReal.ofReal_le_ofReal
          rw [mul_comm, Real.exp_nat_mul]
          apply pow_le_pow_left₀ (sub_nonneg.mpr (delta_lt_one i).le) _ n
          exact (Real.one_sub_le_exp_neg _).trans
            (Real.exp_le_exp.mpr (neg_le_neg (delta_antitone (le_of_not_ge hj))))
        exact mul_le_mul' le_rfl hr
    calc
      _ ≤ ∑' i, (c i * q + (if j ≤ i then c i else 0)) := tsum_le_tsum hterms
      _ = (∑' i, c i) * q + (∑' i, if j ≤ i then c i else 0) := by
        rw [tsum_add, ENNReal.tsum_mul_right]
      _ ≤ _ := by gcongr; exact mul_le_of_le_one_left' c_sum_le
  have htail :
      (∑' i, if j ≤ i then c i else 0) + (∑' i, if j < i then g i else 0) ≤
        ENNReal.ofReal (4 * weight (j + 1)) :=
    couponState_future_rawWeight_le couponTime delta delta_pos j
  have hK : (0 : ℝ) < K j := by exact_mod_cast K_pos j
  have hOld : Real.exp (-(delta j) * n) ≤ Real.exp (-t) * (weight j / (2 * K j)) := by
    rw [neg_mul, mul_comm (Real.exp (-t))]
    exact (stage j).old_contamination_exp
  have hNew : weight (j + 1) ≤ (weight j / (8 * K j)) * Real.exp (-t) :=
    (stage j).nextWeight_le_suppression
  have htotal : Real.exp (-(delta j) * n) + 4 * weight (j + 1) ≤
      Real.exp (-t) * (weight j / K j) := by
    have hn : 4 * weight (j + 1) ≤ 4 * ((weight j / (8 * K j)) * Real.exp (-t)) :=
      mul_le_mul_of_nonneg_left hNew (by norm_num)
    refine (add_le_add hOld hn).trans_eq ?_
    field_simp
    ring
  calc
    _ ≤ q + ((∑' i, if j ≤ i then c i else 0) + (∑' i, if j < i then g i else 0)) := by
      rw [← add_assoc]; exact add_le_add hsplit le_rfl
    _ ≤ q + ENNReal.ofReal (4 * weight (j + 1)) := add_le_add le_rfl htail
    _ ≤ _ := by
      dsimp only [q, g]
      rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (by positivity [weight_pos (j + 1)]),
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos hK,
        ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      exact ENNReal.ofReal_le_ofReal htotal

private theorem eta_sum_lt : (∑' i, eta i) < 1 := by
  change (∑' i, ENNReal.ofReal (stage i).eta) < 1
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => (stage i).eta_pos.le)
    (couponStage_summable_eta couponTime delta delta_pos)]
  exact (ENNReal.ofReal_le_ofReal
    (couponStage_tsum_eta_le_half couponTime delta delta_pos)).trans_lt (by norm_num)

private theorem prior_sum_fin : (∑' i, blockRawWeight K c g i) ≠ ⊤ := by
  refine blockRawWeight_tsum_ne_top K c g K_pos ?_ ?_
  · exact ne_top_of_le_ne_top ENNReal.one_ne_top c_sum_le
  · change (∑' i, ENNReal.ofReal (weight i)) ≠ ⊤
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => (weight_pos i).le)
      (couponState_summable_weight couponTime delta delta_pos)]
    exact ENNReal.ofReal_ne_top

/-- A countable prior with KL support has unbounded expected instantaneous
predictive loss along deterministic times. -/
theorem exists_risk_spikes :
    ∃ (P w : PMF ℕ) (Q : ℕ → PMF ℕ) (time : ℕ → ℕ),
      HasKLSupport P w Q ∧ Tendsto time atTop atTop ∧
      ∀ j : ℕ, ENNReal.ofReal ((3 / 2) * ((j : ℝ) + 1)) ≤ bayesRisk P w Q (time j) := by
  let P := blockTruth K K_pos eta eta_sum_lt.le
  have hP0 : P 0 = 0 := blockTruth_apply_zero K K_pos eta eta_sum_lt.le
  let a := fun j => 1 - delta j
  have ha₀ (j : ℕ) : 0 < a j := sub_pos.mpr (delta_lt_one j)
  have ha₁ (j : ℕ) : a j ≤ 1 := sub_le_self _ (delta_pos j).le
  let F := omittedSymbolModels P 0 (truthPrefix K) (truthAtom K)
  have hc (j : ℕ) : c j ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (weight_pos (j + 1))
  have hSupp := blockPrior_hasKLSupport K c g P hP0 a ha₀ ha₁ retained_tendsto hc F prior_sum_fin
  refine ⟨P, _, _, fun j => (stage j).n, hSupp, ?_, ?_⟩
  · refine tendsto_atTop.2 fun N => eventually_atTop.2 ⟨N, ?_⟩
    exact fun j hj => hj.trans (stage j).n_gt_index.le
  intro j
  let n := (stage j).n
  let p := (stage j).atomMass
  let t := couponLoss j p
  have ht : 1 ≤ t := (stage j).loss_ge_one
  have hAt : ∀ x ∈ Finset.univ.map (truthAtom K j), (P x).toReal = p := by
    intro x hx
    rw [← truthBlock_eq_map_truthAtom] at hx
    rw [show P x = eta j / (K j : ℝ≥0∞) from blockTruth_apply_of_mem K K_pos eta eta_sum_lt.le hx,
      ENNReal.toReal_div, ENNReal.toReal_natCast, eta, ENNReal.toReal_ofReal (stage j).eta_pos.le]
    rfl
  have hTail : (n : ℝ) * P.toMeasure.real ((truthPrefix K j : Set ℕ)ᶜ) ≤ 1/32 := by
    rw [Measure.real, blockTruth_tail K K_pos eta eta_sum_lt.le]
    change (n : ℝ) * (∑' i, ENNReal.ofReal (stage (i+j+1)).eta).toReal ≤ 1/32
    have hEq : (∑' i, ENNReal.ofReal (stage (i+j+1)).eta) =
        ∑' i, ENNReal.ofReal (stage (j+1+i)).eta :=
      tsum_congr (fun i => by rw [show i+j+1 = j+1+i by omega])
    rw [hEq]
    have hshift := summable_shift_of_halfDecay
      (fun i => (stage i).eta) (fun i => (stage i).eta_pos.le)
      (couponStage_eta_succ_le_half couponTime delta delta_pos) (j + 1)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => (stage (j+1+i)).eta_pos.le) hshift,
      ENNReal.toReal_ofReal (tsum_nonneg (fun i => (stage (j+1+i)).eta_pos.le))]
    have hle : (∑' i, (stage (j+1+i)).eta) ≤ 1 / (32 * (n : ℝ)) :=
      couponStage_tsum_eta_tail_le couponTime delta delta_pos j
    have hn : (0 : ℝ) < n := by exact_mod_cast (stage j).n_pos
    exact (mul_le_mul_of_nonneg_left hle hn.le).trans_eq (by field_simp)
  have hRisk := bayesRisk_ge_of_coupon_suppression P _ _ n (Finset.univ.map (truthAtom K j))
    (truthPrefix K j : Set ℕ) p t hAt ht
    (by
      rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
      exact (stage j).coupon_lower)
    (by
      rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
      exact (stage j).coupon_upper)
    hTail (by
      intro x hx xs hxs
      refine coupon_history_suppression P 0 hP0 K (fun i => (stage i).two_le_K)
        (truthPrefix K) (truthAtom K)
        (fun i k => truthBlock_subset_truthPrefix K le_rfl (truthAtom_mem K i k))
        (fun i k hik l hmem => Finset.disjoint_left.mp
          (truthBlock_disjoint_truthPrefix K hik) (truthAtom_mem K k l) hmem)
        (fun _ _ hx' => blockTruth_ne_zero_on_prefix K K_pos eta eta_sum_lt
          (fun i => ENNReal.ofReal_ne_zero_iff.mpr (stage i).eta_pos) hx')
        c g (hc 0) prior_sum_fin a (fun i => (ha₀ i).le) ha₁ j
        (ENNReal.ofReal_ne_zero_iff.mpr (weight_pos j)) ENNReal.ofReal_ne_top
        n (ENNReal.ofReal (Real.exp (-t))) (projected_budget j) x hx xs hxs)
  refine le_trans ?_ hRisk
  apply ENNReal.ofReal_le_ofReal
  have he : (t - 1) * p = 16 * ((j : ℝ) + 1) := (stage j).loss_sub_one_mul
  rw [he]
  linarith

/-- Barron's expected instantaneous predictive-risk question has a negative
answer, including on a countable alphabet with a countable prior. -/
theorem disproof : ¬ Statement := by
  intro hStatement
  obtain ⟨P, w, Q, time, hs, ht, hr⟩ := exists_risk_spikes
  refine not_tendsto_bayesRisk_of_spikes P w Q (c := 1) (by norm_num) ?_ (hStatement P w Q hs)
  intro N
  obtain ⟨j, hj⟩ := ((tendsto_atTop.1 ht) N).exists
  refine ⟨time j, hj, le_trans ?_ (hr j)⟩
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by linarith [Nat.cast_nonneg (α := ℝ) j])

end InfoTheory.Solutions.BayesPredictiveKlConsistency
