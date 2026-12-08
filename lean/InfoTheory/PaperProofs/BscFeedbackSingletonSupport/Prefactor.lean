import InfoTheory.PaperProofs.BscFeedbackSingletonSupport.Limits

namespace InfoTheory.PaperProofs.BscFeedbackSingleton

open Filter Topology

private theorem laneReward_bound {k : ℕ} {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    ∃ K, ∀ s : Lane k, |laneReward a s| ≤ K := by
  let c (b : Fin (k+1)) : ℝ := ((k+1 : ℕ) - (b.val : ℝ) + b.val * a^(k+2)) / a^b.val
  refine ⟨Finset.univ.sup' Finset.univ_nonempty (fun b => |c b|), fun s => ?_⟩
  have he : laneReward a s = a^s.2 * c s.1 := by unfold laneReward c; ring
  rw [he, abs_mul, abs_of_nonneg (pow_nonneg ha.le _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ha.le ha'.le)).trans
    (Finset.le_sup' (fun b => |c b|) (Finset.mem_univ s.1))

private theorem laneMass_sum {k : ℕ} {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    (∑' x : Lane k, laneMass r x) = (k+2 : ℕ) / (1-r) := by
  have h := laneMass_eq (k := k) hr hr' (fun _ => 1) (K := 1) (fun _ => by norm_num)
  simp only [mul_one] at h
  rw [h]
  simp only [mul_one, geometricLane, tsum_geometric_of_norm_lt_one
    (show ‖r‖ < 1 by simpa [Real.norm_eq_abs, abs_of_pos hr] using hr'), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
  ring

/-- Signed geometric moment of the normalized stationary error contribution.
Set `s = 1` for the mean and `s = -1` for the parity correction.
The term for lane zero is included in the sum, and its additional return
contribution is the separate `s*a*(k+1)` term. -/
noncomputable def prefactorMoment (k : ℕ) (a s : ℝ) : ℝ :=
  (1-a^k) / (((k+2 : ℕ) : ℝ)^2 * (1-s*a*a^k)) *
    ((∑ b : Fin (k+1), s^b.val / a^b.val *
      ((k+1 : ℕ) - (b.val : ℝ) + b.val * a^(k+2))) + s*a*(k+1 : ℕ))

private theorem laneReward_moment {k : ℕ} {a s : ℝ} (hk : 0 < k)
    (ha : 0 < a) (ha' : a < 1) (hs : |s| = 1) :
    (∑' x : Lane k, laneMass (a^k) x * (s^(x.1.val+x.2) * laneReward a x)) /
        ((∑' x : Lane k, laneMass (a^k) x) * (k+2 : ℕ)) =
      prefactorMoment k a s := by
  have hr := pow_pos ha k
  have hr' := pow_lt_one₀ ha.le ha' (Nat.ne_of_gt hk)
  obtain ⟨K, hK⟩ := laneReward_bound (k := k) ha ha'
  have hf (x : Lane k) : |s^(x.1.val+x.2) * laneReward a x| ≤ K := by
    simpa [abs_mul, abs_pow, hs] using hK x
  rw [laneMass_eq hr hr' _ hf, laneMass_sum hr hr']
  let c (b : Fin (k+1)) : ℝ := s^b.val / a^b.val *
      ((k+1 : ℕ) - (b.val : ℝ) + b.val * a^(k+2))
  have hg : ‖s*a*a^k‖ < 1 := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, hs, abs_of_pos ha, abs_of_pos hr, one_mul]
    nlinarith
  have hm : ∑' x : ℕ, (s*a*a^k)^x = (1-s*a*a^k)⁻¹ :=
    tsum_geometric_of_norm_lt_one hg
  have he (b : Fin (k+1)) (j : ℕ) :
      geometricLane (a^k) (fun x => s^(b.val+(x+j)) * laneReward a (b,x+j)) =
        (s*a)^j * c b * (1-s*a*a^k)⁻¹ := by
    unfold geometricLane
    have hterm (x : ℕ) : (a^k)^x * (s^(b.val+(x+j)) * laneReward a (b,x+j)) =
        (s*a)^j * c b * (s*a*a^k)^x := by
      simp only [laneReward, c, pow_add, mul_pow]
      ring
    simp_rw [hterm, tsum_mul_left, hm]
  have base (b : Fin (k+1)) :
      geometricLane (a^k) (fun x => s^(b.val+x) * laneReward a (b,x)) =
        c b * (1-s*a*a^k)⁻¹ := by simpa only [Nat.add_zero, pow_zero, one_mul] using he b 0
  have h0 : c 0 = (k+1 : ℕ) := by simp [c]
  change ((∑ b : Fin (k+1), geometricLane (a^k) (fun x => s^(b.val+x) * laneReward a (b,x))) +
    geometricLane (a^k) (fun x => s^((0 : Fin (k+1)).val+(x+1)) * laneReward a (0,x+1))) / _ = _
  simp only [base, he (0 : Fin (k+1)) 1, h0, pow_one, ← Finset.sum_mul, ← add_mul]
  unfold prefactorMoment c
  have hne : 1-s*a*a^k ≠ 0 := by
    have hh := le_abs_self (s*a*a^k)
    rw [Real.norm_eq_abs] at hg
    linarith
  have hrne : 1-a^k ≠ 0 := by linarith
  have hkne : ((k+2 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp
  ring_nf
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- Uniform-prior MAP error of a singleton feedback tree, parameterized by
`a^(k+2) = p/(1-p)` and `q = 1-p`. -/
noncomputable def singletonError {k n : ℕ} (a q : ℝ) (T : SingletonTree (Fin (k+2)) n) : ℝ :=
  q^n / (k+2 : ℕ) * singletonLoss a T (fun _ => 0)

private theorem prefactor_identity {k n : ℕ} {a q : ℝ} (ha : 0 < a) (hq : 0 < q)
    (T : SingletonTree (Fin (k+2)) n) (hT : T.greedy (fun _ => (0 : ℕ))) :
    singletonError a q T / (q*(a+a^(k+1)))^n =
      walk (1/(1+a^k)) laneDown laneUp (laneReward a) n ((0,0) : Lane k) / (k+2 : ℕ) := by
  have he : a/(a+a^(k+1)) = 1/(1+a^k) := by rw [pow_succ]; field_simp
  rw [singletonError, fixedMessage_identity ha T hT, he, mul_pow]
  have hne : (a+a^(k+1))^n ≠ 0 := by positivity
  field_simp [pow_ne_zero _ hq.ne', hne]

/-- Exact odd-message prefactor for arbitrary greedy tie-breaking rules. -/
theorem fixedMessage_prefactor_odd {k : ℕ} (hk : k%2 = 1) {a q : ℝ}
    (ha : 0 < a) (ha' : a < 1) (hq : 0 < q)
    (T : (n : ℕ) → SingletonTree (Fin (k+2)) n) (hT : ∀ n, (T n).greedy (fun _ => (0 : ℕ))) :
    Tendsto (fun n => singletonError a q (T n) / (q*(a+a^(k+1)))^n) atTop
      (𝓝 (prefactorMoment k a 1)) := by
  have hk' : 0 < k := by omega
  obtain ⟨K, hK⟩ := laneReward_bound (k := k) ha ha'
  have h := lane_limit_odd hk (pow_pos ha k) (pow_lt_one₀ ha.le ha' hk'.ne') _ hK
  have hm := laneReward_moment hk' ha ha' (s := 1) (by norm_num)
  simpa only [prefactor_identity ha hq _ (hT _), div_div, ← hm, one_pow, one_mul] using
    h.div_const ((k+2 : ℕ) : ℝ)

/-- Exact parity-dependent prefactor for an even number of messages.
`j = 0` and `j = 1` give the even and odd blocklength limits. -/
theorem fixedMessage_prefactor_even {k : ℕ} (hk : k%2 = 0) (hk' : 0 < k) {a q : ℝ}
    (ha : 0 < a) (ha' : a < 1) (hq : 0 < q)
    (T : (n : ℕ) → SingletonTree (Fin (k+2)) n) (hT : ∀ n, (T n).greedy (fun _ => (0 : ℕ)))
    (j : ℕ) :
    Tendsto (fun n => singletonError a q (T (2*n+j)) / (q*(a+a^(k+1)))^(2*n+j)) atTop
      (𝓝 (prefactorMoment k a 1 + (-1 : ℝ)^j * prefactorMoment k a (-1))) := by
  obtain ⟨K, hK⟩ := laneReward_bound (k := k) ha ha'
  have h := lane_limit_even hk (pow_pos ha k) (pow_lt_one₀ ha.le ha' hk'.ne') _ hK j
  have hm := laneReward_moment hk' ha ha' (s := 1) (by norm_num)
  have hm' := laneReward_moment hk' ha ha' (s := -1) (by norm_num)
  simp only [prefactor_identity ha hq _ (hT _), ← hm, ← hm', one_pow, one_mul]
  simpa only [div_div, add_div, mul_div_assoc, laneSign] using h.div_const ((k+2 : ℕ) : ℝ)

private theorem laneReward_pos {k : ℕ} {a : ℝ} (ha : 0 < a) (x : Lane k) :
    0 < laneReward a x := by
  have hx : (x.1.val : ℝ) < (k+1 : ℕ) := by exact_mod_cast x.1.isLt
  unfold laneReward
  exact mul_pos (div_pos (pow_pos ha _) (pow_pos ha _))
    (add_pos_of_pos_of_nonneg (sub_pos.mpr hx) (by positivity))

/-- Both parity limits are strictly positive (including the odd-message mean). -/
theorem prefactorMoment_pos {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    0 < prefactorMoment k a 1 ∧
      ∀ j : ℕ, 0 < prefactorMoment k a 1 + (-1 : ℝ)^j * prefactorMoment k a (-1) := by
  let π : Lane k → ℝ := laneMass (a^k)
  have hr := pow_pos ha k
  have hr' := pow_lt_one₀ ha.le ha' hk.ne'
  have hπ (x : Lane k) : 0 < π x := by unfold π laneMass; split <;> positivity
  have hs := laneMass_summable (k := k) hr hr'
  obtain ⟨K, hK⟩ := laneReward_bound (k := k) ha ha'
  have hS := summable_weight_mul hs (fun x => (hπ x).le) hK
  have hsign (x : Lane k) : |(-1 : ℝ)^(x.1.val+x.2) * laneReward a x| ≤ K := by
    simpa [abs_mul, abs_pow] using hK x
  have hT := summable_weight_mul hs (fun x => (hπ x).le) hsign
  have hD : 0 < (∑' x, π x) * (k+2 : ℕ) :=
    mul_pos ((hπ (0,0)).trans_le (hs.le_tsum (0,0) (fun x _ => (hπ x).le))) (by positivity)
  have h1 := laneReward_moment hk ha ha' (s := 1) (by norm_num)
  simp only [one_pow, one_mul] at h1
  have h2 := laneReward_moment hk ha ha' (s := -1) (by norm_num)
  constructor
  · rw [← h1]
    apply div_pos _ hD
    exact (mul_pos (hπ (0,0)) (laneReward_pos ha _)).trans_le
      (hS.le_tsum (0,0) (fun x _ => mul_nonneg (hπ x).le (laneReward_pos ha x).le))
  · intro j
    rw [← h1, ← h2, ← mul_div_assoc, ← add_div]
    apply div_pos _ hD
    rw [← tsum_mul_left, ← hS.tsum_add (hT.mul_left ((-1 : ℝ)^j))]
    have hql (x : Lane k) : 0 ≤ (1 + (-1 : ℝ)^j * (-1 : ℝ)^(x.1.val+x.2)) := by
      have hb : |(-1 : ℝ)^j * (-1 : ℝ)^(x.1.val+x.2)| = 1 := by simp [abs_mul, abs_pow]
      have hh := (abs_le.mp (le_of_eq hb)).1
      linarith
    have he (x : Lane k) :
        laneMass (a^k) x * laneReward a x + (-1 : ℝ)^j *
          (laneMass (a^k) x * ((-1 : ℝ)^(x.1.val+x.2) * laneReward a x)) =
        π x * laneReward a x * (1 + (-1 : ℝ)^j * (-1 : ℝ)^(x.1.val+x.2)) := by
      unfold π
      ring
    let x : Lane k := (0,j)
    have hx : 0 < π x * laneReward a x * (1 + (-1 : ℝ)^j * (-1 : ℝ)^(x.1.val+x.2)) := by
      have hh : (-1 : ℝ)^j * (-1 : ℝ)^(x.1.val+x.2) = 1 := by
        simp only [x, Prod.fst, Prod.snd, Fin.val_zero, Nat.zero_add, ← mul_pow]
        norm_num
      rw [hh]
      exact mul_pos (mul_pos (hπ x) (laneReward_pos ha x)) (by norm_num)
    rw [← he] at hx
    exact hx.trans_le ((hS.add (hT.mul_left ((-1 : ℝ)^j))).le_tsum x
      (fun y _ => by rw [he]; exact mul_nonneg (mul_nonneg (hπ y).le
        (laneReward_pos ha y).le) (hql y)))

/-- The uniform three-message prefactor has a particularly simple form. -/
theorem prefactor_three {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    prefactorMoment 1 a 1 = (1+a+a⁻¹)/9 := by
  have h : 1 - a^2 ≠ 0 := by nlinarith
  unfold prefactorMoment
  simp [Fin.sum_univ_two]
  field_simp [ha.ne', h]
  <;> ring

end InfoTheory.PaperProofs.BscFeedbackSingleton
