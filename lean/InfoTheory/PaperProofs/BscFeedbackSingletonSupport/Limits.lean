import InfoTheory.PaperProofs.BscFeedbackSingletonSupport.FixedMessages

namespace InfoTheory.PaperProofs.BscFeedbackSingleton

open Filter Topology

private theorem lanePath_up {k : ℕ} (b : Fin (k+1)) (x j : ℕ) :
    WalkPath (@laneDown k) laneUp j (b,x) (b,x+j) := by
  induction j generalizing x with
  | zero => exact .nil _
  | succ j ih =>
    rw [show x+(j+1) = (x+1)+j by omega]
    exact .upper (ih (x+1))

private theorem lanePath_lane (k : ℕ) (j : ℕ) (hj : j < k+1) :
    WalkPath (@laneDown k) laneUp j (0,0) (⟨j,hj⟩,0) := by
  induction j with
  | zero => exact .nil _
  | succ j ih =>
    have h : j < k := by omega
    have step : WalkPath (@laneDown k) laneUp 1 (⟨j, by omega⟩,0) (⟨j+1,hj⟩,0) :=
      .lower (by simpa [laneDown, h] using (WalkPath.nil ((⟨j+1,hj⟩,0) : Lane k) :
        WalkPath (@laneDown k) laneUp 0 (⟨j+1,hj⟩,0) (⟨j+1,hj⟩,0)))
    simpa [Nat.add_comm] using (ih (by omega)).append step

private theorem lanePath_even (k j : ℕ) :
    WalkPath (@laneDown k) laneUp (2*j) (0,0) (0,0) := by
  induction j with
  | zero => exact .nil _
  | succ j ih =>
    have step : WalkPath (@laneDown k) laneUp 2 (0,0) (0,0) :=
      .upper (.lower (by exact .nil _))
    simpa [Nat.mul_succ, Nat.add_comm] using ih.append step

private theorem lanePath_cycle (k : ℕ) :
    WalkPath (@laneDown k) laneUp (k+2) (0,0) (0,0) := by
  have step : WalkPath (@laneDown k) laneUp 2 (Fin.last k,0) (0,0) :=
    .lower (.lower (by simpa [laneDown] using (WalkPath.nil ((0,0) : Lane k) :
      WalkPath (@laneDown k) laneUp 0 (0,0) (0,0))))
  simpa [Nat.add_comm] using (lanePath_lane k k (by omega)).append step

private theorem lanePath_common {k : ℕ} (s : Lane k) (h : k%2 = 1 ∨ (s.1.val+s.2)%2 = 0) :
    ∃ j, WalkPath (@laneDown k) laneUp j (0,0) s ∧ WalkPath (@laneDown k) laneUp j (0,0) (0,0) := by
  obtain ⟨b,x⟩ := s
  let d := x+b.val
  have hpath : WalkPath (@laneDown k) laneUp d (0,0) (b,x) := by
    have hup : WalkPath (@laneDown k) laneUp x (b,0) (b,x) := by
      simpa only [Nat.zero_add] using lanePath_up b 0 x
    exact (lanePath_lane k b.val b.isLt).append hup
  by_cases hd : d % 2 = 0
  · have he : 2*(d/2) = d := by omega
    exact ⟨d, hpath, he ▸ lanePath_even k (d/2)⟩
  · have hk : k%2 = 1 := h.resolve_right (fun hh => hd (by simpa [d, Nat.add_comm] using hh))
    have he : 2*((d+(k+2))/2) = d+(k+2) := by omega
    exact ⟨d+(k+2), (lanePath_cycle k).append hpath, he ▸ lanePath_even k _⟩

noncomputable def laneSign {k : ℕ} (s : Lane k) : ℝ := (-1 : ℝ) ^ (s.1.val + s.2)

private theorem laneSign_eq {k : ℕ} (s : Lane k) :
    laneSign s = if (s.1.val+s.2)%2 = 0 then 1 else -1 := by
  unfold laneSign
  let j := s.1.val+s.2
  change (-1 : ℝ)^j = _
  have he : (-1 : ℝ)^j = (-1 : ℝ)^(j%2) := by
    conv_lhs => rw [← Nat.mod_add_div j 2]
    simp [pow_add, pow_mul]
  rw [he]
  change (-1 : ℝ)^(j%2) = if j%2 = 0 then 1 else -1
  by_cases h : j%2 = 0
  · simp [h]
  · have h' : j%2 = 1 := by omega
    simp [h']

private theorem laneSign_abs {k : ℕ} (s : Lane k) : |laneSign s| = 1 := by
  simp [laneSign, abs_pow]

private theorem laneSign_up {k : ℕ} (s : Lane k) : laneSign (laneUp s) = -laneSign s := by
  simp [laneSign, laneUp, ← Nat.add_assoc, pow_succ]

private theorem laneSign_down {k : ℕ} (hk : k%2 = 0) (s : Lane k) :
    laneSign (laneDown s) = -laneSign s := by
  obtain ⟨b, x | x⟩ := s
  · by_cases h : b.val < k
    · simp [laneDown, h, laneSign, pow_succ]
    · have hb : b.val = k := by have := b.isLt; omega
      simp [laneDown, laneSign_eq, hb, hk]
  · simp [laneDown, laneSign, ← Nat.add_assoc, pow_succ]

private theorem lane_sum_walk {k : ℕ} {r K : ℝ} (hr : 0 < r) (hr' : r < 1)
    (f : Lane k → ℝ) (hf : ∀ x, |f x| ≤ K) (n : ℕ) :
    (∑' x, laneMass r x * walk (1/(1+r)) laneDown laneUp f n x) =
      ∑' x, laneMass r x * f x := by
  have hu : 0 ≤ 1/(1+r) := by positivity
  have hv : 1/(1+r) ≤ 1 := (div_le_iff₀ (by positivity : 0 < 1+r)).mpr (by linarith)
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (laneMass_invariant hr hr' _ K (walk_bound hu hv hf n)).trans ih

private theorem lane_sum_signed_walk {k : ℕ} (hk : k%2 = 0) {r K : ℝ}
    (hr : 0 < r) (hr' : r < 1) (f : Lane k → ℝ) (hf : ∀ x, |f x| ≤ K) (n : ℕ) :
    (∑' x, laneMass r x * (laneSign x * walk (1/(1+r)) laneDown laneUp f n x)) =
      (-1 : ℝ)^n * ∑' x, laneMass r x * (laneSign x * f x) := by
  let u := (1 : ℝ)/(1+r)
  let F := walk u laneDown laneUp f
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hv : u ≤ 1 := (div_le_iff₀ (by positivity : 0 < 1+r)).mpr (by linarith)
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    have hb (s : Lane k) : |laneSign s * F n s| ≤ K := by
      rw [abs_mul, laneSign_abs, one_mul]
      exact walk_bound hu hv hf n s
    have hI := laneMass_invariant hr hr' _ K hb
    have hstep (s : Lane k) :
        laneMass r s * walkStep u laneDown laneUp (fun x => laneSign x * F n x) s =
          -(laneMass r s * (laneSign s * F (n+1) s)) := by
      change laneMass r s * (u * (laneSign (laneDown s) * F n (laneDown s)) +
        (1-u) * (laneSign (laneUp s) * F n (laneUp s))) =
          -(laneMass r s * (laneSign s * (u * F n (laneDown s) + (1-u)*F n (laneUp s))))
      rw [laneSign_down hk, laneSign_up]
      ring
    change (∑' s, laneMass r s * walkStep u laneDown laneUp (fun x => laneSign x * F n x) s) =
      _ at hI
    simp only [hstep, tsum_neg] at hI
    have hI' := congrArg Neg.neg hI
    simp only [neg_neg] at hI'
    rw [pow_succ]
    change (∑' s, laneMass r s * (laneSign s * F (n+1) s)) = _
    rw [hI', ih]
    ring

private theorem laneMass_pos' {k : ℕ} {r : ℝ} (hr : 0 < r) (s : Lane k) :
    0 < laneMass r s := by unfold laneMass; split <;> positivity

/-- Aperiodic limit of the tilted walk when the message count is odd. -/
theorem lane_limit_odd {k : ℕ} (hk : k%2 = 1) {r K : ℝ} (hr : 0 < r) (hr' : r < 1)
    (f : Lane k → ℝ) (hf : ∀ x, |f x| ≤ K) :
    Tendsto (fun n => walk (1/(1+r)) laneDown laneUp f n (0,0)) atTop
      (𝓝 ((∑' x, laneMass r x * f x) / ∑' x : Lane k, laneMass r x)) := by
  have hu : (0 : ℝ) < 1/(1+r) := by positivity
  have hv : (1 : ℝ)/(1+r) < 1 := (div_lt_iff₀ (by positivity : 0 < 1+r)).mpr (by linarith)
  have hs := laneMass_summable (k := k) hr hr'
  have hpos := laneMass_pos' (k := k) hr
  have hn : 0 < ∑' x : Lane k, laneMass r x :=
    (hpos (0,0)).trans_le (hs.le_tsum (0,0) (fun x _ => (hpos x).le))
  have h := walk_anchor_difference hu hv hs hpos (laneMass_invariant hr hr') hf (0,0)
    (laneMass r) (fun x => ⟨(hpos x).le, le_rfl⟩) (fun x _ => by
      obtain ⟨j, px, po⟩ := lanePath_common x (Or.inl hk)
      exact ⟨j, (0,0), px, po⟩)
  simp only [lane_sum_walk hr hr' f hf] at h
  have he (n : ℕ) : ((∑' x, laneMass r x * f x) -
      (∑' x : Lane k, laneMass r x) * walk (1/(1+r)) laneDown laneUp f n (0,0)) /
        (∑' x : Lane k, laneMass r x) =
      (∑' x, laneMass r x * f x) / (∑' x : Lane k, laneMass r x) -
        walk (1/(1+r)) laneDown laneUp f n (0,0) := by
    rw [sub_div, mul_comm, mul_div_cancel_right₀ _ hn.ne']
  have hh := h.div_const (∑' x : Lane k, laneMass r x)
  have hc : Tendsto (fun _ : ℕ => (∑' x, laneMass r x * f x) / (∑' x : Lane k, laneMass r x))
      atTop (𝓝 ((∑' x, laneMass r x * f x) / (∑' x : Lane k, laneMass r x))) := tendsto_const_nhds
  simpa only [he, zero_div, sub_zero, sub_sub_cancel] using hc.sub hh

private theorem lane_even_split {k : ℕ} {r K : ℝ} (hr : 0 < r) (hr' : r < 1)
    (f : Lane k → ℝ) (hf : ∀ x, |f x| ≤ K) :
    (∑' x, (if (x.1.val+x.2)%2 = 0 then laneMass r x else 0) * f x) =
      ((∑' x, laneMass r x * f x) + ∑' x, laneMass r x * (laneSign x * f x)) / 2 := by
  have hsum := laneMass_summable (k := k) hr hr'
  have hpos (x : Lane k) := (laneMass_pos' hr x).le
  have hs := summable_weight_mul hsum hpos hf
  have ht := summable_weight_mul hsum hpos (f := fun x => laneSign x * f x) (K := K) (by
    intro x
    simpa [abs_mul, laneSign_abs] using hf x)
  have he (x : Lane k) :
      (if (x.1.val+x.2)%2 = 0 then laneMass r x else 0) * f x =
        (laneMass r x * f x + laneMass r x * (laneSign x * f x))/2 := by
    rw [laneSign_eq]
    split_ifs <;> ring
  simp only [he, div_eq_mul_inv, tsum_mul_right, hs.tsum_add ht]

/-- For even message counts, the tilted walk converges on each parity subsequence.
`j = 0` selects the even limit and `j = 1` the odd limit. -/
theorem lane_limit_even {k : ℕ} (hk : k%2 = 0) {r K : ℝ} (hr : 0 < r) (hr' : r < 1)
    (f : Lane k → ℝ) (hf : ∀ x, |f x| ≤ K) (j : ℕ) :
    Tendsto (fun n => walk (1/(1+r)) laneDown laneUp f (2*n+j) (0,0)) atTop
      (𝓝 (((∑' x, laneMass r x * f x) + (-1 : ℝ)^j *
        (∑' x, laneMass r x * (laneSign x * f x))) / ∑' x : Lane k, laneMass r x)) := by
  let u := (1 : ℝ)/(1+r)
  let F := walk u laneDown laneUp f
  have hu : 0 < u := by dsimp [u]; positivity
  have hv : u < 1 := (div_lt_iff₀ (by positivity : 0 < 1+r)).mpr (by linarith)
  let w (x : Lane k) := if (x.1.val+x.2)%2 = 0 then laneMass r x else 0
  let M := ∑' x : Lane k, laneMass r x
  let A := ∑' x, laneMass r x * f x
  let C := ∑' x, laneMass r x * (laneSign x * f x)
  have hsum := laneMass_summable (k := k) hr hr'
  have hpos := laneMass_pos' (k := k) hr
  have hM : 0 < M := (hpos (0,0)).trans_le (hsum.le_tsum (0,0) (fun x _ => (hpos x).le))
  have hw x : 0 ≤ w x ∧ w x ≤ laneMass r x := by unfold w; split <;> simp [(hpos x).le]
  have h := walk_anchor_difference hu hv hsum hpos (laneMass_invariant hr hr') hf (0,0) w hw
    (fun x hx => by
      have hx' : (x.1.val+x.2)%2 = 0 := by
        by_contra hh
        exact hx (if_neg hh)
      obtain ⟨j, px, po⟩ := lanePath_common x (Or.inr hx')
      exact ⟨j, (0,0), px, po⟩)
  have hS : (∑' x : Lane k, laneMass r x * (laneSign x * 1)) = 0 := by
    have hs := lane_sum_signed_walk hk hr hr' (fun _ : Lane k => 1)
      (K := 1) (fun _ => by norm_num) 1
    have he (x : Lane k) : walk u laneDown laneUp (fun _ => 1) 1 x = 1 := by
      simp [walk, walkStep]
    simp only [show 1 / (1+r) = u from rfl, he, pow_one, neg_one_mul] at hs
    linarith
  have hwM : ∑' x, w x = M/2 := by
    have hs : (∑' x : Lane k, laneMass r x * laneSign x) = 0 := by simpa using hS
    simpa only [w, mul_one, hs, add_zero] using
      lane_even_split hr hr' (fun _ : Lane k => 1) (K := 1) (fun _ => by norm_num)
  have hwF (n : ℕ) : ∑' x, w x * F n x = (A + (-1 : ℝ)^n*C)/2 := by
    rw [lane_even_split hr hr' _ (walk_bound hu.le hv.le hf n)]
    exact congrArg (fun t : ℝ => t/2)
      (congrArg₂ (· + ·) (lane_sum_walk hr hr' f hf n) (lane_sum_signed_walk hk hr hr' f hf n))
  have hj : Tendsto (fun n : ℕ => 2*n+j) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => n) (fun n => by omega) tendsto_id
  have hh : Tendsto (fun n => (∑' x, w x * F (2*n+j) x) - (∑' x, w x) * F (2*n+j) (0,0))
      atTop (𝓝 0) := h.comp hj
  have hexp (n : ℕ) : (-1 : ℝ)^(2*n+j) = (-1 : ℝ)^j := by simp [pow_add, pow_mul]
  simp only [hwM, hwF, hexp] at hh
  have he (n : ℕ) :
      ((A + (-1 : ℝ)^j*C)/2 - M/2 * F (2*n+j) (0,0))/(M/2) =
        (A + (-1 : ℝ)^j*C)/M - F (2*n+j) (0,0) := by
    field_simp [hM.ne']
  have hh' := hh.div_const (M/2)
  have hc : Tendsto (fun _ : ℕ => (A + (-1 : ℝ)^j*C)/M) atTop (𝓝 ((A + (-1 : ℝ)^j*C)/M)) :=
    tendsto_const_nhds
  simpa only [he, zero_div, sub_zero, sub_sub_cancel] using hc.sub hh'

end InfoTheory.PaperProofs.BscFeedbackSingleton
