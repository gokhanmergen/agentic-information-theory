import InfoTheory.PaperProofs.GaussianMacFeedbackCornerSupport.GaussianOverlayDecoding
import InfoTheory.PaperProofs.GaussianMacFeedbackCornerSupport.MessageTruncation
import Mathlib.Algebra.Order.Floor.Div

/-! Operational assembly of the Gaussian split code at the prescribed message counts. -/

open MeasureTheory Filter
open scoped ENNReal BigOperators Topology

namespace InfoTheory.PaperProofs.GaussianMacFeedbackCorner

open InfoTheory InfoTheory.Problems.GaussianMacFeedbackLinearOptimality

noncomputable section

set_option maxHeartbeats 1800000

private def auxCount (s : ℝ) (k : ℕ) : ℕ := ⌈Real.exp ((k : ℝ)*2*s)⌉₊

private theorem auxCount_pos (s : ℝ) (k : ℕ) : 0 < auxCount s k := by
  have h : (0 : ℝ) < (auxCount s k : ℝ) :=
    (Real.exp_pos ((k : ℝ)*2*s)).trans_le (Nat.le_ceil _)
  exact_mod_cast h

private theorem auxCount_bounds {s : ℝ} (hs : 0 ≤ s) (k : ℕ) :
    Real.exp ((k : ℝ)*2*s) ≤ (auxCount s k : ℝ) ∧
      (auxCount s k : ℝ) ≤ 2*Real.exp ((k : ℝ)*2*s) := by
  have h : 1 ≤ Real.exp ((k : ℝ)*2*s) := Real.one_le_exp_iff.mpr (by positivity)
  exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (Real.exp_nonneg _)).le.trans (by linarith)⟩

private theorem messageCount_pos (R : Sender → ℝ) (n : ℕ) (j : Sender) :
    0 < messageCount R n j := zero_lt_one.trans_le (le_max_left _ _)

private theorem messageCount_bounds {R : Sender → ℝ} {j : Sender} (hR : 0 ≤ R j) (n : ℕ) :
    Real.exp ((n : ℝ)*R j*Real.log 2)/2 ≤ (messageCount R n j : ℝ) ∧
      (messageCount R n j : ℝ) ≤ Real.exp ((n : ℝ)*R j*Real.log 2) := by
  have e : Real.exp ((n : ℝ)*R j*Real.log 2) = (2 : ℝ)^((n : ℝ)*R j) := by
    rw [Real.rpow_def_of_pos (by norm_num : 0 < (2 : ℝ))]
    ring_nf
  rw [e]
  let x := (2 : ℝ)^((n : ℝ)*R j)
  change x/2 ≤ (max 1 ⌊x⌋₊ : ℕ) ∧ (max 1 ⌊x⌋₊ : ℕ) ≤ x
  have hx : 1 ≤ x := Real.one_le_rpow (by norm_num) (by positivity)
  have hl : x < (⌊x⌋₊ : ℝ)+1 := Nat.lt_floor_add_one x
  push_cast
  refine ⟨?_, max_le hx (Nat.floor_le (by linarith))⟩
  by_cases h : x ≤ 2
  · exact (by linarith : x/2 ≤ (1 : ℝ)).trans (le_max_left _ _)
  · exact (by linarith : x/2 ≤ (⌊x⌋₊ : ℝ)).trans (le_max_right _ _)

private theorem exp_mul_tendsto_zero {d : ℝ} (hd : d < 0) :
    Tendsto (fun k : ℕ => Real.exp ((k : ℝ)*d)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg hd)

private def splitBaseCount (s : ℝ) (k n : ℕ) (R : Sender → ℝ) (j : Sender) : ℕ :=
  if j = 0 then messageCount R n j ⌈/⌉ auxCount s k else messageCount R n j

private theorem splitBaseCount_pos (s : ℝ) (k n : ℕ) (R : Sender → ℝ) (j : Sender) :
    0 < splitBaseCount s k n R j := by
  unfold splitBaseCount
  split
  · have h := le_smul_ceilDiv (b := messageCount R n j) (auxCount_pos s k)
    change messageCount R n j ≤ auxCount s k*(messageCount R n j ⌈/⌉ auxCount s k) at h
    by_contra! h'
    have h0 := Nat.eq_zero_of_le_zero h'
    simp [h0] at h
    exact (messageCount_pos R n j).ne' h
  · exact messageCount_pos R n j

private theorem assemble_counts {s γ : ℝ} (hs : 0 < s) (hγ : 1 < γ)
    {R T : Sender → ℝ} (hR : ∀ j, 0 ≤ R j)
    (hT : ∀ j, 0 ≤ T j) (hR0 : s < R 0 * Real.log 2)
    (hT0 : R 0*Real.log 2 < s+T 0*Real.log 2)
    (hother : ∀ j, j ≠ 0 → R j ≤ T j) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, k*2 ≤ n → n ≤ k*2+1 →
      (∀ j, splitBaseCount s k n R j ≤ messageCount T (k*2+1) j) ∧
      (∀ j, messageCount R n j ≤ splitSizes (splitBaseCount s k n R) (auxCount s k) j) ∧
      (∀ j, j ≠ 0 → splitSizes (splitBaseCount s k n R) (auxCount s k) j = messageCount R n j) ∧
      (splitSizes (splitBaseCount s k n R) (auxCount s k) 0 : ℝ) ≤
        γ * (messageCount R n 0 : ℝ) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let d := R 0*Real.log 2-s-T 0*Real.log 2
  have hd : d < 0 := by dsimp [d]; linarith
  have h₁ : ∀ᶠ k : ℕ in atTop,
      2*Real.exp (d+s)*Real.exp ((k : ℝ)*(2*d)) < 1 := by
    have ht := (exp_mul_tendsto_zero (show 2*d < 0 by linarith)).const_mul (2*Real.exp (d+s))
    have ht' : Tendsto (fun k : ℕ => 2*Real.exp (d+s)*Real.exp ((k : ℝ)*(2*d)))
        atTop (𝓝 (0 : ℝ)) := by simpa only [mul_zero] using ht
    exact (tendsto_order.mp ht').2 _ zero_lt_one
  have h₂ : ∀ᶠ k : ℕ in atTop,
      4 * Real.exp ((k : ℝ)*(2*(s-R 0*Real.log 2))) < γ-1 := by
    have ht := (exp_mul_tendsto_zero (show 2*(s-R 0*Real.log 2) < 0 by linarith)).const_mul 4
    have ht' : Tendsto (fun k : ℕ => 4*Real.exp ((k : ℝ)*(2*(s-R 0*Real.log 2))))
        atTop (𝓝 (0 : ℝ)) := by simpa only [mul_zero] using ht
    exact (tendsto_order.mp ht').2 _ (sub_pos.mpr hγ)
  filter_upwards [h₁,h₂] with k hk₁ hk₂ n hkn hnk
  let A := auxCount s k
  let m := messageCount R n 0
  let L := messageCount T (k*2+1) 0
  have hA : 0 < A := auxCount_pos s k
  have hm : 0 < m := messageCount_pos R n 0
  have hk₀ : (k : ℝ)*2 ≤ n := by exact_mod_cast hkn
  have hnk' : (n : ℝ) ≤ (k : ℝ)*2+1 := by exact_mod_cast hnk
  have hcount (j : Sender) (h : R j ≤ T j) :
      messageCount R n j ≤ messageCount T (k*2+1) j := by
    apply max_le_max_left
    apply Nat.floor_mono
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    exact mul_le_mul (by exact_mod_cast hnk) h (hR j) (by positivity)
  have hm₁ : m ≤ A*L := by
    apply (Nat.cast_le (α := ℝ)).mp
    push_cast
    refine (messageCount_bounds (hR 0) n).2.trans ?_
    have eh : (n : ℝ)*R 0*Real.log 2 ≤ ((k : ℝ)*2+1)*R 0*Real.log 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnk' (hR 0)) hl.le
    refine (Real.exp_le_exp.mpr eh).trans ?_
    have hexp : Real.exp (((k : ℝ)*2+1)*R 0*Real.log 2) ≤
        Real.exp ((k : ℝ)*2*s) * (Real.exp (((k : ℝ)*2+1)*T 0*Real.log 2)/2) := by
      have e : ((k : ℝ)*2+1)*R 0*Real.log 2 =
          (d+s+(k : ℝ)*(2*d)) + ((k : ℝ)*2*s+((k : ℝ)*2+1)*T 0*Real.log 2) := by
        dsimp [d]
        ring
      rw [e, Real.exp_add, Real.exp_add (d+s), Real.exp_add ((k : ℝ)*2*s)]
      nlinarith only [mul_le_mul_of_nonneg_right hk₁.le
        (mul_nonneg (Real.exp_nonneg ((k : ℝ)*2*s)) (Real.exp_nonneg (((k : ℝ)*2+1)*T 0*Real.log 2)))]
    have hL : Real.exp (((k : ℝ)*2+1)*T 0*Real.log 2)/2 ≤ (L : ℝ) := by
      have h := (messageCount_bounds (hT 0) (k*2+1)).1
      push_cast at h
      exact h
    exact hexp.trans (mul_le_mul (auxCount_bounds hs.le k).1 hL
      (by positivity) (Nat.cast_nonneg _))
  have hm₂ : (A : ℝ) ≤ (γ-1)*(m : ℝ) := by
    refine (auxCount_bounds hs.le k).2.trans ?_
    have eh : (k : ℝ)*2*R 0*Real.log 2 ≤ (n : ℝ)*R 0*Real.log 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk₀ (hR 0)) hl.le
    have e : (k : ℝ)*2*s = (k : ℝ)*(2*(s-R 0*Real.log 2)) +
        (k : ℝ)*2*R 0*Real.log 2 := by ring
    rw [e, Real.exp_add]
    calc
      _ ≤ (γ-1)*(Real.exp ((k : ℝ)*2*R 0*Real.log 2)/2) := by
        nlinarith only [mul_le_mul_of_nonneg_right hk₂.le
          (Real.exp_nonneg ((k : ℝ)*2*R 0*Real.log 2))]
      _ ≤ (γ-1)*(Real.exp ((n : ℝ)*R 0*Real.log 2)/2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr eh) (by norm_num))
          (sub_nonneg.mpr hγ.le)
      _ ≤ _ := mul_le_mul_of_nonneg_left (messageCount_bounds (hR 0) n).1 (by linarith)
  have hceil : m ≤ A*(m ⌈/⌉ A) := le_smul_ceilDiv hA
  refine ⟨?_,?_,?_,?_⟩
  · intro j
    by_cases hj : j = 0
    · subst j
      exact (ceilDiv_le_iff_le_mul hA).2 hm₁
    · simpa [splitBaseCount,hj] using hcount j (hother j hj)
  · intro j
    by_cases hj : j = 0
    · subst j
      simpa [splitSizes,splitBaseCount,m,A,mul_comm] using hceil
    · simp [splitSizes,splitBaseCount,hj]
  · intro j hj
    simp [splitSizes,splitBaseCount,hj]
  · have hu : A*(m ⌈/⌉ A) ≤ m+A := by
      rw [Nat.ceilDiv_eq_add_pred_div, mul_comm]
      exact (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
    have hu' : (A : ℝ)*(m ⌈/⌉ A : ℕ) ≤ (m : ℝ)+A := by exact_mod_cast hu
    simp only [splitSizes, splitBaseCount, ite_true, Nat.cast_mul]
    change ((m ⌈/⌉ A : ℕ) : ℝ)*A ≤ γ*m
    rw [mul_comm]
    exact hu'.trans (by linarith only [hm₂])

private theorem eventual_selection_budget {q N τ s K U ε : ℝ}
    (hN : 0 ≤ N) (hq : 0 ≤ q) (hs : 0 < s) (hsτ : s < τ)
    (hK : 0 ≤ K) (hε : 0 < ε) (d : Sender → ℝ) (hd : ∀ j, 0 < d j) :
    ∀ᶠ k : ℕ in atTop, 0 < k ∧
    (((↑(k*2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((q+N)/(k : ℝ)^2)) +
        ENNReal.ofReal (K/(k*2 : ℕ)) +
        (auxCount s k : ℝ≥0∞)*(ENNReal.ofReal (Real.exp ((k*2 : ℕ)*τ)))⁻¹) /
      ENNReal.ofReal ε +
      ∑ j : Sender, ENNReal.ofReal (((k*2 : ℕ) : ℝ)^2*(24*U^2) /
        ((auxCount s k : ℝ)*(((k*2 : ℕ) : ℝ)*d j)^2)) < 1 := by
  let v (k : ℕ) : ℝ := (2*(q+N)/k+K/2/k+2*Real.exp ((k : ℝ)*(2*(s-τ))))/ε
  let w (j : Sender) (k : ℕ) : ℝ :=
    (24*U^2/(d j)^2)*Real.exp ((k : ℝ)*(-2*s))
  have hv : Tendsto v atTop (𝓝 0) := by
    have h1 := tendsto_const_div_atTop_nhds_zero_nat (2*(q+N))
    have h2 := tendsto_const_div_atTop_nhds_zero_nat (K/2)
    have h3 := (exp_mul_tendsto_zero (show 2*(s-τ) < 0 by linarith)).const_mul 2
    simpa [v] using (((h1.add h2).add h3).div_const ε)
  have hw (j : Sender) : Tendsto (w j) atTop (𝓝 0) := by
    simpa [w] using (exp_mul_tendsto_zero (show -2*s < 0 by linarith)).const_mul (24*U^2/(d j)^2)
  have hsmall : ∀ᶠ k : ℕ in atTop, v k + ∑ j, w j k < 1 := by
    have hsum : Tendsto (fun k : ℕ => ∑ j : Sender, w j k) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ (fun j _ => hw j)
    have hh : Tendsto (fun k => v k + ∑ j, w j k) atTop (𝓝 0) := by simpa using hv.add hsum
    exact (tendsto_order.mp hh).2 _ zero_lt_one
  filter_upwards [hsmall,eventually_gt_atTop (0 : ℕ)] with k hk hk₀
  refine ⟨hk₀,?_⟩
  let A := auxCount s k
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk₀
  have hA : (0 : ℝ) < A := by exact_mod_cast auxCount_pos s k
  have e1 : ((↑(k*2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((q+N)/(k : ℝ)^2)) =
      ENNReal.ofReal (2*(q+N)/k) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    field_simp
  have e2 : K/((k*2 : ℕ) : ℝ) = K/2/k := by push_cast; ring
  have e3 : (A : ℝ≥0∞)*(ENNReal.ofReal (Real.exp ((k*2 : ℕ)*τ)))⁻¹ ≤
      ENNReal.ofReal (2*Real.exp ((k : ℝ)*(2*(s-τ)))) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [← Real.exp_neg]
    push_cast
    refine (mul_le_mul_of_nonneg_right (auxCount_bounds hs.le k).2 (Real.exp_nonneg _)).trans_eq ?_
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hv' : 0 ≤ v k := by dsimp [v]; positivity
  have hw' (j : Sender) : 0 ≤ w j k := by dsimp [w]; positivity
  have hleft : (((↑(k*2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((q+N)/(k : ℝ)^2)) +
        ENNReal.ofReal (K/(k*2 : ℕ)) +
        (A : ℝ≥0∞)*(ENNReal.ofReal (Real.exp ((k*2 : ℕ)*τ)))⁻¹) /
      ENNReal.ofReal ε ≤ ENNReal.ofReal (v k) := by
    dsimp only [v]
    rw [e1,e2, ENNReal.ofReal_div_of_pos hε,
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.div_le_div_right (add_le_add_right e3 _) _
  have hright (j : Sender) : ENNReal.ofReal (((k*2 : ℕ) : ℝ)^2*(24*U^2) /
        ((A : ℝ)*(((k*2 : ℕ) : ℝ)*d j)^2)) ≤ ENNReal.ofReal (w j k) := by
    apply ENNReal.ofReal_le_ofReal
    have e : ((k*2 : ℕ) : ℝ)^2*(24*U^2)/((A : ℝ)*(((k*2 : ℕ) : ℝ)*d j)^2) =
        (24*U^2/(d j)^2)*(A : ℝ)⁻¹ := by
      push_cast
      field_simp [(hd j).ne']
    dsimp only [w]
    rw [e, show (k : ℝ)*(-2*s) = -((k : ℝ)*2*s) by ring, Real.exp_neg]
    have hInv : (A : ℝ)⁻¹ ≤ (Real.exp ((k : ℝ)*2*s))⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le
        (Real.exp_pos _) (auxCount_bounds hs.le k).1
    exact mul_le_mul_of_nonneg_left hInv (by positivity)
  refine (add_le_add hleft (Finset.sum_le_sum (fun j _ => hright j))).trans_lt ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hw' j),
    ← ENNReal.ofReal_add hv' (Finset.sum_nonneg fun j _ => hw' j), ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : 0 < (1 : ℝ))).2 hk

/-- Every strictly interior split with rates below the modal and auxiliary limits
is achievable with the prescribed finite message counts. -/
theorem fourMode_split_strict {β γ N q P s : ℝ} (hβ : 1 < β) (hγ : 1 < γ)
    (hN : 0 < N) (hq : 0 < q) (hs : 0 < s) (hs' : s < 1/2*Real.log ((q+N)/N))
    (hp : ∀ j, (q+N)*covariance (β^2) (γ^2) j j+(if j = 0 then q else 0) < P)
    (r : Sender → ℝ) (hr : ∀ j, 0 < r j)
    (hgap : ∀ j, 2*r j*Real.log 2 <
      (senderDimension j : ℝ)*Real.log (senderModulus β γ j)) :
    IsMacFbAchievable 3 P N true (fun j => r j+(if j = 0 then s/Real.log 2 else 0)) := by
  let R : Sender → ℝ := fun j => r j+(if j = 0 then s/Real.log 2 else 0)
  let L := Real.log 2
  have hL : 0 < L := Real.log_pos (by norm_num)
  let limit (j : Sender) := (senderDimension j : ℝ)*Real.log (senderModulus β γ j)/(2*L)
  have hlim (j : Sender) : r j < limit j := by
    apply (lt_div_iff₀ (by positivity : 0 < 2*L)).2
    linarith only [hgap j]
  let T (j : Sender) := (r j+limit j)/2
  have hT (j : Sender) : 0 ≤ T j := by dsimp [T]; linarith [hr j,hlim j]
  have hT' (j : Sender) : 2*T j*L < (senderDimension j : ℝ)*Real.log (senderModulus β γ j) := by
    have hh : T j < limit j := by dsimp [T]; linarith [hlim j]
    have he := (lt_div_iff₀ (by positivity : 0 < 2*L)).1 hh
    linarith only [he]
  have hR (j : Sender) : 0 ≤ R j := (hr j).le.trans (le_add_of_nonneg_right (by split <;> positivity))
  have hr0 : R 0*L = r 0*L+s := by
    simp [R,L,add_mul,div_mul_cancel₀ s hL.ne']
  let v (j : Sender) := (q+N)*covariance (β^2) (γ^2) j j+(if j = 0 then q else 0)
  obtain ⟨jₘ,_,hjₘ⟩ := Finset.exists_max_image (Finset.univ : Finset Sender) v Finset.univ_nonempty
  have hv₀ (j : Sender) : 0 ≤ v j := by
    have hB : 1 < β^2 := by nlinarith [sq_nonneg (β-1)]
    have hG : 1 < γ^2 := by nlinarith [sq_nonneg (γ-1)]
    have hcov : 0 ≤ covariance (β^2) (γ^2) j j := by
      fin_cases j
      · exact (power₁_pos hB hG.le).le
      · exact (power₂_pos hB.le hG).le
      · exact (power₂_pos hB.le hG).le
    exact add_nonneg (mul_nonneg (by positivity) hcov) (by split <;> positivity)
  obtain ⟨P',hP',hP⟩ := exists_between (hp jₘ)
  have hP'₀ : 0 < P' := (hv₀ jₘ).trans_lt hP'
  let a := P/P'
  have ha : 1 < a := (one_lt_div hP'₀).2 hP
  let d (j : Sender) := (P'-v j)/2
  have hd (j : Sender) : 0 < d j := by dsimp [d]; linarith [(hjₘ j (Finset.mem_univ j)).trans_lt hP']
  obtain ⟨τ,hsτ,hτ⟩ := exists_between hs'
  obtain ⟨K,hK,hdec⟩ := gaussian_overlay_error_bound hq hN hτ
  obtain ⟨D,hD,hbase⟩ := fourMode_base_family hβ hγ (add_nonneg hq.le hN.le) T hT hT'
  let U := ∑ j, (v j+D j)
  have hU : 0 ≤ U := Finset.sum_nonneg fun j _ => add_nonneg (hv₀ j) (hD j)
  have hU' (j : Sender) : v j+D j ≤ U :=
    Finset.single_le_sum (fun j _ => add_nonneg (hv₀ j) (hD j)) (Finset.mem_univ _)
  refine ⟨hR,?_⟩
  intro δ hδ
  let ε := δ/a
  have hε : 0 < ε := div_pos hδ (zero_lt_one.trans ha)
  have hg := assemble_counts hs ha hR hT (by rw [hr0]; linarith [mul_pos (hr 0) hL])
    (by rw [hr0]; dsimp [T]; nlinarith [mul_pos (sub_pos.mpr (hlim 0)) hL])
    (fun j hj => by simp [R,hj,T]; linarith [hlim j])
  have hd' : ∀ᶠ k : ℕ in atTop, ∀ j, D j ≤ (k : ℝ)*2*d j := by
    apply eventually_all.mpr
    intro j
    obtain ⟨m,hm⟩ := exists_nat_ge (D j/(2*d j))
    filter_upwards [eventually_ge_atTop m] with k hk
    have hh := (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) (hd j))).mp (hm.trans (Nat.cast_le.mpr hk))
    simpa [mul_assoc] using hh
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.mp
    (hg.and (hbase.and (hd'.and (eventual_selection_budget hN.le hq.le hs hsτ hK hε d hd))))
  refine ⟨2*k₀,?_⟩
  intro n hn
  let k := n/2
  have hk : k₀ ≤ k := by omega
  have hn₁ : k*2 ≤ n := by omega
  have hn₂ : n ≤ k*2+1 := by omega
  obtain ⟨hc,hb,htrans,hkpos,hsmall⟩ := hk₀ k hk
  obtain ⟨hcount,hretain,hother,hratio⟩ := hc n hn₁ hn₂
  let M := splitBaseCount s k n R
  let A := auxCount s k
  have hM : ∀ j, 0 < M j := splitBaseCount_pos s k n R
  have hA : 0 < A := auxCount_pos s k
  have hk2 : 0 < k*2 := by omega
  obtain ⟨C,hC,hpower,huse,herr⟩ := hb M hM hcount
  obtain ⟨dec,hdec',hbad⟩ := hdec hk2 hA hM C
    (δ := ENNReal.ofReal ε) (ENNReal.ofReal_ne_zero_iff.mpr hε) ENNReal.ofReal_ne_top
  have hp' (j : Sender) : (C.expectedEnergy (q+N) j).toReal +
      (if j = 0 then (k*2 : ℕ)*q else 0) + ((k*2 : ℕ) : ℝ)*d j ≤ ((k*2 : ℕ) : ℝ)*P' := by
    have hb' := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hpower j)
    rw [ENNReal.toReal_ofReal (by
      have h : 0 ≤ covariance (β^2) (γ^2) j j := by
        have hB : 1 < β^2 := by nlinarith [sq_nonneg (β-1)]
        have hG : 1 < γ^2 := by nlinarith [sq_nonneg (γ-1)]
        fin_cases j
        · exact (power₁_pos hB hG.le).le
        · exact (power₂_pos hB.le hG).le
        · exact (power₂_pos hB.le hG).le
      exact add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (add_nonneg hq.le hN.le)) h) (hD j))] at hb'
    have he := htrans j
    push_cast at he hb' ⊢
    have hsplit : (if j = 0 then (k : ℝ)*2*q else 0) = (k : ℝ)*2*(if j = 0 then q else 0) := by
      split <;> ring
    rw [hsplit]
    dsimp only [d,v] at he ⊢
    linarith only [hb',he]
  obtain ⟨C',hC',hpC',heC'⟩ := derandomize_gaussian_overlay C hC hM hA hN.le hq.le P' U hU
    (ENNReal.ofReal ε) dec hdec'
    (fun j m i => (add_le_add_left (huse j m i) _).trans (by
      have hh := hU' j
      dsimp only [v] at hh
      linarith only [hh]))
    (fun j => ((k*2 : ℕ) : ℝ)*d j) (fun j => mul_pos (by exact_mod_cast hk2) (hd j)) hp'
    (by
      refine (add_le_add_left (hbad.trans ?_) _).trans_lt hsmall
      apply ENNReal.div_le_div_right
      exact add_le_add_left (add_le_add_left herr _) _)
  obtain ⟨C'',hC'',hpC'',heC''⟩ := truncate_first_user C' hC' (messageCount_pos R n)
    hretain hother hratio N
  have e₁ : a*P' = P := div_mul_cancel₀ _ hP'₀.ne'
  have e₂ : a*ε = δ := mul_div_cancel₀ _ (zero_lt_one.trans ha).ne'
  have he : C''.avgErrorProb N ≤ ENNReal.ofReal δ := by
    refine heC''.trans ?_
    rw [← e₂, ENNReal.ofReal_mul (zero_lt_one.trans ha).le]
    exact mul_le_mul_right heC' _
  have hp'' (j : Sender) : C''.expectedEnergy N j ≤ ENNReal.ofReal (((k*2 : ℕ) : ℝ)*P) := by
    refine (hpC'' j).trans ((mul_le_mul_right (hpC' j) _).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (zero_lt_one.trans ha).le, ← e₁]
    ring_nf
  let Good (t : ℕ) := ∃ D : MacFeedbackCode 3 t (messageCount R n), (true = true → D.IsLinear) ∧
    D.SatisfiesPower N P ∧ D.avgErrorProb N ≤ ENNReal.ofReal δ
  change Good n
  rcases hn₁.eq_or_lt with h | h
  · exact Eq.mp (congrArg Good h) (show Good (k*2) from ⟨C'',fun _ => hC'',hp'',he⟩)
  · have hn' : k*2+1 = n := by omega
    apply Eq.mp (congrArg Good hn')
    refine ⟨silenceLast C'',fun _ => silenceLast_linear C'' hC'',fun j => ?_,?_⟩
    · rw [silenceLast_energy]
      exact (hp'' j).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.le_succ (k*2)) (hP'₀.trans hP).le))
    · simpa only [silenceLast_avgError] using he

end

end InfoTheory.PaperProofs.GaussianMacFeedbackCorner
