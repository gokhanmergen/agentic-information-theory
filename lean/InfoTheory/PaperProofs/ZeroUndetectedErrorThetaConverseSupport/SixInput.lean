import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.Refinement
import InfoTheory.Known.Channels
import InfoTheory.Bridge.UniversalCoding
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.ActiveRows
import Mathlib.Algebra.BigOperators.Fin

/-! Exact theta value on the six-input antichain channel. -/

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

/-- The six-input antichain channel, with Boolean tag `true` for the three
fully supported rows and `false` for the three rows with one missing output. -/
noncomputable def sixInputChannel : DMC (Bool × Fin 3) (Fin 3) where
  trans x y := if x.1 then (if x.2 = y then 49/50 else 1/100) else
    (if x.2 = y then 0 else 1/2)
  nonneg x y := by split_ifs <;> norm_num
  sum_one x := by
    rcases x with ⟨b, i⟩
    cases b <;> fin_cases i <;> norm_num [Fin.sum_univ_three]

private noncomputable def k : ℝ := (1/50 : ℝ) ^ (1/49 : ℝ)
private noncomputable def s : ℝ := 1 + (49/50) * k

private theorem kpos : 0 < k := Real.rpow_pos_of_pos (by norm_num) _
private theorem ks : (9/10 : ℝ) < k := by
  have hk : k^49 = 1/50 := by
    unfold k
    simpa only [one_div, Nat.cast_ofNat] using
      (Real.rpow_inv_natCast_pow (x := (1/50 : ℝ)) (n := 49) (by norm_num) (by decide))
  by_contra! h
  have he : k^49 ≤ (9/10 : ℝ)^49 := pow_le_pow_left₀ kpos.le h 49
  rw [hk] at he
  norm_num at he

private theorem klt : k < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
private theorem spos : 0 < s := by unfold s; exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg (by norm_num) kpos.le)
private theorem sgt : (3/2 : ℝ) < s := by unfold s; linarith [ks]

private noncomputable def sixPrimal (p : Supp sixInputChannel) : ℝ :=
  if p.val.1.1 = true ∧ p.val.1.2 = p.val.2 then 1 - s⁻¹ else 1 / (2 * s)

private theorem sixPrimal_feasible : InThetaBody (compatGraph sixInputChannel)ᶜ sixPrimal := by
  let π : Option (Fin 3) → ℝ := fun j => j.elim (1 - 3 / (2*s)) (fun _ => 1/(2*s))
  let selected (j : Option (Fin 3)) (p : Supp sixInputChannel) : Prop :=
    j.elim (p.val.1.1 = true ∧ p.val.1.2 = p.val.2) (fun y => p.val.2 = y)
  let v (j : Option (Fin 3)) (p : Supp sixInputChannel) : ℝ :=
    if selected j p then 1 else 0
  have hπ (j) : 0 ≤ π j := by
    cases j with
    | none => exact sub_nonneg.mpr ((div_le_one (mul_pos (by norm_num) spos)).mpr (by linarith [sgt]))
    | some j => exact div_nonneg one_pos.le (mul_pos (by norm_num) spos).le
  have hπsum : ∑ j, π j = 1 := by
    simp [Fintype.sum_option, π, nsmul_eq_mul]
    ring
  have hv (j) : InThetaBody (compatGraph sixInputChannel)ᶜ (v j) := by
    apply thetaBody_indicator
    intro p q had hp hq
    cases j with
    | none =>
      change p.val.1.1 = true ∧ p.val.1.2 = p.val.2 at hp
      change q.val.1.1 = true ∧ q.val.1.2 = q.val.2 at hq
      apply had.2
      have hr : p.val.1 ≠ q.val.1 := by
        intro he
        exact had.1 (Subtype.ext (Prod.ext he (hp.2.symm.trans ((congrArg Prod.snd he).trans hq.2))))
      exact ⟨hr, by simp only [sixInputChannel, hp.1, ite_true]; split_ifs <;> norm_num,
        by simp only [sixInputChannel, hq.1, ite_true]; split_ifs <;> norm_num⟩
    | some j =>
      change p.val.2 = j at hp
      change q.val.2 = j at hq
      have he := hp.trans hq.symm
      apply had.2
      refine ⟨fun h => had.1 (Subtype.ext (Prod.ext h he)), ?_, ?_⟩
      · rw [← he]; exact p.property
      · rw [he]; exact q.property
  have h := (thetaBody_convex _).sum_mem (t := Finset.univ) (fun j _ => hπ j) hπsum
    (fun j _ => hv j)
  have he : (∑ j, π j • v j) = sixPrimal := by
    funext p
    have h3 : (1 - 3 / (2*s)) + 1/(2*s) = 1 - s⁻¹ := by field_simp [spos.ne']; ring
    have ht : (∑ i : Fin 3, if p.val.2 = i then 1 / (2*s) else 0) = 1/(2*s) := by
      simp
    have hnone : v none p = (if p.val.1.1 = true ∧ p.val.1.2 = p.val.2 then 1 else 0) := by
      by_cases h : p.val.1.1 = true ∧ p.val.1.2 = p.val.2
      · exact (if_pos (show selected none p from h)).trans (if_pos h).symm
      · exact (if_neg (show ¬ selected none p from h)).trans (if_neg h).symm
    have hsome (j : Fin 3) : v (some j) p = (if p.val.2 = j then 1 else 0) := by
      by_cases h : p.val.2 = j
      · exact (if_pos (show selected (some j) p from h)).trans (if_pos h).symm
      · exact (if_neg (show ¬ selected (some j) p from h)).trans (if_neg h).symm
    have hπnone : π none = 1 - 3/(2*s) := rfl
    have hπsome (j : Fin 3) : π (some j) = 1/(2*s) := rfl
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_option,
      hnone, hsome, hπnone, hπsome, sixPrimal, mul_ite, mul_one, mul_zero, ht]
    by_cases h : p.val.1.1 = true ∧ p.val.1.2 = p.val.2
    · rw [if_pos h, if_pos h, h3]
    · rw [if_neg h, if_neg h, zero_add]
  rwa [he] at h

private theorem sixPrimal_pos (p : Supp sixInputChannel) : 0 < sixPrimal p := by
  unfold sixPrimal
  split_ifs
  · rw [sub_pos, inv_lt_one₀ spos]
    linarith [sgt]
  · exact div_pos one_pos (mul_pos (by norm_num) spos)

private theorem sixPrimal_cost (x : Bool × Fin 3) : rowCost sixInputChannel sixPrimal x = log2 s := by
  have hs : 0 < 1 - s⁻¹ := by rw [sub_pos, inv_lt_one₀ spos]; linarith [sgt]
  have hdiag : (49/50 : ℝ) / (1 - s⁻¹) = s / k := by
    have h := show (1 - s⁻¹) = ((49/50 : ℝ)*k)/s by
      apply (eq_div_iff spos.ne').mpr
      rw [sub_mul, one_mul, inv_mul_cancel₀ spos.ne']
      unfold s
      ring
    rw [h]
    field_simp [spos.ne', kpos.ne']
  have hl : (49/50 : ℝ) * log2 (s/k) + (1/50 : ℝ) * log2 (s/50) = log2 s := by
    unfold log2
    rw [Real.log_div spos.ne' kpos.ne', Real.log_div spos.ne' (by norm_num)]
    have h : Real.log k = -(1/49 : ℝ) * Real.log 50 := by
      unfold k
      rw [Real.log_rpow (by norm_num : (0 : ℝ) < 1/50), Real.log_div (by norm_num) (by norm_num), Real.log_one]
      ring
    rw [h]
    ring
  rcases x with ⟨b,i⟩
  have hoff : (1/100 : ℝ) / (1 / (2*s)) = s/50 := by field_simp <;> ring
  have hb : (1/2 : ℝ) / (1 / (2*s)) = s := by field_simp
  have hterm (y : Fin 3) : sixInputChannel.trans (b,i) y *
      logLikelihood sixInputChannel sixPrimal (b,i) y =
      if b then (if i=y then (49/50) * log2 (s/k) else (1/100) * log2 (s/50)) else
        (if i=y then 0 else (1/2) * log2 s) := by
    by_cases h : 0 < sixInputChannel.trans (b,i) y
    · unfold logLikelihood
      rw [supportWeight_of_pos _ h]
      cases b <;> by_cases he : i = y
      · simp [sixInputChannel, he] at h
      · simp only [sixInputChannel, Bool.false_eq_true, ite_false, sixPrimal, he, false_and, hb]
      · simp [sixInputChannel, sixPrimal, he, hdiag]
      · simp only [sixInputChannel, ite_true, sixPrimal, he, and_false, ite_false, hoff]
    · have hz := le_antisymm (le_of_not_gt h) (sixInputChannel.nonneg (b,i) y)
      rw [hz, zero_mul]
      cases b <;> by_cases he : i = y <;> norm_num [sixInputChannel, he] at hz <;> simp [he]
  unfold rowCost
  simp_rw [hterm]
  cases b <;> fin_cases i <;> simp [Fin.sum_univ_three] <;> linarith

private theorem sixPrimal_upper : thetaCirc sixInputChannel ≤ log2 s := by
  refine (thetaCirc_le_witnessCost sixInputChannel sixPrimal_feasible sixPrimal_pos).trans ?_
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨x, rfl⟩
  exact (sixPrimal_cost x).le

private noncomputable def α : ℝ := (1/50 : ℝ) * k
private theorem αpos : 0 < α := by unfold α; exact mul_pos (by norm_num) kpos
private theorem αlt : α < 1 := by unfold α; linarith [klt]
private theorem αpow : α^(1/50 : ℝ) = k := by
  unfold α k
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1/50) (Real.rpow_nonneg (by norm_num) _),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1/50), ← Real.rpow_add (by norm_num : (0 : ℝ) < 1/50)]
  norm_num

private noncomputable def sixDual (p : Supp sixInputChannel) : ℝ :=
  if p.val.1 = (true,0) then (if p.val.2 = 0 then 1 else α) else
    if p.val.1 = (false,0) then 1-α else 0

private theorem sixDual_feasible : InThetaBody (compatGraph sixInputChannel) sixDual := by
  classical
  let A (p : Supp sixInputChannel) : Prop := p.val.1 = (true,0)
  let B (p : Supp sixInputChannel) : Prop :=
    p.val.1 = (true,0) ∧ p.val.2 = 0 ∨ p.val.1 = (false,0)
  have hA : InThetaBody (compatGraph sixInputChannel) (fun p => if A p then 1 else 0) :=
    thetaBody_indicator _ fun _ _ h hp hq => h.1 (hp.trans hq.symm)
  have hB : InThetaBody (compatGraph sixInputChannel) (fun p => if B p then 1 else 0) := by
    apply thetaBody_indicator
    intro p q h hp hq
    rcases hp with ⟨hp, he⟩ | hp <;> rcases hq with ⟨hq, he'⟩ | hq
    · exact h.1 (hp.trans hq.symm)
    · have hz := h.2.2
      rw [hq, he] at hz
      norm_num [sixInputChannel] at hz
    · have hz := h.2.1
      rw [hp, he'] at hz
      norm_num [sixInputChannel] at hz
    · exact h.1 (hp.trans hq.symm)
  have hc := (thetaBody_convex _) hA hB αpos.le (sub_nonneg.mpr αlt.le) (by ring)
  have he : sixDual = (α • (fun p => if A p then 1 else 0)) +
      (1 - α) • (fun p => if B p then 1 else 0) := by
    funext p
    change sixDual p = α * (if A p then 1 else 0) + (1-α) * (if B p then 1 else 0)
    by_cases h : p.val.1 = (true,0)
    · by_cases h' : p.val.2 = 0 <;> simp [sixDual, A, B, h, h']
    · by_cases h' : p.val.1 = (false,0) <;> simp [sixDual, A, B, h, h']
  rw [he]
  exact hc

private theorem sixDual_sum : (∑ x, rowGeom sixInputChannel sixDual x) = s := by
  classical
  have hrow (x : Bool × Fin 3) : rowGeom sixInputChannel sixDual x =
      if x = (true,0) then k else if x = (false,0) then 1-α else 0 := by
    rcases x with ⟨b,i⟩
    cases b <;> fin_cases i <;>
      simp [rowGeom, Fin.prod_univ_three, supportWeight, sixInputChannel, sixDual, Real.one_rpow,
        Real.zero_rpow, ← Real.rpow_add αpos, ← Real.rpow_add (sub_pos.mpr αlt)] <;> norm_num [αpow]
  simp_rw [hrow]
  simp [Fintype.sum_prod_type, Fin.sum_univ_three, s, α]
  ring

/-- Exact compatibility-graph theta value for the rational six-input antichain channel. -/
theorem sixInput_thetaCirc :
    thetaCirc sixInputChannel = log2 (1 + (49/50) * (50 : ℝ)^(-(1/49 : ℝ))) := by
  have he : k = (50 : ℝ)^(-(1/49 : ℝ)) := by
    unfold k
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 50),
      ← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 50), one_div]
  have hl : log2 s ≤ thetaCirc sixInputChannel := by
    obtain ⟨u, _, hm, h⟩ := thetaCircDual_attained sixInputChannel
    have hp := hm sixDual sixDual_feasible
    rw [sixDual_sum] at hp
    rw [thetaCirc_eq_thetaCircDual sixInputChannel, h]
    exact div_le_div_of_nonneg_right (Real.log_le_log spos hp) (Real.log_nonneg (by norm_num))
  simpa [s, he] using le_antisymm sixPrimal_upper hl

/-- The restriction of the six-input channel to the two rows indexed by zero. -/
noncomputable def sixInputRestricted : DMC Bool (Fin 3) where
  trans b y := sixInputChannel.trans (b, 0) y
  nonneg b y := sixInputChannel.nonneg (b, 0) y
  sum_one b := sixInputChannel.sum_one (b, 0)

/-- The binary Z-channel with crossover probability `1/50`. -/
noncomputable def sixInputZ : DMC Bool Bool where
  trans x y := if x then (if y then 49/50 else 1/50) else (if y then 0 else 1)
  nonneg x y := by cases x <;> cases y <;> norm_num
  sum_one x := by cases x <;> norm_num [Fintype.sum_bool]

private noncomputable def rowDist {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (x : X) : ProbDist Y :=
  ⟨W.trans x, W.nonneg x, W.sum_one x⟩

private theorem capacity_of_matched_radius {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (P : ProbDist X) (Q : ProbDist Y) (c : ℝ)
    (hpos : ∀ y, 0 < Q.pmf y) (hQ : Bridge.bayesMixture P (rowDist W) = Q)
    (hrow : ∀ x, klDivergence (rowDist W x) Q = c) : W.capacity = c := by
  have hac (A : ProbDist X) (x : X) (_ : 0 < A.pmf x) : AbsCont (rowDist W x) Q :=
    fun y hy => ((hpos y).ne' hy).elim
  have hsum (A : ProbDist X) : (∑ x, A.pmf x * klDivergence (rowDist W x) Q) = c := by
    simp_rw [hrow, ← Finset.sum_mul, A.sum_one, one_mul]
  refine Known.capacity_eq_of_le_of_eq W (fun A => ?_) P ?_
  · exact ((Bridge.redundancy_ge_mutualInfo A (rowDist W) Q (hac A)).1).trans_eq (hsum A)
  · have h := Bridge.bayes_kl_decomposition P (rowDist W) Q (hac P)
    rw [hsum, hQ] at h
    have hz : klDivergence Q Q = 0 := by
      apply Finset.sum_eq_zero
      intro y _
      simp [div_self (hpos y).ne', log2]
    change mutualInfo (Bridge.jointPrior P (rowDist W)) = c
    rw [hz, add_zero] at h
    exact h.symm

private noncomputable def sixPrior : ProbDist Bool where
  pmf x := if x then k/s else 1-k/s
  nonneg x := by
    have hk : k ≤ s := by unfold s; linarith [klt]
    cases x
    · exact sub_nonneg.mpr ((div_le_one spos).mpr hk)
    · exact (div_pos kpos spos).le
  sum_one := by simp [Fintype.sum_bool]

private theorem six_q_zero : (49/50 : ℝ) * (k/s) = 1 - s⁻¹ := by
  calc
    _ = ((49/50 : ℝ)*k)/s := by ring
    _ = (s-1)/s := by unfold s; ring
    _ = _ := by rw [sub_div, div_self (by exact spos.ne'), one_div]

private theorem six_q_zero_pos : 0 < 1 - s⁻¹ := by rw [sub_pos, inv_lt_one₀ spos]; linarith [sgt]

private theorem six_log_identity :
    (49/50 : ℝ) * log2 (s/k) + (1/50 : ℝ) * log2 (s/50) = log2 s := by
  unfold log2
  rw [Real.log_div spos.ne' kpos.ne', Real.log_div spos.ne' (by norm_num)]
  have hk : Real.log k = -(1/49 : ℝ) * Real.log 50 := by
    unfold k
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 1/50),
      Real.log_div (by norm_num) (by norm_num), Real.log_one]
    ring
  rw [hk]
  ring

private theorem six_q_ratio : (49/50 : ℝ) / (1 - s⁻¹) = s/k := by
  rw [← six_q_zero]
  field_simp [spos.ne', kpos.ne']

private theorem six_s_formula : log2 s = log2 (1 + (49/50) * (50 : ℝ)^(-(1/49 : ℝ))) := by
  have he : k = (50 : ℝ)^(-(1/49 : ℝ)) := by
    unfold k
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 50),
      ← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 50), one_div]
  simp [s, he]

/-- Shannon capacity of the Z-channel obtained by merging the two nonzero columns. -/
theorem sixInputZ_capacity :
    sixInputZ.capacity = log2 (1 + (49/50) * (50 : ℝ)^(-(1/49 : ℝ))) := by
  rw [← six_s_formula]
  let Q : ProbDist Bool := ⟨fun y => if y then 1-s⁻¹ else s⁻¹,
    fun y => by cases y; exact (inv_pos.mpr spos).le; exact six_q_zero_pos.le,
    by simp [Fintype.sum_bool]⟩
  refine capacity_of_matched_radius sixInputZ sixPrior Q _ (fun y => ?_) ?_ ?_
  · cases y
    · exact inv_pos.mpr spos
    · exact six_q_zero_pos
  · have he (y : Bool) : (Bridge.bayesMixture sixPrior (rowDist sixInputZ)).pmf y = Q.pmf y := by
      change (∑ x, sixPrior.pmf x * sixInputZ.trans x y) = _
      cases y
      · simp [Fintype.sum_bool, sixPrior, sixInputZ, Q]
        have h := six_q_zero
        push_cast at h ⊢
        linarith
      · simpa [Fintype.sum_bool, sixPrior, sixInputZ, Q, mul_comm] using six_q_zero
    cases hm : Bridge.bayesMixture sixPrior (rowDist sixInputZ) with
    | mk p hn hs =>
      cases hQ : Q with
      | mk q hq ht =>
        congr
        exact funext fun y => by simpa [hm, hQ] using he y
  · intro x
    have hratio : (1/50 : ℝ) / s⁻¹ = s/50 := by field_simp
    cases x
    · norm_num [rowDist, klDivergence, sixInputZ, Fintype.sum_bool, Q]
    · simp only [klDivergence, rowDist, Fintype.sum_bool, sixInputZ, ite_true,
        Bool.false_eq_true, ite_false, Q]
      norm_num only [show ¬(49/50 : ℝ) ≤ 0 by norm_num, show ¬(1/50 : ℝ) ≤ 0 by norm_num, ite_false]
      rw [six_q_ratio, hratio]
      exact six_log_identity

/-- The two retained input rows have the same Shannon capacity before the two
nonzero columns are merged. -/
theorem sixInputRestricted_capacity :
    sixInputRestricted.capacity = log2 (1 + (49/50) * (50 : ℝ)^(-(1/49 : ℝ))) := by
  rw [← six_s_formula]
  let Q : ProbDist (Fin 3) := ⟨fun y => if y = 0 then 1-s⁻¹ else 1/(2*s),
    fun y => by split_ifs; exact six_q_zero_pos.le; exact div_nonneg one_pos.le (mul_pos (by norm_num) spos).le,
    by norm_num [Fin.sum_univ_three]; field_simp [spos.ne']; ring⟩
  refine capacity_of_matched_radius sixInputRestricted sixPrior Q _ (fun y => ?_) ?_ ?_
  · change 0 < if y = 0 then 1 - s⁻¹ else 1 / (2*s)
    split_ifs
    · exact six_q_zero_pos
    · exact div_pos one_pos (mul_pos (by norm_num) spos)
  · have he (y : Fin 3) : (Bridge.bayesMixture sixPrior (rowDist sixInputRestricted)).pmf y = Q.pmf y := by
      change (∑ x, sixPrior.pmf x * sixInputRestricted.trans x y) = _
      fin_cases y <;> norm_num [Fintype.sum_bool, sixPrior, sixInputRestricted, sixInputChannel, Q]
      all_goals have h := six_q_zero; simp only [one_div, div_eq_mul_inv, mul_inv_rev] at h ⊢; linarith
    cases hm : Bridge.bayesMixture sixPrior (rowDist sixInputRestricted) with
    | mk p hn hs =>
      cases hQ : Q with
      | mk q hq ht =>
        congr
        exact funext fun y => by simpa [hm, hQ] using he y
  · intro x
    have h₁ : (1/2 : ℝ) / (1/(2*s)) = s := by field_simp
    have h₂ : (1/100 : ℝ) / (1/(2*s)) = s/50 := by field_simp <;> ring
    cases x
    · norm_num [rowDist, klDivergence, sixInputRestricted, sixInputChannel, Fin.sum_univ_three, Q]
      rw [show (1/2:ℝ) / (s⁻¹*(1/2)) = s from by simpa using h₁]
      ring
    · norm_num [rowDist, klDivergence, sixInputRestricted, sixInputChannel, Fin.sum_univ_three, Q,
        six_q_ratio]
      rw [show (1/100:ℝ) / (s⁻¹*(1/2)) = s/50 from by simpa using h₂]
      linarith [six_log_identity]

private noncomputable def sixSplit : ℝ := 1/(2*k)

private theorem sixSplit_pos : 0 < sixSplit := div_pos one_pos (mul_pos (by norm_num) kpos)

private theorem sixSplit_lt : sixSplit < 49/50 := by
  unfold sixSplit
  rw [div_lt_iff₀ (mul_pos (by norm_num) kpos)]
  linarith [ks]

private noncomputable def sixRoute (x : Bool × Fin 3) (i : Option (Fin 3)) (y : Fin 3) : ℝ :=
  match i with
  | none => if x.1 = true ∧ x.2 = y then 49/50 - sixSplit else 0
  | some j => if y = j then (if x.1 = true ∧ x.2 = y then sixSplit else sixInputChannel.trans x y) else 0

private theorem sixRoute_nonneg (x : Bool × Fin 3) (i : Option (Fin 3)) (y : Fin 3) :
    0 ≤ sixRoute x i y := by
  cases i <;> simp only [sixRoute] <;> split_ifs <;>
    first | exact sub_nonneg.mpr sixSplit_lt.le | exact sixSplit_pos.le |
      exact sixInputChannel.nonneg x y | exact le_rfl

private theorem sixRoute_right (x : Bool × Fin 3) (y : Fin 3) :
    (∑ i, sixRoute x i y) = sixInputChannel.trans x y := by
  rw [Fintype.sum_option]
  by_cases h : x.1 = true ∧ x.2 = y
  · simp [sixRoute, h, h.1, h.2, sixInputChannel]
  · simp [sixRoute, h]

private noncomputable def sixRefined : DMC (Bool × Fin 3) (Option (Fin 3)) where
  trans x i := ∑ y, sixRoute x i y
  nonneg x i := Finset.sum_nonneg fun y _ => sixRoute_nonneg x i y
  sum_one x := by rw [Finset.sum_comm]; simp_rw [sixRoute_right, sixInputChannel.sum_one]

private noncomputable def sixLabels (i : Option (Fin 3)) : Finset (Bool × Fin 3) :=
  Finset.univ.filter fun x => x.1 = true ∨ ∃ j, i = some j ∧ x.2 ≠ j

private theorem sixRoute_sub (x : Bool × Fin 3) (i : Option (Fin 3)) (y : Fin 3)
    (h : 0 < sixRoute x i y) (z : Bool × Fin 3) (hz : z ∈ sixLabels i) :
    0 < sixInputChannel.trans z y := by
  have hz' := (Finset.mem_filter.mp hz).2
  cases i with
  | none =>
    norm_num at hz'
    simp [sixInputChannel, hz']
    split_ifs <;> norm_num
  | some j =>
    have he : y = j := by by_contra hn; simp [sixRoute, hn] at h
    subst y
    obtain hz' | ⟨j', hj, hz'⟩ := hz'
    · simp [sixInputChannel, hz']; split_ifs <;> norm_num
    · have he := Option.some.inj hj
      subst j'
      simp [sixInputChannel, hz']; split_ifs <;> norm_num

private theorem sixRefined_mem (x : Bool × Fin 3) (i : Option (Fin 3))
    (h : 0 < sixRefined.trans x i) : x ∈ sixLabels i := by
  have hex : ∃ y, 0 < sixRoute x i y := by
    by_contra! hn
    exact h.not_ge (show (∑ y, sixRoute x i y) ≤ 0 from Finset.sum_nonpos fun y _ => hn y)
  obtain ⟨y, hy⟩ := hex
  rcases x with ⟨b,j⟩
  cases b
  · cases i with
    | none => simp [sixRoute] at hy
    | some i =>
      have he : y = i := by by_contra hn; simp [sixRoute, hn] at hy
      subst y
      have hi : j ≠ i := by intro he; simp [sixRoute, sixInputChannel, he] at hy
      simp [sixLabels, hi]
  · simp [sixLabels]

private theorem sixRefined_none (x : Bool × Fin 3) :
    sixRefined.trans x none = if x.1 then 49/50-sixSplit else 0 := by
  cases hx : x.1
  · simp [sixRefined, sixRoute, hx]
  · simp [sixRefined, sixRoute, hx, Finset.sum_ite_eq]

private theorem sixRefined_some (x : Bool × Fin 3) (j : Fin 3) :
    sixRefined.trans x (some j) =
      if x.1 = true ∧ x.2 = j then sixSplit else sixInputChannel.trans x j := by
  simp [sixRefined, sixRoute]

private theorem sixRefined_capacity_le : sixRefined.capacity ≤ log2 s := by
  classical
  let r : ℝ := 1 - 3/(2*s)
  have hr : 0 < r := sub_pos.mpr ((div_lt_one (mul_pos (by norm_num) spos)).mpr (by linarith [sgt]))
  let Q : ProbDist (Option (Fin 3)) := ⟨fun y => y.elim r (fun _ => 1/(2*s)),
    fun y => by cases y; exact hr.le; exact div_nonneg one_pos.le (mul_pos (by norm_num) spos).le,
    by rw [Fintype.sum_option]; dsimp [r]; simp; ring⟩
  have hQ (y) : 0 < Q.pmf y := by cases y; exact hr; exact div_pos one_pos (mul_pos (by norm_num) spos)
  have hdiag : sixSplit / (1/(2*s)) = s/k := by unfold sixSplit; field_simp [kpos.ne']
  have hnew : (49/50-sixSplit) / r = s/k := by
    apply (div_eq_iff hr.ne').mpr
    unfold sixSplit r
    field_simp [spos.ne', kpos.ne']
    unfold s
    ring
  have h₁ : (1/2 : ℝ) / (1/(2*s)) = s := by field_simp
  have h₂ : (1/100 : ℝ) / (1/(2*s)) = s/50 := by field_simp <;> ring
  have hrow (x : Bool × Fin 3) : klDivergence (rowDist sixRefined x) Q = log2 s := by
    rcases x with ⟨b,j⟩
    have hne : ¬ (49/50-sixSplit ≤ 0) := not_le.mpr (sub_pos.mpr sixSplit_lt)
    cases b <;> fin_cases j <;>
      norm_num [klDivergence, rowDist, Q, Fintype.sum_option, Fin.sum_univ_three,
        sixRefined_none, sixRefined_some, sixInputChannel, hne, not_le.mpr sixSplit_pos]
    all_goals try
      rw [show (1/2:ℝ) / (s⁻¹*(1/2)) = s from by simpa using h₁] <;> ring
    all_goals
      rw [hnew, show sixSplit / (s⁻¹*(1/2)) = s/k from by simpa using hdiag,
        show (1/100:ℝ) / (s⁻¹*(1/2)) = s/50 from by simpa using h₂]
      have he := six_log_identity
      linear_combination he
  apply csSup_le (Known.capacity_set_nonempty sixRefined)
  rintro _ ⟨P,rfl⟩
  have h := (Bridge.redundancy_ge_mutualInfo P (rowDist sixRefined) Q
    (fun x _ y hy => ((hQ y).ne' hy).elim)).1
  change mutualInfo (Bridge.jointPrior P (rowDist sixRefined)) ≤ log2 s
  simpa only [hrow, ← Finset.sum_mul, P.sum_one, one_mul] using h

/-- The six-input refinement bound is attained at the same value as the
compatibility-graph theta bound and the Z-channel capacity. -/
theorem sixInput_U : U sixInputChannel = sixInputZ.capacity := by
  rw [sixInputZ_capacity, ← six_s_formula]
  have hx := thetaCirc_le_U sixInputChannel
  rw [sixInput_thetaCirc, ← six_s_formula] at hx
  exact le_antisymm ((U_le_labeled_capacity sixInputChannel sixRefined sixLabels sixRoute
    sixRoute_nonneg (fun _ _ => rfl) sixRoute_right sixRefined_mem sixRoute_sub).trans
    sixRefined_capacity_le) hx

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse
