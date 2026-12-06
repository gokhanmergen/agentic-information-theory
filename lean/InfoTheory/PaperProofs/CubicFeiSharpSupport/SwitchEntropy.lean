import InfoTheory.PaperProofs.CubicFeiSharpSupport.SwitchFaces

open InfoTheory
open scoped BigOperators

namespace InfoTheory.PaperProofs.CubicFeiSharp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma avg_switch {X : Type*} [Fintype X] [Nonempty X] (m : X → Bit)
    (hM : avg (fun y => if m y=1 then (1:ℝ) else 0) = 1/2) (a b : ℝ) :
    avg (fun y => if m y=0 then a else b) = (a+b)/2 := by
  have h (y : X) : (if m y=0 then a else b) =
      a + (b-a) * (if m y=1 then (1:ℝ) else 0) := by
    rcases bit_cases (m y) with h | h <;> simp [h] <;> ring
  simp_rw [h,avg_add,avg_const,avg_const_mul,hM]
  ring

private lemma switch_conditional_bound {F : Cube ι → Bit} {C : Component F}
    {m : Cube (HighOutsideLow F) → Bit} (hm : density m = 1/2)
    (hoff : ∀ y, m y = 0 → ∃ b : Bit, facePhase F C y = fun _ => b)
    {s : ℝ} (hon : ∀ y, m y = 1 → spectralEntropy (facePhase F C y) ≤ s) :
    avg (fun y => spectralEntropy (facePhase F C y)) ≤ s/2 := by
  have h (y : Cube (HighOutsideLow F)) :
      spectralEntropy (facePhase F C y) ≤ if m y=0 then 0 else s := by
    rcases bit_cases (m y) with h | h
    · obtain ⟨b,hb⟩ := hoff y h
      simp [h,hb,spectralEntropy_const]
    · simpa [h] using hon y h
  exact (avg_mono h).trans_eq (by rw [avg_switch m hm]; ring)

private lemma switched_mixture_zero_mass {F : Cube ι → Bit} {C : Component F}
    {m : Cube (HighOutsideLow F) → Bit} (hm : density m = 1/2)
    (hoff : ∀ y, m y = 0 → ∃ b : Bit, facePhase F C y = fun _ => b) :
    1/2 ≤ (faceMixture F C).pmf 0 := by
  have h (y : Cube (HighOutsideLow F)) :
      (if m y=0 then (1:ℝ) else 0) ≤ weight (facePhase F C y) 0 := by
    by_cases hy : m y = 0
    · obtain ⟨b,hb⟩ := hoff y hy
      simp [hy,hb,weight_const]
    · simpa [hy] using weight_nonneg (facePhase F C y) 0
  have hAvg := avg_mono h
  rw [avg_switch m hm] at hAvg
  simpa [faceMixture,spectrum] using hAvg

private lemma entropy_upper_by_zero_mass {X : Type*} [Fintype X] [DecidableEq X]
    (P : ProbDist X) (o : X) (h : 2 ≤ Fintype.card X) :
    shannonEntropy P ≤ 1+(1-P.pmf o)*log2 ((Fintype.card X : ℝ)-1) := by
  classical
  let k := (Fintype.card X : ℝ)-1
  have hk : 0 < k := by unfold k; exact sub_pos.mpr (by exact_mod_cast (show 1 < Fintype.card X by omega))
  let r : X → ℝ := fun x => if x=o then 1/2 else 1/(2*k)
  have hr (x : X) : 0 < r x := by
    unfold r
    split_ifs <;> positivity
  have hlog (x : X) : log2 (r x) = if x=o then -1 else -1-log2 k := by
    unfold r
    split_ifs <;> rw [log2_div one_ne_zero (by positivity)] <;> unfold log2
    · simp [Real.log_pos (show (1:ℝ)<2 by norm_num) |>.ne']
    · rw [Real.log_mul (by norm_num) hk.ne',add_div]
      simp [Real.log_pos (show (1:ℝ)<2 by norm_num) |>.ne']
      ring
  have hNorm : (∑ x, r x) = 1 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ o)]
    have he (x : X) (hx : x ∈ (Finset.univ : Finset X).erase o) :
        r x = 1/(2*k) := if_neg (Finset.ne_of_mem_erase hx)
    rw [Finset.sum_congr rfl he,Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ o),
      Finset.card_univ,nsmul_eq_mul]
    have hCast : ((Fintype.card X - 1 : ℕ) : ℝ) = k := by
      unfold k
      rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card X),Nat.cast_one]
    rw [hCast]
    change k*(1/(2*k)) + (if o=o then 1/2 else 1/(2*k)) = 1
    rw [if_pos rfl]
    field_simp
    <;> ring
  have hSub : (∑ x ∈ (Finset.univ : Finset X).erase o, P.pmf x) = 1-P.pmf o := by
    have he := Finset.sum_erase_add (Finset.univ : Finset X) P.pmf (Finset.mem_univ o)
    rw [P.sum_one] at he
    linarith only [he]
  have hTerm (x : X) :
      -(P.pmf x*log2 (r x)) = P.pmf x + (if x=o then 0 else P.pmf x*log2 k) := by
    rw [hlog]
    split_ifs <;> ring
  have hc : (∑ x, -(P.pmf x*log2 (r x))) = 1+(1-P.pmf o)*log2 k := by
    simp only [hTerm,Finset.sum_add_distrib,P.sum_one]
    congr 1
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ o)]
    simp only [if_pos rfl,add_zero]
    rw [Finset.sum_congr rfl (fun x hx => if_neg (Finset.ne_of_mem_erase hx)),
      ← Finset.sum_mul,hSub]
    simp
  have hCross := Finset.sum_le_sum (s := (Finset.univ : Finset X))
    (fun x _ => negPLogP_le_cross (P.nonneg x) (hr x))
  simp only [Finset.sum_add_distrib,← Finset.sum_div,Finset.sum_sub_distrib,hNorm,P.sum_one,
    sub_self,zero_div,add_zero,hc] at hCross
  exact hCross

lemma log2_mono {a b : ℝ} (ha : 0 < a) (h : a ≤ b) : log2 a ≤ log2 b := by
  exact div_le_div_of_nonneg_right (Real.strictMonoOn_log.monotoneOn ha (ha.trans_le h) h)
    (Real.log_nonneg (by norm_num))

private lemma mixture_entropy_bound {F : Cube ι → Bit} {C : Component F}
    (h : 2 ≤ Fintype.card (Members F C)) (hZero : 1/2 ≤ (faceMixture F C).pmf 0) :
    shannonEntropy (faceMixture F C) ≤
      1+log2 ((2:ℝ)^ Fintype.card (Members F C)-1)/2 := by
  have hK : 2 ≤ 2 ^ Fintype.card (Members F C) := by
    calc
      2 ≤ 2^2 := by decide
      _ ≤ _ := Nat.pow_le_pow_right (by decide : 0 < 2) h
  have hc : 2 ≤ Fintype.card (Cube (Members F C)) := by rwa [card_cube]
  have he := entropy_upper_by_zero_mass (faceMixture F C) 0 hc
  rw [card_cube,Nat.cast_pow,Nat.cast_ofNat] at he
  refine he.trans ?_
  have hl : 0 ≤ log2 ((2:ℝ)^ Fintype.card (Members F C)-1) := by
    have hK' : (2:ℝ) ≤ 2 ^ Fintype.card (Members F C) := by exact_mod_cast hK
    have hh := log2_mono (a := 1) (by norm_num) (by linarith only [hK'] :
      (1:ℝ) ≤ 2^Fintype.card (Members F C)-1)
    simpa [log2,Real.log_one] using hh
  nlinarith only [mul_le_mul_of_nonneg_right (show 1-(faceMixture F C).pmf 0 ≤ 1/2 by linarith only [hZero]) hl]

private lemma pair_mixture_entropy {F : Cube ι → Bit} {C : Component F}
    {m : Cube (HighOutsideLow F) → Bit} (hm : density m = 1/2)
    (hoff : ∀ y, m y = 0 → ∃ b : Bit, facePhase F C y = fun _ => b)
    (hon : ∀ y, m y = 1 → ∀ t, weight (facePhase F C y) t = 1/4)
    (hCard : Fintype.card (Members F C) = 2) :
    shannonEntropy (faceMixture F C) = negPLogP (5/8) + 3*negPLogP (1/8) := by
  have hMass (t : Cube (Members F C)) :
      (faceMixture F C).pmf t = if t=0 then 5/8 else 1/8 := by
    unfold faceMixture
    rw [averageDist_pmf]
    have h (y : Cube (HighOutsideLow F)) : (spectrum (facePhase F C y)).pmf t =
        if m y=0 then (if t=0 then 1 else 0) else 1/4 := by
      rcases bit_cases (m y) with he | he
      · obtain ⟨b,hb⟩ := hoff y he
        simp only [spectrum,he,if_true,hb,weight_const]
      · simp [spectrum,he,hon y he]
    simp_rw [h]
    rw [avg_switch m hm]
    split_ifs <;> norm_num
  unfold shannonEntropy
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ 0)]
  have he (t : Cube (Members F C)) (ht : t ∈ (Finset.univ : Finset (Cube (Members F C))).erase 0) :
      negPLogP ((faceMixture F C).pmf t) = negPLogP (1/8) := by
    rw [hMass,if_neg (Finset.ne_of_mem_erase ht)]
  rw [Finset.sum_congr rfl he,Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ 0),
    Finset.card_univ,card_cube,hCard,hMass,if_pos rfl,nsmul_eq_mul]
  norm_num
  ring

set_option maxHeartbeats 1000000 in
theorem switched_component_charge {F : Cube ι → Bit} (hF : DegreeLE 3 F)
    {C : Component F} (hC : NoInternalCubic F C) (hs : 2 ≤ Fintype.card (Members F C)) :
    (1-blend)*shannonEntropy (faceMixture F C) +
        blend*avg (fun y => spectralEntropy (facePhase F C y)) ≤
      (quarterCost-1/200)*Fintype.card (Members F C) := by
  obtain ⟨m,hm,hoff,hpair,htri⟩ := switched_faces hF hC hs
  have hb : 0 ≤ blend := by norm_num [blend]
  have hb' : 0 ≤ 1-blend := by norm_num [blend]
  let s := Fintype.card (Members F C)
  change 2 ≤ s at hs
  by_cases h₂ : s=2
  · have hOn (y : Cube (HighOutsideLow F)) (hy : m y=1) :
        spectralEntropy (facePhase F C y) ≤ 2 := by
      exact (entropy_two_bit_uniform (facePhase F C y) h₂ (hpair y hy h₂)).le
    have h1 := switch_conditional_bound hm hoff hOn
    have h2 := pair_mixture_entropy hm hoff (fun y hy => hpair y hy h₂) h₂
    change _ ≤ (quarterCost-1/200)*s
    rw [h₂,h2]
    exact (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left h1 hb)).trans (by simpa using pair_slack)
  have hMarg := mixture_entropy_bound hs (switched_mixture_zero_mass hm hoff)
  by_cases h₃ : s=3
  · have hCond := switch_conditional_bound hm hoff (fun y _ => htri y h₃)
    change _ ≤ (quarterCost-1/200)*s
    change _ ≤ 1+log2 ((2:ℝ)^s-1)/2 at hMarg
    rw [h₃] at *
    norm_num at hMarg hCond ⊢
    exact (add_le_add (mul_le_mul_of_nonneg_left hMarg hb') (mul_le_mul_of_nonneg_left hCond hb)).trans
      (by simpa only [mul_one] using triangle_slack)
  have hLarge : 4 ≤ s := by omega
  have hCond := switch_conditional_bound hm hoff
    (fun y _ => spectralEntropy_le_card (facePhase F C y))
  have hPow : (0:ℝ) < 2^s-1 := by
    have hn : 1 < 2 ^ s := Nat.one_lt_pow (by omega) (by decide)
    exact sub_pos.mpr (by exact_mod_cast hn)
  have hLog := log2_mono hPow (by linarith : (2:ℝ)^s-1 ≤ 2^s)
  rw [log2_natPow_two] at hLog
  have hMarg' : shannonEntropy (faceMixture F C) ≤ 1+(s:ℝ)/2 :=
    hMarg.trans (by linarith only [hLog])
  change _ ≤ (quarterCost-1/200)*s
  refine (add_le_add (mul_le_mul_of_nonneg_left hMarg' hb')
    (mul_le_mul_of_nonneg_left hCond hb)).trans ?_
  convert large_component_slack hLarge using 1 <;> ring

end InfoTheory.PaperProofs.CubicFeiSharp
