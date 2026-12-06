import InfoTheory.PaperProofs.ShearerGibbsStabilitySupport.LowerCertificate
import InfoTheory.PaperProofs.ShearerGibbsStabilitySupport.Sweep

/-! An explicit strict lower witness on a three-spin cube. -/

open scoped BigOperators
open InfoTheory.Bridge InfoTheory.Known.Operational

namespace InfoTheory.PaperProofs.ShearerGibbsStability

/-- Half the fair cube plus half fair repetition on three spins. -/
noncomputable def threeSpinLaw : ProbDist (BinaryCube 3) where
  pmf x := 1 / 16 + (if x = fun _ => false then 1 / 4 else 0) +
    (if x = fun _ => true then 1 / 4 else 0)
  nonneg x := by split_ifs <;> norm_num
  sum_one := by
    classical
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    norm_num

theorem threeSpinLaw_positive (x : BinaryCube 3) : 0 < threeSpinLaw.pmf x := by
  unfold threeSpinLaw
  dsimp only
  split_ifs <;> norm_num

private theorem cube_amgm (f : Fin 3 → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∏ i, f i) ≤ (∑ i, f i ^ 3) / 3 := by
  rw [Fin.prod_univ_three, Fin.sum_univ_three]
  have h := mul_nonneg (add_nonneg (add_nonneg (hf 0) (hf 1)) (hf 2))
    (show 0 ≤ (f 0 - f 1) ^ 2 + (f 1 - f 2) ^ 2 + (f 2 - f 0) ^ 2 by positivity)
  nlinarith only [h]

private theorem cube_mean (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hn : a ^ 2 + b ^ 2 = 2) :
    (1 / 2) * ((a + b) / 2) ^ 3 + (1 / 4) * a ^ 3 + (1 / 4) * b ^ 3 ≤ 1 := by
  let s := (a + b) / 2
  have hh : 0 ≤ (1 - s) ^ 2 * (s + 2) := by positivity
  have hn' := congrArg (fun y : ℝ => y * (a + b)) hn
  dsimp [s] at hh
  nlinarith only [hh, hn']

theorem threeSpinLaw_atom (q : Fin 3 → ProbDist Bool) :
    mean threeSpinLaw (productAtom q) ≤ 1 := by
  let f := fun (i : Fin 3) b => Real.sqrt (2 * (q i).pmf b)
  have hf (i b) : 0 ≤ f i b := Real.sqrt_nonneg _
  have hn (i) : f i false ^ 2 + f i true ^ 2 = 2 := by
    unfold f
    rw [Real.sq_sqrt (by have := (q i).nonneg false; positivity), Real.sq_sqrt (by have := (q i).nonneg true; positivity)]
    have h := (q i).sum_one
    simp only [Fintype.sum_bool] at h
    linarith
  have hs : mean threeSpinLaw (productAtom q) =
      (1 / 2) * (∏ i, (f i false + f i true) / 2) +
      (1 / 4) * (∏ i, f i false) + (1 / 4) * (∏ i, f i true) := by
    classical
    unfold mean threeSpinLaw
    dsimp only
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    have he (b : Bool) :
        (∑ x : BinaryCube 3, (if x = (fun _ => b) then (1 / 4 : ℝ) else 0) * productAtom q x) =
          (1 / 4) * (∏ i, f i b) := by
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rfl
    rw [he false, he true]
    have hsum : (∑ x : BinaryCube 3, productAtom q x) =
        ∏ i, (f i false + f i true) := by
      change (∑ x : BinaryCube 3, ∏ i, f i (x i)) = _
      rw [← Fintype.prod_sum]
      simp only [Fintype.sum_bool, add_comm]
    rw [hsum]
    simp only [Fin.prod_univ_three]
    ring
  rw [hs]
  have h₁ := cube_amgm (fun i => (f i false + f i true) / 2) (fun i => by have := hf i false; have := hf i true; positivity)
  have h₂ := cube_amgm (fun i => f i false) (fun i => hf i false)
  have h₃ := cube_amgm (fun i => f i true) (fun i => hf i true)
  have hm := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    cube_mean (f i false) (f i true) (hf i false) (hf i true) (hn i))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_one] at hm
  linarith only [h₁, h₂, h₃, hm]

private def threeCoordinates : BinaryCube 3 ≃ Bool × Bool × Bool where
  toFun x := (x 0, x 1, x 2)
  invFun z := Fin.cons z.1 (Fin.cons z.2.1 (Fin.cons z.2.2 (fun j => Fin.elim0 j)))
  left_inv x := by
    funext i
    fin_cases i <;> rfl
  right_inv _ := rfl

private theorem negLog_ratio (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    negPLogP (a / b) = -(a / b) * (log2 a - log2 b) := by
  unfold negPLogP log2
  rw [ite_eq_right (div_pos ha hb).not_ge, Real.log_div ha.ne' hb.ne', sub_div]

theorem threeSpinLaw_entropy :
    shannonEntropy threeSpinLaw = 4 - (5 / 8) * log2 5 := by
  rw [← shannonEntropy_map_equiv threeCoordinates]
  unfold shannonEntropy
  simp only [map_equiv_pmf, Fintype.sum_prod_type, Fintype.sum_bool]
  have hm (a b c : Bool) : threeSpinLaw.pmf (threeCoordinates.symm (a, b, c)) =
      if a = b ∧ b = c then 5 / 16 else 1 / 16 := by
    have he (z : Bool) : threeCoordinates (fun _ => z) = (z, z, z) := rfl
    simp only [threeSpinLaw, Equiv.symm_apply_eq, he]
    cases a <;> cases b <;> cases c <;> norm_num
  simp only [hm, Bool.true_eq_false, Bool.false_eq_true, and_self, false_and, and_false, ite_true, ite_false]
  have h16 : log2 16 = 4 := by
    unfold log2
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]
    field_simp [ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
    norm_num
  rw [negLog_ratio 5 16 (by norm_num) (by norm_num), negLog_ratio 1 16 (by norm_num) (by norm_num), h16]
  simp [log2]
  ring

private theorem putSite_const_iff (i : Fin 3) (c : Complement (fun _ : Fin 3 => Bool) i)
    (a b : Bool) : putSite i c a = (fun _ => b) ↔ a = b ∧ c = (fun _ => b) := by
  let e := Equiv.piSplitAt i (fun _ => Bool)
  change e.symm (a, c) = _ ↔ _
  rw [e.symm_apply_eq]
  change (a, c) = (b, fun _ => b) ↔ _
  simp only [Prod.mk.injEq]

private theorem dropSite_threeSpinLaw_pmf (i : Fin 3) (c : Complement (fun _ : Fin 3 => Bool) i) :
    (threeSpinLaw.map (dropSite i)).pmf c = 1 / 8 +
      (if c = fun _ => false then 1 / 4 else 0) + (if c = fun _ => true then 1 / 4 else 0) := by
  classical
  have hw := congrArg (fun f : Bool → ℝ => ∑ a, f a)
    (funext (siteChannel_weighted threeSpinLaw i c))
  simp only [← Finset.mul_sum, DMC.sum_one, mul_one] at hw
  rw [hw]
  unfold threeSpinLaw
  dsimp only
  simp [putSite_const_iff]
  ring

private def complementCoordinates (i : Fin 3) : Complement (fun _ : Fin 3 => Bool) i ≃ Bool × Bool :=
  (Equiv.piCongrLeft (fun _ : {j : Fin 3 // j ≠ i} => Bool) (finSuccAboveEquiv i)).symm.trans
    (finTwoArrowEquiv Bool)

theorem threeSpinLaw_complement_entropy (i : Fin 3) :
    shannonEntropy (threeSpinLaw.map (dropSite i)) = 3 - (3 / 4) * log2 3 := by
  rw [← shannonEntropy_map_equiv (complementCoordinates i)]
  unfold shannonEntropy
  simp only [map_equiv_pmf, dropSite_threeSpinLaw_pmf, Fintype.sum_prod_type, Fintype.sum_bool]
  have hc (b : Bool) : complementCoordinates i (fun _ => b) = (b, b) := rfl
  simp only [Equiv.symm_apply_eq, hc, Prod.mk.injEq, Bool.true_eq_false, Bool.false_eq_true, and_self,
    false_and, and_false, ite_true, ite_false, add_zero]
  norm_num
  have h8 : log2 8 = 3 := by
    unfold log2
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
    field_simp [ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
    norm_num
  rw [negLog_ratio 3 8 (by norm_num) (by norm_num), negLog_ratio 1 8 (by norm_num) (by norm_num), h8]
  simp [log2]
  ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- The entropy lower bound from the atom certificate exceeds four thirds of
the dual total correlation on this finite law. -/
theorem threeSpinLaw_strict :
    (4 / 3) * shearerDeficit threeSpinLaw < 3 - shannonEntropy threeSpinLaw := by
  have hs (i : Fin 3) : siteEntropy threeSpinLaw i =
      shannonEntropy threeSpinLaw - shannonEntropy (threeSpinLaw.map (dropSite i)) := by
    unfold siteEntropy condEntropy
    have hh := shannonEntropy_map_equiv (Equiv.piSplitAt i (fun _ => Bool)) threeSpinLaw
    rw [← map_snd_eq_snd, map_comp_eq]
    exact congrArg₂ (· - ·) hh rfl
  unfold shearerDeficit
  simp_rw [hs, threeSpinLaw_entropy, threeSpinLaw_complement_entropy]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr : (2 : ℝ) ^ (56 : ℕ) * 5 ^ (25 : ℕ) < 3 ^ (72 : ℕ) := by norm_num1
  have hi := Real.log_lt_log (show 0 < (2 : ℝ) ^ (56 : ℕ) * 5 ^ (25 : ℕ) by positivity) hr
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hi
  norm_num at hi
  unfold log2
  apply (mul_lt_mul_iff_right₀ hlog).mp
  field_simp
  linarith only [hi]

end InfoTheory.PaperProofs.ShearerGibbsStability
