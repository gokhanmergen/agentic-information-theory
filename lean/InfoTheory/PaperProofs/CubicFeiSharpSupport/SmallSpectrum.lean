import InfoTheory.PaperProofs.CubicFeiSharpSupport.BlockFactor

open InfoTheory
open scoped BigOperators

namespace InfoTheory.PaperProofs.CubicFeiSharp

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma weight_const (b : Bit) (t : Cube ι) :
    weight (fun _ => b) t = if t=0 then 1 else 0 := by
  rw [weight,walsh_const]
  split_ifs <;> simp [sign_sq]

lemma spectralEntropy_const (b : Bit) : spectralEntropy (fun (_ : Cube ι) => b) = 0 := by
  change (∑ t : Cube ι, negPLogP (weight (fun _ => b) t)) = 0
  simp only [weight_const]
  refine Finset.sum_eq_zero (fun t _ => ?_)
  split_ifs <;> simp [negPLogP_one,negPLogP_zero]

private def sumSigns (F : Cube ι → Bit) (t : Cube ι) : ℤ :=
  ∑ x, if F x + dot t x = 0 then 1 else -1

private lemma walsh_int (F : Cube ι → Bit) (t : Cube ι) :
    walsh F t = (sumSigns F t : ℝ) / Fintype.card (Cube ι) := by
  unfold walsh avg sumSigns sign
  push_cast
  rfl

def cubeCongr (e : ι ≃ κ) : Cube ι ≃ Cube κ := e.arrowCongr (Equiv.refl Bit)

lemma dot_cubeCongr (e : ι ≃ κ) (x t : Cube ι) :
    dot (cubeCongr e t) (cubeCongr e x) = dot t x :=
  e.symm.sum_comp (fun i => t i * x i)

lemma weight_cubeCongr (e : ι ≃ κ) (F : Cube κ → Bit) (t : Cube ι) :
    weight (F ∘ cubeCongr e) t = weight F (cubeCongr e t) := by
  apply congrArg (fun r : ℝ => r^2)
  unfold walsh
  have he := avg_equiv (cubeCongr e) (fun x => sign (F x + dot (cubeCongr e t) x))
  change avg (fun x => sign (F (cubeCongr e x) + dot (cubeCongr e t) (cubeCongr e x))) = _ at he
  simp only [dot_cubeCongr] at he
  exact he

lemma spectralEntropy_cubeCongr (e : ι ≃ κ) (F : Cube κ → Bit) :
    spectralEntropy (F ∘ cubeCongr e) = spectralEntropy F := by
  change (∑ t, negPLogP (weight (F ∘ cubeCongr e) t)) = ∑ t, negPLogP (weight F t)
  simp_rw [weight_cubeCongr]
  exact (cubeCongr e).sum_comp (fun t => negPLogP (weight F t))

lemma flip_cubeCongr (e : ι ≃ κ) (x : Cube ι) (i : ι) :
    cubeCongr e (flip x i) = flip (cubeCongr e x) (e i) := by
  funext k
  change flip x i (e.symm k) = flip (cubeCongr e x) (e i) k
  by_cases hk : k = e i
  · subst k
    simp [cubeCongr,Equiv.arrowCongr,flip_apply_self]
  · have hn : e.symm k ≠ i := fun h => hk (by simpa using congrArg e h)
    rw [flip_apply_of_ne _ hn,flip_apply_of_ne _ hk]
    rfl

lemma derivative_cubeCongr (e : ι ≃ κ) (F : Cube κ → Bit) (i : ι) :
    derivative (F ∘ cubeCongr e) i = derivative F (e i) ∘ cubeCongr e := by
  funext x
  change F (cubeCongr e (flip x i)) + F (cubeCongr e x) =
    F (flip (cubeCongr e x) (e i)) + F (cubeCongr e x)
  rw [flip_cubeCongr]

private theorem one_bit_numerator :
    ∀ (F : Cube (Fin 1) → Bit) (t : Cube (Fin 1)),
      sumSigns F t = 0 ∨ sumSigns F t = 2 ∨ sumSigns F t = -2 := by decide

private lemma sum_cube_succ {A : Type*} [AddCommMonoid A] {n : ℕ} (f : Cube (Fin (n+1)) → A) :
    (∑ x, f x) = ∑ a : Bit, ∑ x : Cube (Fin n), f (Fin.cons a x) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bit)).sum_comp f,Fintype.sum_prod_type]
  rfl

private lemma sum_bit {A : Type*} [AddCommMonoid A] (f : Bit → A) :
    (∑ b, f b) = f 0+f 1 := by
  have h : (Finset.univ : Finset Bit) = {0,1} := by decide
  rw [h,Finset.sum_insert (by decide),Finset.sum_singleton]

private lemma sum_cube_zero {A : Type*} [AddCommMonoid A] (f : Cube (Fin 0) → A) :
    (∑ x, f x) = f 0 := by
  exact (Fintype.sum_unique f).trans (congrArg f (Subsingleton.elim _ _))

private lemma cube_two_vector (a b : Bit) :
    Fin.cons a (Fin.cons b (0 : Cube (Fin 0))) =
      a • bitUnit (0 : Fin 2) + b • bitUnit (1 : Fin 2) := by
  funext i
  fin_cases i <;> simp [bitUnit]

private lemma cube_three_vector (a b c : Bit) :
    Fin.cons a (Fin.cons b (Fin.cons c (0 : Cube (Fin 0)))) =
      a • bitUnit (0 : Fin 3) + b • bitUnit (1 : Fin 3) + c • bitUnit (2 : Fin 3) := by
  funext i
  fin_cases i <;> simp [bitUnit]

private lemma parity_two (F : Cube (Fin 2) → Bit) :
    (∑ x, F x) = mixed F 0 1 0 := by
  simp only [sum_cube_succ,sum_cube_zero,sum_bit,cube_two_vector,zero_smul,one_smul,
    zero_add,add_zero,mixed,derivative,flip]
  ac_rfl

private lemma parity_three (F : Cube (Fin 3) → Bit) :
    (∑ x, F x) = third F 0 1 2 0 := by
  simp only [sum_cube_succ,sum_cube_zero,sum_bit,cube_three_vector,zero_smul,one_smul,
    zero_add,add_zero,third,mixed,derivative,flip]
  simp only [show bitUnit (2 : Fin 3) + bitUnit 1 = bitUnit 1 + bitUnit 2 from add_comm _ _]
  ac_rfl

private lemma derivative_dot (t : Cube ι) (i : ι) :
    derivative (dot t) i = fun _ => t i := by
  funext x
  simp only [derivative,flip,dot_add_right,dot_bitUnit]
  rw [add_comm (dot t x) (t i),add_assoc,bit_add_self,add_zero]

private lemma bit_count {X : Type*} [Fintype X] (G : X → Bit) :
    ∃ n : ℕ, n ≤ Fintype.card X ∧ (n : Bit) = ∑ x, G x ∧
      (∑ x, if G x=0 then (1:ℤ) else -1) = (Fintype.card X : ℤ)-2*(n : ℤ) := by
  let f (x : X) : ℕ := if G x=0 then 0 else 1
  have hf (x : X) : f x ≤ 1 := by unfold f; split_ifs <;> omega
  have hfs (x : X) : (f x : Bit) = G x := by
    rcases bit_cases (G x) with h | h <;> simp [f,h]
  have hfi (x : X) : (if G x=0 then (1:ℤ) else -1) = 1-2*(f x : ℤ) := by
    by_cases h : G x=0 <;> simp [f,h] <;> decide
  refine ⟨∑ x, f x, (Finset.sum_le_sum fun x _ => hf x).trans_eq (by simp),
    by push_cast; simp_rw [hfs],?_⟩
  simp only [hfi,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  push_cast
  ring

private theorem two_bit_numerator (F : Cube (Fin 2) → Bit) (h : mixed F 0 1 0 = 1)
    (t : Cube (Fin 2)) : sumSigns F t = 2 ∨ sumSigns F t = -2 := by
  let G : Cube (Fin 2) → Bit := fun x => F x+dot t x
  obtain ⟨n,hn,hp,he⟩ := bit_count G
  have hCard : Fintype.card (Cube (Fin 2)) = 4 := by norm_num [card_cube]
  have hz : (n : Bit) = 1 := by
    rw [hp,parity_two]
    change derivative (derivative G 0) 1 0 = _
    dsimp only [G]
    rw [derivative_add,derivative_dot]
    change derivative (fun x => derivative F 0 x + (fun _ : Cube (Fin 2) => t 0) x) 1 0 = _
    have he : derivative (fun _ : Cube (Fin 2) => t 0) 1 = 0 :=
      (derivative_zero_iff_invariant _ _).mpr (fun _ => rfl)
    rw [derivative_add,he,add_zero]
    exact h
  have hMod := (ZMod.natCast_eq_natCast_iff' n 1 2).mp hz
  change sumSigns F t = _ at he
  rw [hCard] at hn he
  omega

private theorem three_bit_numerator (F : Cube (Fin 3) → Bit) (h : third F 0 1 2 0 = 0)
    (t : Cube (Fin 3)) : sumSigns F t = 0 ∨ 4 ≤ |sumSigns F t| := by
  let G : Cube (Fin 3) → Bit := fun x => F x+dot t x
  obtain ⟨n,hn,hp,he⟩ := bit_count G
  have hCard : Fintype.card (Cube (Fin 3)) = 8 := by norm_num [card_cube]
  have hz : (n : Bit) = 0 := by
    rw [hp,parity_three]
    have hD : derivative (derivative G 0) 1 = derivative (derivative F 0) 1 := by
      dsimp only [G]
      rw [derivative_add,derivative_dot]
      change derivative (fun x => derivative F 0 x + (fun _ : Cube (Fin 3) => t 0) x) 1 = _
      rw [derivative_add]
      have he : derivative (fun _ : Cube (Fin 3) => t 0) 1 = 0 :=
        (derivative_zero_iff_invariant _ _).mpr (fun _ => rfl)
      rw [he,add_zero]
    change derivative (derivative (derivative G 0) 1) 2 0 = _
    rwa [hD]
  have hMod := (ZMod.natCast_eq_natCast_iff' n 0 2).mp hz
  change sumSigns F t = _ at he
  rw [hCard] at hn he
  rw [le_abs]
  omega

lemma one_bit_entropy (F : Cube ι → Bit) (h : Fintype.card ι = 1) :
    spectralEntropy F = 0 := by
  let e := Fintype.equivFinOfCardEq h
  rw [show F = (F ∘ cubeCongr e.symm) ∘ cubeCongr e from by
    funext x; congr 1; funext i; exact congrArg x (e.symm_apply_apply i).symm]
  rw [spectralEntropy_cubeCongr]
  let G : Cube (Fin 1) → Bit := F ∘ cubeCongr e.symm
  change (∑ t : Cube (Fin 1), negPLogP (weight G t)) = 0
  apply Finset.sum_eq_zero
  intro t _
  rcases one_bit_numerator G t with he | he | he <;>
    norm_num [weight,walsh_int,he,card_cube,negPLogP_one,negPLogP_zero]

lemma two_bit_weight (F : Cube ι → Bit) (h : Fintype.card ι = 2)
    (hPair : ∀ i j : ι, i ≠ j → mixed F i j 0 = 1) (t : Cube ι) :
    weight F t = 1/4 := by
  let e := Fintype.equivFinOfCardEq h
  let G : Cube (Fin 2) → Bit := F ∘ cubeCongr e.symm
  have he : F = G ∘ cubeCongr e := by
    funext x
    congr 1
    funext i
    exact congrArg x (e.symm_apply_apply i).symm
  have hG : mixed G 0 1 0 = 1 := by
    change derivative (derivative G 0) 1 0 = _
    simp only [G,derivative_cubeCongr,Function.comp_apply]
    have hz : cubeCongr e.symm 0 = 0 := rfl
    rw [hz]
    exact hPair _ _ (e.symm.injective.ne (by decide))
  rw [he,weight_cubeCongr]
  rcases two_bit_numerator G hG (cubeCongr e t) with hs | hs <;>
    norm_num [weight,walsh_int,hs,card_cube]

lemma entropy_two_bit_uniform (F : Cube ι → Bit) (h : Fintype.card ι = 2)
    (hWeight : ∀ t, weight F t = 1/4) :
    spectralEntropy F = 2 := by
  change (∑ t : Cube ι, negPLogP (weight F t)) = _
  simp_rw [hWeight,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,card_cube,h]
  have he : log2 (1/4) = -2 := by
    rw [log2_div one_ne_zero (by norm_num),show (4:ℝ) = 2^2 by norm_num,log2_natPow_two]
    simp [log2]
  norm_num [negPLogP_of_pos (by norm_num : (0:ℝ)<1/4),he]

lemma three_bit_entropy_le (F : Cube ι → Bit) (h : Fintype.card ι = 3)
    (hTriple : ∀ i j k : ι, i ≠ j → i ≠ k → j ≠ k → third F i j k 0 = 0) :
    spectralEntropy F ≤ 2 := by
  let e := Fintype.equivFinOfCardEq h
  let G : Cube (Fin 3) → Bit := F ∘ cubeCongr e.symm
  have he : F = G ∘ cubeCongr e := by
    funext x
    congr 1
    funext i
    exact congrArg x (e.symm_apply_apply i).symm
  have hG : third G 0 1 2 0 = 0 := by
    change derivative (derivative (derivative G 0) 1) 2 0 = _
    simp only [G,derivative_cubeCongr,Function.comp_apply]
    have hz : cubeCongr e.symm 0 = 0 := rfl
    rw [hz]
    exact hTriple _ _ _ (e.symm.injective.ne (by decide))
      (e.symm.injective.ne (by decide)) (e.symm.injective.ne (by decide))
  rw [he,spectralEntropy_cubeCongr]
  have hLower (t : Cube (Fin 3)) : weight G t = 0 ∨ 1/4 ≤ weight G t := by
    rcases three_bit_numerator G hG t with hz | ht
    · left
      simp [weight,walsh_int,hz]
    · right
      have hu : (4 : ℝ) ≤ |(sumSigns G t : ℝ)| := by exact_mod_cast ht
      have hv := mul_le_mul hu hu (by norm_num : (0 : ℝ) ≤ 4) (abs_nonneg _)
      rw [← sq,← sq,sq_abs] at hv
      norm_num [weight,walsh_int,card_cube,div_pow] at ⊢
      linarith only [hv]
  have hTerm (t : Cube (Fin 3)) : negPLogP (weight G t) ≤ 2 * weight G t := by
    rcases hLower t with hz | ht
    · simp [hz,negPLogP_zero]
    · have hp : 0 < weight G t := by linarith only [ht]
      rw [negPLogP_of_pos hp]
      have hl := Real.strictMonoOn_log.monotoneOn (show (1/4:ℝ) ∈ Set.Ioi 0 by norm_num) hp ht
      change Real.log (1/4) ≤ Real.log (weight G t) at hl
      have hLog : -(2:ℝ) ≤ log2 (weight G t) := by
        unfold log2
        have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
        rw [le_div_iff₀ h₂]
        rw [Real.log_div (by norm_num) (by norm_num),
          show (4:ℝ) = 2^2 by norm_num,Real.log_pow,Real.log_one] at hl
        norm_num at hl
        linarith only [hl]
      nlinarith only [mul_le_mul_of_nonneg_left hLog hp.le]
  change (∑ t, negPLogP (weight G t)) ≤ _
  calc
    _ ≤ ∑ t, 2 * weight G t := Finset.sum_le_sum fun t _ => hTerm t
    _ = 2 := by rw [← Finset.mul_sum,sum_weight,mul_one]

end InfoTheory.PaperProofs.CubicFeiSharp
