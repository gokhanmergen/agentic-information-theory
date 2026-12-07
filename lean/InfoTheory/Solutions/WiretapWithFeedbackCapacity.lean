import InfoTheory.Solutions.WiretapWithFeedbackCapacitySupport.BlockConverse
import InfoTheory.Known.Certificates.WiretapWithFeedbackCapacity

/-!
# Independent equal-erasure wiretap channel with secure output feedback

For the 16-symbol channel with independent fair erasures, the operational secrecy
capacity is at most (191/96) bits per use, and the Ahlswede–Cai bound is at least two.
The upper bound is Lemma 2, equation (5.1), of Ahlswede and Cai's 2006 LNCS
chapter (vol. 4123, pp. 258–275). The strict gap follows the erasure and Marton-coupling
argument in the December 5, 2026 attempt by gemini-4-neon.
-/

open scoped BigOperators

set_option maxRecDepth 2000
set_option maxHeartbeats 800000

namespace InfoTheory.Solutions.WiretapWithFeedbackCapacity

open Bridge Known.Operational WiretapWithFeedbackCapacitySupport
open InfoTheory.Problems.WiretapWithFeedbackCapacity
open InfoTheory.Known.Certificates.WiretapWithFeedbackCapacity (ahlswedeCai_bddAbove)
open InfoTheory.Known.Certificates.MacWithFeedback (natMax_one_floor_ge natMax_one_pos)

private theorem log2_rpow_two (x : ℝ) : log2 ((2 : ℝ) ^ x) = x := by
  rw [log2, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  exact mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne'

private theorem log2_mono {a b : ℝ} (ha : 0 < a) (h : a ≤ b) : log2 a ≤ log2 b :=
  div_le_div_of_nonneg_right (Real.log_le_log ha h) (Real.log_pos one_lt_two).le

private theorem log2_msg_bounds (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    let m := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * r)))
    (n : ℝ) * r - 1 ≤ log2 (m : ℝ) ∧ log2 (m : ℝ) ≤ (n : ℝ) * r := by
  dsimp only
  let t : ℝ := (2 : ℝ) ^ ((n : ℝ) * r)
  let m := Nat.max 1 (Nat.floor t)
  have ht : 0 < t := Real.rpow_pos_of_pos (by norm_num) _
  have ht1 : 1 ≤ t := Real.one_le_rpow (by norm_num) (by positivity)
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast le_max_left 1 (Nat.floor t)
  have hle : (m : ℝ) ≤ t := by
    rw [Nat.cast_max, max_le_iff]
    exact ⟨ht1, Nat.floor_le ht.le⟩
  have hfloor : t / 2 ≤ (m : ℝ) := natMax_one_floor_ge n hr
  have hlow := log2_mono ht (show t ≤ 2 * (m : ℝ) by linarith)
  rw [log2_mul_pos (by norm_num) (by linarith)] at hlow
  have htlog := log2_rpow_two ((n : ℝ) * r)
  have hup := log2_mono (show (0 : ℝ) < m by linarith) hle
  change log2 t = _ at htlog
  change log2 t ≤ _ at hlow
  rw [htlog] at hlow hup
  have htwo : log2 2 = 1 := by simp [log2, (Real.log_pos one_lt_two).ne']
  rw [htwo] at hlow
  exact ⟨by linarith, hup⟩

private theorem estError_map {M Y Z : Type*} [Fintype M] [Fintype Y] [Fintype Z]
    (Q : ProbDist (M × Y × Z)) (dec : Y → M) [DecidableEq M] :
    estErrorProb (Q.map (fun t => (t.1,t.2.1))) dec =
      ∑ t, if dec t.2.1 ≠ t.1 then Q.pmf t else 0 := by
  classical
  rw [estErrorProb]
  calc
    _ = ∑ t : M × Y, (Q.map (fun t => (t.1,t.2.1))).pmf t *
        (if dec t.2 ≠ t.1 then 1 else 0) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs <;> simp
    _ = _ := by
      rw [sum_map]
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs <;> simp

theorem rate_le (r : ℝ) (hr : IsWiretapFeedbackAchievable equalErasure r) :
    r ≤ (191 / 96 : ℝ) := by
  classical
  by_contra! h
  let δ := r - (191 / 96 : ℝ)
  have hδ : 0 < δ := sub_pos.mpr h
  let ε := δ / (2 * (r + 1))
  have hε : 0 < ε := div_pos hδ (by linarith [hr.1])
  have hεδ : ε * (r + 1) = δ / 2 := by
    have hne : r + 1 ≠ 0 := by linarith [hr.1]
    dsimp [ε]
    field_simp
  obtain ⟨N, hN⟩ := hr.2 ε hε
  obtain ⟨k : ℕ, hk⟩ := exists_nat_gt (4 / δ)
  let n := max N (k+1)
  have hn : 0 < n := lt_of_lt_of_le (Nat.zero_lt_succ k) (le_max_right _ _)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk' : (k : ℝ) ≤ n := by
    exact_mod_cast (Nat.le_succ k).trans (le_max_right N (k + 1))
  have hbig : 4 < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp (hk.trans_le hk')
  let m := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * r)))
  have : Nonempty (Fin m) := ⟨⟨0, natMax_one_pos _⟩⟩
  obtain ⟨kR, Pr, enc, Qdec, Q, hQ, he, hs⟩ := hN n (le_max_left _ _)
  let U : ProbDist (Fin m) := ProbDist.uniform
  let S := source (n := n) U Pr
  let B := Q.map (fun t => (t.1,t.2.1))
  let E := Q.map (fun t => (t.1,t.2.2))
  have hQlaw (m' : Fin m) (y z : Fin n → Output) :
      Q.pmf (m', y, z) = U.pmf m' * ∑ seed : Fin kR, Pr.pmf seed *
        ∏ i : Fin n, equalErasure.trans (enc i m' seed (history i y)) (y i, z i) := by
    refine (hQ m' y z).trans ?_
    have hmass : U.pmf m' = (1 : ℝ) / (m : ℝ) := by
      change (1 : ℝ) / (Fintype.card (Fin m) : ℝ) = _
      rw [Fintype.card_fin]
    rw [hmass]
    congr 1
  have hsample : Q = S.map (fun t => (message t,bob enc t,eve enc t)) := by
    apply Known.Operational.probDist_eq_of_pmf
    rintro ⟨m',y,z⟩
    rw [source_joint]
    exact hQlaw m' y z
  have hB : mutualInfo B = I S message (bob enc) := by
    rw [show B = Q.map (fun t => (t.1,t.2.1)) from rfl, hsample, map_comp_eq]; rfl
  have hE : mutualInfo E = I S message (eve enc) := by
    rw [show E = Q.map (fun t => (t.1,t.2.2)) from rfl, hsample, map_comp_eq]; rfl
  have hblock := block_converse hn U Pr enc
  dsimp only at hblock
  rw [← hB, ← hE] at hblock
  have hmi : mutualInfo B ≤ (191 / 96 : ℝ) * n + (2 / 3 : ℝ) * ((n : ℝ) * ε) := by
    change mutualInfo E ≤ _ at hs
    linarith
  have hmsg : B.fst = U := by
    change (Q.map (fun t => (t.1,t.2.1))).fst = U
    rw [fst_map_pair, map_fst_eq_fst]
    exact frozen_message_marginal U Pr enc Q hQlaw
  have hBerr : estErrorProb B Qdec ≤ ε := by
    change estErrorProb (Q.map (fun t => (t.1,t.2.1))) Qdec ≤ ε
    rw [estError_map]
    exact he
  have hfa := fano_inequality_card B Qdec
  have hbin := Known.binaryEntropy_le_one (estErrorProb_nonneg B Qdec) (estErrorProb_le_one B Qdec)
  have hlog := log2_msg_bounds n hr.1
  dsimp only at hlog
  change (n : ℝ) * r - 1 ≤ log2 (m : ℝ) ∧ log2 (m : ℝ) ≤ (n : ℝ) * r at hlog
  have hcond : condEntropy B ≤ 1 + ε * ((n : ℝ) * r) := by
    rw [Fintype.card_fin] at hfa
    have hnonneg : 0 ≤ log2 (m : ℝ) := by
      apply div_nonneg (Real.log_nonneg _) (Real.log_pos one_lt_two).le
      exact_mod_cast le_max_left 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * r)))
    have hp := mul_le_mul_of_nonneg_right hBerr hnonneg
    have hp' := mul_le_mul_of_nonneg_left hlog.2 hε.le
    linarith
  have hlink : mutualInfo B + condEntropy B = log2 (m : ℝ) := by
    simp only [mutualInfo, condEntropy]
    rw [hmsg]
    change shannonEntropy (ProbDist.uniform : ProbDist (Fin m)) + _ - _ + (_ - _) = _
    rw [Known.shannonEntropy_uniform, Fintype.card_fin]
    ring
  have hest : (n : ℝ) * δ ≤ 2 + (n : ℝ) * (ε * (r + 1)) := by
    have hnon := mul_nonneg hn'.le hε.le
    dsimp [δ]
    nlinarith only [hlog.1, hlink, hcond, hmi, hnon]
  rw [hεδ] at hest
  nlinarith only [hest, hbig]

theorem capacity_le : wiretapFeedbackCapacity equalErasure ≤ (191 / 96 : ℝ) :=
  Real.sSup_le (fun r hr => rate_le r hr) (by norm_num)

private theorem ac_value :
    2 ≤ ahlswedeCaiBound equalErasure := by
  classical
  let U : ProbDist Symbol := ProbDist.uniform
  let F := U.prod (fair.prod fair)
  let X (t : Symbol × Bool × Bool) := t.1
  let Y (t : Symbol × Bool × Bool) := erase t.1 t.2.1
  let Z (t : Symbol × Bool × Bool) := erase t.1 t.2.2
  have hJ : equalErasure.joint U = F.map (fun t => (X t,Y t,Z t)) := by
    have he := map_extend U (fun _ => fair.prod fair) id (fun x b => (erase x b.1,erase x b.2))
      (fun x => (fair.prod fair).map (fun b => (erase x b.1,erase x b.2))) (fun _ => rfl)
    rw [map_id'] at he
    exact he.symm
  have hX : H F X = 4 := by
    rw [H, show X = Prod.fst from rfl, map_fst_eq_fst, prod_fst']
    exact Known.shannonEntropy_uniform.trans log2_symbol
  have hnoise {C : Type} [Fintype C] (c : Symbol → C) :
      F.map (fun t => (((c (X t)),X t),t.2)) =
      (F.map (fun t => (c (X t),X t))).prod (fair.prod fair) := by
    change (U.prod (fair.prod fair)).map (fun t => ((c t.1,t.1), id t.2)) = _
    rw [map_prod' U (fair.prod fair) (fun x => (c x,x)) id, map_id']
    congr 1
    change U.map (fun x => (c x,x)) = F.map ((fun x => (c x,x)) ∘ Prod.fst)
    rw [← map_comp_eq, map_fst_eq_fst]
    congr 1
    exact (prod_fst' U (fair.prod fair)).symm
  have hfresh {C : Type} [Fintype C] (c : Symbol → C) (side : Bool × Bool → Bool)
      (hf : (fair.prod fair).map side = fair) :
      F.map (fun t => ((c (X t),X t),side t.2)) =
        (F.map (fun t => (c (X t),X t))).prod fair := by
    have he := congrArg (ProbDist.map (fun t : (C × Symbol) × Bool × Bool => (id t.1,side t.2)))
      (hnoise c)
    rw [map_comp_eq, map_prod', map_id', hf] at he
    exact he
  have hb := hfresh (fun _ => ()) Prod.fst (by rw [map_fst_eq_fst, prod_fst'])
  have he := hfresh (fun _ => ()) Prod.snd (by rw [map_snd_eq_snd, prod_snd'])
  have hy : H F Y = 3 := by
    rw [← Hc_const_right F Y (), Hc_erase F X (fun _ => ()) (fun t => t.2.1) hb,
      Hc_const_right, hX]
    norm_num
  have hz : H F Z = 3 := by
    rw [← Hc_const_right F Z (), Hc_erase F X (fun _ => ()) (fun t => t.2.2) he,
      Hc_const_right, hX]
    norm_num
  have hyz : H F (fun t => (Y t,Z t)) = 5 := by
    have hh := Hc_erase_pair F X (fun _ => ()) Prod.snd (hnoise (fun _ => ()))
    change Hc F (fun t => (Y t,Z t)) (fun _ => ()) = _ at hh
    rw [Hc_const_right, Hc_const_right, hX] at hh
    linarith
  have hXX : Hc F X X = 0 := by
    rw [Hc_eq, H_eq_of_fun F (fun t => (X t,X t)) X (fun x => (x,x)) Prod.snd
      (fun _ _ => rfl) (fun _ _ => rfl), sub_self]
  have hyX : Hc F Y X = 1 := by
    rw [Hc_erase F X X (fun t => t.2.1)
      (hfresh id Prod.fst (by rw [map_fst_eq_fst, prod_fst'])), hXX]
    norm_num
  have hMI : I F X Y = 2 := by rw [I_symm, I_eq, hy, hyX]; norm_num
  have hCE : Hc F Y Z = 2 := by rw [Hc_eq, hyz, hz]; norm_num
  unfold ahlswedeCaiBound
  apply le_csSup (ahlswedeCai_bddAbove equalErasure)
  refine ⟨U, ?_⟩
  rw [hJ, map_comp_eq, map_comp_eq]
  change 2 = min (I F X Y) (Hc F Y Z)
  rw [hMI, hCE, min_self]

/-- A 16-symbol independent equal-erasure channel disproves universal tightness. -/
theorem disproof : ¬ InfoTheory.Problems.WiretapWithFeedbackCapacity.Statement := by
  intro h
  have he := h 16 17 17 equalErasure (by decide) (by decide) (by decide)
  linarith [capacity_le, ac_value]

end InfoTheory.Solutions.WiretapWithFeedbackCapacity
