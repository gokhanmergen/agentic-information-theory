import InfoTheory.Solutions.WiretapWithFeedbackCapacitySupport.Erasure
import InfoTheory.Solutions.WiretapWithFeedbackCapacitySupport.MaskCoupling
import InfoTheory.Known.MarkovSource
import Mathlib.Analysis.Complex.ExponentialBounds

open scoped BigOperators

namespace InfoTheory.Solutions.WiretapWithFeedbackCapacitySupport

open Bridge Known.Operational
open Known.MarkovSource (binaryEntropy_le_of_le sum_binaryEntropy_le)

variable {n : ℕ}

abbrev Word (n : ℕ) := Fin n → Symbol

theorem H_masked (P : ProbDist (Word n × Mask n)) (hp : P.snd = fairMask n) :
    H P (fun s => eraseBlock s.1 s.2) =
      n + Hc P (fun s => eraseBlock s.1 s.2) Prod.snd := by
  have h : H P (fun s => (eraseBlock s.1 s.2, s.2)) = H P (fun s => eraseBlock s.1 s.2) :=
    H_eq_of_fun P _ _ (fun y => (y, flags y)) Prod.fst
      (fun s _ => by rw [flags_eraseBlock]) (fun _ _ => rfl)
  rw [Hc_eq, h]
  have hh : H P Prod.snd = n := by rw [H, map_snd_eq_snd, hp, fairMask_entropy]
  rw [hh]
  ring

/-- Independent half-erasure observations retain at least half the entropy of a word. -/
theorem independent_mask_shearer (P : ProbDist (Word n)) :
    shannonEntropy P / 2 ≤
      Hc (P.prod (fairMask n)) (fun s => eraseBlock s.1 s.2) Prod.snd := by
  classical
  let retained (b : Mask n) := Finset.univ.filter (fun i => b i = false)
  have hc (i : Fin n) : (1 / 2 : ℝ) ≤ ∑ b : Mask n,
      if i ∈ retained b then (fairMask n).pmf b else 0 := by
    have h := congrArg (fun Q : ProbDist Bool => Q.pmf false) (fairMask_coord i)
    simp only [ProbDist.map, fair_pmf] at h
    apply h.ge.trans_eq
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : b i = false <;> simp [retained, hb]
  have hs := shearer_inequality_weighted P retained (fairMask n).pmf (fairMask n).nonneg
    (1 / 2) hc
  have hp : Hc (P.prod (fairMask n)) (fun s => eraseBlock s.1 s.2) Prod.snd =
      ∑ b : Mask n, (fairMask n).pmf b * H P (fun x => eraseBlock x b) := by
    have he := map_extend (fairMask n) (fun _ => P) id (fun b x => eraseBlock x b)
      (fun b => P.map (fun x => eraseBlock x b)) (fun _ => rfl)
    rw [map_id'] at he
    have hh := condEntropy_extend (fairMask n) (fun b => P.map (fun x => eraseBlock x b))
    rw [← he, map_comp_eq] at hh
    have hswap : (P.prod (fairMask n)).map Prod.swap = extend (fairMask n) (fun _ => P) := by
      apply Known.Operational.probDist_eq_of_pmf
      rintro ⟨b, x⟩
      rw [show Prod.swap = ⇑(Equiv.prodComm (Word n) (Mask n)) from rfl, map_equiv_pmf]
      simp [ProbDist.prod, mul_comm]
    rw [← hswap, map_comp_eq] at hh
    exact hh
  have he (b : Mask n) : H P (fun x => eraseBlock x b) = subsetEntropy P (retained b) := by
    let reconstruct (v : (i : retained b) → Symbol) (i : Fin n) :=
      if h : i ∈ retained b then erase (v ⟨i, h⟩) false else 16
    apply H_eq_of_fun P _ _ reconstruct (fun y (i : retained b) => readSymbol (y i))
    · intro x _
      funext i
      by_cases hi : b i = false
      · simp [reconstruct, retained, hi, eraseBlock]
      · have hb : b i = true := Bool.eq_true_of_ne_false hi
        simp [reconstruct, retained, hb, eraseBlock]
    · intro x _
      funext i
      have hi : b i.val = false := (Finset.mem_filter.mp i.property).2
      simp [eraseBlock, hi]
  rw [hp]
  simp_rw [he]
  linarith

private theorem log_two_lower : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
private theorem log_two_upper : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]

private theorem eighth_entropy : binaryEntropy (1 / 8) ≤ 5 / 8 := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h8 : Real.log (1 / 8) = -3 * Real.log 2 := by
    rw [show (1 / 8 : ℝ) = (2 ^ 3)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
    norm_num
  have h7 : -Real.log (7 / 8) ≤ 1 / 7 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (8 / 7 : ℝ) by norm_num)
    rw [show (8 / 7 : ℝ) = (7 / 8)⁻¹ by norm_num, Real.log_inv] at h
    linarith
  have hratio : -Real.log (7 / 8) / Real.log 2 ≤ (1 / 7) / (1 / 2) := by
    have hstep := div_le_div_of_nonneg_right h7 hL.le
    apply hstep.trans
    exact (div_le_div_iff₀ hL (by norm_num : (0 : ℝ) < 1 / 2)).mpr (by
      linarith [log_two_lower])
  rw [binaryEntropy, show (1 : ℝ) - 1 / 8 = 7 / 8 by norm_num]
  have h₁ : negPLogP (1 / 8) = 3 / 8 := by
    simp only [negPLogP, show ¬(1 / 8 : ℝ) ≤ 0 by norm_num, ite_false, log2, h8]
    field_simp
  have h₂ : negPLogP (7 / 8) = (7 / 8) * (-Real.log (7 / 8) / Real.log 2) := by
    simp only [negPLogP, show ¬(7 / 8 : ℝ) ≤ 0 by norm_num, ite_false, log2]
    ring
  rw [h₁, h₂]
  linarith

private theorem fair_mismatch (L : ProbDist (Bool × Bool)) (h₁ : L.fst = fair)
    (h₂ : L.snd = fair) :
    (∑ t : Bool × Bool, if !t.1 && t.2 then L.pmf t else 0) =
      probTrue L (fun t => decide (t.1 ≠ t.2)) / 2 := by
  classical
  have hb := congrArg (fun p : ProbDist Bool => p.pmf false) h₁
  have hc := congrArg (fun p : ProbDist Bool => p.pmf false) h₂
  change (∑ b : Bool, L.pmf (false,b)) = fair.pmf false at hb
  change (∑ b : Bool, L.pmf (b,false)) = fair.pmf false at hc
  simp at hb hc
  rw [probTrue_eq]
  simp [Fintype.sum_prod_type]
  linarith

private theorem coupled_output_difference {K : ProbDist (MaskPair (Word n) n)}
    (hl : K.map (fun s => s.1.2) = fairMask n) (hr : K.map Prod.snd = fairMask n)
    (hn : 0 < n)
    (hp : (∑ i : Fin n, probTrue K (fun s => decide (s.1.2 i ≠ s.2 i))) ≤ (n : ℝ) / 8) :
    H K (fun s => eraseBlock s.1.1 s.1.2) - H K (fun s => eraseBlock s.1.1 s.2) ≤
      (7 / 8 : ℝ) * n := by
  classical
  let Y (s : MaskPair (Word n) n) := eraseBlock s.1.1 s.1.2
  let T (s : MaskPair (Word n) n) := eraseBlock s.1.1 s.2
  let D (s : MaskPair (Word n) n) (i : Fin n) : Bool := decide (s.1.2 i ≠ s.2 i)
  let V (s : MaskPair (Word n) n) (i : Fin n) : Symbol :=
    if !s.1.2 i && s.2 i then s.1.1 i else 0
  let p (i : Fin n) := probTrue K (fun s => D s i)
  have hrecon : Hc K Y T ≤ Hc K (fun s => (V s, D s)) T := by
    apply Hc_le_of_fun K Y _ T (fun w z i =>
      if w.2 i then (if flag (z i) then erase (w.1 i) false else 16) else z i)
    intro s _
    funext i
    cases h₁ : s.1.2 i <;> cases h₂ : s.2 i <;> simp [Y, T, D, V, eraseBlock, h₁, h₂]
  have hstep (i : Fin n) : Hc K (fun s => V s i) (fun s => (D s,T s)) ≤ 2 * p i := by
    let c (s : MaskPair (Word n) n) := (s.1.2 i,s.2 i)
    have hdrop := Hc_drop K (fun s => V s i) (fun s => (D s,T s)) c (fun t =>
      (if t.1 i then !(flag (t.2 i)) else flag (t.2 i), flag (t.2 i))) (by
      intro s _
      cases h₁ : s.1.2 i <;> cases h₂ : s.2 i <;> simp [c, D, T, eraseBlock, h₁, h₂])
    have hcard := Hc_flag_card K (fun s => s.1.1 i) c (fun t => !t.1 && t.2) 0
    change Hc K (fun s => V s i) c ≤ _ at hcard
    rw [log2_symbol] at hcard
    let L := K.map c
    have h₁ : L.fst = fair := by
      rw [← map_fst_eq_fst, map_comp_eq]
      change K.map ((fun b : Mask n => b i) ∘ (fun s => s.1.2)) = _
      rw [← map_comp_eq, hl, fairMask_coord]
    have h₂ : L.snd = fair := by
      rw [← map_snd_eq_snd, map_comp_eq]
      change K.map ((fun b : Mask n => b i) ∘ Prod.snd) = _
      rw [← map_comp_eq, hr, fairMask_coord]
    have hpm : probTrue L (fun t => decide (t.1 ≠ t.2)) = p i := by
      simp only [probTrue, p, L, map_comp_eq]
      rfl
    rw [fair_mismatch L h₁ h₂, hpm] at hcard
    linarith
  have hv : Hc K V (fun s => (D s,T s)) ≤ 2 * ∑ i, p i := by
    rw [Finset.mul_sum]
    exact (Hc_pi_le K V _).trans (Finset.sum_le_sum fun i _ => hstep i)
  have hd : H K D ≤ (n : ℝ) * (5 / 8) := by
    refine (H_pi_le K D).trans ?_
    simp only [H, entropy_bool]
    change ∑ i, binaryEntropy (p i) ≤ _
    have hp0 (i : Fin n) := (K.map (fun s => D s i)).nonneg true
    have hp1 (i : Fin n) := pmf_le_one (K.map (fun s => D s i)) true
    have hJ := sum_binaryEntropy_le hn p hp0 hp1
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have havg : (1 / (n : ℝ)) * ∑ i, p i ≤ 1 / 8 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hn']
      change ∑ i, p i ≤ _
      linarith only [hp]
    have hmono := binaryEntropy_le_of_le
      (mul_nonneg (by positivity : 0 ≤ (1 / (n : ℝ))) (Finset.sum_nonneg fun i _ => hp0 i))
      havg (by norm_num)
    exact hJ.trans (mul_le_mul_of_nonneg_left (hmono.trans eighth_entropy) hn'.le)
  have hb := Hc_le_H K D T
  have hu := H_le_of_fun K Y (fun s => (Y s,T s)) Prod.fst (fun _ _ => rfl)
  rw [Hc_chain] at hrecon
  have ht := Hc_eq K Y T
  change H K Y - H K T ≤ _
  change ∑ i, p i ≤ (n : ℝ) / 8 at hp
  linarith

/-- The two-case entropy gap for Bob's correlated mask and Eve's independent mask.
Both outputs contain a fair mask of entropy `n`, so this difference also equals the
difference of the two entropies conditioned on their respective masks. -/
theorem erasure_gap (hn : 0 < n) (J : ProbDist (Word n × Mask n))
    (hJ : J.snd = fairMask n)
    (hB : Hc J (fun s => eraseBlock s.1 s.2) Prod.snd ≤ 2 * (n : ℝ)) :
    H J (fun s => eraseBlock s.1 s.2) -
      H (J.fst.prod (fairMask n)) (fun s => eraseBlock s.1 s.2) ≤ (63 / 64 : ℝ) * n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let G := J.fst.prod (fairMask n)
  by_cases hlarge : (n : ℝ) / 32 ≤ mutualInfo J
  · have hfirst := Hc_le_of_fun J (fun s => eraseBlock s.1 s.2) Prod.fst Prod.snd
      eraseBlock (fun _ _ => rfl)
    have hi := I_eq J Prod.fst Prod.snd
    change I J Prod.fst Prod.snd = H J Prod.fst - Hc J Prod.fst Prod.snd at hi
    have hI : I J Prod.fst Prod.snd = mutualInfo J := by
      rw [I, show (fun s : Word n × Mask n => (s.1,s.2)) = id from by funext x; cases x; rfl,
        map_id']
    rw [hI, H, map_fst_eq_fst] at hi
    have hS := independent_mask_shearer J.fst
    rw [H_masked J hJ, H_masked G (prod_snd' _ _)]
    linarith
  · obtain ⟨K, hL, hR, hcost⟩ := marton_fair J hJ
    have hMI := mutualInfo_nonneg J
    have hroot : Real.sqrt ((n : ℝ) * Real.log 2 / 2 * mutualInfo J) < (n : ℝ) / 8 := by
      rw [Real.sqrt_lt' (by positivity : 0 < (n : ℝ) / 8)]
      have h₁ := mul_le_mul_of_nonneg_right log_two_upper.le hMI
      have h₂ := mul_lt_mul_of_pos_left
        (show Real.log 2 * mutualInfo J < (n : ℝ) / 32 by linarith only [h₁, lt_of_not_ge hlarge])
        (show 0 < (n : ℝ) / 2 by positivity)
      nlinarith only [h₂]
    have hl : K.map (fun s => s.1.2) = fairMask n := by
      change K.map (Prod.snd ∘ Prod.fst) = _
      rw [← map_comp_eq, map_fst_eq_fst, hL, map_snd_eq_snd, hJ]
    have hr : K.map Prod.snd = fairMask n := by
      have hm := congrArg ProbDist.snd hR
      simpa only [map_snd_eq_snd, snd_map_pair, prod_snd'] using hm
    have hd := coupled_output_difference hl hr hn (hcost.trans hroot.le)
    have hLY : H K (fun s => eraseBlock s.1.1 s.1.2) =
        H J (fun s => eraseBlock s.1 s.2) := by
      rw [← hL, ← map_fst_eq_fst, H_push]; rfl
    have hRY : H K (fun s => eraseBlock s.1.1 s.2) = H G (fun s => eraseBlock s.1 s.2) := by
      change _ = H (J.fst.prod (fairMask n)) _
      rw [← hR, H_push]; rfl
    rw [hLY, hRY] at hd
    linarith only [hd, hn']

end InfoTheory.Solutions.WiretapWithFeedbackCapacitySupport
