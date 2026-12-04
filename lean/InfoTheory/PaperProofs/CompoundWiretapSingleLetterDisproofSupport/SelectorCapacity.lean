import InfoTheory.PaperProofs.CompoundWiretapSingleLetterDisproofSupport.SelectorConverse
import InfoTheory.PaperProofs.CompoundWiretapSingleLetterDisproofSupport.SelectorCoding

/-! Exact selector capacity, with an explicit zero-leakage parallel-share code. -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Known
open InfoTheory.Problems.WiretapChannelCompoundSecrecy
open InfoTheory.Solutions.WiretapChannelCompoundSecrecy (selectorChannel)
open InfoTheory.Known.Certificates.WiretapChannelCompoundSecrecy
  (compoundWiretapRateN_le log2_card_nonneg)

namespace InfoTheory.PaperProofs.CompoundWiretapSingleLetterDisproof

/-- The physical parallel-share code is available at every sufficiently
large length at any nonnegative rate below one half, with exact secrecy. -/
theorem selector_parallel_achievable {r : ℝ} (hr₀ : 0 ≤ r) (hr : r < 1/2) :
    ∀ δ > 0, ∃ N : ℕ, ∀ n ≥ N,
      let M := max 1 ⌊(2:ℝ)^((n:ℝ)*r)⌋₊
      ∃ (hM : NeZero M) (enc : Fin M → Fin n → Bool) (dec : (Fin n → Option Bool) → Fin M),
        letI : NeZero M := hM
        let T := fun s => selectorTrial (selectorParallelLaw enc) s
        ∀ s : Fin 2,
          estErrorProb ((T s).map (fun t => (t.1,fun i => (t.2.2 i).1)))
                (selectorParallelDecode dec) ≤ δ ∧
            mutualInfo ((T s).map (fun t => (t.1,fun i => (t.2.2 i).2))) = 0 := by
  have hcap : halfErasure.capacity = (1:ℝ)/2 := by
    unfold halfErasure
    rw [bec_capacity]
    norm_num
  obtain ⟨_,ha⟩ := shannon_channel_coding_achievability halfErasure r hr₀ (hr.trans_eq hcap.symm)
  intro δ hδ
  obtain ⟨N,hN⟩ := ha (δ/2) (half_pos hδ)
  refine ⟨N,fun n hn => ?_⟩
  let M := max 1 ⌊(2:ℝ)^((n:ℝ)*r)⌋₊
  letI : NeZero M := ⟨by dsimp [M]; omega⟩
  obtain ⟨enc,dec,herr⟩ := hN n hn
  have herr' := (mul_le_mul_of_nonneg_left herr (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (show 2*(δ/2)=δ by ring)
  exact ⟨inferInstance, enc, dec, fun s =>
    ⟨(selector_parallel_error enc dec s).trans herr',selector_parallel_zeroLeakage enc s⟩⟩

private theorem selector_rate_of_trial {k n : ℕ}
    (P : ProbDist (Fin k × (Fin n → Fin 4))) (r : ℝ)
    (hY : ∀ s : Fin 2, r ≤ mutualInfo ((selectorTrial P s).map
      (fun t => (t.1,fun i => (t.2.2 i).1))))
    (hZ : ∀ s : Fin 2, mutualInfo ((selectorTrial P s).map
      (fun t => (t.1,fun i => (t.2.2 i).2))) = 0) :
    r ≤ compoundWiretapRateN selectorChannel n := by
  let a (s : Fin 2) := mutualInfo ((selectorTrial P s).map (fun t => (t.1,fun i => (t.2.2 i).1)))
  let b (s : Fin 2) := mutualInfo ((selectorTrial P s).map (fun t => (t.1,fun i => (t.2.2 i).2)))
  let A := { x : ℝ | ∃ s : Fin 2, x = a s }
  let B := { x : ℝ | ∃ s : Fin 2, x = b s }
  have hA : r ≤ sInf A := le_csInf ⟨a 0,0,rfl⟩ (fun x ⟨s,hs⟩ => hs ▸ hY s)
  have hB : B = {0} := by
    ext x
    simp only [B,Set.mem_ofPred_eq,Set.mem_singleton_iff]
    exact ⟨fun ⟨s,hs⟩ => hs.trans (hZ s), fun h => ⟨0,h.trans (hZ 0).symm⟩⟩
  refine (show r ≤ sInf A - sSup B by rw [hB,csSup_singleton,sub_zero]; exact hA).trans ?_
  unfold compoundWiretapRateN
  apply le_csSup
  · refine ⟨log2 (Fintype.card (Fin n → Fin 4)), ?_⟩
    rintro x ⟨k',P',J',-,rfl⟩
    let a (s : Fin 2) := mutualInfo ((J' s).map (fun t => (t.1,fun i => (t.2.2 i).1)))
    let b (s : Fin 2) := mutualInfo ((J' s).map (fun t => (t.1,fun i => (t.2.2 i).2)))
    have ha : sInf {x | ∃ s, x = a s} ≤ a 0 :=
      csInf_le ⟨0,fun x ⟨s,hs⟩ => hs ▸ mutualInfo_nonneg _⟩ ⟨0,rfl⟩
    have hb : 0 ≤ sSup {x | ∃ s, x = b s} :=
      Real.sSup_nonneg fun x ⟨s,hs⟩ => hs ▸ mutualInfo_nonneg _
    have H : a 0 ≤ log2 (Fintype.card (Fin n → Fin 4)) :=
      (mutualInfo_le_entropy_snd _).trans (shannonEntropy_le_log2_card _)
    change sInf {x | ∃ s, x = a s} - sSup {x | ∃ s, x = b s} ≤ _
    linarith only [ha,hb,H]
  · exact ⟨k,P,selectorTrial P,selectorTrial_pmf P,rfl⟩

private theorem selector_capacity_ge_block {n : ℕ} (hn : 0 < n) :
    compoundWiretapRateN selectorChannel n / n ≤ compoundSecrecyCapacity selectorChannel := by
  unfold compoundSecrecyCapacity
  refine le_csSup ⟨log2 (Fintype.card (Fin 4)),?_⟩ ⟨n,hn,rfl⟩
  rintro r ⟨k,hk,rfl⟩
  rw [div_le_iff₀ (Nat.cast_pos.mpr hk),mul_comm]
  exact compoundWiretapRateN_le (by decide : 0 < 2) _ _

private theorem selector_log_code_size {x : ℝ} :
    x - 1 ≤ log2 ((max 1 ⌊(2:ℝ)^x⌋₊ : ℕ) : ℝ) := by
  let T := (2:ℝ)^x
  let M := max 1 ⌊T⌋₊
  have hM₁ : (1:ℝ) ≤ M := by exact_mod_cast le_max_left 1 ⌊T⌋₊
  have hf := Nat.lt_floor_add_one T
  have hmf : (⌊T⌋₊ : ℝ) ≤ (M:ℝ) := by exact_mod_cast le_max_right 1 ⌊T⌋₊
  have he : T/2 ≤ M := by linarith only [hf,hmf,hM₁]
  have hp : 0 < T := by unfold T; positivity
  have hn := Real.log_le_log (div_pos hp (by norm_num)) he
  unfold T at hn
  rw [Real.log_div (by positivity) (by norm_num),Real.log_rpow (by norm_num)] at hn
  apply (le_div_iff₀ (Real.log_pos one_lt_two)).mpr
  linarith only [hn]

private theorem selector_mi_from_error {M n : ℕ} [NeZero M]
    (enc : Fin M → Fin n → Bool) (dec : (Fin n → Option Bool) → Fin M)
    (s : Fin 2) {δ : ℝ}
    (herr : estErrorProb ((selectorTrial (selectorParallelLaw enc) s).map
      (fun t => (t.1,fun i => (t.2.2 i).1))) (selectorParallelDecode dec) ≤ δ) :
    (1-δ)*log2 (M:ℝ)-1 ≤ mutualInfo ((selectorTrial (selectorParallelLaw enc) s).map
      (fun t => (t.1,fun i => (t.2.2 i).1))) := by
  let J := (selectorTrial (selectorParallelLaw enc) s).map (fun t => (t.1,fun i => (t.2.2 i).1))
  let e := estErrorProb J (selectorParallelDecode dec)
  have hF := fano_inequality_card J (selectorParallelDecode dec)
  have hE : binaryEntropy e ≤ 1 :=
    binaryEntropy_le_one (estErrorProb_nonneg _ _) (estErrorProb_le_one _ _)
  have hlog : 0 ≤ log2 (M:ℝ) := by
    simpa using log2_card_nonneg (Fin M)
  have hMul := mul_le_mul_of_nonneg_right herr hlog
  have hU : shannonEntropy J.fst = log2 (M:ℝ) := by
    rw [selector_parallel_message_uniform,shannonEntropy_uniform,Fintype.card_fin]
  change (1-δ)*log2 (M:ℝ)-1 ≤ mutualInfo J
  unfold mutualInfo
  unfold condEntropy at hF
  rw [Fintype.card_fin] at hF
  nlinarith only [hF,hE,hMul,hU]

/-- Parallel erasure coding of two private shares attains one half bit/use
in the regularized objective. -/
theorem selector_capacity_lower_half : (1:ℝ)/2 ≤ compoundSecrecyCapacity selectorChannel := by
  by_contra! hlt
  let C := compoundSecrecyCapacity selectorChannel
  have hC : 0 ≤ C := le_trans (by norm_num : (0:ℝ) ≤ 1/4)
    (InfoTheory.Solutions.WiretapChannelCompoundSecrecy.selectorWitnessBounds.2)
  let r := (C+1/2)/2
  have hr₀ : 0 < r := by unfold r; linarith only [hC]
  have hr₁ : r < 1/2 := by unfold r; linarith only [hlt]
  have hrC : C < r := by unfold r; linarith only [hlt]
  let δ := (r-C)/(2*r)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hrC) (by positivity)
  have hδ₁ : δ ≤ 1 := by
    unfold δ
    rw [div_le_one (by positivity : (0:ℝ) < 2*r)]
    linarith only [hC,hr₀]
  have hrδ : C < (1-δ)*r := by
    have h := div_mul_cancel₀ (r-C) (show 2*r ≠ 0 by positivity)
    change δ*(2*r)=r-C at h
    linarith only [h,hrC]
  obtain ⟨N,hN⟩ := selector_parallel_achievable hr₀.le hr₁ δ hδ
  obtain ⟨k,hk⟩ := exists_nat_gt (2/((1-δ)*r-C))
  let n := max N (k+1)
  have hn : 0 < n := by dsimp [n]; omega
  have hnN : N ≤ n := le_max_left _ _
  have hnk : (k:ℝ) ≤ n := by exact_mod_cast (show k ≤ n by dsimp [n]; omega)
  have hmargin : 2 ≤ ((1-δ)*r-C)*(n:ℝ) := by
    have h := (div_lt_iff₀ (sub_pos.mpr hrδ)).mp (hk.trans_le hnk)
    simpa [mul_comm] using h.le
  let M := max 1 ⌊(2:ℝ)^((n:ℝ)*r)⌋₊
  obtain ⟨hM,enc,dec,hcode⟩ := hN n hnN
  letI : NeZero M := hM
  have hlog := selector_log_code_size (x := (n:ℝ)*r)
  change (n:ℝ)*r-1 ≤ log2 (M:ℝ) at hlog
  let L := (1-δ)*log2 (M:ℝ)-1
  have hcb : L ≤ compoundWiretapRateN selectorChannel n :=
    selector_rate_of_trial (selectorParallelLaw enc) L
      (fun s => selector_mi_from_error enc dec s (hcode s).1) (fun s => (hcode s).2)
  have hcn : compoundWiretapRateN selectorChannel n / n ≤ C := selector_capacity_ge_block hn
  have hnn := (div_le_iff₀ (Nat.cast_pos.mpr hn)).mp hcn
  have hm := mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr hδ₁)
  have hδn : 0 < δ := hδ
  unfold L at hcb
  nlinarith only [hcb,hnn,hm,hmargin,hδn]

/-- Exact regularized secrecy capacity of the fixed-state selector channel. -/
theorem selector_capacity_exact :
    compoundSecrecyCapacity selectorChannel = (1:ℝ)/2 :=
  le_antisymm selector_capacity_upper selector_capacity_lower_half

end InfoTheory.PaperProofs.CompoundWiretapSingleLetterDisproof
