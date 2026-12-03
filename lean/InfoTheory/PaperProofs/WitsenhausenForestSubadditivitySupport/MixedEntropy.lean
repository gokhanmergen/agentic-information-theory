import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.OrPower
import InfoTheory.Bridge.CoverThomas

open InfoTheory InfoTheory.Bridge InfoTheory.Problems.GraphEntropySubadditivity
open InfoTheory.Known.Certificates.GraphEntropySubadditivity
open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.WitsenhausenForestSubadditivity

variable {V : Type*} [Fintype V] [Nonempty V]

private theorem completeBlock_lower (P : ProbDist V) {t : ℕ} (ht : 0 < t) {δ : ℝ}
    (hT : 3 / 4 ≤ iidProb P t (weakTypicalSet P t δ)) :
    shannonEntropy P - δ - 1 / (t : ℝ) ≤
      powBlock (strongPower (⊤ : SimpleGraph V)) P (1 / 4) t := by
  apply le_powBlock _ P (by norm_num)
  intro U m c hU hm hc
  let T := weakTypicalSet P t δ
  let S := U ∩ T
  have hmass : (1 / 2 : ℝ) ≤ iidProb P t S := by
    have h := iidProb_inter_ge P t U T
    linarith
  have hcard : S.card ≤ m := by
    have hinj : Set.InjOn c S := by
      intro x hx y hy he
      by_contra hne
      apply hc x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1 _ he
      exact ⟨hne, fun i => eq_or_ne (x i) (y i)⟩
    have h := Finset.card_image_of_injOn hinj
    rw [← h]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  let e : ℝ := (t : ℝ) * (shannonEntropy P - δ)
  have hbound : iidProb P t S ≤ (m : ℝ) * (2 : ℝ) ^ (-e) := by
    calc
      iidProb P t S ≤ ∑ _x ∈ S, (2 : ℝ) ^ (-e) := by
        apply Finset.sum_le_sum
        intro x hx
        have hx' : x ∈ weakTypicalSet P t δ := (Finset.mem_inter.mp hx).2
        have hx'' := (Finset.mem_filter.mp hx').2.2
        exact hx''
      _ = (S.card : ℝ) * (2 : ℝ) ^ (-e) := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have he' : 0 < (2 : ℝ) ^ e := by positivity
  have hprod : (2 : ℝ) ^ (-e) * (2 : ℝ) ^ e = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero]
  have h := mul_le_mul_of_nonneg_right (hmass.trans hbound) he'.le
  rw [mul_assoc, hprod, mul_one] at h
  have hlog := Real.log_le_log (mul_pos (by norm_num : (0 : ℝ) < 1/2) he') h
  rw [Real.log_mul (by norm_num : (1/2 : ℝ) ≠ 0) he'.ne',
    Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0), Real.log_one,
    Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have hlog2 : e - 1 ≤ log2 (m : ℝ) := by
    unfold log2
    apply (le_div_iff₀ hl).2
    linarith
  apply (le_div_iff₀ ht').2
  calc
    (shannonEntropy P - δ - 1 / (t : ℝ)) * t = e - 1 := by
      dsimp [e]
      field_simp
      <;> ring
    _ ≤ _ := hlog2

/-- A complete graph needs at least the source entropy in its normal-power coding rate.
This is the AEP converse with the precise high-probability-subset convention. -/
theorem shannonEntropy_le_complete_coEntropy (P : ProbDist V) :
    shannonEntropy P ≤ complementaryGraphEntropy (⊤ : SimpleGraph V) P := by
  let Γ := strongPower (⊤ : SimpleGraph V)
  let a := powBlock Γ P (1 / 4)
  have hB : ∀ t : ℕ, 0 < t → a t ≤ log2 (Fintype.card V) :=
    fun _ ht => powBlock_le_log2_card Γ P (by norm_num) ht
  have ha : ∀ t : ℕ, 0 < t → 0 ≤ a t := fun t _ => powBlock_nonneg Γ P _ t
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N, hN⟩ := aep_typical_prob_tendsto_one P (δ := 1/4) hδ (by norm_num)
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
  have hb : shannonEntropy P - ε ≤ tailLimsup a := by
    unfold tailLimsup
    refine le_csInf ⟨tailSup a 0, 0, rfl⟩ ?_
    rintro y ⟨K, rfl⟩
    let t := max N (max M (K+1))
    have hNt : N ≤ t := le_max_left _ _
    have hMt : M ≤ t := (le_max_left _ _).trans (le_max_right _ _)
    have hKt : K + 1 ≤ t := (le_max_right _ _).trans (le_max_right _ _)
    have ht : 0 < t := (Nat.succ_pos K).trans_le hKt
    have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
    have hdt : 1 / δ < (t : ℝ) := hM.trans_le (by exact_mod_cast hMt)
    have hsmall : 1 / (t : ℝ) ≤ δ := by
      apply (div_le_iff₀ ht').2
      have := (div_lt_iff₀ hδ).mp hdt
      linarith
    refine (show shannonEntropy P - ε ≤ shannonEntropy P - δ - 1 / (t : ℝ) by
      dsimp [δ] at *
      linarith).trans ?_
    have htMass := hN t hNt
    change 1 - 1 / 4 ≤ iidProb P t (weakTypicalSet P t δ) at htMass
    exact (completeBlock_lower P ht (by linarith only [htMass])).trans
      (le_tailSup hB (show K ≤ t by omega) ht)
  have hs := powLimsup_le_powEntropy Γ P (ε := 1/4) (by norm_num) (by norm_num)
  have hfinal : shannonEntropy P - ε ≤ complementaryGraphEntropy (⊤ : SimpleGraph V) P :=
    hb.trans hs
  linarith only [hfinal]

/-- Operational mixed-entropy bound: strong powers in the first term and OR powers
of the complement in the second. The proof combines the complete-graph AEP converse
with the finite pair-coloring construction. -/
theorem mixed_entropy_operational (F : SimpleGraph V) (P : ProbDist V) :
    shannonEntropy P ≤ complementaryGraphEntropy F P + kornerOpEntropy Fᶜ P := by
  have hu : graphUnion Fᶜ F = ⊤ := by
    ext x y
    by_cases h : F.Adj x y
    · exact iff_of_true (Or.inr h) h.ne
    · simp [graphUnion, SimpleGraph.compl_adj, h]
  have h := coEntropy_union_le_kornerOp_add Fᶜ F P
  rw [hu] at h
  exact (shannonEntropy_le_complete_coEntropy P).trans (by simpa [add_comm] using h)

end InfoTheory.PaperProofs.WitsenhausenForestSubadditivity
