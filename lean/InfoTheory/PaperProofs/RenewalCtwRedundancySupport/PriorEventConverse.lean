import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.EventRedundancy

/-! A minimax converse from a test on source parameters and the observed block. -/

namespace InfoTheory.PaperProofs.RenewalCtwRedundancy

open scoped BigOperators

variable {Θ Ω : Type*} [Fintype Θ] [Fintype Ω]

noncomputable def parameterJoint (W : ProbDist Θ) (P : Θ → ProbDist Ω) :
    ProbDist (Θ × Ω) where
  pmf z := W.pmf z.1 * (P z.1).pmf z.2
  nonneg z := mul_nonneg (W.nonneg z.1) ((P z.1).nonneg z.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, fun j => (P j).sum_one, mul_one, W.sum_one]

private theorem parameterJoint_kl (W : ProbDist Θ) (P : Θ → ProbDist Ω) (Q : ProbDist Ω) :
    klDivergence (parameterJoint W P) (parameterJoint W (fun _ => Q)) =
      ∑ θ, W.pmf θ * klDivergence (P θ) Q := by
  unfold klDivergence
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro θ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  change (if W.pmf θ * (P θ).pmf w ≤ 0 then 0 else
    W.pmf θ * (P θ).pmf w * log2 (W.pmf θ * (P θ).pmf w / (W.pmf θ * Q.pmf w))) = _
  by_cases hW : 0 < W.pmf θ
  · by_cases hP : 0 < (P θ).pmf w
    · rw [ite_eq_right (not_le.mpr (mul_pos hW hP)), ite_eq_right (not_le.mpr hP),
        mul_div_mul_left _ _ hW.ne', mul_assoc]
    · have hP' : (P θ).pmf w = 0 := le_antisymm (not_lt.mp hP) ((P θ).nonneg w)
      simp [hP']
  · have hW' : W.pmf θ = 0 := le_antisymm (not_lt.mp hW) (W.nonneg θ)
    simp [hW']

private theorem event_true_pos_of_absCont (P Q : ProbDist (Θ × Ω))
    (e : Θ × Ω → Bool) (habs : AbsCont P Q) (hp : 0 < (P.map e).pmf true) :
    0 < (Q.map e).pmf true := by
  classical
  by_contra! hq
  have h0 : (Q.map e).pmf true = 0 := le_antisymm hq ((Q.map e).nonneg true)
  have hh (z : Θ × Ω) (hz : e z = true) : Q.pmf z = 0 := by
    have h : Q.pmf z ≤ (Q.map e).pmf true := by
      let term (x : Θ × Ω) := @ite ℝ (e x = true) (Classical.propDecidable _) (Q.pmf x) 0
      change Q.pmf z ≤ ∑ x, term x
      calc
        Q.pmf z = term z := by simp [term, hz]
        _ ≤ _ := Finset.single_le_sum (fun x _ => by dsimp [term]; split <;> simp [Q.nonneg])
          (Finset.mem_univ z)
    exact le_antisymm (by simpa only [h0] using h) (Q.nonneg z)
  have hP : (P.map e).pmf true = 0 := by
    unfold ProbDist.map
    apply Finset.sum_eq_zero
    intro z _
    by_cases hz : e z = true
    · simp [hz, habs z (hh z hz)]
    · simp [hz]
  linarith

/-- A parameter test that has probability at least `p` under the joint source
and at most `q` under an independent coding law implies a minimax lower bound.
The extended divergence includes coding laws with unsupported source outcomes. -/
theorem minimax_ge_prior_event [Nonempty Θ] (W : ProbDist Θ) (P : Θ → ProbDist Ω)
    (Q : ProbDist Ω) (event : Θ × Ω → Bool) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hq' : q < 1)
    (hP : p ≤ ((parameterJoint W P).map event).pmf true)
    (hQ : ((parameterJoint W (fun _ : Θ => Q)).map event).pmf true ≤ q) :
    ∃ θ, ((-p * log2 q - 1 : ℝ) : EReal) ≤ klDivergenceEReal (P θ) Q := by
  classical
  by_cases habs : ∀ θ, AbsCont (P θ) Q
  · let J := parameterJoint W P
    let R := parameterJoint W (fun _ : Θ => Q)
    have hj : AbsCont J R := by
      intro z hz
      rcases mul_eq_zero.mp hz with hw | hq
      · exact mul_eq_zero.mpr (.inl hw)
      · exact mul_eq_zero.mpr (.inr (habs z.1 z.2 hq))
    have hpos := event_true_pos_of_absCont J R event hj (hp.trans_le hP)
    have hQpos (b : Bool) : 0 < (R.map event).pmf b := by
      cases b
      · have h := (R.map event).sum_one
        rw [Fintype.sum_bool] at h
        change (R.map event).pmf true ≤ q at hQ
        linarith
      · exact hpos
    have he := klDivergence_ge_event_of_absCont J R event hj hQpos
    have hl : log2 ((R.map event).pmf true) ≤ log2 q :=
      div_le_div_of_nonneg_right (Real.log_le_log hpos hQ) (Real.log_pos (by norm_num)).le
    have hn : log2 q ≤ 0 := div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hq.le hq'.le)
      (Real.log_pos (by norm_num)).le
    have hb : -p * log2 q - 1 ≤ klDivergence J R := by
      refine (sub_le_sub_right ?_ 1).trans he
      calc
        _ ≤ -((J.map event).pmf true) * log2 q :=
          mul_le_mul_of_nonpos_right (neg_le_neg hP) hn
        _ ≤ _ := mul_le_mul_of_nonpos_left hl (neg_nonpos.mpr ((J.map event).nonneg _))
    change _ ≤ klDivergence (parameterJoint W P) (parameterJoint W (fun _ => Q)) at hb
    rw [parameterJoint_kl] at hb
    obtain ⟨θ, hθ⟩ : ∃ θ, -p * log2 q - 1 ≤ klDivergence (P θ) Q := by
      by_contra! h
      have ht : ∑ θ, W.pmf θ * klDivergence (P θ) Q <
          ∑ θ, W.pmf θ * (-p * log2 q - 1) := by
        apply Finset.sum_lt_sum
        · exact fun θ _ => mul_le_mul_of_nonneg_left (h θ).le (W.nonneg _)
        · obtain ⟨θ, hθ⟩ : ∃ θ, 0 < W.pmf θ := by
            by_contra! hh
            have hz : ∑ θ, W.pmf θ = 0 :=
              Finset.sum_eq_zero (fun θ _ => le_antisymm (hh θ) (W.nonneg _))
            simpa [W.sum_one] using hz
          exact ⟨θ, Finset.mem_univ _, mul_lt_mul_of_pos_left (h θ) hθ⟩
      rw [← Finset.sum_mul, W.sum_one, one_mul] at ht
      linarith
    refine ⟨θ, ?_⟩
    rw [klDivergenceEReal, ite_eq_left (habs θ)]
    exact EReal.coe_le_coe_iff.mpr hθ
  · push_neg at habs
    obtain ⟨θ, hθ⟩ := habs
    exact ⟨θ, by simp [klDivergenceEReal, hθ]⟩

end InfoTheory.PaperProofs.RenewalCtwRedundancy
