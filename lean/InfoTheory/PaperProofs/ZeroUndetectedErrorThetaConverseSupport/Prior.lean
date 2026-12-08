import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.ActiveRows

/-! The variational form with an input prior and its geometric-mean elimination. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Positive-prior rows must have positive dual weight on their entire support. -/
def PriorFeasible (W : DMC X Y) (P : ProbDist X) (u : Supp W → ℝ) : Prop :=
  ∀ p, 0 < P.pmf p.val.1 → 0 < u p

/-- The expected log of the dual weight divided by the input prior, in bits. -/
noncomputable def priorValue (W : DMC X Y) (P : ProbDist X) (u : Supp W → ℝ) : ℝ :=
  ∑ x, ∑ y, P.pmf x * W.trans x y * log2 (supportWeight W u x y / P.pmf x)

private theorem rowGeom_nonneg (W : DMC X Y) {u : Supp W → ℝ}
    (hu : InThetaBody (compatGraph W) u) (x : X) : 0 ≤ rowGeom W u x := by
  apply Finset.prod_nonneg
  intro y _
  apply Real.rpow_nonneg
  unfold supportWeight
  split
  · exact thetaBody_nonneg hu _
  · exact zero_le_one

private theorem rowGeom_pos_of_row (W : DMC X Y) {u : Supp W → ℝ} {x : X}
    (hu : ∀ p : Supp W, p.val.1 = x → 0 < u p) : 0 < rowGeom W u x := by
  apply Finset.prod_pos
  intro y _
  apply Real.rpow_pos_of_pos
  unfold supportWeight
  split
  · exact hu _ rfl
  · exact zero_lt_one

private theorem rowGeom_row_pos (W : DMC X Y) {u : Supp W → ℝ}
    (hu : InThetaBody (compatGraph W) u) {p : Supp W}
    (h : 0 < rowGeom W u p.val.1) : 0 < u p := by
  by_contra! hn
  have hz := le_antisymm hn (thetaBody_nonneg hu p)
  have he : rowGeom W u p.val.1 = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ p.val.2)
    rw [supportWeight_of_pos _ p.property]
    change u p ^ (W.trans p.val.1 p.val.2) = 0
    rw [hz, Real.zero_rpow p.property.ne']
  exact h.ne' he

private theorem priorValue_row (W : DMC X Y) (P : ProbDist X) {u : Supp W → ℝ}
    (hf : PriorFeasible W P u) (x : X) :
    (∑ y, P.pmf x * W.trans x y * log2 (supportWeight W u x y / P.pmf x)) =
      P.pmf x * log2 (rowGeom W u x / P.pmf x) := by
  by_cases hp : 0 < P.pmf x
  · have hU (y : Y) : 0 < supportWeight W u x y := by
      unfold supportWeight
      split
      · exact hf _ hp
      · exact zero_lt_one
    have hg : 0 < rowGeom W u x := Finset.prod_pos fun y _ => Real.rpow_pos_of_pos (hU y) _
    have hl : Real.log (rowGeom W u x) = ∑ y, W.trans x y * Real.log (supportWeight W u x y) := by
      unfold rowGeom
      rw [Real.log_prod (fun y _ => (Real.rpow_pos_of_pos (hU y) _).ne')]
      simp_rw [Real.log_rpow (hU _)]
    unfold log2
    simp_rw [Real.log_div (hU _).ne' hp.ne', ← mul_div_assoc, ← Finset.sum_div, mul_assoc,
      ← Finset.mul_sum, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, W.sum_one, one_mul,
      ← hl, Real.log_div hg.ne' hp.ne']
  · have h := le_antisymm (le_of_not_gt hp) (P.nonneg x)
    simp [h]

/-- For a fixed dual witness, the best prior is its row geometric mean normalized. -/
theorem priorValue_le_log_sum (W : DMC X Y) [Nonempty X] (P : ProbDist X)
    {u : Supp W → ℝ} (hu : InThetaBody (compatGraph W) u) (hf : PriorFeasible W P u) :
    priorValue W P u ≤ log2 (∑ x, rowGeom W u x) := by
  let s := ∑ x, rowGeom W u x
  have hrow : ∃ x, 0 < P.pmf x := by
    by_contra! h
    have hz (x : X) : P.pmf x = 0 := le_antisymm (h x) (P.nonneg x)
    have hs := P.sum_one
    simp [hz] at hs
  obtain ⟨x₀, hx₀⟩ := hrow
  have hx' : 0 < rowGeom W u x₀ := rowGeom_pos_of_row W (fun p h => hf p (h ▸ hx₀))
  have hs : 0 < s := hx'.trans_le
    (Finset.single_le_sum (fun x _ => rowGeom_nonneg W hu x) (Finset.mem_univ x₀))
  have he (x : X) : P.pmf x * Real.log (rowGeom W u x / P.pmf x) ≤
      P.pmf x * Real.log s + (rowGeom W u x / s - P.pmf x) := by
    by_cases h : 0 < P.pmf x
    · have h' := rowGeom_pos_of_row W (fun p hp => hf p (hp ▸ h))
      have hr := Real.log_le_sub_one_of_pos (div_pos (div_pos h' h) hs)
      rw [Real.log_div (div_pos h' h).ne' hs.ne'] at hr
      have hm := mul_le_mul_of_nonneg_left hr h.le
      have hd : (rowGeom W u x / P.pmf x) / s = (rowGeom W u x / s) / P.pmf x := by ring
      rw [mul_sub, mul_sub, mul_one, hd, mul_div_cancel₀ _ h.ne'] at hm
      linarith
    · have hz := le_antisymm (le_of_not_gt h) (P.nonneg x)
      simp [hz, div_nonneg (rowGeom_nonneg W hu x) hs.le]
  have hsum := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => he x)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div, P.sum_one,
    one_mul, div_self hs.ne', sub_self, add_zero] at hsum
  unfold priorValue
  simp_rw [priorValue_row W P hf]
  unfold log2
  simp_rw [← mul_div_assoc, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right hsum (Real.log_nonneg (by norm_num))

/-- The variational prior maximum is attained and equals the primal value. -/
theorem thetaCirc_variational (W : DMC X Y) [Nonempty X] :
    ∃ (P : ProbDist X) (u : Supp W → ℝ),
      InThetaBody (compatGraph W) u ∧ PriorFeasible W P u ∧
      priorValue W P u = thetaCirc W ∧
      ∀ (Q : ProbDist X) (v : Supp W → ℝ),
        InThetaBody (compatGraph W) v → PriorFeasible W Q v → priorValue W Q v ≤ thetaCirc W := by
  obtain ⟨u, hu, hmax, he⟩ := thetaCircDual_attained W
  let s := ∑ x, rowGeom W u x
  have he' : (sSup {t | ∃ u, InThetaBody (compatGraph W) u ∧ ∑ x, rowGeom W u x = t}) = s :=
    IsGreatest.csSup_eq ⟨⟨u, hu, rfl⟩, fun _ ⟨v, hv, h⟩ => h ▸ hmax v hv⟩
  have hs : 0 < s := zero_lt_one.trans_le (he' ▸ one_le_dual_sup W)
  let P : ProbDist X := ⟨fun x => rowGeom W u x / s,
    fun x => div_nonneg (rowGeom_nonneg W hu x) hs.le, by
      rw [← Finset.sum_div, div_self hs.ne']⟩
  have hf : PriorFeasible W P u := fun p hp =>
    rowGeom_row_pos W hu ((div_pos_iff_of_pos_right hs).mp hp)
  refine ⟨P, u, hu, hf, ?_, fun Q v hv hfv => ?_⟩
  · rw [thetaCirc_eq_thetaCircDual W, he, priorValue]
    simp_rw [priorValue_row W P hf]
    have h (x : X) : P.pmf x * log2 (rowGeom W u x / P.pmf x) = P.pmf x * log2 s := by
      rcases (P.nonneg x).eq_or_lt with h | h
      · simp [← h]
      · have hp : rowGeom W u x ≠ 0 := ((div_pos_iff_of_pos_right hs).mp h).ne'
        change rowGeom W u x / s * log2 (rowGeom W u x / (rowGeom W u x / s)) = _
        have he : rowGeom W u x / (rowGeom W u x / s) = s := by
          rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hp]
        rw [he]
    simp_rw [h, ← Finset.sum_mul, P.sum_one, one_mul, s]
  · have h₁ := priorValue_le_log_sum W Q hv hfv
    have hpos : 0 < ∑ x, rowGeom W v x := by
      obtain ⟨x, h⟩ : ∃ x, 0 < Q.pmf x := by
        by_contra! h
        have hn (x : X) := le_antisymm (h x) (Q.nonneg x)
        simpa [hn] using Q.sum_one
      exact (rowGeom_pos_of_row W (fun p hp => hfv p (hp ▸ h))).trans_le
        (Finset.single_le_sum (fun a _ => rowGeom_nonneg W hv a) (Finset.mem_univ x))
    rw [thetaCirc_eq_thetaCircDual W, he]
    exact h₁.trans (div_le_div_of_nonneg_right (Real.log_le_log hpos (hmax v hv))
      (Real.log_nonneg (by norm_num)))

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse
