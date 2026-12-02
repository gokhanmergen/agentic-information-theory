import InfoTheory.PaperProofs.MutualInformationSharpContinuitySupport.General

/-!
# Equal larger-marginal case (paper, Theorem 1, Case 2): conditional maximal coupling + Fano

If `P_{YZ} = Q_{YZ}` then, at exact distance `δ = TV(P, Q)`,

  `|I(X;Y|Z)_P - I(X;Y|Z)_Q| ≤ h(δ) + δ log₂(|X| - 1)`     for every `δ ∈ [0, 1]`.

The coupling `R(x, x', w) = [x = x'] min(P, Q)(x, w) + (P - Q)_+(x, w) (Q - P)_+(x', w) / D(w)`
(`w = (y, z)`, `D(w) = ∑ₓ (P - Q)_+(x, w)`) has marginals `P` and `Q` and
`Pr[X ≠ X'] = TV(P, Q)`; the chain rule gives `ΔI ≤ H(X | X')`, and Fano finishes.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.MutualInformationSharpContinuity

section Coupling

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
variable (P Q : ProbDist (α × β × γ))

/-- Positive part, negative part and overlap of `P - Q`. -/
noncomputable def cpos (x : α) (w : β × γ) : ℝ := max (P.pmf (x, w) - Q.pmf (x, w)) 0
noncomputable def cneg (x : α) (w : β × γ) : ℝ := max (Q.pmf (x, w) - P.pmf (x, w)) 0
noncomputable def cmin (x : α) (w : β × γ) : ℝ := min (P.pmf (x, w)) (Q.pmf (x, w))
noncomputable def cD (w : β × γ) : ℝ := ∑ x, cpos P Q x w

lemma cpos_nonneg (x w) : 0 ≤ cpos P Q x w := le_max_right _ _
lemma cneg_nonneg (x w) : 0 ≤ cneg P Q x w := le_max_right _ _
lemma cmin_nonneg (x w) : 0 ≤ cmin P Q x w := le_min (P.nonneg _) (Q.nonneg _)
lemma cD_nonneg (w) : 0 ≤ cD P Q w := Finset.sum_nonneg fun x _ => cpos_nonneg P Q x w

lemma cpos_mul_cneg (x w) : cpos P Q x w * cneg P Q x w = 0 := by
  unfold cpos cneg
  rcases le_total (P.pmf (x, w)) (Q.pmf (x, w)) with h | h
  · rw [max_eq_right (by linarith)]; ring
  · rw [max_eq_right (by linarith : Q.pmf (x, w) - P.pmf (x, w) ≤ 0)]; ring

lemma P_eq_split (x w) : P.pmf (x, w) = cmin P Q x w + cpos P Q x w := by
  unfold cmin cpos
  rcases le_total (P.pmf (x, w)) (Q.pmf (x, w)) with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]; ring
  · rw [min_eq_right h, max_eq_left (by linarith)]; ring

lemma Q_eq_split (x w) : Q.pmf (x, w) = cmin P Q x w + cneg P Q x w := by
  unfold cmin cneg
  rcases le_total (P.pmf (x, w)) (Q.pmf (x, w)) with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]; ring
  · rw [min_eq_right h, max_eq_right (by linarith)]; ring

variable {P Q}

lemma pYZ_pmf (P : ProbDist (α × β × γ)) (w : β × γ) :
    (P.map (fun t => (t.2.1, t.2.2))).pmf w = ∑ x, P.pmf (x, w) := by
  classical
  rw [map_pmf_eq_push]
  unfold push
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single w]
  · simp
  · intro w' _ hw'; simp [hw']
  · intro h; exact absurd (Finset.mem_univ _) h

lemma sum_cneg_eq (hYZ : P.map (fun t => (t.2.1, t.2.2)) = Q.map (fun t => (t.2.1, t.2.2)))
    (w : β × γ) : ∑ x, cneg P Q x w = cD P Q w := by
  have h1 := pYZ_pmf P w
  have h2 := pYZ_pmf Q w
  rw [hYZ] at h1
  have hs : ∑ x, P.pmf (x, w) = ∑ x, Q.pmf (x, w) := by rw [← h1, ← h2]
  unfold cD
  have : ∑ x, P.pmf (x, w) = ∑ x, cmin P Q x w + ∑ x, cpos P Q x w := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ => P_eq_split P Q x w
  have : ∑ x, Q.pmf (x, w) = ∑ x, cmin P Q x w + ∑ x, cneg P Q x w := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ => Q_eq_split P Q x w
  linarith

lemma cpos_eq_zero_of_cD (w : β × γ) (h : cD P Q w = 0) (x : α) : cpos P Q x w = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => cpos_nonneg P Q x w)).mp h x (Finset.mem_univ x)

open Classical in
/-- Raw coupling weight. -/
noncomputable def cR (P Q : ProbDist (α × β × γ)) (ω : α × α × (β × γ)) : ℝ :=
  (if ω.1 = ω.2.1 then cmin P Q ω.1 ω.2.2 else 0) +
    cpos P Q ω.1 ω.2.2 * cneg P Q ω.2.1 ω.2.2 / cD P Q ω.2.2

lemma cR_nonneg (ω : α × α × (β × γ)) : 0 ≤ cR P Q ω := by
  unfold cR
  refine add_nonneg (by split_ifs; exact cmin_nonneg P Q _ _; exact le_rfl) ?_
  exact div_nonneg (mul_nonneg (cpos_nonneg P Q _ _) (cneg_nonneg P Q _ _)) (cD_nonneg P Q _)

lemma cR_sum_snd (hYZ : P.map (fun t => (t.2.1, t.2.2)) = Q.map (fun t => (t.2.1, t.2.2)))
    (x : α) (w : β × γ) : ∑ x', cR P Q (x, x', w) = P.pmf (x, w) := by
  classical
  unfold cR
  simp only
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  simp_rw [mul_div_assoc]
  rw [← Finset.mul_sum, ← Finset.sum_div, sum_cneg_eq hYZ w, P_eq_split P Q x w]
  by_cases hD : cD P Q w = 0
  · rw [cpos_eq_zero_of_cD w hD x]; simp
  · rw [div_self hD, mul_one]

lemma cR_sum_fst (hYZ : P.map (fun t => (t.2.1, t.2.2)) = Q.map (fun t => (t.2.1, t.2.2)))
    (x' : α) (w : β × γ) : ∑ x, cR P Q (x, x', w) = Q.pmf (x', w) := by
  classical
  unfold cR
  simp only
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  rw [← Finset.sum_div, ← Finset.sum_mul]
  change cmin P Q x' w + cD P Q w * cneg P Q x' w / cD P Q w = Q.pmf (x', w)
  rw [Q_eq_split P Q x' w]
  by_cases hD : cD P Q w = 0
  · have : cneg P Q x' w = 0 := by
      have hs := sum_cneg_eq hYZ w
      rw [hD] at hs
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => cneg_nonneg P Q x w)).mp hs x'
        (Finset.mem_univ _)
    rw [this]; simp
  · rw [mul_div_assoc, mul_div_cancel₀ _ hD]

/-- The conditional maximal coupling as a joint law of `(X, X', (Y, Z))`. -/
noncomputable def couplingDist (hYZ : P.map (fun t => (t.2.1, t.2.2)) = Q.map (fun t => (t.2.1, t.2.2))) :
    ProbDist (α × α × (β × γ)) where
  pmf := cR P Q
  nonneg := cR_nonneg
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type (f := fun p : α × (β × γ) => cR P Q (_, p))]
    rw [show (∑ x : α, ∑ x' : α, ∑ w : β × γ, cR P Q (x, x', w)) =
        ∑ x : α, ∑ w : β × γ, ∑ x' : α, cR P Q (x, x', w) from
      Finset.sum_congr rfl fun x _ => Finset.sum_comm]
    simp_rw [cR_sum_snd hYZ]
    rw [← Fintype.sum_prod_type (f := fun p : α × (β × γ) => P.pmf p)]
    exact P.sum_one

variable (hYZ : P.map (fun t => (t.2.1, t.2.2)) = Q.map (fun t => (t.2.1, t.2.2)))
include hYZ

lemma coupling_map_P : (couplingDist hYZ).map (fun ω => (ω.1, ω.2.2)) = P := by
  classical
  refine probDist_ext fun t => ?_
  rw [map_pmf_eq_push]
  unfold push
  obtain ⟨x, w⟩ := t
  rw [← cR_sum_snd hYZ x w, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [Finset.sum_eq_single w]
    · simp [couplingDist]
    · intro w' _ hw'; simp [hw']
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x'' _ hx''
    exact Finset.sum_eq_zero fun p _ => by simp [hx'']
  · intro h; exact absurd (Finset.mem_univ _) h

lemma coupling_map_Q : (couplingDist hYZ).map (fun ω => (ω.2.1, ω.2.2)) = Q := by
  classical
  refine probDist_ext fun t => ?_
  rw [map_pmf_eq_push]
  unfold push
  obtain ⟨x', w⟩ := t
  rw [← cR_sum_fst hYZ x' w, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x']
  · rw [Finset.sum_eq_single w]
    · simp [couplingDist]
    · intro w' _ hw'; simp [hw']
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x'' _ hx''
    exact Finset.sum_eq_zero fun p _ => by simp [hx'']
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Disagreement probability of the coupling equals `TV(P, Q)`. -/
lemma coupling_error :
    estErrorProb ((couplingDist hYZ).map (fun ω => (ω.1, ω.2.1))) id = tvDistance P Q := by
  classical
  have h1 := one_sub_estErrorProb ((couplingDist hYZ).map (fun ω => (ω.1, ω.2.1))) id
  have hdiag : ∀ x : α, ((couplingDist hYZ).map (fun ω => (ω.1, ω.2.1))).pmf (id x, x) =
      ∑ w, cmin P Q x w := by
    intro x
    rw [map_pmf_eq_push]
    unfold push
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x]
    · rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x]
      · refine Finset.sum_congr rfl fun w _ => ?_
        simp only [couplingDist, cR, id, if_true]
        rw [cpos_mul_cneg, zero_div, add_zero]
      · intro x'' _ hx''; exact Finset.sum_eq_zero fun w _ => by simp [hx'']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x'' _ hx''
      exact Finset.sum_eq_zero fun p _ => by simp [hx'']
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hdiag] at h1
  rw [tvDistance_eq_one_sub_sum_min]
  have : ∑ x : α, ∑ w : β × γ, cmin P Q x w = ∑ a : α × β × γ, min (P.pmf a) (Q.pmf a) := by
    rw [Fintype.sum_prod_type (f := fun a : α × (β × γ) => min (P.pmf a) (Q.pmf a))]
    rfl
  linarith

/-- Chain-rule step: `I(X;Y|Z)_P - I(X';Y|Z)_Q ≤ H(X | X')` under the coupling. -/
lemma cmi_sub_le_condEntropy :
    condMutualInfo P - condMutualInfo Q ≤
      condEntropy ((couplingDist hYZ).map (fun ω => (ω.1, ω.2.1))) := by
  set R := couplingDist hYZ
  have hP : condMutualInfo P = Hf R (fun ω => (ω.1, ω.2.2.2)) + Hf R (fun ω => ω.2.2) -
      Hf R (fun ω => (ω.1, ω.2.2)) - Hf R (fun ω => ω.2.2.2) := by
    conv_lhs => rw [← coupling_map_P hYZ]
    unfold condMutualInfo; simp only [map_comp_eq]; rfl
  have hQ : condMutualInfo Q = Hf R (fun ω => (ω.2.1, ω.2.2.2)) + Hf R (fun ω => ω.2.2) -
      Hf R (fun ω => (ω.2.1, ω.2.2)) - Hf R (fun ω => ω.2.2.2) := by
    conv_lhs => rw [← coupling_map_Q hYZ]
    unfold condMutualInfo; simp only [map_comp_eq]; rfl
  have hH : condEntropy (R.map (fun ω => (ω.1, ω.2.1))) =
      Hf R (fun ω => (ω.1, ω.2.1)) - Hf R (fun ω => ω.2.1) := by
    unfold condEntropy Hf
    rw [snd_eq_map_snd, map_comp_eq]; rfl
  rw [hP, hQ, hH]
  -- (a) I(Y; X' | X, Z) ≥ 0
  have sa := Hf_submod R (fun ω => ω.2.1) (fun ω => ω.2.2.1) (fun ω => (ω.1, ω.2.2.2))
  have ia1 : Hf R (fun ω => (ω.2.1, ω.2.2.1, (ω.1, ω.2.2.2))) = Hf R id :=
    Hf_eq_of_factor R _ _ (fun p => (p.2.1, p.2.2.1, (p.1, p.2.2.2)))
      (fun q => (q.2.2.1, q.1, q.2.1, q.2.2.2)) (fun _ => rfl) (fun _ => rfl)
  have ia2 : Hf R (fun ω => (ω.2.1, (ω.1, ω.2.2.2))) = Hf R (fun ω => (ω.1, ω.2.1, ω.2.2.2)) :=
    Hf_eq_of_factor R _ _ (fun p => (p.2.1, (p.1, p.2.2))) (fun q => (q.2.1, q.1, q.2.2))
      (fun _ => rfl) (fun _ => rfl)
  have ia3 : Hf R (fun ω => (ω.2.2.1, (ω.1, ω.2.2.2))) = Hf R (fun ω => (ω.1, ω.2.2)) :=
    Hf_eq_of_factor R _ _ (fun p => (p.2.1, p.1, p.2.2)) (fun q => (q.2.1, (q.1, q.2.2)))
      (fun _ => rfl) (fun _ => rfl)
  -- (b) monotonicity
  have mb : Hf R (fun ω => (ω.2.1, ω.2.2)) ≤ Hf R id :=
    Hf_le_of_factor R _ _ (fun p => (p.2.1, p.2.2)) (fun _ => rfl)
  -- (c) H(X | X', Z) ≤ H(X | X')
  have sc := Hf_submod R (fun ω => ω.1) (fun ω => ω.2.2.2) (fun ω => ω.2.1)
  have ic1 : Hf R (fun ω => (ω.1, ω.2.2.2, ω.2.1)) = Hf R (fun ω => (ω.1, ω.2.1, ω.2.2.2)) :=
    Hf_eq_of_factor R _ _ (fun p => (p.1, p.2.2, p.2.1)) (fun q => (q.1, q.2.2, q.2.1))
      (fun _ => rfl) (fun _ => rfl)
  have ic2 : Hf R (fun ω => (ω.2.2.2, ω.2.1)) = Hf R (fun ω => (ω.2.1, ω.2.2.2)) :=
    Hf_eq_of_factor R _ _ (fun p => (p.2, p.1)) (fun q => (q.2, q.1)) (fun _ => rfl)
      (fun _ => rfl)
  rw [ia1, ia2, ia3] at sa
  rw [ic1, ic2] at sc
  linarith

/-- One-sided Fano bound for the equal-`YZ`-marginal case. -/
lemma cmi_sub_le_fano (hα : 2 ≤ Fintype.card α) :
    condMutualInfo P - condMutualInfo Q ≤
      binaryEntropy (tvDistance P Q) + tvDistance P Q * log2 ((Fintype.card α : ℝ) - 1) := by
  have h1 := cmi_sub_le_condEntropy hYZ
  have h2 := fano_inequality ((couplingDist hYZ).map (fun ω => (ω.1, ω.2.1))) id hα
  rw [coupling_error hYZ] at h2
  linarith

end Coupling

section Case2

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- **Theorem 1, eq. (equal-marginal-exact)**: if `P_{YZ} = Q_{YZ}` and `|X| ≥ 2`, then for the
exact distance `δ = TV(P, Q) ∈ [0, 1]`,
`|I(X;Y|Z)_P - I(X;Y|Z)_Q| ≤ h(δ) + δ log₂(|X| - 1)`. -/
theorem cmi_equal_YZ_exact (P Q : ProbDist (α × β × γ)) (hα : 2 ≤ Fintype.card α)
    (hYZ : P.map (fun t => (t.2.1, t.2.2)) = Q.map (fun t => (t.2.1, t.2.2))) :
    |condMutualInfo P - condMutualInfo Q| ≤
      binaryEntropy (tvDistance P Q) + tvDistance P Q * log2 ((Fintype.card α : ℝ) - 1) := by
  rw [abs_le]
  constructor
  · have := cmi_sub_le_fano hYZ.symm hα
    rw [tvDistance_comm] at this
    linarith
  · exact cmi_sub_le_fano hYZ hα

end Case2

end InfoTheory.PaperProofs.MutualInformationSharpContinuity
