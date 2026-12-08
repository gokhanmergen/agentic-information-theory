import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.Regions

namespace InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

open InfoTheory.Problems.CorrelatedSourcesOverBc
open scoped BigOperators

/-- Derandomize a source word for each uniform message. If a label has an empty fiber, the
entire uniform target mass of that label is covered by the variation term. -/
theorem selectForUniformLabels {S M : Type*} [Fintype S] [Fintype M] [Nonempty S] [Nonempty M]
    [DecidableEq M] (P : ProbDist S) (b : S → M) (e : S → ℝ) (he₀ : ∀ s, 0 ≤ e s) (he₁ : ∀ s, e s ≤ 1) :
    ∃ f : M → S,
      (∑ m, if b (f m) = m then e (f m) else 1) / (Fintype.card M : ℝ) ≤
        (∑ s, P.pmf s * e s) + tvDistance (P.map b) ProbDist.uniform := by
  classical
  let fiber (m : M) := Finset.univ.filter (fun s => b s = m)
  have hchoose (m : M) : ∃ s : S,
      (fiber m).Nonempty → b s = m ∧ ∀ t ∈ fiber m, e s ≤ e t := by
    by_cases h : (fiber m).Nonempty
    · obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image (fiber m) e h
      exact ⟨s, fun _ => ⟨(Finset.mem_filter.mp hs).2, hmin⟩⟩
    · exact ⟨Classical.arbitrary S, fun h' => (h h').elim⟩
  choose f hf using hchoose
  refine ⟨f, ?_⟩
  let A (m : M) := if b (f m) = m then e (f m) else 1
  let B (m : M) := (P.map b).pmf m
  let u : ℝ := 1 / (Fintype.card M : ℝ)
  have hA₀ (m : M) : 0 ≤ A m := by dsimp [A]; split_ifs <;> simp [he₀]
  have hA₁ (m : M) : A m ≤ 1 := by dsimp [A]; split_ifs <;> simp [he₁]
  have hterm (m : M) : B m * A m ≤ ∑ s ∈ fiber m, P.pmf s * e s := by
    have hB : B m = ∑ s ∈ fiber m, P.pmf s := by
      simp only [B, ProbDist.map, fiber, Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : b z = m <;> simp [hz]
    rw [hB, Finset.sum_mul]
    refine Finset.sum_le_sum fun s hs => ?_
    have hh := hf m ⟨s, hs⟩
    exact mul_le_mul_of_nonneg_left (by simpa [A, hh.1] using hh.2 s hs) (P.nonneg s)
  have hsum :
      ∑ m, ∑ s ∈ fiber m, P.pmf s * e s = ∑ s, P.pmf s * e s := by
    simp_rw [fiber, Finset.sum_filter]
    rw [Finset.sum_comm]
    simp
  have hdev (m : M) : u * A m ≤ B m * A m + max (u - B m) 0 := by
    rcases le_total u (B m) with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), add_zero]
      exact mul_le_mul_of_nonneg_right h (hA₀ m)
    · rw [max_eq_left (sub_nonneg.mpr h)]
      linarith [mul_le_mul_of_nonneg_left (hA₁ m) (sub_nonneg.mpr h)]
  have hbal : ∑ m, (u - B m) = 0 := by
    change ∑ m, ((ProbDist.uniform : ProbDist M).pmf m - (P.map b).pmf m) = _
    rw [Finset.sum_sub_distrib, ProbDist.sum_one, ProbDist.sum_one, sub_self]
  have htv : ∑ m, max (u - B m) 0 = tvDistance (P.map b) (ProbDist.uniform : ProbDist M) := by
    have heq (m : M) : max (u - B m) 0 = (1 / 2 : ℝ) * (|B m - u| + (u - B m)) := by
      rcases le_total u (B m) with h | h
      · rw [max_eq_right (sub_nonpos.mpr h), abs_of_nonneg (sub_nonneg.mpr h)]
        ring
      · rw [max_eq_left (sub_nonneg.mpr h), abs_of_nonpos (sub_nonpos.mpr h)]
        ring
    simp_rw [heq, ← Finset.mul_sum, Finset.sum_add_distrib, hbal, add_zero]
    rfl
  change (∑ m, A m) / (Fintype.card M : ℝ) ≤ _
  have hu : (∑ m, A m) / (Fintype.card M : ℝ) = u * (∑ m, A m) := by
    dsimp [u]
    rw [one_div, div_eq_mul_inv, mul_comm]
  rw [hu, Finset.mul_sum, ← htv]
  exact (Finset.sum_le_sum (fun m _ => hdev m)).trans (by
    rw [Finset.sum_add_distrib]
    exact add_le_add ((Finset.sum_le_sum (fun m _ => hterm m)).trans_eq hsum) le_rfl)

/-- The finite JSCC error transfer for any two chosen hashes. The common alphabet is a
singleton and the excess error is bounded by the variation of the joint labels. -/
theorem extractPrivateCode {U V X Y₁ Y₂ : Type*}
    [Fintype U] [Fintype V] [Fintype X] [Fintype Y₁] [Fintype Y₂]
    [DecidableEq U] [DecidableEq V] [Nonempty U] [Nonempty V]
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂) {k n m₁ m₂ : ℕ}
    [NeZero m₁] [NeZero m₂]
    (enc : (Fin k → U × V) → Fin n → X)
    (dec₁ : (Fin n → Y₁) → Fin k → U) (dec₂ : (Fin n → Y₂) → Fin k → V)
    (b₁ : (Fin k → U) → Fin m₁) (b₂ : (Fin k → V) → Fin m₂) :
    let b (s : Fin k → U × V) := (b₁ (fun i => (s i).1), b₂ (fun i => (s i).2))
    let Q : ProbDist (Fin k → U × V) := ⟨fun s => ∏ i, P.pmf (s i),
      fun s => Finset.prod_nonneg fun i _ => P.nonneg (s i),
      by rw [← Fintype.prod_sum]; simp [P.sum_one]⟩
    ∃ C : CommonPrivateCode W n 1 m₁ m₂,
      C.averageError ≤ bcJsccError P W k n enc dec₁ dec₂ +
        tvDistance (Q.map b) ProbDist.uniform := by
  classical
  dsimp only
  let S := Fin k → U × V
  let M := Fin m₁ × Fin m₂
  let Q : ProbDist S := ⟨fun s => ∏ i, P.pmf (s i),
    fun s => Finset.prod_nonneg fun i _ => P.nonneg (s i),
    by rw [← Fintype.prod_sum]; simp [P.sum_one]⟩
  let b (s : S) : M := (b₁ (fun i => (s i).1), b₂ (fun i => (s i).2))
  let e (s : S) := ∑ y : Fin n → Y₁ × Y₂,
    if dec₁ (fun i => (y i).1) ≠ (fun i => (s i).1) ∨
       dec₂ (fun i => (y i).2) ≠ (fun i => (s i).2)
    then (W.power n).trans (enc s) y else 0
  have he₀ (s : S) : 0 ≤ e s := by
    refine Finset.sum_nonneg fun y _ => ?_
    split_ifs
    · exact (W.power n).nonneg _ _
    · rfl
  have he₁ (s : S) : e s ≤ 1 := by
    rw [← (W.power n).sum_one (enc s)]
    refine Finset.sum_le_sum fun y _ => ?_
    split_ifs
    · rfl
    · exact (W.power n).nonneg _ _
  obtain ⟨f, hf⟩ := selectForUniformLabels Q b e he₀ he₁
  let C : CommonPrivateCode W n 1 m₁ m₂ :=
    ⟨fun m => enc (f m.2), fun y => (0, b₁ (dec₁ y)), fun y => (0, b₂ (dec₂ y))⟩
  have hc (m : Fin 1 × Fin m₁ × Fin m₂) :
      C.errorAt m ≤ if b (f m.2) = m.2 then e (f m.2) else 1 := by
    have hm : m.1 = 0 := Subsingleton.elim _ _
    by_cases hb : b (f m.2) = m.2
    · rw [ite_eq_left hb]
      unfold CommonPrivateCode.errorAt e
      refine Finset.sum_le_sum fun y _ => ?_
      split_ifs with h₁ h₂ h₂
      · exact (W.power n).nonneg _ _
      · exact le_rfl
      · exact le_rfl
      · push Not at h₂
        exfalso
        apply h₁
        obtain ⟨h₂₁, h₂₂⟩ := h₂
        change (b₁ (fun i => (f m.2 i).1), b₂ (fun i => (f m.2 i).2)) = m.2 at hb
        have hb₁ := congrArg Prod.fst hb
        have hb₂ := congrArg Prod.snd hb
        simp only [C, hm, h₂₁, h₂₂, Prod.mk.injEq, true_and]
        exact ⟨hb₁, hb₂⟩
    · rw [ite_eq_right hb, ← (W.power n).sum_one (C.encode m)]
      refine Finset.sum_le_sum fun y _ => ?_
      split_ifs
      · exact (W.power n).nonneg _ _
      · exact le_rfl
  refine ⟨C, ?_⟩
  change _ ≤ (∑ s, Q.pmf s * e s) + tvDistance (Q.map b) ProbDist.uniform
  apply le_trans _ hf
  unfold CommonPrivateCode.averageError
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, one_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Fintype.sum_prod_type, Fintype.sum_unique]
  exact Finset.sum_le_sum (fun m _ => hc (default, m))

end InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation
