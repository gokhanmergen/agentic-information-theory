import InfoTheory.Solutions.MacWithFeedbackSupport.LikelihoodPacking

open scoped BigOperators

namespace InfoTheory.Solutions.MacWithFeedbackSupport

open InfoTheory.Bridge (iidDist weakTypicalSet map_comp_eq sum_pmf_mul_comp aep_typical_prob_tendsto_one)

variable {A : Type*} [Fintype A]

open Classical in
/-- Applying a map coordinatewise to independently sampled symbols preserves the
independence and pushes forward their common law. -/
theorem iidDist_map_symbols {Y : Type*} [Fintype Y] (P : ProbDist A) (n : ℕ) (f : A → Y) :
    (iidDist P n).map (fun x i => f (x i)) = iidDist (P.map f) n := by
  unfold ProbDist.map iidDist
  congr 1
  funext y
  trans ∑ x : Fin n → A, ∏ i : Fin n, if f (x i) = y i then P.pmf (x i) else 0
  · refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : (fun i => f (x i)) = y
    · subst y
      simp
    · simp only [h, ite_false]
      obtain ⟨i, hi⟩ : ∃ i, f (x i) ≠ y i := by
        by_contra! hh
        exact h (funext hh)
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm
  · exact (Fintype.prod_sum (fun i a => if f a = y i then P.pmf a else 0)).symm

open Classical in
private theorem projected_not_typical_le {Y : Type*} [Fintype Y] (P : ProbDist A) (f : A → Y)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N,
      (∑ x : Fin n → A, if (fun i => f (x i)) ∉ weakTypicalSet (P.map f) n ε then
        (iidDist P n).pmf x else 0) ≤ δ := by
  obtain ⟨N, hN⟩ := aep_typical_prob_tendsto_one (P.map f) hε hδ
  refine ⟨N, fun n hn => ?_⟩
  let S := weakTypicalSet (P.map f) n ε
  let Q := iidDist (P.map f) n
  have h := sum_pmf_mul_comp (iidDist P n) (fun x i => f (x i))
    (fun y => if y ∉ S then (1 : ℝ) else 0)
  rw [iidDist_map_symbols] at h
  simp_rw [mul_ite, mul_one, mul_zero, ← Finset.sum_filter] at h
  have hcomp := Finset.sum_add_sum_compl S Q.pmf
  rw [Q.sum_one] at hcomp
  have he : (Finset.univ.filter (fun y => y ∉ S)) = Sᶜ := by ext y; simp
  rw [he] at h
  simp_rw [← Finset.sum_filter]
  change _ ≤ δ
  rw [h]
  dsimp only [S, Q] at hcomp
  linarith only [hN n hn, hcomp]

open Classical in
/-- An independent word is jointly typical with all of a finite family of its
deterministic projections, with probability tending to one. -/
theorem aep_all_projections {I : Type*} [Fintype I] {Y : I → Type*} [∀ i, Fintype (Y i)]
    (P : ProbDist A) (f : ∀ i, A → Y i) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N,
      1 - δ ≤ ∑ x ∈ Finset.univ.filter
        (fun x : Fin n → A => ∀ i, (fun j => f i (x j)) ∈ weakTypicalSet (P.map (f i)) n ε),
          (iidDist P n).pmf x := by
  let τ := δ / ((Fintype.card I : ℝ) + 1)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  choose N hN using fun i => projected_not_typical_le P (f i) hε hτ
  refine ⟨Finset.univ.sup N, fun n hn => ?_⟩
  let good (x : Fin n → A) : Prop := ∀ i, (fun j => f i (x j)) ∈ weakTypicalSet (P.map (f i)) n ε
  let p := iidDist P n
  let failure (x : Fin n → A) (i : I) : ℝ :=
    if (fun j => f i (x j)) ∉ weakTypicalSet (P.map (f i)) n ε then p.pmf x else 0
  have hpoint (x : Fin n → A) : (if good x then 0 else p.pmf x) ≤ ∑ i, failure x i := by
    by_cases hx : good x
    · rw [ite_eq_left hx]
      exact Finset.sum_nonneg fun i _ => by dsimp [failure]; split_ifs <;> first | exact p.nonneg _ | exact le_rfl
    · rw [ite_eq_right hx]
      obtain ⟨i, hi⟩ : ∃ i, (fun j => f i (x j)) ∉ weakTypicalSet (P.map (f i)) n ε := by
        by_contra! hh
        exact hx hh
      refine (show p.pmf x = failure x i by simp [failure, hi]).le.trans ?_
      exact Finset.single_le_sum (fun j _ => by dsimp [failure]; split_ifs <;> first
        | exact p.nonneg _
        | exact le_rfl) (Finset.mem_univ i)
  have hbad : (∑ x, if good x then 0 else p.pmf x) ≤ δ := calc
    _ ≤ ∑ x, ∑ i, failure x i := Finset.sum_le_sum fun x _ => hpoint x
    _ = ∑ i, ∑ x, failure x i := Finset.sum_comm
    _ ≤ ∑ i : I, τ := Finset.sum_le_sum fun i _ => hN i n ((Finset.le_sup (Finset.mem_univ i)).trans hn)
    _ ≤ δ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp [τ]
      rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (Fintype.card I : ℝ) + 1)]
      nlinarith only [hδ.le]
  have hmass : (∑ x ∈ Finset.univ.filter good, p.pmf x) + (∑ x, if good x then 0 else p.pmf x) = 1 := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib, ← p.sum_one]
    exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
  change 1 - δ ≤ ∑ x ∈ Finset.univ.filter good, p.pmf x
  linarith only [hbad, hmass]

end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  for decl in [``InfoTheory.Solutions.MacWithFeedbackSupport.iidDist_map_symbols,
      ``InfoTheory.Solutions.MacWithFeedbackSupport.aep_all_projections] do
    for ax in ← collectAxioms decl do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError m!"{decl} depends on non-standard axiom {ax}"
