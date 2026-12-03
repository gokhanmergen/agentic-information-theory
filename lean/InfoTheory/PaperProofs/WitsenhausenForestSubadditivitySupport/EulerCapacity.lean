import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.ScheduleCapacity
import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.FractionalRate
import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.GroupedEntropy
import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.PackingEntropy
import Mathlib.Algebra.Order.Floor.Semiring

open InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Problems.GraphEntropySubadditivity
open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.WitsenhausenForestSubadditivity

section ForestColoring

variable {L R V : Type*} [Fintype L] [Fintype R] [Fintype V] [Nonempty V]

private noncomputable def edgeIndex (E : Finset (L × R)) : E ≃ Fin E.card :=
  (Fintype.equivFin E).trans (finCongr (Fintype.card_coe _))

private noncomputable def scheduleDegree (E : Finset (L × R)) : L ⊕ R → ℕ :=
  Sum.elim (leftDegree E) (rightDegree E)

private noncomputable def scheduleRestriction (E : Finset (L × R)) :
    (b : L ⊕ R) → (Fin E.card → V) → Fin (scheduleDegree E b) → V
  | .inl i, x, j => x (edgeIndex E ((leftFiberEquiv E i).symm j).val)
  | .inr i, x, j => x (edgeIndex E ((rightFiberEquiv E i).symm j).val)

private noncomputable def scheduleGraph (F G : SimpleGraph V) (E : Finset (L × R)) :
    (b : L ⊕ R) → SimpleGraph (Fin (scheduleDegree E b) → V)
  | .inl i => strongPower F (leftDegree E i)
  | .inr j => strongPower G (rightDegree E j)

private theorem forest_separates_edge (F G : SimpleGraph V) (E : Finset (L × R))
    (hE : (bipartiteGraph E).IsAcyclic) {x y : Fin E.card → V}
    (hxy : (strongPower (graphUnion F G) E.card).Adj x y) :
    ∃ b, (scheduleGraph F G E b).Adj (scheduleRestriction E b x) (scheduleRestriction E b y) := by
  by_contra! hbad
  let Active (e : E) := x (edgeIndex E e) ≠ y (edgeIndex E e)
  let P : Set (L ⊕ R) := {b | Sum.elim
    (fun i => ∃ e : E, e.val.1 = i ∧ Active e)
    (fun j => ∃ e : E, e.val.2 = j ∧ Active e) b}
  let first (e : E) := x (edgeIndex E e)
  let second (e : E) := y (edgeIndex E e)
  have hCoord (e : E) (he : Active e) : F.Adj (first e) (second e) ∨ G.Adj (first e) (second e) :=
    (hxy.2 (edgeIndex E e)).resolve_left he
  have hleft (i : L) (hi : Sum.inl i ∈ P) :
      ∃ e : E, e.val.1 = i ∧ Active e ∧ ¬ F.Adj (first e) (second e) := by
    obtain ⟨e₀, h₀, hne₀⟩ := hi
    have hne : scheduleRestriction E (.inl i) x ≠ scheduleRestriction E (.inl i) y := by
      intro he
      have he' := congrFun he (leftFiberEquiv E i ⟨e₀, h₀⟩)
      exact hne₀ (by simpa [scheduleRestriction] using he')
    have hw : ∃ j : Fin (leftDegree E i),
        scheduleRestriction E (.inl i) x j ≠ scheduleRestriction E (.inl i) y j ∧
        ¬ F.Adj (scheduleRestriction E (.inl i) x j) (scheduleRestriction E (.inl i) y j) := by
      by_contra! hn
      exact hbad (.inl i) ⟨hne, fun j => or_iff_not_imp_left.mpr (hn j)⟩
    obtain ⟨j, hj, hj'⟩ := hw
    let e := (leftFiberEquiv E i).symm j
    exact ⟨e.val, e.prop, hj, hj'⟩
  have hright (j : R) (hj : Sum.inr j ∈ P) :
      ∃ e : E, e.val.2 = j ∧ Active e ∧ ¬ G.Adj (first e) (second e) := by
    obtain ⟨e₀, h₀, hne₀⟩ := hj
    have hne : scheduleRestriction E (.inr j) x ≠ scheduleRestriction E (.inr j) y := by
      intro he
      have he' := congrFun he (rightFiberEquiv E j ⟨e₀, h₀⟩)
      exact hne₀ (by simpa [scheduleRestriction] using he')
    have hw : ∃ k : Fin (rightDegree E j),
        scheduleRestriction E (.inr j) x k ≠ scheduleRestriction E (.inr j) y k ∧
        ¬ G.Adj (scheduleRestriction E (.inr j) x k) (scheduleRestriction E (.inr j) y k) := by
      by_contra! hn
      exact hbad (.inr j) ⟨hne, fun k => or_iff_not_imp_left.mpr (hn k)⟩
    obtain ⟨k, hk, hk'⟩ := hw
    let e := (rightFiberEquiv E j).symm k
    exact ⟨e.val, e.prop, hk, hk'⟩
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hxy.1
  let e := (edgeIndex E).symm k
  have he : Active e := by simpa [Active, e] using hk
  have : Nonempty E := ⟨e⟩
  choose! f hf using hleft
  choose! g hg using hright
  let N : L ⊕ R → L ⊕ R := Sum.elim (fun i => .inr (f i).val.2) (fun j => .inl (g j).val.1)
  have hnleft (i : L) (hi : Sum.inl i ∈ P) : N (.inl i) ∈ P := ⟨f i, rfl, (hf i hi).2.1⟩
  have hnright (j : R) (hj : Sum.inr j ∈ P) : N (.inr j) ∈ P := ⟨g j, rfl, (hg j hj).2.1⟩
  refine not_isAcyclic_of_nxt (bipartiteGraph E) P (Set.toFinite P)
    ⟨.inl e.val.1, e, rfl, he⟩ N ?_ ?_ ?_ hE
  · rintro (i | j) hx
    · exact hnleft i hx
    · exact hnright j hx
  · rintro (i | j) hx
    · change (i, (f i).val.2) ∈ E
      rw [show (i, (f i).val.2) = (f i).val from Prod.ext (hf i hx).1.symm rfl]
      exact (f i).prop
    · change ((g j).val.1, j) ∈ E
      rw [show ((g j).val.1, j) = (g j).val from Prod.ext rfl (hg j hx).1.symm]
      exact (g j).prop
  · rintro (i | j) hx hh
    · let j := (f i).val.2
      have hj : Sum.inr j ∈ P := hnleft i hx
      have hEq : f i = g j := by
        apply Subtype.ext
        exact Prod.ext ((hf i hx).1.trans (Sum.inl_injective hh).symm) (hg j hj).1.symm
      have hF := (hf i hx).2.2
      have hG : ¬ G.Adj (first (f i)) (second (f i)) := hEq ▸ (hg j hj).2.2
      exact (hCoord _ (hf i hx).2.1).elim hF hG
    · let i := (g j).val.1
      have hi : Sum.inl i ∈ P := hnright j hx
      have hEq : g j = f i := by
        apply Subtype.ext
        exact Prod.ext (hf i hi).1.symm ((hg j hx).1.trans (Sum.inr_injective hh).symm)
      have hG := (hg j hx).2.2
      have hF : ¬ F.Adj (first (g j)) (second (g j)) := hEq ▸ (hf i hi).2.2
      exact (hCoord _ (hg j hx).2.1).elim hF hG

/-- The finite product-cover inequality in Theorem 2(a). -/
theorem forest_schedule_fractional (F G : SimpleGraph V) (E : Finset (L × R))
    (hE : (bipartiteGraph E).IsAcyclic) :
    fractionalChromatic (strongPower (graphUnion F G) E.card) ≤
      (∏ i, fractionalChromatic (strongPower F (leftDegree E i))) *
        (∏ j, fractionalChromatic (strongPower G (rightDegree E j))) := by
  have h := fractionalChromatic_le_product (scheduleGraph F G E) (scheduleRestriction E)
    (fun _ _ => forest_separates_edge F G E hE)
  rw [Fintype.prod_sum_type] at h
  convert h using 2
  · apply Finset.prod_congr rfl
    intro i _
    rfl
  · apply Finset.prod_congr rfl
    intro j _
    rfl

/-- Finite Euler schedule for the fractional chromatic bound. -/
theorem euler_schedule_fractional (F G : SimpleGraph V) {d : L → ℕ} {e : R → ℕ} {K : ℕ}
    (hdpos : ∀ i, 0 < d i) (hepos : ∀ j, 0 < e j)
    (hd : ∑ i, d i = K) (he : ∑ j, e j = K)
    (hbudget : K + 1 ≤ Fintype.card L + Fintype.card R) :
    fractionalChromatic (strongPower (graphUnion F G) K) ≤
      (∏ i, fractionalChromatic (strongPower F (d i))) *
        (∏ j, fractionalChromatic (strongPower G (e j))) := by
  let l := (Fintype.equivFin L).symm
  let r := (Fintype.equivFin R).symm
  obtain ⟨E, hcard, hE, hl, hr⟩ := lemma2_bipartite_forest (d ∘ l) (e ∘ r)
    (fun i => hdpos (l i)) (fun i => hepos (r i)) ((Equiv.sum_comp l d).trans hd)
    ((Equiv.sum_comp r e).trans he) hbudget
  have h := forest_schedule_fractional F G E hE
  rw [hcard, show leftDegree E = d ∘ l from funext hl, show rightDegree E = e ∘ r from funext hr] at h
  rwa [show (∏ i, fractionalChromatic (strongPower F ((d ∘ l) i))) =
      ∏ i, fractionalChromatic (strongPower F (d i)) from Equiv.prod_comp l
        (fun i => fractionalChromatic (strongPower F (d i))),
    show (∏ j, fractionalChromatic (strongPower G ((e ∘ r) j))) =
      ∏ j, fractionalChromatic (strongPower G (e j)) from Equiv.prod_comp r
        (fun j => fractionalChromatic (strongPower G (e j)))] at h


/-- The forest product-cover estimate for finite graph entropy. The word
on each vertex of the schedule has precisely its assigned iid block law. -/
theorem forest_schedule_kornerGraphEntropy [DecidableEq V]
    (packing : ∀ k : ℕ, CKLMSPacking (Fin k → V))
    (F G : SimpleGraph V) (P : ProbDist V) (E : Finset (L × R))
    (hE : (bipartiteGraph E).IsAcyclic) :
    kornerGraphEntropy (strongPower (graphUnion F G) E.card) (iidDist P E.card) ≤
      (∑ i, kornerGraphEntropy (strongPower F (leftDegree E i)) (iidDist P (leftDegree E i))) +
        (∑ j, kornerGraphEntropy (strongPower G (rightDegree E j)) (iidDist P (rightDegree E j))) := by
  classical
  have hP (b : L ⊕ R) :
      (iidDist P E.card).map (scheduleRestriction E b) = iidDist P (scheduleDegree E b) := by
    cases b with
    | inl i =>
        let e : Fin (leftDegree E i) ↪ Fin E.card :=
          ⟨fun j => edgeIndex E ((leftFiberEquiv E i).symm j).val, by
            intro j k h
            exact (leftFiberEquiv E i).symm.injective
              (Subtype.ext ((edgeIndex E).injective h))⟩
        exact iidDist_map_restriction P e
    | inr i =>
        let e : Fin (rightDegree E i) ↪ Fin E.card :=
          ⟨fun j => edgeIndex E ((rightFiberEquiv E i).symm j).val, by
            intro j k h
            exact (rightFiberEquiv E i).symm.injective
              (Subtype.ext ((edgeIndex E).injective h))⟩
        exact iidDist_map_restriction P e
  have h := kornerGraphEntropy_le_sum_of_block_maps (packing E.card)
    (fun b => packing (scheduleDegree E b)) (strongPower (graphUnion F G) E.card)
    (iidDist P E.card) (scheduleGraph F G E) (fun b => iidDist P (scheduleDegree E b))
    (scheduleRestriction E) hP (fun _ _ => forest_separates_edge F G E hE)
  rw [Fintype.sum_sum_type] at h
  convert h using 2
  · apply Finset.sum_congr rfl
    intro i _
    rfl
  · apply Finset.sum_congr rfl
    intro j _
    rfl

private theorem euler_schedule_kornerGraphEntropy [DecidableEq V]
    (packing : ∀ k : ℕ, CKLMSPacking (Fin k → V))
    (F G : SimpleGraph V) (P : ProbDist V) {d : L → ℕ} {e : R → ℕ} {K : ℕ}
    (hdpos : ∀ i, 0 < d i) (hepos : ∀ j, 0 < e j)
    (hd : ∑ i, d i = K) (he : ∑ j, e j = K)
    (hbudget : K + 1 ≤ Fintype.card L + Fintype.card R) :
    kornerGraphEntropy (strongPower (graphUnion F G) K) (iidDist P K) ≤
      (∑ i, kornerGraphEntropy (strongPower F (d i)) (iidDist P (d i))) +
        ∑ j, kornerGraphEntropy (strongPower G (e j)) (iidDist P (e j)) := by
  let l := (Fintype.equivFin L).symm
  let r := (Fintype.equivFin R).symm
  obtain ⟨E, hcard, hE, hl, hr⟩ := lemma2_bipartite_forest (d ∘ l) (e ∘ r)
    (fun i => hdpos (l i)) (fun i => hepos (r i)) ((Equiv.sum_comp l d).trans hd)
    ((Equiv.sum_comp r e).trans he) hbudget
  have h := forest_schedule_kornerGraphEntropy packing F G P E hE
  rw [hcard, show leftDegree E = d ∘ l from funext hl, show rightDegree E = e ∘ r from funext hr] at h
  rwa [show (∑ i, kornerGraphEntropy (strongPower F ((d ∘ l) i)) (iidDist P ((d ∘ l) i))) =
      ∑ i, kornerGraphEntropy (strongPower F (d i)) (iidDist P (d i)) from Equiv.sum_comp l
        (fun i => kornerGraphEntropy (strongPower F (d i)) (iidDist P (d i))),
    show (∑ j, kornerGraphEntropy (strongPower G ((e ∘ r) j)) (iidDist P ((e ∘ r) j))) =
      ∑ j, kornerGraphEntropy (strongPower G (e j)) (iidDist P (e j)) from Equiv.sum_comp r
        (fun j => kornerGraphEntropy (strongPower G (e j)) (iidDist P (e j)))] at h

end ForestColoring

variable {V W : Type*} [Fintype V] [Fintype W]

private def size {M : ℕ} (i : Fin M) : ℕ := i.val + 1

private noncomputable def repetitions {M : ℕ} (a : Fin M → ℝ) (N : ℕ) (i : Fin M) : ℕ :=
  ⌊(N : ℝ) * a i / size i⌋₊

private noncomputable def excess {M : ℕ} (a : Fin M → ℝ) (N : ℕ) : ℕ :=
  N + 1 - ∑ i, size i * repetitions a N i

private abbrev Blocks {M : ℕ} (a : Fin M → ℝ) (N : ℕ) :=
  Fin (excess a N) ⊕ (Σ i : Fin M, Fin (repetitions a N i))

private noncomputable def degree {M : ℕ} (a : Fin M → ℝ) (N : ℕ) :
    Blocks a N → ℕ := Sum.elim (fun _ => 1) (fun t => size t.1)

private theorem degree_pos {M : ℕ} (a : Fin M → ℝ) (N : ℕ) (i : Blocks a N) :
    0 < degree a N i := by cases i <;> simp [degree, size]

private theorem weighted_repetitions_le {M : ℕ} {a : Fin M → ℝ} {N : ℕ}
    (ha : ∀ i, 0 ≤ a i) (ha₁ : ∑ i, a i = 1) :
    ∑ i, size i * repetitions a N i ≤ N := by
  have hs (i : Fin M) : 0 < (size i : ℝ) := by simp [size]; positivity
  have hterm i : (size i : ℝ) * repetitions a N i ≤ (N : ℝ) * a i := by
    have h : (repetitions a N i : ℝ) ≤ (N : ℝ) * a i / size i :=
      Nat.floor_le (div_nonneg (mul_nonneg (Nat.cast_nonneg N) (ha i)) (hs i).le)
    have h' := (le_div_iff₀ (hs i)).mp h
    rwa [mul_comm] at h'
  have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  rw [← Finset.mul_sum, ha₁, mul_one] at h
  exact_mod_cast h

private theorem degree_sum {M : ℕ} {a : Fin M → ℝ} (N : ℕ)
    (ha : ∀ i, 0 ≤ a i) (ha₁ : ∑ i, a i = 1) :
    ∑ i, degree a N i = N + 1 := by
  have h := weighted_repetitions_le (N := N) ha ha₁
  simp only [Fintype.sum_sum_type, degree, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Fintype.sum_sigma]
  change excess a N + (∑ i, repetitions a N i * size i) = N + 1
  have hcomm : (∑ i, repetitions a N i * size i) = ∑ i, size i * repetitions a N i :=
    Finset.sum_congr rfl fun i _ => Nat.mul_comm _ _
  rw [hcomm]
  unfold excess
  omega

private theorem blocks_card_lower {M : ℕ} {a : Fin M → ℝ} (N : ℕ)
    (ha : ∀ i, 0 ≤ a i) (ha₁ : ∑ i, a i = 1) :
    1 + (N : ℝ) * ∑ i, a i / size i ≤ Fintype.card (Blocks a N) := by
  have hweighted := weighted_repetitions_le (N := N) ha ha₁
  have hfloor i : (repetitions a N i : ℝ) ≤ (N : ℝ) * a i / size i :=
    Nat.floor_le (div_nonneg (mul_nonneg (by positivity) (ha i)) (by positivity))
  have hsum : (∑ i, ((size i : ℝ) - 1) * repetitions a N i) ≤
      ∑ i, ((size i : ℝ) - 1) * ((N : ℝ) * a i / size i) := by
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left (hfloor i) (by simp [size])
  have hs i : ((size i : ℝ) - 1) * ((N : ℝ) * a i / size i) =
      (N : ℝ) * a i - (N : ℝ) * (a i / size i) := by
    have hp : (size i : ℝ) ≠ 0 := by change ((i.val + 1 : ℕ) : ℝ) ≠ 0; positivity
    field_simp
    <;> ring
  simp_rw [hs, Finset.sum_sub_distrib, ← Finset.mul_sum, ha₁, mul_one,
    sub_mul, one_mul] at hsum
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
  rw [Finset.sum_sub_distrib] at hsum
  push_cast
  rw [excess, Nat.cast_sub (by omega)]
  push_cast
  linarith

private theorem euler_counts {M N : ℕ} {a : Fin M → ℝ} {b : Fin N → ℝ} (k : ℕ)
    (ha : ∀ i, 0 ≤ a i) (ha₁ : ∑ i, a i = 1)
    (hb : ∀ i, 0 ≤ b i) (hb₁ : ∑ i, b i = 1)
    (hEuler : 1 ≤ (∑ i, a i / size i) + ∑ j, b j / size j) :
    k + 1 + 1 ≤ Fintype.card (Blocks a k) + Fintype.card (Blocks b k) := by
  have ha' := blocks_card_lower k ha ha₁
  have hb' := blocks_card_lower k hb hb₁
  have he := mul_le_mul_of_nonneg_left hEuler (show 0 ≤ (k : ℝ) by positivity)
  exact_mod_cast (show (k : ℝ) + 1 + 1 ≤
    (Fintype.card (Blocks a k) : ℝ) + Fintype.card (Blocks b k) by linarith)

private theorem schedule_fin {L R : Type*} [Fintype L] [Fintype R]
    (G : SimpleGraph V) (H : SimpleGraph W) (d : L → ℕ) (e : R → ℕ) {K : ℕ}
    (hdpos : ∀ i, 0 < d i) (hepos : ∀ j, 0 < e j)
    (hd : ∑ i, d i = K) (he : ∑ j, e j = K) (hbudget : K + 1 ≤ Fintype.card L + Fintype.card R) :
    (∏ i, indepNumber (strongPower G (d i))) * (∏ j, indepNumber (strongPower H (e j))) ≤
      indepNumber (strongPower (orProd G H) K) := by
  let l := (Fintype.equivFin L).symm
  let r := (Fintype.equivFin R).symm
  have hsumL := Equiv.sum_comp l d
  have hsumR := Equiv.sum_comp r e
  have h := euler_schedule_independence G H (d ∘ l) (e ∘ r)
    (fun i => hdpos (l i)) (fun i => hepos (r i))
    (hsumL.trans hd) (hsumR.trans he) hbudget
  change (∏ i, indepNumber (strongPower G (d (l i)))) *
    (∏ j, indepNumber (strongPower H (e (r j)))) ≤ _ at h
  rwa [Equiv.prod_comp l (fun i => indepNumber (strongPower G (d i))),
    Equiv.prod_comp r (fun j => indepNumber (strongPower H (e j)))] at h

private noncomputable def blockLog (G : SimpleGraph V) (n : ℕ) : ℝ :=
  Real.log (indepNumber (strongPower G n))

private theorem blockIndependence_pos [Nonempty V] (G : SimpleGraph V) (n : ℕ) :
    0 < indepNumber (strongPower G n) := by
  classical
  let x : Fin n → V := fun _ => Classical.choice ‹Nonempty V›
  have h : IsIndepSet (strongPower G n) ({x} : Finset (Fin n → V)) := by
    simp [IsIndepSet]
  exact Nat.succ_le_iff.mp (by simpa using card_le_indepNumber h)

private theorem blockLog_nonneg [Nonempty V] (G : SimpleGraph V) (n : ℕ) : 0 ≤ blockLog G n :=
  Real.log_nonneg (by exact_mod_cast blockIndependence_pos G n)

private theorem sum_block_log_ge [Nonempty V] {M : ℕ} (G : SimpleGraph V)
    (a : Fin M → ℝ) (k : ℕ) :
    (k : ℝ) * (∑ i, a i / size i * blockLog G (size i)) - ∑ i : Fin M, blockLog G (size i) ≤
      ∑ i : Blocks a k, blockLog G (degree a k i) := by
  have h i : ((k : ℝ) * a i / size i - 1) * blockLog G (size i) ≤
      (repetitions a k i : ℝ) * blockLog G (size i) := by
    apply mul_le_mul_of_nonneg_right _ (blockLog_nonneg G _)
    unfold repetitions
    linarith [Nat.lt_floor_add_one ((k : ℝ) * a i / size i)]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h i
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib] at hsum
  have hl : (∑ i : Fin M, (k * a i / size i) * blockLog G (size i)) =
      (k : ℝ) * ∑ i : Fin M, a i / size i * blockLog G (size i) := by
    simp_rw [Finset.mul_sum, mul_div_assoc, mul_assoc]
  rw [hl] at hsum
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma, degree, Sum.elim_inl, Sum.elim_inr,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact hsum.trans (le_add_of_nonneg_left (mul_nonneg (by positivity) (blockLog_nonneg G _)))

private theorem pow_log_capacity_bound [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) {K : ℕ} (hK : 0 < K) {L R : Type*}
    [Fintype L] [Fintype R] (d : L → ℕ) (e : R → ℕ)
    (h : (∏ i, indepNumber (strongPower G (d i))) *
      (∏ j, indepNumber (strongPower H (e j))) ≤ indepNumber (strongPower (orProd G H) K)) :
    (∑ i, blockLog G (d i)) + (∑ j, blockLog H (e j)) ≤
      (K : ℝ) * Real.log (shannonCapacity (orProd G H)) := by
  let P : ℝ := ∏ i, (indepNumber (strongPower G (d i)) : ℝ)
  let Q : ℝ := ∏ j, (indepNumber (strongPower H (e j)) : ℝ)
  have hG i : 0 < (indepNumber (strongPower G (d i)) : ℝ) := by
    exact_mod_cast blockIndependence_pos G (d i)
  have hH j : 0 < (indepNumber (strongPower H (e j)) : ℝ) := by
    exact_mod_cast blockIndependence_pos H (e j)
  have hp : 0 < P := Finset.prod_pos fun i _ => hG i
  have hq : 0 < Q := Finset.prod_pos fun j _ => hH j
  have hKpos : 0 < (K : ℝ) := by exact_mod_cast hK
  have hcap := indepNumber_strongPower_rpow_le_shannonCapacity (orProd G H) hK
  have h' : (P * Q) ^ (1 / (K : ℝ)) ≤ shannonCapacity (orProd G H) := by
    refine (Real.rpow_le_rpow (mul_pos hp hq).le ?_ (by positivity)).trans hcap
    dsimp [P, Q]
    exact_mod_cast h
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos (mul_pos hp hq) _) h'
  rw [Real.log_rpow (mul_pos hp hq), Real.log_mul hp.ne' hq.ne', one_div_mul_eq_div] at hlog
  have hpLog : Real.log P = ∑ i, blockLog G (d i) :=
    Real.log_prod (fun i _ => (hG i).ne')
  have hqLog : Real.log Q = ∑ j, blockLog H (e j) :=
    Real.log_prod (fun j _ => (hH j).ne')
  rw [hpLog, hqLog] at hlog
  have h' := (div_le_iff₀ hKpos).mp hlog
  rwa [mul_comm] at h'

/-- Theorem 2(c) for nonempty finite vertex sets and every pair of finitely supported
distributions satisfying the Euler condition. The index `i` represents size `i+1`. -/
private theorem euler_capacity_bound_nonempty [Nonempty V] [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W)
    {M N : ℕ} (a : Fin M → ℝ) (b : Fin N → ℝ)
    (ha : ∀ i, 0 ≤ a i) (ha₁ : ∑ i, a i = 1)
    (hb : ∀ i, 0 ≤ b i) (hb₁ : ∑ i, b i = 1)
    (hEuler : 1 ≤ (∑ i, a i / (i.val + 1 : ℕ)) + ∑ j, b j / (j.val + 1 : ℕ)) :
    (∏ i, (indepNumber (strongPower G (i.val + 1)) : ℝ) ^ (a i / (i.val + 1 : ℕ))) *
      (∏ j, (indepNumber (strongPower H (j.val + 1)) : ℝ) ^ (b j / (j.val + 1 : ℕ))) ≤
      shannonCapacity (orProd G H) := by
  let A := ∑ i, a i / size i * blockLog G (size i)
  let B := ∑ j, b j / size j * blockLog H (size j)
  let E := (∑ i : Fin M, blockLog G (size i)) + ∑ j : Fin N, blockLog H (size j)
  let C := Real.log (shannonCapacity (orProd G H))
  have hbound (k : ℕ) : (k : ℝ) * (A + B - C) ≤ C + E := by
    have hf := schedule_fin G H (degree a k) (degree b k)
      (degree_pos a k) (degree_pos b k) (degree_sum k ha ha₁) (degree_sum k hb hb₁)
      (euler_counts k ha ha₁ hb hb₁ hEuler)
    have h := pow_log_capacity_bound G H (Nat.succ_pos k) _ _ hf
    have hA := sum_block_log_ge G a k
    have hB := sum_block_log_ge H b k
    push_cast at h
    dsimp [A, B, E, C]
    linarith
  have hAB : A + B ≤ C := by
    by_contra! h
    obtain ⟨k, hk⟩ := exists_nat_gt ((C + E) / (A + B - C))
    have hf := (div_lt_iff₀ (sub_pos.mpr h)).mp hk
    exact (not_lt_of_ge (hbound k)) (by simpa [mul_comm] using hf)
  have hg i : 0 < (indepNumber (strongPower G (size (i : Fin M))) : ℝ) := by
    exact_mod_cast blockIndependence_pos G (size i)
  have hh j : 0 < (indepNumber (strongPower H (size (j : Fin N))) : ℝ) := by
    exact_mod_cast blockIndependence_pos H (size j)
  have eqG : (∏ i : Fin M, (indepNumber (strongPower G (size i)) : ℝ) ^
      (a i / (size i : ℕ))) = Real.exp A := by
    simp only [A, blockLog, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro i hi
    rw [Real.rpow_def_of_pos (hg i), mul_comm]
  have eqH : (∏ j : Fin N, (indepNumber (strongPower H (size j)) : ℝ) ^
      (b j / (size j : ℕ))) = Real.exp B := by
    simp only [B, blockLog, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro j hj
    rw [Real.rpow_def_of_pos (hh j), mul_comm]
  change (∏ i, (indepNumber (strongPower G (size i)) : ℝ) ^ (a i / size i)) *
    (∏ j, (indepNumber (strongPower H (size j)) : ℝ) ^ (b j / size j)) ≤ _
  rw [eqG, eqH, ← Real.exp_add]
  have hC : 0 < shannonCapacity (orProd G H) := zero_lt_one.trans_le (one_le_shannonCapacity _)
  exact (Real.exp_le_exp.mpr hAB).trans (Real.exp_log hC).le


private theorem capacity_product_zero_of_isEmpty [IsEmpty V] (G : SimpleGraph V)
    {M : ℕ} (a : Fin M → ℝ) (ha : ∑ i, a i = 1) :
    (∏ i, (indepNumber (strongPower G (size i)) : ℝ) ^ (a i / (size i : ℕ))) = 0 := by
  have hpos : ∃ i, 0 < a i := by
    by_contra! h
    have hz := Finset.sum_nonpos (fun i (_ : i ∈ Finset.univ) => h i)
    linarith
  obtain ⟨i, hi⟩ := hpos
  letI : IsEmpty (Fin (size i) → V) := ⟨fun x => isEmptyElim (x ⟨0, Nat.succ_pos _⟩)⟩
  have hz : indepNumber (strongPower G (size i)) = 0 :=
    Nat.eq_zero_of_le_zero (by simpa using indepNumber_le_card (strongPower G (size i)))
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [hz, Nat.cast_zero]
  exact Real.zero_rpow (ne_of_gt (div_pos hi (by dsimp [size]; positivity)))

/-- Theorem 2(c) for all finite factor graphs and every finitely supported pair of
block-size probability laws. Index `i : Fin M` stands for positive size `i.val + 1`. -/
theorem theorem2c_euler_capacity (G : SimpleGraph V) (H : SimpleGraph W)
    {M N : ℕ} (a : Fin M → ℝ) (b : Fin N → ℝ)
    (ha : ∀ i, 0 ≤ a i) (ha₁ : ∑ i, a i = 1)
    (hb : ∀ j, 0 ≤ b j) (hb₁ : ∑ j, b j = 1)
    (hEuler : 1 ≤ (∑ i, a i / (i.val + 1 : ℕ)) + ∑ j, b j / (j.val + 1 : ℕ)) :
    (∏ i, (indepNumber (strongPower G (i.val + 1)) : ℝ) ^ (a i / (i.val + 1 : ℕ))) *
      (∏ j, (indepNumber (strongPower H (j.val + 1)) : ℝ) ^ (b j / (j.val + 1 : ℕ))) ≤
      shannonCapacity (orProd G H) := by
  change (∏ i, (indepNumber (strongPower G (size i)) : ℝ) ^ (a i / (size i : ℕ))) *
    (∏ j, (indepNumber (strongPower H (size j)) : ℝ) ^ (b j / (size j : ℕ))) ≤ _
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [capacity_product_zero_of_isEmpty G a ha₁, zero_mul]
    exact shannonCapacity_nonneg _
  rcases isEmpty_or_nonempty W with hW | hW
  · rw [capacity_product_zero_of_isEmpty H b hb₁, mul_zero]
    exact shannonCapacity_nonneg _
  exact euler_capacity_bound_nonempty G H a b ha ha₁ hb hb₁ hEuler

private theorem sum_block_cost_le {M : ℕ} (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j)
    (a : Fin M → ℝ) (k : ℕ) (ha : ∀ i, 0 ≤ a i) (ha₁ : ∑ i, a i = 1) :
    (∑ i : Blocks a k, f (degree a k i)) ≤
      (k : ℝ) * (∑ i, a i / size i * f (size i)) + (1 + ∑ i : Fin M, (size i : ℝ)) * f 1 := by
  have hweighted := weighted_repetitions_le (N := k) ha ha₁
  have hfloor i : (repetitions a k i : ℝ) ≤ (k : ℝ) * a i / size i :=
    Nat.floor_le (div_nonneg (mul_nonneg (by positivity) (ha i)) (by positivity))
  have hexcess : (excess a k : ℝ) ≤ 1 + ∑ i : Fin M, (size i : ℝ) := by
    have hlo i : (k : ℝ) * a i - size i ≤ (size i : ℝ) * repetitions a k i := by
      have hpos : 0 < (size i : ℝ) := by simp [size]; positivity
      have hterm := mul_le_mul_of_nonneg_left
        (Nat.lt_floor_add_one ((k : ℝ) * a i / size i)).le hpos.le
      dsimp only [repetitions]
      rw [mul_add, mul_one, mul_div_cancel₀ _ hpos.ne'] at hterm
      linarith
    have hh := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hlo i
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ha₁, mul_one] at hh
    unfold excess
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith
  have hterms := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_right (hfloor i) (hf (size i))
  have hmul : (∑ i : Fin M, ((k : ℝ) * a i / size i) * f (size i)) =
      (k : ℝ) * ∑ i, a i / size i * f (size i) := by
    simp_rw [Finset.mul_sum, mul_div_assoc, mul_assoc]
  rw [hmul] at hterms
  have he := mul_le_mul_of_nonneg_right hexcess (hf 1)
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma, degree, Sum.elim_inl, Sum.elim_inr,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

private noncomputable def fractionalBlockLog [Nonempty V] (G : SimpleGraph V) (n : ℕ) : ℝ :=
  log2 (fractionalChromatic (strongPower G n))

private theorem fractionalBlockLog_nonneg [Nonempty V] (G : SimpleGraph V) (n : ℕ) :
    0 ≤ fractionalBlockLog G n :=
  div_nonneg (Real.log_nonneg (one_le_fractionalChromatic _)) (Real.log_pos (by norm_num)).le

/-- Theorem 2(a) for every nonempty finite vertex set and arbitrary real
finite-support block-size laws satisfying the Euler–forest condition. -/
theorem theorem2a_euler_rate [Nonempty V] (F G : SimpleGraph V)
    {M N : ℕ} (a : Fin M → ℝ) (b : Fin N → ℝ)
    (ha : ∀ i, 0 ≤ a i) (ha₁ : ∑ i, a i = 1)
    (hb : ∀ i, 0 ≤ b i) (hb₁ : ∑ i, b i = 1)
    (hEuler : 1 ≤ (∑ i, a i / (i.val + 1 : ℕ)) + ∑ j, b j / (j.val + 1 : ℕ)) :
    witsenhausenRate (graphUnion F G) ≤
      (∑ i, a i * fractionalBlockRate F (i.val+1)) +
        ∑ j, b j * fractionalBlockRate G (j.val+1) := by
  let A := ∑ i, a i / size i * fractionalBlockLog F (size i)
  let B := ∑ j, b j / size j * fractionalBlockLog G (size j)
  let R := witsenhausenRate (graphUnion F G)
  let E := (1 + ∑ i : Fin M, (size i : ℝ)) * fractionalBlockLog F 1 +
    (1 + ∑ j : Fin N, (size j : ℝ)) * fractionalBlockLog G 1
  have hbound (k : ℕ) : (k : ℝ) * (R - (A + B)) ≤ E - R := by
    have hs := euler_schedule_fractional F G
      (degree_pos a k) (degree_pos b k) (degree_sum k ha ha₁) (degree_sum k hb hb₁)
      (euler_counts k ha ha₁ hb hb₁ hEuler)
    have hpos (G : SimpleGraph V) (t : ℕ) :
        0 < fractionalChromatic (strongPower G t) :=
      zero_lt_one.trans_le (one_le_fractionalChromatic _)
    have hp : 0 < ∏ i : Blocks a k, fractionalChromatic (strongPower F (degree a k i)) :=
      Finset.prod_pos fun i _ => hpos F _
    have hq : 0 < ∏ j : Blocks b k, fractionalChromatic (strongPower G (degree b k j)) :=
      Finset.prod_pos fun j _ => hpos G _
    have hlog := log₂_le_log₂ (hpos (graphUnion F G) (k+1)) hs
    rw [log₂_mul hp hq] at hlog
    have hprod (H : SimpleGraph V) {T : Type} [Fintype T] (d : T → ℕ) :
        log2 (∏ i, fractionalChromatic (strongPower H (d i))) =
          ∑ i, fractionalBlockLog H (d i) := by
      unfold fractionalBlockLog log2
      rw [Real.log_prod (fun i _ => (hpos H (d i)).ne'), Finset.sum_div]
    rw [hprod F (degree a k), hprod G (degree b k)] at hlog
    have hA := sum_block_cost_le (fractionalBlockLog F) (fractionalBlockLog_nonneg F) a k ha ha₁
    have hB := sum_block_cost_le (fractionalBlockLog G) (fractionalBlockLog_nonneg G) b k hb hb₁
    have hK : (0 : ℝ) < ((k+1 : ℕ) : ℝ) := by positivity
    have hrate₀ := witsenhausenRate_le_fractionalBlockRate (graphUnion F G) (Nat.succ_pos k)
    change R ≤ fractionalBlockLog (graphUnion F G) (k+1) / ((k+1 : ℕ) : ℝ) at hrate₀
    have hrate := (le_div_iff₀ hK).mp hrate₀
    change fractionalBlockLog (graphUnion F G) (k+1) ≤
      (∑ i, fractionalBlockLog F (degree a k i)) + (∑ j, fractionalBlockLog G (degree b k j)) at hlog
    push_cast at hrate
    dsimp [A, B, R, E]
    linarith
  have hAB : R ≤ A + B := by
    by_contra! h
    obtain ⟨k, hk⟩ := exists_nat_gt ((E-R) / (R-(A+B)))
    have hf := (div_lt_iff₀ (sub_pos.mpr h)).mp hk
    exact (not_lt_of_ge (hbound k)) (by simpa [mul_comm] using hf)
  have hA : A = ∑ i, a i * fractionalBlockRate F (i.val+1) := by
    unfold A fractionalBlockRate fractionalBlockLog
    exact Finset.sum_congr rfl fun i _ => by
      simp only [size, div_mul_eq_mul_div, mul_div_assoc] <;> rfl
  have hB : B = ∑ j, b j * fractionalBlockRate G (j.val+1) := by
    unfold B fractionalBlockRate fractionalBlockLog
    exact Finset.sum_congr rfl fun j _ => by
      simp only [size, div_mul_eq_mul_div, mul_div_assoc] <;> rfl
  rwa [hA, hB] at hAB


private noncomputable def blockGraphEntropy [DecidableEq V] (G : SimpleGraph V)
    (P : ProbDist V) (n : ℕ) : ℝ :=
  kornerGraphEntropy (strongPower G n) (iidDist P n)

/-- The paper's distribution-dependent block rate in bits per letter. -/
noncomputable def graphEntropyBlockRate [DecidableEq V] (G : SimpleGraph V)
    (P : ProbDist V) (n : ℕ) : ℝ := blockGraphEntropy G P n / (n : ℝ)

private theorem blockGraphEntropy_nonneg [DecidableEq V] (G : SimpleGraph V)
    (P : ProbDist V) (n : ℕ) : 0 ≤ blockGraphEntropy G P n := by
  unfold blockGraphEntropy kornerGraphEntropy
  apply Real.sInf_nonneg
  rintro _ ⟨Q, _, _, rfl⟩
  exact mutualInfo_nonneg Q

/-- Theorem 2(b), with the base-2 graph entropy of each finite strong block.
The literature inputs are Körner's OR-power coding theorem (1973, Prague
proceedings, pp. 411–425) and the vertex-packing formula of Csiszár, Körner,
Lovász, Marton and Simonyi (Combinatorica 10(1), 1990, Lemma 8).
Their complete statements are encoded by `KornerCoding` and `CKLMSPacking`
and instantiated on finite word alphabets. -/
theorem theorem2b_euler_entropy [Nonempty V] [DecidableEq V]
    (coding : ∀ k : ℕ, KornerCoding (Fin k → V))
    (packing : ∀ k : ℕ, CKLMSPacking (Fin k → V))
    (F G : SimpleGraph V) (P : ProbDist V)
    {M N : ℕ} (a : Fin M → ℝ) (b : Fin N → ℝ)
    (ha : ∀ i, 0 ≤ a i) (ha₁ : ∑ i, a i = 1)
    (hb : ∀ i, 0 ≤ b i) (hb₁ : ∑ i, b i = 1)
    (hEuler : 1 ≤ (∑ i, a i / (i.val + 1 : ℕ)) + ∑ j, b j / (j.val + 1 : ℕ)) :
    complementaryGraphEntropy (graphUnion F G) P ≤
      (∑ i, a i * graphEntropyBlockRate F P (i.val+1)) +
        ∑ j, b j * graphEntropyBlockRate G P (j.val+1) := by
  let A := ∑ i, a i / size i * blockGraphEntropy F P (size i)
  let B := ∑ j, b j / size j * blockGraphEntropy G P (size j)
  let R := complementaryGraphEntropy (graphUnion F G) P
  let E := (1 + ∑ i : Fin M, (size i : ℝ)) * blockGraphEntropy F P 1 +
    (1 + ∑ j : Fin N, (size j : ℝ)) * blockGraphEntropy G P 1
  have hbound (k : ℕ) : (k : ℝ) * (R - (A + B)) ≤ E - R := by
    have hs := euler_schedule_kornerGraphEntropy packing F G P
      (degree_pos a k) (degree_pos b k) (degree_sum k ha ha₁) (degree_sum k hb hb₁)
      (euler_counts k ha ha₁ hb hb₁ hEuler)
    change blockGraphEntropy (graphUnion F G) P (k+1) ≤
      (∑ i, blockGraphEntropy F P (degree a k i)) + (∑ j, blockGraphEntropy G P (degree b k j)) at hs
    have hA := sum_block_cost_le (blockGraphEntropy F P) (blockGraphEntropy_nonneg F P) a k ha ha₁
    have hB := sum_block_cost_le (blockGraphEntropy G P) (blockGraphEntropy_nonneg G P) b k hb hb₁
    have hK : (0 : ℝ) < ((k+1 : ℕ) : ℝ) := by positivity
    have hrate₀ := coEntropy_le_grouped_korner (graphUnion F G) P (Nat.succ_pos k) (coding (k+1))
    change R ≤ blockGraphEntropy (graphUnion F G) P (k+1) / ((k+1 : ℕ) : ℝ) at hrate₀
    have hrate := (le_div_iff₀ hK).mp hrate₀
    push_cast at hrate
    dsimp [A, B, R, E]
    linarith
  have hAB : R ≤ A + B := by
    by_contra! h
    obtain ⟨k, hk⟩ := exists_nat_gt ((E-R) / (R-(A+B)))
    have hf := (div_lt_iff₀ (sub_pos.mpr h)).mp hk
    exact (not_lt_of_ge (hbound k)) (by simpa [mul_comm] using hf)
  have hA : A = ∑ i, a i * graphEntropyBlockRate F P (i.val+1) := by
    unfold A graphEntropyBlockRate blockGraphEntropy
    exact Finset.sum_congr rfl fun i _ => by
      simp only [size, div_mul_eq_mul_div, mul_div_assoc] <;> rfl
  have hB : B = ∑ j, b j * graphEntropyBlockRate G P (j.val+1) := by
    unfold B graphEntropyBlockRate blockGraphEntropy
    exact Finset.sum_congr rfl fun j _ => by
      simp only [size, div_mul_eq_mul_div, mul_div_assoc] <;> rfl
  rwa [hA, hB] at hAB

end InfoTheory.PaperProofs.WitsenhausenForestSubadditivity
