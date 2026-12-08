import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation
namespace ProjectivePlane

/-- Affine points `(x,y)` and one point at infinity for each affine direction.
`none` is the vertical direction. -/
abbrev Point (F : Type*) := (F × F) ⊕ Option F

/-- Affine lines `y = mx+b`, vertical lines indexed by `some x`, and the line at infinity
indexed by `none`. -/
abbrev Line (F : Type*) := (F × F) ⊕ Option F

variable {F : Type*} [Field F]

def incident : Point F → Line F → Prop
  | .inl (x, y), .inl (m, b) => y = m * x + b
  | .inl (x, _), .inr (some a) => x = a
  | .inl _, .inr none => False
  | .inr d, .inl (m, _) => d = some m
  | .inr d, .inr (some _) => d = none
  | .inr _, .inr none => True

theorem card_point [Fintype F] : Fintype.card (Point F) =
    Fintype.card F ^ 2 + Fintype.card F + 1 := by
  simp [Point, pow_two, add_assoc]

theorem card_line [Fintype F] : Fintype.card (Line F) =
    Fintype.card F ^ 2 + Fintype.card F + 1 := card_point

noncomputable def edges (F : Type*) [Field F] [Fintype F] : Finset (Point F × Line F) := by
  classical
  exact Finset.univ.filter (fun z => incident z.1 z.2)

@[simp] theorem mem_edges [Fintype F] (p : Point F) (l : Line F) :
    (p, l) ∈ edges F ↔ incident p l := by
  classical
  simp [edges]

private def lineAtPoint (p : Point F) (v : Option F) : Line F :=
  match p, v with
  | .inl (x, y), some m => .inl (m, y - m * x)
  | .inl (x, _), none => .inr (some x)
  | .inr (some m), some b => .inl (m, b)
  | .inr none, some x => .inr (some x)
  | .inr _, none => .inr none

private def pointOnLine (l : Line F) (v : Option F) : Point F :=
  match l, v with
  | .inl (m, b), some x => .inl (x, m * x + b)
  | .inl (m, _), none => .inr (some m)
  | .inr (some x), some y => .inl (x, y)
  | .inr (some _), none => .inr none
  | .inr none, d => .inr d

private theorem lineAtPoint_incident (p : Point F) (v : Option F) :
    incident p (lineAtPoint p v) := by
  rcases p with ⟨x,y⟩ | (_ | d)
  all_goals cases v <;> simp [lineAtPoint, incident, sub_eq_add_neg, add_comm, add_assoc]

private theorem pointOnLine_incident (l : Line F) (v : Option F) :
    incident (pointOnLine l v) l := by
  rcases l with ⟨m,b⟩ | (_ | x)
  all_goals cases v <;> simp [pointOnLine, incident]

/-- The (q+1) lines through a point, parameterized by a field element or one extra value. -/
noncomputable def lineAtPointEquiv (p : Point F) : Option F ≃ {l : Line F // incident p l} :=
  Equiv.ofBijective (fun v => ⟨lineAtPoint p v, lineAtPoint_incident p v⟩) (by
    constructor
    · intro u v h
      have hv := congrArg Subtype.val h
      rcases p with ⟨x,y⟩ | (_ | d)
      all_goals cases u <;> cases v <;> simp_all [lineAtPoint]
    · rintro ⟨l, hp⟩
      rcases p with ⟨x,y⟩ | (_ | d) <;> rcases l with ⟨m,b⟩ | (_ | a)
      all_goals simp only [incident, Option.some.injEq, reduceCtorEq] at hp
      all_goals try contradiction
      · refine ⟨some m, Subtype.ext ?_⟩
        simp only [lineAtPoint, Sum.inl.injEq, Prod.mk.injEq, true_and]
        linear_combination hp
      · exact ⟨none, Subtype.ext (by simp [lineAtPoint, hp])⟩
      · exact ⟨none, rfl⟩
      · exact ⟨some a, rfl⟩
      · exact ⟨some b, Subtype.ext (by simp [lineAtPoint, hp])⟩
      · exact ⟨none, rfl⟩)

/-- The (q+1) points on a line, parameterized by a field element or one extra value. -/
noncomputable def pointOnLineEquiv (l : Line F) : Option F ≃ {p : Point F // incident p l} :=
  Equiv.ofBijective (fun v => ⟨pointOnLine l v, pointOnLine_incident l v⟩) (by
    constructor
    · intro u v h
      have hv := congrArg Subtype.val h
      rcases l with ⟨m,b⟩ | (_ | x)
      all_goals cases u <;> cases v <;> simp_all [pointOnLine]
    · rintro ⟨p, hp⟩
      rcases l with ⟨m,b⟩ | (_ | a) <;> rcases p with ⟨x,y⟩ | (_ | d)
      all_goals simp only [incident, Option.some.injEq, reduceCtorEq] at hp
      all_goals try contradiction
      · exact ⟨some x, Subtype.ext (by simp [pointOnLine, hp])⟩
      · exact ⟨none, Subtype.ext (by simp [pointOnLine, hp])⟩
      · exact ⟨none, rfl⟩
      · exact ⟨some d, rfl⟩
      · exact ⟨some y, Subtype.ext (by simp [pointOnLine, hp])⟩
      · exact ⟨none, rfl⟩)

open Classical in
theorem card_linesAtPoint [Fintype F] (p : Point F) :
    (Finset.univ.filter (incident p)).card = Fintype.card F + 1 := by
  classical
  simpa [Fintype.card_subtype] using (Fintype.card_congr (lineAtPointEquiv p)).symm

open Classical in
theorem card_pointsOnLine [Fintype F] (l : Line F) :
    (Finset.univ.filter (fun p => incident p l)).card = Fintype.card F + 1 := by
  classical
  simpa [Fintype.card_subtype] using (Fintype.card_congr (pointOnLineEquiv l)).symm

private theorem affine_unique (x y x' y' : F) (hne : (x, y) ≠ (x', y')) :
    ∃! l, incident (.inl (x, y)) l ∧ incident (.inl (x', y')) l := by
  classical
  by_cases hx : x = x'
  · subst x'
    have hy : y ≠ y' := fun h => hne (by simp [h])
    refine ⟨.inr (some x), by simp [incident], ?_⟩
    rintro (⟨m,b⟩ | (_ | a)) ⟨h₁,h₂⟩
    · exact (hy (h₁.trans h₂.symm)).elim
    · exact h₁.elim
    · exact congrArg (fun a => Sum.inr (some a)) h₁.symm
  · let m := (y' - y) / (x' - x)
    have hdx : x' - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
    have hm : m * (x' - x) = y' - y := div_mul_cancel₀ _ hdx
    refine ⟨.inl (m, y - m * x), ?_, ?_⟩
    · constructor
      · simp [incident, add_sub_cancel]
      · simp only [incident]
        linear_combination -hm
    · rintro (⟨m',b'⟩ | (_ | a)) ⟨h₁,h₂⟩
      · change y = m' * x + b' at h₁
        change y' = m' * x' + b' at h₂
        have hm' : m' = m := (eq_div_iff hdx).mpr (by linear_combination h₁ - h₂)
        simp only [Sum.inl.injEq, Prod.mk.injEq, hm', true_and]
        rw [hm'] at h₁
        linear_combination -h₁
      · exact h₁.elim
      · exact (hx (h₁.trans h₂.symm)).elim

private theorem affine_infinity_unique (x y : F) (d : Option F) :
    ∃! l, incident (.inl (x, y)) l ∧ incident (.inr d) l := by
  rcases d with _ | m
  · refine ⟨.inr (some x), by simp [incident], ?_⟩
    rintro (⟨m,b⟩ | (_ | a)) ⟨h₁,h₂⟩
    · cases h₂
    · exact h₁.elim
    · exact congrArg (fun a => Sum.inr (some a)) h₁.symm
  · refine ⟨.inl (m, y - m * x), by simp [incident, add_sub_cancel], ?_⟩
    rintro (⟨s,b⟩ | (_ | a)) ⟨h₁,h₂⟩
    · obtain rfl : m = s := Option.some.inj h₂
      change y = m * x + b at h₁
      simp only [Sum.inl.injEq, Prod.mk.injEq, true_and]
      linear_combination -h₁
    · exact h₁.elim
    · cases h₂

/-- Two distinct points are incident to exactly one common line. -/
theorem unique_line {p p' : Point F} (hne : p ≠ p') :
    ∃! l, incident p l ∧ incident p' l := by
  rcases p with ⟨x,y⟩ | d <;> rcases p' with ⟨x',y'⟩ | d'
  · exact affine_unique x y x' y' (fun h => hne (congrArg Sum.inl h))
  · exact affine_infinity_unique x y d'
  · simpa only [and_comm] using affine_infinity_unique x' y' d
  · refine ⟨.inr none, ⟨trivial, trivial⟩, ?_⟩
    rintro (⟨m,b⟩ | (_ | a)) ⟨h₁,h₂⟩
    · exact (hne (congrArg Sum.inr (h₁.trans h₂.symm))).elim
    · rfl
    · exact (hne (congrArg Sum.inr (h₁.trans h₂.symm))).elim

open scoped BigOperators

open Classical in
/-- The row inner products of the incidence matrix are the entries of `q I + J`. -/
theorem incidence_gram [Fintype F] (p p' : Point F) :
    (∑ l : Line F, (if incident p l then (1 : ℝ) else 0) *
      (if incident p' l then (1 : ℝ) else 0)) =
      (if p = p' then (Fintype.card F : ℝ) else 0) + 1 := by
  have he (l : Line F) :
      (if incident p l then (1 : ℝ) else 0) * (if incident p' l then (1 : ℝ) else 0) =
        (if incident p l ∧ incident p' l then (1 : ℝ) else 0) := by
    by_cases h₁ : incident p l <;> by_cases h₂ : incident p' l <;> simp [h₁, h₂]
  simp_rw [he]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  by_cases h : p = p'
  · subst p'
    simpa using (show ((Finset.univ.filter (incident p)).card : ℝ) =
      (Fintype.card F : ℝ) + 1 by exact_mod_cast card_linesAtPoint p)
  · obtain ⟨l, hl, hu⟩ := unique_line h
    have heq : (Finset.univ.filter (fun a => incident p a ∧ incident p' a)) = {l} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ha => hu a ha, fun ha => ha.symm ▸ hl⟩
    simp [heq, h]

open Classical in
/-- Each vertex on the point side has the same degree, giving `M(q+1)` edges. -/
theorem card_edges [Fintype F] : (edges F).card =
    (Fintype.card F ^ 2 + Fintype.card F + 1) * (Fintype.card F + 1) := by
  rw [← card_point (F := F)]
  calc
    (edges F).card = ∑ z : Point F × Line F, if incident z.1 z.2 then 1 else 0 := by
      rw [← Finset.sum_filter]
      simp [edges]
    _ = ∑ p : Point F, (Fintype.card F + 1) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, card_linesAtPoint]
      rfl
    _ = _ := by simp

/-- Every prime power yields the corresponding cardinalities by constructing its finite field. -/
theorem exists_plane_over_prime_power (p n : ℕ) [Fact p.Prime] (hn : n ≠ 0) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F),
      Fintype.card (Point F) = (p ^ n)^2 + p ^ n + 1 ∧
      Fintype.card (Line F) = (p ^ n)^2 + p ^ n + 1 := by
  let : Fintype (GaloisField p n) := Fintype.ofFinite _
  refine ⟨GaloisField p n, inferInstance, inferInstance, ?_⟩
  have h : Fintype.card (GaloisField p n) = p ^ n := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p n hn]
  exact ⟨by rw [card_point, h], by rw [card_line, h]⟩

end ProjectivePlane
end InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation
