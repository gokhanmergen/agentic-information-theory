import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.Recursion
import Mathlib.Computability.Primrec.List

/-!
# Computability of the Dowling-geometry reduction

The source data distinguish the family construction, the simplification algorithm, and the
entropy-membership comparison proved by the group-embedding theorem. The target uses the
integer matroid penalty and disjoint sum. The proof below checks that the same total map reduces
the word problem to the three strict predicates and its complement to the two tight predicates.
-/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability

variable {Word Raw Matroid Code : Type*}
variable [Primcodable Word] [Primcodable Raw] [Primcodable Matroid] [Primcodable Code]

/-- The group-theoretic input consists of a computable nonempty family and a computable
simplification. A missing simplified geometry represents an almost-entropic degenerate member. -/
structure DowlingFamilies (wordProblem : Word → Prop) where
  family : Word → List Raw
  computable_family : Computable family
  nonempty_family : ∀ w, family w ≠ []
  simplify : Raw → Option Matroid
  prim_simplify : Primrec simplify
  almostEntropic : Matroid → Prop
  embedding : ∀ w, ¬ wordProblem w ↔ ∃ x ∈ family w,
    (simplify x).elim True almostEntropic

/-- The target operations needed by the finite-family reduction. -/
structure DowlingPenalties (almostEntropic : Matroid → Prop) where
  shannon : Code → Prop
  strict : Code → Prop
  weak : Code → Prop
  boundary : Code → Prop
  zero : Code
  penalty : Matroid → Code
  join : Code → Code → Code
  shift : Code → ℕ → Code
  prim_penalty : Primrec penalty
  prim_join : Primrec₂ join
  prim_shift : Primrec₂ shift
  zero_shannon : shannon zero
  zero_not_strict : ¬ strict zero
  penalty_shannon : ∀ m, shannon (penalty m)
  penalty_strict : ∀ m, strict (penalty m) ↔ ¬ almostEntropic m
  join_shannon : ∀ a b, shannon a → shannon b → shannon (join a b)
  join_strict : ∀ a b, shannon a → shannon b →
    (strict (join a b) ↔ strict a ∧ strict b)
  boundary_iff : ∀ c, shannon c → (boundary c ↔ ¬ strict c)
  penalty_exists : ∀ c, strict c ↔ ∃ k, weak (shift c k)
  shift_mono : ∀ c i j, shannon c → i ≤ j → weak (shift c i) → weak (shift c j)

private def joinPenalty (zero : Code) (penalty : Matroid → Code) (join : Code → Code → Code)
    (m : Option Matroid) (tail : Option Code) : Option Code :=
  some (Option.casesOn m zero fun r => Option.casesOn tail (penalty r) (join (penalty r)))

private theorem prim_joinPenalty (zero : Code) {penalty : Matroid → Code}
    {join : Code → Code → Code} (hp : Primrec penalty) (hj : Primrec₂ join) :
    Primrec₂ (joinPenalty zero penalty join) := by
  change Primrec (fun a : Option Matroid × Option Code => joinPenalty zero penalty join a.1 a.2)
  unfold joinPenalty
  let S := Option Matroid × Option Code
  have hTail : Primrec (fun a : S × Matroid =>
      Option.casesOn (motive := fun _ => Code) a.1.2 (penalty a.2) (join (penalty a.2))) :=
    Primrec.option_casesOn (Primrec.snd.comp Primrec.fst) (hp.comp Primrec.snd)
      (hj.comp (hp.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd).to₂
  have hAll : Primrec (fun a : S =>
      Option.casesOn (motive := fun _ => Code) a.1 zero (fun r => Option.casesOn (motive := fun _ => Code) a.2 (penalty r) (join (penalty r)))) :=
    Primrec.option_casesOn Primrec.fst (Primrec.const zero) hTail.to₂
  exact Primrec.option_some.comp hAll

variable {almostEntropic : Matroid → Prop}
variable (T : DowlingPenalties (Code := Code) almostEntropic)

/-- The explicit right-associated disjoint sum. A degenerate member forces a zero output. -/
def familyPenalty (xs : List (Option Matroid)) : Code :=
  if xs.any (fun x => x.isNone) then T.zero
  else (xs.foldr (joinPenalty T.zero T.penalty T.join) none).getD T.zero

private theorem prim_familyPenalty : Primrec (familyPenalty T) := by
  have hf : Primrec (fun (xs : List (Option Matroid)) =>
      xs.foldr (joinPenalty T.zero T.penalty T.join) none) :=
    Primrec.list_foldr Primrec.id (Primrec.const none)
      ((prim_joinPenalty T.zero T.prim_penalty T.prim_join).comp
        (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  have ha : Primrec (fun xs : List (Option Matroid) => xs.any (fun x => !x.isSome)) :=
    Primrec.list_any Primrec.id (Primrec.not.comp (Primrec.option_isSome.comp Primrec.snd)).to₂
  refine (Primrec.cond ha (Primrec.const T.zero)
    (Primrec.option_getD.comp hf (Primrec.const T.zero))).of_eq fun xs => ?_
  have he : (fun x : Option Matroid => !x.isSome) = fun x => x.isNone :=
    funext fun x => by cases x <;> rfl
  simp [familyPenalty, he, Bool.cond_eq_ite]

private theorem foldr_joinPenalty_spec {xs : List (Option Matroid)}
    (hx : xs ≠ []) (hn : ∀ m ∈ xs, ∃ a, m = some a) :
    ∃ c, xs.foldr (joinPenalty T.zero T.penalty T.join) none = some c ∧ T.shannon c ∧
      (T.strict c ↔ ∀ m ∈ xs, ¬ m.elim True almostEntropic) := by
  induction xs with
  | nil => exact (hx rfl).elim
  | cons m xs ih =>
    obtain ⟨a, rfl⟩ := hn m (by simp)
    cases xs with
    | nil =>
      refine ⟨T.penalty a, rfl, T.penalty_shannon a, ?_⟩
      simpa using T.penalty_strict a
    | cons m' xs =>
      obtain ⟨c, hc, hcSh, hcStrict⟩ := ih (by simp) (fun m hm => hn m (by simp [hm]))
      refine ⟨T.join (T.penalty a) c, ?_, T.join_shannon _ _ (T.penalty_shannon a) hcSh, ?_⟩
      · change joinPenalty T.zero T.penalty T.join (some a)
          ((m' :: xs).foldr (joinPenalty T.zero T.penalty T.join) none) = _
        rw [hc]
        rfl
      · rw [T.join_strict _ _ (T.penalty_shannon a) hcSh, T.penalty_strict a, hcStrict]
        simp

theorem familyPenalty_spec {xs : List (Option Matroid)} (hx : xs ≠ []) :
    T.shannon (familyPenalty T xs) ∧
      (T.strict (familyPenalty T xs) ↔ ∀ m ∈ xs, ¬ m.elim True almostEntropic) := by
  by_cases hnone : none ∈ xs
  · have hany : (xs.any fun x => x.isNone) = true :=
      List.any_eq_true.mpr ⟨none, hnone, rfl⟩
    simp only [familyPenalty, hany, ite_true]
    refine ⟨T.zero_shannon, ⟨fun h => (T.zero_not_strict h).elim, fun h => ?_⟩⟩
    exact (h none hnone trivial).elim
  · have hsome (m) (hm : m ∈ xs) : ∃ a, m = some a := by
      cases m with
      | none => exact (hnone hm).elim
      | some a => exact ⟨a, rfl⟩
    have hany : (xs.any fun x => x.isNone) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨m, hm, he⟩ := List.any_eq_true.mp h
      obtain ⟨a, rfl⟩ := hsome m hm
      cases he
    obtain ⟨c, hc, hs, hst⟩ := foldr_joinPenalty_spec T hx hsome
    simpa [familyPenalty, hany, hc] using And.intro hs hst

variable {wordProblem : Word → Prop}
variable (D : DowlingFamilies (Raw := Raw) (Matroid := Matroid) wordProblem)
variable (T : DowlingPenalties (Code := Code) D.almostEntropic)

/-- Simplify the source family, use the zero branch for degenerate members, and take the
disjoint sum of the remaining matroid penalties. -/
def reduceWord (w : Word) : Code := familyPenalty T ((D.family w).map D.simplify)

theorem computable_reduceWord : Computable (reduceWord D T) :=
  (prim_familyPenalty T).to_comp.comp
    ((Primrec.list_map Primrec.id (D.prim_simplify.comp Primrec.snd).to₂).to_comp.comp
      D.computable_family)

theorem reduceWord_spec (w : Word) :
    T.shannon (reduceWord D T w) ∧ (wordProblem w ↔ T.strict (reduceWord D T w)) := by
  have hlist : (D.family w).map D.simplify ≠ [] := by simpa using D.nonempty_family w
  obtain ⟨hs, ht⟩ := familyPenalty_spec T hlist
  refine ⟨hs, Iff.trans ?_ ht.symm⟩
  rw [← not_not (a := wordProblem w), D.embedding w]
  simp only [not_exists, not_and]
  constructor
  · rintro h m hm hp
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
    exact h a ha hp
  · intro h a ha
    exact h _ (List.mem_map.mpr ⟨a, ha, rfl⟩)

theorem word_manyOne (w : Word) :
    (wordProblem w ↔ T.strict (reduceWord D T w)) ∧
    (wordProblem w ↔ T.shannon (reduceWord D T w) ∧ T.strict (reduceWord D T w)) ∧
    (wordProblem w ↔ T.shannon (reduceWord D T w) ∧ ∃ k, T.weak (T.shift (reduceWord D T w) k)) ∧
    (¬ wordProblem w ↔ T.shannon (reduceWord D T w) ∧ ¬ T.strict (reduceWord D T w)) ∧
    (¬ wordProblem w ↔ T.boundary (reduceWord D T w)) := by
  obtain ⟨hs, h⟩ := reduceWord_spec D T w
  exact ⟨h, h.trans (and_iff_right hs).symm,
    h.trans ((T.penalty_exists _).trans (and_iff_right hs).symm),
    (not_congr h).trans (and_iff_right hs).symm,
    (not_congr h).trans (T.boundary_iff _ hs).symm⟩

theorem reduction_consequences (hRe : REPred wordProblem) (hUndec : ¬ ComputablePred wordProblem) :
    (¬ CoREPred T.strict) ∧
    (¬ CoREPred fun c => T.shannon c ∧ T.strict c) ∧
    (¬ CoREPred fun c => T.shannon c ∧ ∃ k, T.weak (T.shift c k)) ∧
    (¬ REPred fun c => T.shannon c ∧ ¬ T.strict c) ∧
    (¬ REPred T.boundary) := by
  have hSource := not_core_of_re_of_not_computable hRe hUndec
  have hComp := computable_reduceWord D T
  refine ⟨not_core_of_reduction ⟨_, hComp, fun w => (word_manyOne D T w).1⟩ hSource,
    not_core_of_reduction ⟨_, hComp, fun w => (word_manyOne D T w).2.1⟩ hSource,
    not_core_of_reduction ⟨_, hComp, fun w => (word_manyOne D T w).2.2.1⟩ hSource, ?_, ?_⟩
  · intro h
    exact hSource ((re_preimage h hComp).of_eq fun w => (word_manyOne D T w).2.2.2.1.symm)
  · intro h
    exact hSource ((re_preimage h hComp).of_eq fun w => (word_manyOne D T w).2.2.2.2.symm)

/-- No computable procedure can bound the least valid penalties in the non-entropic branch. -/
theorem not_computable_penalty_bound (hRe : REPred wordProblem)
    (hUndec : ¬ ComputablePred wordProblem) (hWeak : CoREPred T.weak) :
    ¬ ∃ bound : Matroid → ℕ, Computable bound ∧
      ∀ m, ¬ D.almostEntropic m → ∃ k ≤ bound m, T.weak (T.shift (T.penalty m) k) := by
  rintro ⟨bound, hbound, hGood⟩
  have hEval : Computable (fun m => T.shift (T.penalty m) (bound m)) :=
    T.prim_shift.to_comp.comp T.prim_penalty.to_comp hbound
  have hMem : REPred D.almostEntropic := by
    refine (re_preimage hWeak hEval).of_eq fun m => ?_
    constructor
    · intro hBad
      by_contra hNot
      obtain ⟨k, hk, hv⟩ := hGood m hNot
      exact hBad (T.shift_mono _ _ _ (T.penalty_shannon m) hk hv)
    · intro hYes hValid
      exact ((T.penalty_strict m).1 ((T.penalty_exists _).2 ⟨bound m, hValid⟩)) hYes
  have hOpt : REPred (fun x : Option Matroid => x.elim True D.almostEntropic) := by
    obtain ⟨stage, hs, he⟩ := re_iff_stage.1 hMem
    let step (o : Option Matroid) (k : ℕ) : Bool := Option.casesOn o true fun m => stage m k
    have hstep : Computable₂ step := by
      change Computable (fun x : Option Matroid × ℕ => Option.casesOn (motive := fun _ => Bool) x.1 true fun m => stage m x.2)
      exact Computable.option_casesOn Computable.fst (Computable.const true)
        (hs.comp Computable.snd (Computable.snd.comp Computable.fst)).to₂
    refine re_iff_stage.2 ⟨step, hstep, fun o => ?_⟩
    cases o
    · simp [step]
    · exact he _
  have hp := re_exists_mem_list (re_preimage hOpt D.prim_simplify.to_comp)
  exact not_core_of_re_of_not_computable hRe hUndec
    ((re_preimage hp D.computable_family).of_eq fun w => (D.embedding w).symm)

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for theoremName in [
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.familyPenalty_spec,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.computable_reduceWord,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.reduceWord_spec,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.reduction_consequences,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.not_computable_penalty_bound] do
    for axiomName in ← Lean.collectAxioms theoremName do
      unless allowed.contains axiomName do
        throwError "Non-standard axiom {axiomName} in {theoremName}"
