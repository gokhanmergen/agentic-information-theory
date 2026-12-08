import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.Input

/-! Sparse integer linear forms compile to the frozen dense bit-mask tables. -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability

open InfoTheory.Problems.LinearInformationInequalityDecidability
open scoped BigOperators

abbrev IntegerTerm := ℕ × SignedCode

private def coefficientSum (terms : List IntegerTerm) (m : ℕ) : SignedCode :=
  terms.foldr (fun t a => if t.1 = m then t.2.add a else a) (0, 0)

/-- Compile a list of integer coefficients, adding repeated masks. -/
abbrev compileTerms (arityPred : ℕ) (terms : List IntegerTerm) : IneqCode :=
  IneqCode.table arityPred (coefficientSum terms)

private theorem prim_coefficientSum : Primrec₂ coefficientSum := by
  change Primrec (fun x : List IntegerTerm × ℕ => coefficientSum x.1 x.2)
  let A := (List IntegerTerm × ℕ) × IntegerTerm × SignedCode
  have hmask : Primrec (fun x : A => x.2.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hf : Primrec₂ (fun (x : List IntegerTerm × ℕ) (p : IntegerTerm × SignedCode) =>
      if p.1.1 = x.2 then p.1.2.add p.2 else p.2) :=
    (Primrec.ite (Primrec.eq.comp hmask (Primrec.snd.comp Primrec.fst))
      (SignedCode.prim_add.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)).to₂
  exact Primrec.list_foldr Primrec.fst (Primrec.const (0, 0)) hf

theorem prim_compileTerms : Primrec₂ compileTerms := by
  change Primrec (fun x : ℕ × List IntegerTerm => compileTerms x.1 x.2)
  exact IneqCode.prim_table Primrec.fst (prim_coefficientSum.comp₂ (Primrec.snd.comp₂ Primrec₂.left) Primrec₂.right)

private theorem evaluate_compileTerms_cons (a : ℕ) (t : IntegerTerm) (xs : List IntegerTerm)
    (h : Finset (Fin (a + 1)) → ℝ) (ht : t.1 < 2 ^ (a + 1)) :
    (compileTerms a (t :: xs)).evaluate h =
      (t.2.value : ℝ) * h (maskSubset (a + 1) t.1) + (compileTerms a xs).evaluate h := by
  classical
  let T : Fin (2 ^ (a + 1)) := ⟨t.1, ht⟩
  have hc (i : Fin (2 ^ (a + 1))) :
      (compileTerms a (t :: xs)).coefficients i =
        (if i = T then t.2.value else 0) + (compileTerms a xs).coefficients i := by
    have hi : t.1 = i.1 ↔ i = T := by
      change T.1 = i.1 ↔ i = T
      rw [eq_comm, Fin.ext_iff]
    simp only [IneqCode.coefficients, compileTerms, IneqCode.atMask_table _ i.2,
      coefficientSum, List.foldr_cons, hi]
    split_ifs <;> simp
  change (∑ i : Fin (2 ^ (a + 1)), ((compileTerms a (t :: xs)).coefficients i : ℝ) *
    h (maskSubset (a + 1) i.1)) = _
  simp only [hc, Int.cast_add, add_mul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single T]
  · simp [T]
  · intro i _ hi
    simp [hi]
  · simp

theorem evaluate_compileTerms (a : ℕ) (xs : List IntegerTerm) (h : Finset (Fin (a + 1)) → ℝ)
    (hx : ∀ t ∈ xs, t.1 < 2 ^ (a + 1)) :
    (compileTerms a xs).evaluate h =
      (xs.map (fun t => (t.2.value : ℝ) * h (maskSubset (a + 1) t.1))).sum := by
  induction xs with
  | nil =>
    change (∑ i : Fin (2 ^ (a + 1)), ((compileTerms a []).coefficients i : ℝ) *
      h (maskSubset (a + 1) i.1)) = 0
    apply Finset.sum_eq_zero
    intro i _
    have he : (compileTerms a []).atMask i.1 = (0, 0) :=
      IneqCode.atMask_table _ i.2
    simp [IneqCode.coefficients, he, SignedCode.value]
  | cons t xs ih =>
    rw [evaluate_compileTerms_cons a t xs h (hx t (by simp))]
    rw [ih (fun x hxm => hx x (by simp [hxm]))]
    rfl

/-- Enumerate the mask-coefficient pairs of a frozen input. -/
def termsOf (c : IneqCode) : List IntegerTerm :=
  (List.range (2 ^ c.arity)).map fun m => (m, c.atMask m)

theorem prim_termsOf : Primrec termsOf := by
  have hp : Primrec (fun n : ℕ => 2 ^ n) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 2) Primrec.id
  exact Primrec.list_map (Primrec.list_range.comp (hp.comp IneqCode.prim_arity))
    (Primrec₂.pair.comp₂ Primrec₂.right IneqCode.prim_atMask)

/-- Place two encoded inequalities in consecutive, disjoint blocks. -/
abbrev joinCodes (c d : IneqCode) : IneqCode :=
  compileTerms (c.1 + (d.1 + 1)) (termsOf c ++
    (termsOf d).map fun t => (2 ^ c.arity * t.1, t.2))

theorem prim_joinCodes : Primrec₂ joinCodes := by
  change Primrec (fun x : IneqCode × IneqCode => joinCodes x.1 x.2)
  have hp : Primrec (fun n : ℕ => 2 ^ n) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 2) Primrec.id
  have hn : Primrec (fun x : IneqCode × IneqCode => x.1.1 + (x.2.1 + 1)) :=
    Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (IneqCode.prim_arity.comp Primrec.snd)
  have hl : Primrec (fun x : IneqCode × IneqCode => 2 ^ x.1.arity) :=
    hp.comp (IneqCode.prim_arity.comp Primrec.fst)
  have hr : Primrec (fun x : IneqCode × IneqCode => (termsOf x.2).map
      (fun t => (2 ^ x.1.arity * t.1, t.2))) :=
    Primrec.list_map (prim_termsOf.comp Primrec.snd)
      ((Primrec.nat_mul.comp (hl.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
        (Primrec.snd.comp Primrec.snd)).to₂
  exact prim_compileTerms.comp hn (Primrec.list_append.comp (prim_termsOf.comp Primrec.fst) hr)

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for theoremName in [
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.prim_compileTerms,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.evaluate_compileTerms,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.prim_joinCodes] do
    for axiomName in ← Lean.collectAxioms theoremName do
      unless allowed.contains axiomName do
        throwError "Non-standard axiom {axiomName} in {theoremName}"
