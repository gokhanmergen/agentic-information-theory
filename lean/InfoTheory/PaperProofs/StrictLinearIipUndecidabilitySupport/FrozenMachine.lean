import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.Input
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.Recursion
import InfoTheory.Known.Certificates.LinearInformationInequalityDecidability

/-!
# From the frozen machine to partial-recursive predicates

A bounded simulation uses a list of tape writes and signed positions. The simulation and
translation to the frozen unary input are primitive recursive over ordinary natural-number codes.
-/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability

open InfoTheory.Problems.LinearInformationInequalityDecidability

private abbrev ConfigCode := ℕ × SignedCode × List (SignedCode × Bool)

private def samePlace (i j : SignedCode) : Bool := i.1 + j.2 == j.1 + i.2

private theorem samePlace_spec (i j : SignedCode) :
    samePlace i j = true ↔ i.value = j.value := by
  simp only [samePlace, beq_iff_eq, SignedCode.value]
  omega

private theorem prim_samePlace : Primrec₂ samePlace :=
  Primrec.beq.comp₂ (Primrec.nat_add.comp₂ (Primrec.fst.comp₂ Primrec₂.left)
    (Primrec.snd.comp₂ Primrec₂.right))
    (Primrec.nat_add.comp₂ (Primrec.fst.comp₂ Primrec₂.right)
      (Primrec.snd.comp₂ Primrec₂.left))

private def readTape (inp : List Bool) (updates : List (SignedCode × Bool))
    (i : SignedCode) : Bool :=
  updates.foldr (fun cell old => if samePlace i cell.1 then cell.2 else old)
    (if i.2 ≤ i.1 then inp.getD (i.1 - i.2) false else false)

private theorem prim_readTape :
    Primrec (fun x : List Bool × List (SignedCode × Bool) × SignedCode => readTape x.1 x.2.1 x.2.2) := by
  let A := List Bool × List (SignedCode × Bool) × SignedCode
  have hl : Primrec (fun x : A => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hr : Primrec (fun x : A => x.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hstart : Primrec (fun x : A =>
      if x.2.2.2 ≤ x.2.2.1 then x.1.getD (x.2.2.1 - x.2.2.2) false else false) :=
    Primrec.ite (Primrec.nat_le.comp hr hl)
      ((Primrec.list_getD false).comp Primrec.fst (Primrec.nat_sub.comp hl hr))
      (Primrec.const false)
  have hwhere : Primrec (fun p : A × ((SignedCode × Bool) × Bool) =>
      samePlace p.1.2.2 p.2.1.1) :=
    prim_samePlace.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
  have hfold : Primrec₂ (fun (x : A) (p : (SignedCode × Bool) × Bool) =>
      if samePlace x.2.2 p.1.1 then p.1.2 else p.2) := by
    exact ((Primrec.cond hwhere (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).of_eq fun _ => by rw [Bool.cond_eq_ite]).to₂
  exact Primrec.list_foldr (Primrec.fst.comp Primrec.snd) hstart hfold

private def transition (M : TuringMachine) (q : ℕ) (b : Bool) : ℕ × Bool × Bool :=
  let table : List ((ℕ × Bool × Bool) × (ℕ × Bool × Bool)) := List.ofFn fun i : Fin M.numStates =>
    let pack (r : Fin M.numStates × Bool × Bool) := (r.1.1, r.2)
    (pack (M.trans i false), pack (M.trans i true))
  let row := table.getD q ((0, false, false), (0, false, false))
  if b then row.2 else row.1

private theorem transition_spec (M : TuringMachine) (q : Fin M.numStates) (b : Bool) :
    transition M q.1 b = ((M.trans q b).1.1, (M.trans q b).2) := by
  cases b <;> simp [transition, List.getD_eq_getElem?_getD, q.2]

private theorem prim_transition (M : TuringMachine) : Primrec₂ (transition M) := by
  change Primrec (fun x : ℕ × Bool => transition M x.1 x.2)
  unfold transition
  have hrow : Primrec (fun q : ℕ => (List.ofFn fun i : Fin M.numStates =>
      (((M.trans i false).1.1, (M.trans i false).2),
        ((M.trans i true).1.1, (M.trans i true).2))).getD q
        ((0, false, false), (0, false, false))) :=
    (Primrec.list_getD _).comp (Primrec.const _) Primrec.id
  refine (Primrec.cond Primrec.snd (Primrec.snd.comp (hrow.comp Primrec.fst))
    (Primrec.fst.comp (hrow.comp Primrec.fst))).of_eq fun x => ?_
  rw [Bool.cond_eq_ite]

private def simStep (M : TuringMachine) (inp : List Bool) (c : ConfigCode) : ConfigCode :=
  if c.1 = 0 then c else
    let r := transition M c.1 (readTape inp c.2.2 c.2.1)
    (r.1, (if r.2.2 then (c.2.1.1 + 1, c.2.1.2) else (c.2.1.1, c.2.1.2 + 1)),
      (c.2.1, r.2.1) :: c.2.2)

private theorem prim_simStep (M : TuringMachine) : Primrec₂ (simStep M) := by
  change Primrec (fun x : List Bool × ConfigCode => simStep M x.1 x.2)
  let A := List Bool × ConfigCode
  have hstate : Primrec (fun x : A => x.2.1) := Primrec.fst.comp Primrec.snd
  have hpos : Primrec (fun x : A => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hlist : Primrec (fun x : A => x.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hread : Primrec (fun x : A => readTape x.1 x.2.2.2 x.2.2.1) :=
    prim_readTape.comp (Primrec.fst.pair (hlist.pair hpos))
  have ht : Primrec (fun x : A => transition M x.2.1 (readTape x.1 x.2.2.2 x.2.2.1)) :=
    (prim_transition M).comp hstate hread
  have hmove : Primrec (fun x : A =>
      if (transition M x.2.1 (readTape x.1 x.2.2.2 x.2.2.1)).2.2 then
        (x.2.2.1.1 + 1, x.2.2.1.2) else (x.2.2.1.1, x.2.2.1.2 + 1)) := by
    have hleft := Primrec.fst.comp hpos
    have hright := Primrec.snd.comp hpos
    exact (Primrec.cond (Primrec.snd.comp (Primrec.snd.comp ht))
      ((Primrec.succ.comp hleft).pair hright)
      (hleft.pair (Primrec.succ.comp hright))).of_eq fun _ => by rw [Bool.cond_eq_ite]
  unfold simStep
  exact Primrec.ite (Primrec.eq.comp hstate (Primrec.const 0)) Primrec.snd
    ((Primrec.fst.comp ht).pair (hmove.pair
      (Primrec.list_cons.comp (hpos.pair (Primrec.fst.comp (Primrec.snd.comp ht))) hlist)))

private def initial (M : TuringMachine) (inp : List Bool) : TMConfig M :=
  ⟨⟨1, M.hpos⟩, 0, fun p => if 0 ≤ p then inp.getD p.toNat false else false⟩

private def agrees {M : TuringMachine} (inp : List Bool) (c : ConfigCode) (d : TMConfig M) : Prop :=
  c.1 = d.state.1 ∧ c.2.1.value = d.head ∧ ∀ i : SignedCode, readTape inp c.2.2 i = d.tape i.value

private theorem agrees_init (M : TuringMachine) (inp : List Bool) :
    agrees inp (1, (0, 0), []) (initial M inp) := by
  refine ⟨rfl, rfl, fun i => ?_⟩
  have hp : i.2 ≤ i.1 ↔ 0 ≤ i.value := by unfold SignedCode.value; omega
  have hn : i.1 - i.2 = i.value.toNat := by unfold SignedCode.value; omega
  simp [readTape, initial, hp, hn]

private theorem agrees_step {M : TuringMachine} {inp : List Bool} {c : ConfigCode} {d : TMConfig M}
    (h : agrees inp c d) : agrees inp (simStep M inp c) (tmStep M d) := by
  have hold := h
  obtain ⟨hq, hp, hread⟩ := h
  by_cases hz : d.state.1 = 0
  · simpa [simStep, tmStep, hq, hz] using hold
  · unfold simStep tmStep
    simp only [hq, hz, ite_false, hread, hp, transition_spec]
    let r := M.trans d.state (d.tape d.head)
    change agrees inp (r.1.1,
      (if r.2.2 then (c.2.1.1 + 1, c.2.1.2) else (c.2.1.1, c.2.1.2 + 1)),
      (c.2.1, r.2.1) :: c.2.2)
      ⟨r.1, (if r.2.2 then d.head + 1 else d.head - 1),
        fun i => if i = d.head then r.2.1 else d.tape i⟩
    refine ⟨rfl, ?_, fun i => ?_⟩
    · by_cases hr : r.2.2 = true
      · simp [hr, SignedCode.value] at hp ⊢
        omega
      · simp [hr, SignedCode.value] at hp ⊢
        omega
    · change (if samePlace i c.2.1 = true then r.2.1 else readTape inp c.2.2 i) = _
      simp [samePlace_spec, hp, hread i]

private def simRun (M : TuringMachine) (inp : List Bool) (t : ℕ) : ConfigCode :=
  Nat.rec (1, (0, 0), []) (fun _ c => simStep M inp c) t

private theorem prim_simRun (M : TuringMachine) : Primrec₂ (simRun M) :=
  Primrec.nat_rec (Primrec.const (1, (0, 0), []))
    ((prim_simStep M).comp₂ Primrec₂.left (Primrec.snd.comp₂ Primrec₂.right))

private theorem agrees_run (M : TuringMachine) (inp : List Bool) (t : ℕ) :
    agrees inp (simRun M inp t) (tmRun M t (initial M inp)) := by
  induction t with
  | zero => exact agrees_init M inp
  | succ t ih => exact agrees_step ih

/-- The output predicate of the frozen model is recursively enumerable. -/
theorem frozen_machine_output_re (M : TuringMachine) (b : Bool) :
    REPred fun inp => tmOutputs M inp b := by
  let stage (inp : List Bool) (t : ℕ) :=
    let c := simRun M inp t
    (c.1 == 0) && (readTape inp c.2.2 (0, 0) == b)
  have hc : Primrec₂ stage := by
    have hrun : Primrec (fun x : List Bool × ℕ => simRun M x.1 x.2) := prim_simRun M
    have hread : Primrec (fun x : List Bool × ℕ => readTape x.1 (simRun M x.1 x.2).2.2 (0, 0)) :=
      prim_readTape.comp (Primrec.fst.pair
        ((Primrec.snd.comp (Primrec.snd.comp hrun)).pair (Primrec.const (0, 0))))
    exact (Primrec.and.comp
      (Primrec.beq.comp (Primrec.fst.comp hrun) (Primrec.const 0))
      (Primrec.beq.comp hread (Primrec.const b))).to₂
  refine re_iff_stage.2 ⟨stage, hc.to_comp, fun inp => ?_⟩
  apply exists_congr
  intro t
  obtain ⟨hs, _, ht⟩ := agrees_run M inp t
  simp [stage, hs, ht (0, 0), SignedCode.value, initial]

private theorem prim_encNat : Primrec encNat := by
  have hrep : Primrec (fun n : ℕ => List.replicate n true) := by
    refine (Primrec.nat_rec₁ ([] : List Bool)
      (Primrec.list_cons.comp₂ (Primrec₂.const true) Primrec₂.right)).of_eq fun n => ?_
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, ih]
  exact Primrec.list_append.comp hrep (Primrec.const [false])

private def encodeSigned (z : SignedCode) : List Bool :=
  (z.1 < z.2 |> decide) :: encNat ((z.1 - z.2) + (z.2 - z.1))

private theorem encodeSigned_eq (z : SignedCode) : encodeSigned z = encInt z.value := by
  have hsign : z.1 < z.2 ↔ z.value < 0 := by unfold SignedCode.value; omega
  have habs : (z.1 - z.2) + (z.2 - z.1) = z.value.natAbs := by
    unfold SignedCode.value
    omega
  rw [InfoTheory.Known.Certificates.LinearInformationInequalityDecidability.encInt_eq]
  simp [encodeSigned, hsign, habs]

private theorem prim_encodeSigned : Primrec encodeSigned :=
  Primrec.list_cons.comp Primrec.nat_lt.decide
    (prim_encNat.comp (Primrec.nat_add.comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd)
      (Primrec.nat_sub.comp Primrec.snd Primrec.fst)))

private def freezeInput (c : IneqCode) : List Bool :=
  encNat c.arity ++ (List.range (2 ^ c.arity)).flatMap (fun m => encodeSigned (c.atMask m))

private theorem freezeInput_eq (c : IneqCode) :
    freezeInput c = encodeIneq c.arity c.coefficients := by
  simp only [freezeInput, encodeIneq, List.flatMap, encodeSigned_eq, List.ofFn_eq_map,
    IneqCode.coefficients]
  have hRange : (List.finRange (2 ^ c.arity)).map Fin.val = List.range (2 ^ c.arity) := by
    apply List.ext_getElem
    · simp
    · simp
  rw [← hRange, List.map_map]
  rfl

private theorem prim_freezeInput : Primrec freezeInput := by
  have hp : Primrec (fun n : ℕ => 2 ^ n) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 2) Primrec.id
  exact Primrec.list_append.comp (prim_encNat.comp IneqCode.prim_arity)
    (Primrec.list_flatMap (Primrec.list_range.comp (hp.comp IneqCode.prim_arity))
      (prim_encodeSigned.comp₂ IneqCode.prim_atMask))

/-- A decider in the exact frozen statement yields a computable weak-validity predicate. -/
theorem computable_weak_of_frozen_statement (h : Statement) : ComputablePred IIP := by
  obtain ⟨M, hM⟩ := h
  apply ComputablePred.computable_iff_re_compl_re'.2
  refine ⟨(re_preimage (frozen_machine_output_re M true) prim_freezeInput.to_comp).of_eq
    fun c => ?_, (re_preimage (frozen_machine_output_re M false) prim_freezeInput.to_comp).of_eq
    fun c => ?_⟩
  · rw [freezeInput_eq]
    exact (hM _ _).2
  · rw [freezeInput_eq]
    exact InfoTheory.Known.Certificates.LinearInformationInequalityDecidability.outputs_false_iff_of_spec
      M _ _ (hM _ _).1 (hM _ _).2

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for theoremName in [
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.frozen_machine_output_re,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.computable_weak_of_frozen_statement] do
    for axiomName in ← Lean.collectAxioms theoremName do
      unless allowed.contains axiomName do
        throwError "Non-standard axiom {axiomName} in {theoremName}"
