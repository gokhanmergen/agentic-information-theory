import InfoTheory.Problems.NoisyInteractiveCommunicationRate
import InfoTheory.Known.Entropy

/-!
# Noisy interactive coding: the frozen statement follows from capacity at least one

Two elementary facts about the frozen model `runAdaptiveNoisyViews`.

* `statement_of_capacity_ge_one`: if the frozen capacity `interactiveCapacityBSC ε` is at
  least `1` for all small `ε > 0`, the frozen `Statement` holds (with any constant). So in this
  model the `O(h(ε))` question is only non-trivial if the rate-`1` barrier cannot be broken.
* `listenerObs_*`: the round semantics. A listener cannot tell "the other party listens" from
  "the other party sends `false`", and at zero noise a listener observes exactly whether the
  other party sends `true` (binary multiplying channel).

`listenerObs` is the observation expression used verbatim for `obsB` (and, with the roles
swapped, `obsA`) in `runAdaptiveNoisyViews`; `obsB_eq_listenerObs` checks this by unfolding.
-/

namespace InfoTheory.PaperProofs.NoisyInteractiveCapacityOneReduction

open InfoTheory InfoTheory.Problems.NoisyInteractiveCommunicationRate

/-- If `C_int(ε) ≥ 1` on some interval `(0, ε₀)`, the frozen Statement holds. -/
theorem statement_of_capacity_ge_one
    (h : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 / 2 ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ → 1 ≤ interactiveCapacityBSC ε) :
    Statement := by
  obtain ⟨ε₀, h0, h1, hC⟩ := h
  refine ⟨1, ε₀, one_pos, h0, h1, fun ε hε hε' => ?_⟩
  have hb : 0 ≤ binaryEntropy ε :=
    InfoTheory.Known.binaryEntropy_nonneg hε.le (by linarith)
  have := hC ε hε hε'
  linarith

/-- Observation of a listener (`actSelf = none`) or a speaker, as in `runAdaptiveNoisyViews`. -/
def listenerObs (actOther actSelf : Option Bool) (errBit : Bool) : Option Bool :=
  match actOther, actSelf with
  | _, some _ => none
  | some a, none => some (xor a errBit)
  | none, none => some errBit

/-- The model's Bob-observation in round `t` is `listenerObs` applied to the two actions. -/
theorem obsB_eq_listenerObs {kX kY kR N : ℕ}
    (alice : (t : ℕ) → Fin kX → Fin kR → (Fin t → Option Bool) → Option Bool)
    (bob : (t : ℕ) → Fin kY → Fin kR → (Fin t → Option Bool) → Option Bool)
    (x : Fin kX) (y : Fin kY) (r : Fin kR) (e : Fin N → Bool) (t : ℕ) :
    (runAdaptiveNoisyViews alice bob x y r e (t + 1)).2 ⟨t, by omega⟩ =
      listenerObs (alice t x r (runAdaptiveNoisyViews alice bob x y r e t).1)
        (bob t y r (runAdaptiveNoisyViews alice bob x y r e t).2)
        (if h : t < N then e ⟨t, h⟩ else false) := by
  simp only [runAdaptiveNoisyViews, lt_irrefl, dite_false, listenerObs]
  rcases alice t x r (runAdaptiveNoisyViews alice bob x y r e t).1 with _ | a <;>
    rcases bob t y r (runAdaptiveNoisyViews alice bob x y r e t).2 with _ | b <;> rfl

/-- Listening and sending `false` are indistinguishable to the other party. -/
theorem listenerObs_none_eq_some_false (actSelf : Option Bool) (errBit : Bool) :
    listenerObs none actSelf errBit = listenerObs (some false) actSelf errBit := by
  cases actSelf <;> cases errBit <;> rfl

/-- At zero noise a listener learns exactly whether the other party sends `true`. -/
theorem listenerObs_noiseless (actOther : Option Bool) :
    listenerObs actOther none false = some (decide (actOther = some true)) := by
  rcases actOther with _ | _ | _ <;> rfl

/-- A speaker hears nothing. -/
theorem listenerObs_speaker (actOther : Option Bool) (b errBit : Bool) :
    listenerObs actOther (some b) errBit = none := by
  cases actOther <;> rfl

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.NoisyInteractiveCapacityOneReduction
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && (info matches .thmInfo _) then
      let axioms ← Lean.collectAxioms name
      let extra := axioms.filter (!allowed.contains ·)
      unless extra.isEmpty do
        throwError "{name} depends on disallowed axioms: {extra}"
      checked := checked + 1
  if checked == 0 then
    throwError "axiom guard found no theorems"
  logInfo m!"Axiom guard passed for {checked} theorems."

end InfoTheory.PaperProofs.NoisyInteractiveCapacityOneReduction
