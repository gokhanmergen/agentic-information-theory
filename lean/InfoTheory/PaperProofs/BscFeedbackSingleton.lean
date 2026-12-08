import InfoTheory.PaperProofs.BscFeedbackSingletonSupport.OptimalError
import InfoTheory.PaperProofs.BscFeedbackSingletonSupport.ListOptimal
import InfoTheory.PaperProofs.BscFeedbackSingletonSupport.Testing

/-!
# Singleton BSC feedback and pathwise partition budgets

The exchange theorem maximizes the number of trajectories below every real terminal
mismatch cutoff. It implies most-probable-message MAP optimality with arbitrary priors
and least-probable-message optimality when the decoder lists all but one message.

For uniformly distributed messages the error is a tilted walk on the gap and the count
of higher nonleaders. An invariant geometric weight and an energy estimate give the
exact odd-message limit and the two even-message prefactors.

The shortening theorem replaces omitted questions by a pathwise list of exceptional
labels and yields a binary testing converse on the retained channel uses.
-/

namespace InfoTheory.PaperProofs.BscFeedbackSingleton

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.BscFeedbackSingleton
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
    throwError "The singleton feedback axiom guard found no theorems."
  logInfo m!"Singleton feedback axiom guard passed for {checked} public theorems."

end InfoTheory.PaperProofs.BscFeedbackSingleton
