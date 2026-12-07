import InfoTheory.PaperProofs.TrifferentFourierLPSupport.Rank
import InfoTheory.PaperProofs.TrifferentFourierLPSupport.Coset
import InfoTheory.PaperProofs.TrifferentFourierLPSupport.Construction
import InfoTheory.PaperProofs.TrifferentFourierLPSupport.RateBounds

/-!
# Fourier and polynomial bounds for trifferent codes

The field-alphabet definition is obtained from the frozen `IsTrifferentCode`
predicate by the coordinatewise equivalence between `ZMod 3` and `Fin 3`.

The axiom guard also covers the public theorems from the support modules,
which share this namespace.
-/

open Lean

run_cmd do
  let env ← getEnv
  let namespaceName : Name := `InfoTheory.PaperProofs.TrifferentFourierLP
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for (name, info) in env.constants.toList do
    if namespaceName.isPrefixOf name && info.isTheorem then
      let axioms ← Lean.collectAxioms name
      let extra := axioms.filter (!allowed.contains ·)
      unless extra.isEmpty do
        throwError "{name} depends on disallowed axioms: {extra}"
      checked := checked + 1
  if checked == 0 then
    throwError "The trifferent-code axiom guard found no public theorems."
  logInfo m!"Trifferent-code axiom guard passed for {checked} public theorems."
