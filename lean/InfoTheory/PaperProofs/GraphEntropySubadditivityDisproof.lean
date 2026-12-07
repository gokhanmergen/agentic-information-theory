import InfoTheory.PaperProofs.GraphEntropySubadditivityDisproofSupport.Fourier
import InfoTheory.PaperProofs.GraphEntropySubadditivityDisproofSupport.Lexicographic
import InfoTheory.PaperProofs.GraphEntropySubadditivityDisproofSupport.Theta

/-! # Quantitative graph-entropy subadditivity disproof

The two projection graphs on the uniform pentagon cube give explicit
Witsenhausen-rate and complementary-entropy violations. The support modules
prove the exact factor values, Shannon-capacity and Lovász-theta comparison,
rank of the fitting matrix over the field of sixteen elements, Galois
obstruction for circulant fits, and divergence of both lexicographic gaps.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let namespaceName : Name := `InfoTheory.PaperProofs.GraphEntropySubadditivityDisproof
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    if namespaceName.isPrefixOf name then
      if let .thmInfo _ := info then
        count := count + 1
        for dependency in ← collectAxioms name do
          unless allowed.contains dependency do
            throwError "{name} depends on nonstandard axiom {dependency}"
  unless count > 0 do
    throwError "Graph entropy axiom guard found no public theorems"
  logInfo m!"Graph entropy axiom guard checked {count} public theorems"
