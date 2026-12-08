import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.EncodedDowling
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.HausdorffGrid
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.VamosBounds
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.FanoBounds

/-! # Strict linear information inequalities

The margin is the minimum of a linear functional on the normalized almost-entropic
slice. Connected matroid rank vectors admit exact Shannon-type face penalties
with rank-dependent stability. The minimum margin of a valid disjoint sum is the
minimum of its summands' margins.

The computability theorems preserve the frozen bit-mask inequality predicate.
The Dowling reduction explicitly takes the external group and matroid source
hypotheses as inputs. The six effective conditions include finite rational
Hausdorff approximation, obtained by testing a finite primal grid against a
bounded integer grid of linear objectives.

The exact Vamós certificate uses 207 integral Shannon
multipliers and the Zhang–Yeung inequality on four blocks. The uniform binary
and ternary linear laws certify dual-boundary points for the two Fano ranks.
-/

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let ns : Name := `InfoTheory.PaperProofs.StrictLinearIipUndecidability
  let env ← getEnv
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      count := count + 1
      for dependency in ← collectAxioms name do
        unless allowed.contains dependency do
          throwError "{name} depends on nonstandard axiom {dependency}"
  unless count > 0 do
    throwError "The strict inequality axiom guard found no public theorems"
  logInfo m!"Strict inequality axiom guard checked {count} theorems"
