import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.BlockedRank
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.Schlafli
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.Typewriter
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.CycleRefinement
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.ConstantWeight
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.NoiseLimit
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.Tensor
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.Refinement
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.RationalDensity
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.Prior
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.ActiveRows
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.WeakDuality
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.Pentagon
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.Antiblocker
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.StrongConverse
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.FlagSeparation
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.Numerics

/-!
# A theta-body converse for zero-undetected-error capacity

The vertices of the compatibility graph are the positive input-output incidences
of the channel. Its complementary theta body supplies weights that bound the
total tilted mass of all correctly decoded pairs in every block code.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let namespaceName : Name := `InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : ℕ := 0
  for (name, info) in env.constants.toList do
    if namespaceName.isPrefixOf name && info.isTheorem then
      let extra := (← Lean.collectAxioms name).filter (!allowed.contains ·)
      unless extra.isEmpty do
        throwError "{name} depends on disallowed axioms: {extra}"
      checked := checked + 1
  if checked == 0 then
    throwError "The axiom guard found no theorems."
  logInfo m!"Axiom guard passed for {checked} theorems."
