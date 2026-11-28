import CESC.Final
import CESC.Twirl

/-!
# CESC.Proof: the unconditional theorem

`statement_of_dpi` (the sharp bound, assuming DPI under `Tr_A`) combined with
`dpi_fin` (DPI under `Tr_A`, from joint convexity + twirling) proves the frozen statement.
-/

namespace CESC

theorem proof : InfoTheory.Problems.ConditionalEntropySharpContinuity.Statement :=
  statement_of_dpi fun dA dB => dpi_fin dA (Fin dB)

end CESC

#print axioms CESC.dpi_fin
#print axioms CESC.relEnt_jointly_convex
#print axioms CESC.proof
