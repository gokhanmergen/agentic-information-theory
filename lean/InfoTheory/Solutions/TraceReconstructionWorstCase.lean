import InfoTheory.Solutions.TraceReconstructionWorstCaseSupport.CatalogBridge
import InfoTheory.Solutions.TraceReconstructionWorstCaseSupport.Upstream

namespace InfoTheory.Solutions.TraceReconstructionWorstCase

/-- The upstream superpolynomial one-trace lower bound excludes every polynomial
sample guarantee in the frozen, fair-deletion pairwise model. -/
theorem disproof : ¬ InfoTheory.Problems.TraceReconstructionWorstCase.Statement := by
  apply TraceReconstructionWorstCaseBridge.disproof_of_mask_limit
  intro a ha
  exact OAI.TraceReconstruction.superpolynomial_one_trace
    (1 / 2) ⟨by norm_num, by norm_num⟩ a ha

end InfoTheory.Solutions.TraceReconstructionWorstCase
