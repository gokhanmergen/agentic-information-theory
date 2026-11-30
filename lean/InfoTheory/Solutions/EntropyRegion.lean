import InfoTheory.Problems.EntropyRegion
import InfoTheory.Solutions.EntropyRegionSupport.Bridge
import InfoTheory.Solutions.EntropyRegionSupport.LTSDisproof

/-!
# `cl(Γ*_4)` is not semialgebraic

Disproof of `InfoTheory.Problems.EntropyRegion.Statement`.

The mathematical content is the disproof merged into lefttosolve2/open-math-agents
(PR #34235, YOHSUKE-TAKAHASHI with OpenAI Codex/GPT-6; statement PR #25155 by nnkostov;
Apache-2.0), ported in `EntropyRegionSupport/LTSStatement.lean` and
`EntropyRegionSupport/LTSDisproof.lean`. `EntropyRegionSupport/Bridge.lean` shows that our
frozen statement implies the ported one (`ℝ^16` with `h ∅ = 0` versus `ℝ^15`; `0 ≤ P`
descriptions versus `P = 0, 0 < Q` descriptions; `ε`-closure versus topological closure).
-/

namespace InfoTheory.Solutions.EntropyRegion

theorem disproof : ¬ InfoTheory.Problems.EntropyRegion.Statement := fun h =>
  InfoTheory.Solutions.EntropyRegionSupport.disproof
    (InfoTheory.Solutions.EntropyRegionSupport.LTSBridge.statement_imp_LTSMain h)

end InfoTheory.Solutions.EntropyRegion
