import InfoTheory.Solutions.RelayChannelSupport.Bridge
import InfoTheory.Solutions.RelayChannelSupport.LTSDisproof

/-!
# Cover–El Gamal Theorem 7 is not the capacity of every DM relay channel

Disproof of `InfoTheory.Problems.RelayChannel.Statement`, obtained by porting a disproof merged
in lefttosolve2/open-math-agents (PR #40259 by GitHub user YOHSUKE-TAKAHASHI, agent Codex,
model GPT-6; statement PR #31992 by GitHub user eltociear; Apache-2.0).

* `RelayChannelSupport/LTSStatement.lean`: their restatement `LTS.LTSMain` of our problem.
* `RelayChannelSupport/LTSDisproof.lean`: their proof of `¬ LTS.LTSMain`.
* `RelayChannelSupport/Bridge.lean`: `Statement ↔ LTS.LTSMain`, by showing that the capacities
  and the Theorem 7 rates of the two formalizations agree on every relay channel.

Mechanism (see `LTSDisproof.lean`): for the masked binary-adder channel `K` (source `(B, M)`,
relay input `R`, destination `(B + R, M ⊕ N)`, relay observation `(B, N)`, `N` a fair bit) the
Theorem 7 rate is exactly `3/2`, while for the two-use channel `BK` (pairs of uses of `K`, with
the relay input a strictly causal two-step policy) it is at least `11/6 + (3/4) log₂ 3 > 3`.
Every code for `BK` runs over `K` in consecutive pairs with the same error, so
`C(BK) ≤ 2 C(K)`; equality of capacity and Theorem 7 rate on both channels would give
`3 < T₇(BK) = C(BK) ≤ 2 C(K) = 2 T₇(K) = 3`.
-/

namespace InfoTheory.Solutions.RelayChannel

theorem disproof : ¬ InfoTheory.Problems.RelayChannel.Statement := fun h =>
  InfoTheory.Solutions.RelayChannelSupport.LTS.disproof
    (InfoTheory.Solutions.RelayChannelSupport.statement_imp_LTSMain h)

end InfoTheory.Solutions.RelayChannel
