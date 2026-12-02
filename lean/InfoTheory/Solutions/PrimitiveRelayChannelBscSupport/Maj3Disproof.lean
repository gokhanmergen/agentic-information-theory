import InfoTheory.Problems.PrimitiveRelayChannelBsc
import InfoTheory.Solutions.PrimitiveRelayChannelBscSupport.BinaryEntropyBounds
import InfoTheory.Solutions.PrimitiveRelayChannelBscSupport.CfUpperBound
import InfoTheory.Solutions.PrimitiveRelayChannelBscSupport.MajAchievability

/-!
# Disproof of Time-Shared Compress-and-Forward Optimality for the Symmetric Primitive BSC Relay Channel

We disprove `InfoTheory.Problems.PrimitiveRelayChannelBsc.Statement`, which asks whether for every
symmetric primitive BSC relay channel (`p₁ = p₂ = p ∈ (0, 1/2)`) and every relay bit-pipe rate
`R₀ ≥ 0`, time-shared single-letter compress-and-forward (`primitiveBscCFRateConcave`) achieves
the operational capacity (`primitiveBscRelayCapacity`).

## Counterexample at `p = 19 / 40`, `R₀ = 1 / 3`
1. **Linear upper bound on time-shared single-letter CF** (`CfUpperBound.lean`):
   Since `k = 1 - 2 p = 1 / 20` satisfies `k^3 + k^2 ≤ 1`, every single-letter CF tuple and hence
   the entire time-shared concavification obeys
   `primitiveBscCFRateConcave p p R₀ ≤ 1 - h(p) + s_p * R₀`, where `s_p = k^2 / (1 + k^2) = 1 / 401`.
2. **3-repetition majority-forwarding achievability** (`MajAchievability.lean`):
   Repeating each outer coded bit `3` times and letting the relay forward the 1-bit majority `maj3`
   of each length-`3` block (using `k = ⌊n / 3⌋` raw bits in the pipe of rate `R₀ = 1 / 3`, with no
   Slepian–Wolf binning) turns every `3` channel uses into a single use of the binary-input DMC
   `W_eff = bscRelayBroadcast q q` with `q = 3 p^2 (1 - p) + p^3 = 14801 / 32000`.
   By `InfoTheory.Bridge.dmc_random_coding_bound`, this achieves every rate below
   `I_unif(W_eff) / 3`, so `I_unif(W_eff) / 3 ≤ primitiveBscRelayCapacity p p (1 / 3)`.
3. **Strict separation** (`BinaryEntropyBounds.lean`):
   Elementary quadratic/quartic bounds on `1 - h(x)` and `Real.log 2 < 7 / 10` yield
   `1 - h(19/40) + (1 / 401) * (1 / 3) < I_unif(W_eff) / 3`.
-/

open InfoTheory InfoTheory.Problems.PrimitiveRelayChannelBsc
open InfoTheory.Solutions.PrimitiveRelayChannelBscSupport

namespace InfoTheory.Solutions.PrimitiveRelayChannelBscSupport.Maj3Disproof

theorem disproof_maj3 : ¬ InfoTheory.Problems.PrimitiveRelayChannelBsc.Statement := by
  intro hstmt
  have hp0 : 0 < witnessP := witnessP_pos
  have hp1 : witnessP < 1 / 2 := witnessP_lt_half
  have hk3 : (1 - 2 * witnessP) ^ 3 + (1 - 2 * witnessP) ^ 2 ≤ 1 := by
    unfold witnessP; norm_num
  have hq0 : 0 ≤ 3 * witnessP ^ 2 * (1 - witnessP) + witnessP ^ 3 := witnessQ_pos.le
  have hq1 : 3 * witnessP ^ 2 * (1 - witnessP) + witnessP ^ 3 ≤ 1 := witnessQ_lt_one.le
  have heq := hstmt witnessP (1 / 3) hp0 hp1 (by norm_num)
  have hcf_ub :
      primitiveBscCFRateConcave witnessP witnessP hp0.le (by linarith) hp0.le (by linarith) (1 / 3) ≤
        1 - binaryEntropy witnessP + witnessSlope * (1 / 3) :=
    primitiveBscCFRateConcave_le_tangent hp0 hp1 hk3 (by norm_num)
  have hcap_lb :
      (bscRelayBroadcast witnessQ witnessQ hq0 hq1 hq0 hq1).mutualInfo ProbDist.uniform / 3 ≤
        primitiveBscRelayCapacity witnessP witnessP hp0.le (by linarith) hp0.le (by linarith) (1 / 3) :=
    maj3_rate_le_primitiveBscRelayCapacity witnessP hp0.le (by linarith) hq0 hq1
  have hgap := witness_strict_gap
  linarith

end InfoTheory.Solutions.PrimitiveRelayChannelBscSupport.Maj3Disproof
