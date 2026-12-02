import InfoTheory.Problems.BroadcastChannelThreeReceivers
import InfoTheory.Solutions.BroadcastChannelThreeReceiversSupport.Channel
import InfoTheory.Solutions.BroadcastChannelThreeReceiversSupport.NumericCertificate
import InfoTheory.Solutions.BroadcastChannelThreeReceiversSupport.DualReduction
import InfoTheory.Solutions.BroadcastChannelThreeReceiversSupport.SingleLetterBound
import InfoTheory.Solutions.BroadcastChannelThreeReceiversSupport.CosetAchievability

/-!
# Formal Disproof of `BroadcastChannelThreeReceivers.Statement`

Constructs an explicit cost-free 4-input, 3-binary-output 3-DMBC
`W3 : BroadcastChannel3 (Fin 4) (Fin 2) (Fin 2) (Fin 2)` with crossover probabilities
`δ₁ = 3/100` (Receiver 1 observing `X₂ ⊕ X₃`) and `δ₂ = 13/100` (Receivers 2 and 3
observing `X₂` and `X₃`), and proves:

1. **Achievability (`coset_point_mem_bc3CapacityRegion`):**
   A nested random linear coset code with perturbation parameter `τ = 1/10` achieves
   `(R₁*, R₂*, R₃*) = (h(τ ★ δ₁) - h(δ₁), 1 - h(δ₂), 1 - h(τ ★ δ₂)) ∈ bc3CapacityRegion W3`,
   satisfying `sepFun (R₁*, R₂*, R₃*) > 11.035`.

2. **UM Outer Bound (`sepFun_le_of_umRegion` + `phiM_le_cert`):**
   An exact 9-constraint LP dual reduction eliminates `(Q, W, U₁₂, U₂₃, U₃₁)` and reduces
   `sepFun` on `umRegion W3` to `9 + sup_{P₃} PhiM P₃`. Two analytic single-letter bounds
   (`B1`, `B2A`) and a 12-strip certified 1D-enclosure proof establish `PhiM P₃ ≤ 2035 / 1000`,
   hence `sepFun r ≤ 11.035` for every `r ∈ umRegion W3`.

Therefore `bc3CapacityRegion W3 ≠ umRegion W3`, refuting `Statement`.
-/

open InfoTheory.Problems.BroadcastChannelThreeReceivers
open InfoTheory.Solutions.BroadcastChannelThreeReceiversSupport

namespace InfoTheory.Solutions.BroadcastChannelThreeReceivers

/-- **Disproof of `InfoTheory.Problems.BroadcastChannelThreeReceivers.Statement`:**
    the Padakandla–Pradhan unstructured Marton region `umRegion` is strictly smaller than
    the operational capacity region `bc3CapacityRegion` for the cost-free 4-input,
    3-binary-output broadcast channel `W3`. -/
theorem disproof : ¬ InfoTheory.Problems.BroadcastChannelThreeReceivers.Statement := by
  intro hstmt
  have heq : bc3CapacityRegion W3 = umRegion W3 := hstmt 4 2 2 2 W3
  have hmem : (R₁star, R₂star, R₃star) ∈ umRegion W3 :=
    heq ▸ coset_point_mem_bc3CapacityRegion
  have hub : sepFun (R₁star, R₂star, R₃star) ≤ (M_wt - 1) + 2035 / 1000 :=
    sepFun_le_of_umRegion (fun _ P₃ => phiM_le_cert P₃) hmem
  linarith [coset_strict_gap]

end InfoTheory.Solutions.BroadcastChannelThreeReceivers
