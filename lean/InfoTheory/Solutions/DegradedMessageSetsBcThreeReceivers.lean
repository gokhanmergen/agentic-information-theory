import InfoTheory.Problems.DegradedMessageSetsBcThreeReceivers
import InfoTheory.Solutions.DegradedMessageSetsBcThreeReceiversSupport.NEUpperBound
import InfoTheory.Solutions.DegradedMessageSetsBcThreeReceiversSupport.Achievability

/-!
# Formal Disproof of the Nair–El Gamal Inner Bound Tightness Conjecture (3-DMBC, 2 DMS)

Proves `theorem disproof : ¬ InfoTheory.Problems.DegradedMessageSetsBcThreeReceivers.Statement`.

The counterexample is the 3-input Erasure–Blackwell three-receiver broadcast channel `W_eb`
with `X ∈ Fin 3`, `Y₁ = BEC_{1/16}(X) ∈ Fin 4`, `Y₂ = 1[X = 2] ∈ Fin 2`, `Y₃ = 1[X = 1] ∈ Fin 2`:
1. **Achievability** (`Achievability.lean`): `(R0_wit, R1_wit) = (0.2545, 1.2144)` lies in
   `dms3CapacityRegion W_eb`, proved via constant-composition Marton/Gelfand–Pinsker binning with
   uniform tie-breaking, Azuma–Hoeffding covering + inverse-second-moment domination, and exact
   per-sub-block typical-erasure conditioning. Hence
   `(4 / 3) * R0_wit + R1_wit = 46612 / 30000 ≈ 1.553733`.
2. **Upper bound on the Nair–El Gamal inner bound** (`NEUpperBound.lean`, `SimplexCert.lean`):
   every `(R₀, R₁) ∈ nairElGamalInnerBound W_eb` — across arbitrary finite auxiliary cardinalities
   `(k₁, k₂, k₃) ∈ ℕ³` and taking closure — satisfies
   `(4 / 3) * R₀ + R₁ ≤ 155325 / 100000 = 1.55325 < 46612 / 30000`.
-/

namespace InfoTheory.Solutions.DegradedMessageSetsBcThreeReceivers

open InfoTheory.Problems.DegradedMessageSetsBcThreeReceivers
open InfoTheory.Solutions.DegradedMessageSetsBcThreeReceiversSupport

theorem disproof : ¬ InfoTheory.Problems.DegradedMessageSetsBcThreeReceivers.Statement := by
  intro hstmt
  have heq := hstmt 3 4 2 2 W_eb
  have hmem_cap : (R0_wit, R1_wit) ∈ dms3CapacityRegion W_eb :=
    subset_closure witness_achievable
  rw [heq] at hmem_cap
  have hub := nairElGamalInnerBound_linear_ub (R0_wit, R1_wit) hmem_cap
  have hval := witness_objective_val
  dsimp only at hub
  linarith

end InfoTheory.Solutions.DegradedMessageSetsBcThreeReceivers
