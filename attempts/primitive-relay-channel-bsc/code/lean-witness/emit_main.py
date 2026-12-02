# Generator for lean/InfoTheory/Solutions/PrimitiveRelayChannelBscSupport/Numerics.lean
# (and the witness_mi hypotheses in Solutions/PrimitiveRelayChannelBsc.lean).
# Run from this directory with mpmath + numpy available:  python gen.py && python emit.py && python emit_main.py
# gen.py: exact binomial bin numerators (p = 12/25, L = 121, cuts 56/61/66), smooth-number
#   brackets for all 24 entropy terms, atom bounds, and an exact-rational worst-case check of
#   the final linear certificate (prints the slack, 0.00295 bits).
def b(x): return 'true' if x else 'false'
hs=[]
for x in (False,True):
    for t in range(4):
        for j in (False,True):
            hs.append(f"    (by rw [V_trans, cD_{b(x)}_{t}, cR_{b(x)}_{b(j)}]; push_cast; ring)")
txt='''import InfoTheory.Solutions.PrimitiveRelayChannelBscSupport.Numerics
import InfoTheory.Solutions.PrimitiveRelayChannelBscSupport.Converse

/-!
# Time-shared compress-and-forward is not the capacity of the symmetric primitive BSC relay channel

Disproof of `InfoTheory.Problems.PrimitiveRelayChannelBsc.Statement` at `p = 12/25`,
`R₀ = 1/121`.

* **Ceiling** (`Support/Ceiling.lean`): for every `p ∈ (0, 1/2)`, `R₀ ≥ 0`,
  `primitiveBscCFRateConcave p p R₀ ≤ 1 - h(p) + (1 - 2p) R₀`
  (chain rule, Markov identity, and a binary strong data-processing inequality with
  coefficient `1 - 2p` for the backward channel `Y_r → X` given `Y`).
* **Achievability** (`Support/Transfer.lean`, `Support/Witness.lean`, `Support/Numerics.lean`):
  repeat each input letter `L = 121` times; the relay forwards the majority bit of its 121
  outputs (one bit per block, i.e. relay rate `1/121`); the destination keeps the number of
  `true`s among its 121 outputs, quantized into 4 bins (cuts 56, 61, 66). The resulting block
  channel is a DMC with input `Bool` and output `Fin 4 × Bool`; Shannon's channel coding
  theorem (`dmc_achievable_lt_mutualInfo`) makes every rate below `I(X; T, J) / 121`
  achievable. A kernel-evaluated certificate gives
  `I(X; T, J) > 121 (1 - h(12/25)) + 1/25 + 1/200`.
* **Converse** (`Support/Converse.lean`): achievable rates are `≤ 3`, so `le_csSup` applies.

Hence `C(12/25, 12/25, 1/121) ≥ 1 - h(12/25) + (1/25)(1/121) + 1/48400 >
primitiveBscCFRateConcave (12/25) (12/25) (1/121)`.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.PrimitiveRelayChannelBsc

open InfoTheory InfoTheory.Problems.PrimitiveRelayChannelBsc
  InfoTheory.Solutions.PrimitiveRelayChannelBscSupport

theorem witness_mi (h10 : 0 ≤ (12 / 25 : ℝ)) (h11 : (12 / 25 : ℝ) ≤ 1) (h20 : 0 ≤ (12 / 25 : ℝ))
    (h21 : (12 / 25 : ℝ) ≤ 1) :
    121 * (1 - binaryEntropy (12 / 25)) + (1 - 2 * (12 / 25)) + 1 / 200 <
      (blockChannel (bscRelayBroadcast (12 / 25) (12 / 25) h10 h11 h20 h21) 121
        (pairStat sdW srW)).mutualInfo ProbDist.uniform :=
  mi_certificate _
''' + "\n".join(hs) + '''

theorem disproof : ¬ Statement := by
  intro h
  have hp0 : (0 : ℝ) < 12 / 25 := by norm_num
  have hp1 : (12 / 25 : ℝ) < 1 / 2 := by norm_num
  have hR₀ : (0 : ℝ) ≤ 1 / 121 := by norm_num
  have h10 : (0 : ℝ) ≤ 12 / 25 := hp0.le
  have h11 : (12 / 25 : ℝ) ≤ 1 := by norm_num
  have hS : primitiveBscRelayCapacity (12 / 25) (12 / 25) h10 h11 h10 h11 (1 / 121) =
      primitiveBscCFRateConcave (12 / 25) (12 / 25) h10 h11 h10 h11 (1 / 121) :=
    h (12 / 25) (1 / 121) hp0 hp1 hR₀
  have hceil := cfRateConcave_le (12 / 25) (1 / 121) h10 h11 h10 h11 hp0 hp1 hR₀
  have hmi := witness_mi h10 h11 h10 h11
  have hc0 : 0 ≤ 1 - binaryEntropy (12 / 25) := by
    rw [← InfoTheory.Known.bsc_capacity h10 h11]
    exact InfoTheory.Known.capacity_nonneg _
  set R : ℝ := 1 - binaryEntropy (12 / 25) + (1 - 2 * (12 / 25)) * (1 / 121) + 1 / 48400 with hR
  have hR0 : 0 ≤ R := by
    have : (0 : ℝ) ≤ (1 - 2 * (12 / 25)) * (1 / 121) + 1 / 48400 := by norm_num
    linarith
  have hRL : R * ((121 : ℕ) : ℝ) <
      (blockChannel (bscRelayBroadcast (12 / 25) (12 / 25) h10 h11 h10 h11) 121
        (pairStat sdW srW)).mutualInfo ProbDist.uniform := by
    have : R * ((121 : ℕ) : ℝ) =
        121 * (1 - binaryEntropy (12 / 25)) + (1 - 2 * (12 / 25)) + 1 / 400 := by
      rw [hR]; push_cast; ring
    rw [this]
    linarith
  have hach := achievable_of_blockChannel (12 / 25) h10 h11 h10 h11 (L := 121) (by norm_num)
    sdW srW ProbDist.uniform R hR0 hRL
  have hach' : IsPrimitiveBscAchievable (12 / 25) (12 / 25) h10 h11 h10 h11 (1 / 121) R := by
    have e : (1 / ((121 : ℕ) : ℝ)) = 1 / 121 := by norm_num
    rw [e] at hach
    exact hach
  have hbdd : BddAbove
      {R | IsPrimitiveBscAchievable (12 / 25) (12 / 25) h10 h11 h10 h11 (1 / 121) R} :=
    ⟨3, fun R hR => achievable_le_three _ _ _ _ _ _ _ hR⟩
  have hcap : R ≤ primitiveBscRelayCapacity (12 / 25) (12 / 25) h10 h11 h10 h11 (1 / 121) :=
    le_csSup hbdd hach'
  rw [hS] at hcap
  have : 1 - binaryEntropy (12 / 25) + (1 - 2 * (12 / 25)) * (1 / 121) < R := by
    rw [hR]; linarith
  linarith

end InfoTheory.Solutions.PrimitiveRelayChannelBsc
'''
open('../../../../lean/InfoTheory/Solutions/PrimitiveRelayChannelBsc.lean','w').write(txt)
