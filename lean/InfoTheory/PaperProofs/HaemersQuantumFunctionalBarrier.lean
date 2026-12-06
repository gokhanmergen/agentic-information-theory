import InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrierSupport.Regularized
import InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrierSupport.Quantum
import InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrierSupport.CycleRanks
import InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrierSupport.CycleTheta
import InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrierSupport.Hashing
import Lean.Util.CollectAxioms

/-!
# Haemers, slice-rank, and upper quantum-functional barriers

* Leg elimination controls partition rank over a sufficiently large field.
  Scalar descent has only a linear cost in blocklength over a finite field.
* The optimized graph-power rates of partition and slice rank, including
  their tensor-power regularizations, converge to the scalar minrank rate.
* The CVZ upper quantum-functional comparison is an explicit interface.
  The optimized rate of any family satisfying that interface is the minrank rate.
* An odd cycle of length `n ≥ 5` has minrank rate `n / 2`, strictly above
  its Lovász theta value. The modular covers determine the exact fitting ranks
  in the divisibility regime, including the square and cube of the seven-cycle.
* The hashing barrier holds for weighted cuts, including singleton weights.
-/

namespace InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrier

open InfoTheory Filter
open scoped Topology BigOperators

theorem optimized_asymptotic_fittingRanks {V F : Type*} [Fintype V] [Field F]
    (G : SimpleGraph V) (d : ℕ) :
    (Tendsto (fun k : ℕ => regularizedFittingRank (strongPower G k)
      (fun _ => partitionRank (d := d) (F := F)) ^ (k : ℝ)⁻¹)
      atTop (𝓝 (minrankRate F G))) ∧
    (Tendsto (fun k : ℕ => regularizedFittingRank (strongPower G k)
      (fun _ => sliceRank (d := d) (F := F)) ^ (k : ℝ)⁻¹)
      atTop (𝓝 (minrankRate F G))) :=
  ⟨tendsto_regularizedFittingRank G _ (fun _ _ _ => le_rfl)
      (fun _ _ => partitionRank_le_sliceRank),
    tendsto_regularizedFittingRank G _ (fun _ _ => partitionRank_le_sliceRank)
      (fun _ _ _ => le_rfl)⟩

theorem oddCycle_barrier {F : Type*} [Field F] (m : ℕ) (hm : 2 ≤ m)
    [NeZero (2 * m + 1)] :
    lovaszTheta (cycleGraph (2 * m + 1)) < minrankRate F (cycleGraph (2 * m + 1)) ∧
      minrankRate F (cycleGraph (2 * m + 1)) = ((2 * m + 1 : ℕ) : ℝ) / 2 :=
  ⟨(lovaszTheta_oddCycle_lt_half m hm).trans_eq (minrankRate_oddCycle m hm).symm,
    minrankRate_oddCycle m hm⟩

theorem oddCycle_tensor_barriers {F : Type*} [Field F] {d : ℕ} (Q : CVZUpper d)
    (m : ℕ) (hm : 2 ≤ m) [NeZero (2 * m + 1)] :
    let G := cycleGraph (2 * m + 1)
    ((2 * m + 1 : ℕ) : ℝ) / 2 ≤ quantumFittingValue Q G ∧
      ((2 * m + 1 : ℕ) : ℝ) / 2 ≤ regularizedFittingRank G
        (fun _ => sliceRank (d := d) (F := F)) ∧
      Tendsto (fun k : ℕ => quantumFittingValue Q (strongPower G k) ^ (k : ℝ)⁻¹)
        atTop (𝓝 (((2 * m + 1 : ℕ) : ℝ) / 2)) := by
  let G := cycleGraph (2 * m + 1)
  have hℂ : minrankRate ℂ G = ((2 * m + 1 : ℕ) : ℝ) / 2 := minrankRate_oddCycle m hm
  have hF : minrankRate F G = ((2 * m + 1 : ℕ) : ℝ) / 2 := minrankRate_oddCycle m hm
  exact ⟨hℂ ▸ (quantumFittingValue_bounds Q G).1,
    hF ▸ (regularizedFittingRank_bounds G (fun _ => sliceRank)
      (fun _ => partitionRank_le_sliceRank) (fun _ _ => le_rfl)).1,
    hℂ ▸ tendsto_quantumFittingValue Q G⟩

theorem hashing_singleton_barrier {q k : ℕ} (w : Fin (q + 2) → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (Q : HashingFunctional (singletonCutWeights w hw hs)) (hk : 0 < k)
    {T : Tensor (q + 2) (Word (q + 2) k) ℂ}
    (hv : SeparatedVanishing T) (hp : RepeatedWordSupport T) :
    2 / ((q + 2 : ℕ) : ℝ) ≤ (k : ℝ)⁻¹ * log2 (Q.eval T) :=
  hashing_barrier (singletonCutWeights w hw hs) Q hk hv hp

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let namespaceName : Name := `InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrier
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  for (name, info) in env.constants.toList do
    if namespaceName.isPrefixOf name && (info matches .thmInfo _) then
      let axioms ← Lean.collectAxioms name
      let extra := axioms.filter (!allowed.contains ·)
      unless extra.isEmpty do
        throwError "{name} depends on disallowed axioms: {extra}"
      checked := checked + 1
  if checked == 0 then
    throwError "The axiom guard found none of the barrier theorems."
  logInfo m!"Axiom guard passed for {checked} public theorems."

end InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrier
