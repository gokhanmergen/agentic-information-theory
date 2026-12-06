import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.Capacity
import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.DeletionCapacityPositivity

namespace InfoTheory.Solutions.DnaStorageUnorderedChannel

/-- The large-strand regime of the shuffled deletion capacity formula. -/
theorem proof : InfoTheory.Problems.DnaStorageUnorderedChannel.Statement :=
  frozenStatement_of_clippedCapacity (fun _ => binaryDeletionCapacity_pos)
    shuffledDeletionCapacity_eq

run_cmd do
  let decl := ``proof
  let extra := (← Lean.collectAxioms decl).filter
    fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.DnaStorageUnorderedChannel
