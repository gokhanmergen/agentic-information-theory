import InfoTheory.Solutions.PolarCodeScalingExponentSupport.TensorEntropy
import InfoTheory.Solutions.PolarCodeScalingExponentSupport.UniformContraction

namespace InfoTheory.Solutions.PolarCodeScalingExponent

/-- The frozen BSC scaling statement for a fixed binary kernel and successive cancellation. -/
theorem proof : InfoTheory.Problems.PolarCodeScalingExponent.Statement :=
  statement_of_uniform_bms_contraction exists_uniform_bms_contraction

#print axioms proof

run_cmd do
  let decl := ``proof
  let extra := (← Lean.collectAxioms decl).filter
    fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
