import InfoTheory.PaperProofs.BinaryMiExactModuliSupport.CMIEnvelope
import InfoTheory.PaperProofs.BinaryMiExactModuliSupport.Compression
import InfoTheory.PaperProofs.BinaryMiExactModuliSupport.Cubic
import InfoTheory.PaperProofs.BinaryMiExactModuliSupport.Pivot
import InfoTheory.PaperProofs.BinaryMiExactModuliSupport.RootExpansion

/-!
# Output compression and binary mutual-information moduli

The classical moduli use the definitions from the sharp continuity development.
Conditional blocks use unnormalized nonnegative tables, and information is
measured in bits unless a declaration explicitly uses nats.
-/

open Lean InfoTheory.PaperProofs.BinaryMiExactModuli in
run_cmd do
  for result in [``output_compression_block, ``three_weight_pivot,
      ``binary_mi_cubic_root, ``binary_mi_cubic_expansion,
      ``cmi_rational_envelope, ``cmi_symmetric_cost_min, ``cmi_symmetric_cost_tangent_of_endpoint] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
