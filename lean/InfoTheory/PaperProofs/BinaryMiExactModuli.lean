import InfoTheory.PaperProofs.BinaryMiExactModuliSupport.CmiExact
import InfoTheory.PaperProofs.BinaryMiExactModuliSupport.MiScalar
import InfoTheory.PaperProofs.BinaryMiExactModuliSupport.BinaryBounds
import InfoTheory.PaperProofs.BinaryMiExactModuliSupport.Conditioning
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
      ``output_compression_block_fin, ``mi_output_compression_fin, ``cmi_output_compression, ``mi_modulus_attained, ``cmi_modulus_attained,
      ``binary_mi_modulus_lower, ``binary_cmi_modulus_lower, ``binary_mi_saturation, ``binary_cmi_saturation,
      ``binary_mi_candidate_expansion, ``binary_cmi_candidate_entropy_expansion,
      ``cmi_rational_envelope, ``cmi_symmetric_cost_min, ``cmi_symmetric_cost_tangent_of_endpoint,
      ``binary_mi_exact_modulus, ``binary_mi_exact_expansion, ``binary_cmi_block_tangent,
      ``binary_cmi_exact_modulus, ``binary_cmi_exact_modulus_of_le_third,
      ``binary_cmi_exact_expansion, ``binary_cmi_exact_entropy_expansion] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
