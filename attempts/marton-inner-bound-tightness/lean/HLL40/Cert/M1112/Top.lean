import HLL40.Cert.M1112.B0000
import HLL40.Cert.M1112.B0001

/-! Assembly of the `map:1112` certificate (955 leaves, 2 batches). -/

namespace InfoTheory.HLL40.Cert.M1112

open InfoTheory.HLL40

set_option maxRecDepth 100000

theorem covered : CoveredAt model_map_1112 tauN tauD (rootBox 4) [] :=
  (sp InfoTheory.HLL40.Cert.M1112.B0000.batch
 InfoTheory.HLL40.Cert.M1112.B0001.batch)

/-- **`G < τ` on the whole simplex for `map:1112`.** -/
theorem bound : JobBound model_map_1112 tauN tauD 4 :=
  jobBound_of_coveredAt covered

end InfoTheory.HLL40.Cert.M1112
