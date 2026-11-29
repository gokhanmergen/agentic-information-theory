import HLL40.Cert.M0121.B0000
import HLL40.Cert.M0121.B0001

/-! Assembly of the `map:0121` certificate (962 leaves, 2 batches). -/

namespace InfoTheory.HLL40.Cert.M0121

open InfoTheory.HLL40

set_option maxRecDepth 100000

theorem covered : CoveredAt model_map_0121 tauN tauD (rootBox 4) [] :=
  (sp InfoTheory.HLL40.Cert.M0121.B0000.batch
 InfoTheory.HLL40.Cert.M0121.B0001.batch)

/-- **`G < τ` on the whole simplex for `map:0121`.** -/
theorem bound : JobBound model_map_0121 tauN tauD 4 :=
  jobBound_of_coveredAt covered

end InfoTheory.HLL40.Cert.M0121
