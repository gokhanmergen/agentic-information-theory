import HLL40.Cert.M1222.B0000

/-! Assembly of the `map:1222` certificate (787 leaves, 1 batches). -/

namespace InfoTheory.HLL40.Cert.M1222

open InfoTheory.HLL40

set_option maxRecDepth 100000

theorem covered : CoveredAt model_map_1222 tauN tauD (rootBox 4) [] :=
  InfoTheory.HLL40.Cert.M1222.B0000.batch

/-- **`G < τ` on the whole simplex for `map:1222`.** -/
theorem bound : JobBound model_map_1222 tauN tauD 4 :=
  jobBound_of_coveredAt covered

end InfoTheory.HLL40.Cert.M1222
