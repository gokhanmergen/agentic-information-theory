import HLL40.Cert.SupU.B0000

/-! Assembly of the `sup:u` certificate (29 leaves, 1 batches). -/

namespace InfoTheory.HLL40.Cert.SupU

open InfoTheory.HLL40

set_option maxRecDepth 100000

theorem covered : CoveredAt model_sup_u tauN tauD (rootBox 3) [] :=
  InfoTheory.HLL40.Cert.SupU.B0000.batch

/-- **`G < τ` on the whole simplex for `sup:u`.** -/
theorem bound : JobBound model_sup_u tauN tauD 3 :=
  jobBound_of_coveredAt covered

end InfoTheory.HLL40.Cert.SupU
