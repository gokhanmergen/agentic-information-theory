import HLL40.Cert.SupV.B0000

/-! Assembly of the `sup:v` certificate (38 leaves, 1 batches). -/

namespace InfoTheory.HLL40.Cert.SupV

open InfoTheory.HLL40

set_option maxRecDepth 100000

theorem covered : CoveredAt model_sup_v tauN tauD (rootBox 3) [] :=
  InfoTheory.HLL40.Cert.SupV.B0000.batch

/-- **`G < τ` on the whole simplex for `sup:v`.** -/
theorem bound : JobBound model_sup_v tauN tauD 3 :=
  jobBound_of_coveredAt covered

end InfoTheory.HLL40.Cert.SupV
