import HLL40.Cert.M0112.B0000
import HLL40.Cert.M0112.B0001
import HLL40.Cert.M0112.B0002
import HLL40.Cert.M0112.B0003
import HLL40.Cert.M0112.B0004
import HLL40.Cert.M0112.B0005
import HLL40.Cert.M0112.B0006
import HLL40.Cert.M0112.B0007
import HLL40.Cert.M0112.B0008
import HLL40.Cert.M0112.B0009
import HLL40.Cert.M0112.B0010
import HLL40.Cert.M0112.B0011

/-! Assembly of the `map:0112` certificate (4998 leaves, 12 batches). -/

namespace InfoTheory.HLL40.Cert.M0112

open InfoTheory.HLL40

set_option maxRecDepth 100000

theorem covered : CoveredAt model_map_0112 tauN tauD (rootBox 4) [] :=
  (sp InfoTheory.HLL40.Cert.M0112.B0000.batch
 (sp (sp (sp InfoTheory.HLL40.Cert.M0112.B0001.batch
 (sp InfoTheory.HLL40.Cert.M0112.B0002.batch
 (sp (sp (sp InfoTheory.HLL40.Cert.M0112.B0003.batch
 (sp InfoTheory.HLL40.Cert.M0112.B0004.batch
 (sp InfoTheory.HLL40.Cert.M0112.B0005.batch
 InfoTheory.HLL40.Cert.M0112.B0006.batch)))
 InfoTheory.HLL40.Cert.M0112.B0007.batch)
 (sp InfoTheory.HLL40.Cert.M0112.B0008.batch
 InfoTheory.HLL40.Cert.M0112.B0009.batch))))
 InfoTheory.HLL40.Cert.M0112.B0010.batch)
 InfoTheory.HLL40.Cert.M0112.B0011.batch))

/-- **`G < τ` on the whole simplex for `map:0112`.** -/
theorem bound : JobBound model_map_0112 tauN tauD 4 :=
  jobBound_of_coveredAt covered

end InfoTheory.HLL40.Cert.M0112
