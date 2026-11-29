import HLL40.Cert.M0221.B0000
import HLL40.Cert.M0221.B0001
import HLL40.Cert.M0221.B0002
import HLL40.Cert.M0221.B0003
import HLL40.Cert.M0221.B0004
import HLL40.Cert.M0221.B0005
import HLL40.Cert.M0221.B0006
import HLL40.Cert.M0221.B0007
import HLL40.Cert.M0221.B0008
import HLL40.Cert.M0221.B0009
import HLL40.Cert.M0221.B0010
import HLL40.Cert.M0221.B0011
import HLL40.Cert.M0221.B0012
import HLL40.Cert.M0221.B0013

/-! Assembly of the `map:0221` certificate (5839 leaves, 14 batches). -/

namespace InfoTheory.HLL40.Cert.M0221

open InfoTheory.HLL40

set_option maxRecDepth 100000

theorem covered : CoveredAt model_map_0221 tauN tauD (rootBox 4) [] :=
  (sp InfoTheory.HLL40.Cert.M0221.B0000.batch
 (sp (sp InfoTheory.HLL40.Cert.M0221.B0001.batch
 (sp (sp InfoTheory.HLL40.Cert.M0221.B0002.batch
 InfoTheory.HLL40.Cert.M0221.B0003.batch)
 (sp (sp InfoTheory.HLL40.Cert.M0221.B0004.batch
 (sp (sp InfoTheory.HLL40.Cert.M0221.B0005.batch
 (sp InfoTheory.HLL40.Cert.M0221.B0006.batch
 InfoTheory.HLL40.Cert.M0221.B0007.batch))
 (sp InfoTheory.HLL40.Cert.M0221.B0008.batch
 InfoTheory.HLL40.Cert.M0221.B0009.batch)))
 (sp (sp InfoTheory.HLL40.Cert.M0221.B0010.batch
 InfoTheory.HLL40.Cert.M0221.B0011.batch)
 InfoTheory.HLL40.Cert.M0221.B0012.batch))))
 InfoTheory.HLL40.Cert.M0221.B0013.batch))

/-- **`G < τ` on the whole simplex for `map:0221`.** -/
theorem bound : JobBound model_map_0221 tauN tauD 4 :=
  jobBound_of_coveredAt covered

end InfoTheory.HLL40.Cert.M0221
