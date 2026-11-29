import HLL40.Cert.M0222.B0000
import HLL40.Cert.M0222.B0001
import HLL40.Cert.M0222.B0002
import HLL40.Cert.M0222.B0003
import HLL40.Cert.M0222.B0004
import HLL40.Cert.M0222.B0005
import HLL40.Cert.M0222.B0006
import HLL40.Cert.M0222.B0007
import HLL40.Cert.M0222.B0008
import HLL40.Cert.M0222.B0009
import HLL40.Cert.M0222.B0010
import HLL40.Cert.M0222.B0011
import HLL40.Cert.M0222.B0012
import HLL40.Cert.M0222.B0013
import HLL40.Cert.M0222.B0014
import HLL40.Cert.M0222.B0015
import HLL40.Cert.M0222.B0016
import HLL40.Cert.M0222.B0017
import HLL40.Cert.M0222.B0018

/-! Assembly of the `map:0222` certificate (7666 leaves, 19 batches). -/

namespace InfoTheory.HLL40.Cert.M0222

open InfoTheory.HLL40

set_option maxRecDepth 100000

theorem covered : CoveredAt model_map_0222 tauN tauD (rootBox 4) [] :=
  (sp (sp InfoTheory.HLL40.Cert.M0222.B0000.batch
 InfoTheory.HLL40.Cert.M0222.B0001.batch)
 (sp (sp InfoTheory.HLL40.Cert.M0222.B0002.batch
 (sp (sp InfoTheory.HLL40.Cert.M0222.B0003.batch
 (sp InfoTheory.HLL40.Cert.M0222.B0004.batch
 InfoTheory.HLL40.Cert.M0222.B0005.batch))
 (sp (sp InfoTheory.HLL40.Cert.M0222.B0006.batch
 (sp (sp InfoTheory.HLL40.Cert.M0222.B0007.batch
 (sp InfoTheory.HLL40.Cert.M0222.B0008.batch
 InfoTheory.HLL40.Cert.M0222.B0009.batch))
 (sp (sp InfoTheory.HLL40.Cert.M0222.B0010.batch
 InfoTheory.HLL40.Cert.M0222.B0011.batch)
 InfoTheory.HLL40.Cert.M0222.B0012.batch)))
 (sp (sp InfoTheory.HLL40.Cert.M0222.B0013.batch
 (sp InfoTheory.HLL40.Cert.M0222.B0014.batch
 InfoTheory.HLL40.Cert.M0222.B0015.batch))
 InfoTheory.HLL40.Cert.M0222.B0016.batch))))
 (sp InfoTheory.HLL40.Cert.M0222.B0017.batch
 InfoTheory.HLL40.Cert.M0222.B0018.batch)))

/-- **`G < τ` on the whole simplex for `map:0222`.** -/
theorem bound : JobBound model_map_0222 tauN tauD 4 :=
  jobBound_of_coveredAt covered

end InfoTheory.HLL40.Cert.M0222
