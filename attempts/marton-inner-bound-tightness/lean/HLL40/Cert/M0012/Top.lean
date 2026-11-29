import HLL40.Cert.M0012.B0000
import HLL40.Cert.M0012.B0001
import HLL40.Cert.M0012.B0002
import HLL40.Cert.M0012.B0003
import HLL40.Cert.M0012.B0004
import HLL40.Cert.M0012.B0005
import HLL40.Cert.M0012.B0006
import HLL40.Cert.M0012.B0007
import HLL40.Cert.M0012.B0008
import HLL40.Cert.M0012.B0009
import HLL40.Cert.M0012.B0010
import HLL40.Cert.M0012.B0011
import HLL40.Cert.M0012.B0012
import HLL40.Cert.M0012.B0013
import HLL40.Cert.M0012.B0014
import HLL40.Cert.M0012.B0015
import HLL40.Cert.M0012.B0016
import HLL40.Cert.M0012.B0017
import HLL40.Cert.M0012.B0018
import HLL40.Cert.M0012.B0019
import HLL40.Cert.M0012.B0020
import HLL40.Cert.M0012.B0021
import HLL40.Cert.M0012.B0022
import HLL40.Cert.M0012.B0023
import HLL40.Cert.M0012.B0024

/-! Assembly of the `map:0012` certificate (7886 leaves, 25 batches). -/

namespace InfoTheory.HLL40.Cert.M0012

open InfoTheory.HLL40

set_option maxRecDepth 100000

theorem covered : CoveredAt model_map_0012 tauN tauD (rootBox 4) [] :=
  (sp (sp InfoTheory.HLL40.Cert.M0012.B0000.batch
 InfoTheory.HLL40.Cert.M0012.B0001.batch)
 (sp (sp (sp InfoTheory.HLL40.Cert.M0012.B0002.batch
 (sp (sp (sp InfoTheory.HLL40.Cert.M0012.B0003.batch
 (sp InfoTheory.HLL40.Cert.M0012.B0004.batch
 InfoTheory.HLL40.Cert.M0012.B0005.batch))
 InfoTheory.HLL40.Cert.M0012.B0006.batch)
 (sp (sp (sp InfoTheory.HLL40.Cert.M0012.B0007.batch
 (sp (sp (sp InfoTheory.HLL40.Cert.M0012.B0008.batch
 (sp InfoTheory.HLL40.Cert.M0012.B0009.batch
 InfoTheory.HLL40.Cert.M0012.B0010.batch))
 InfoTheory.HLL40.Cert.M0012.B0011.batch)
 (sp (sp (sp InfoTheory.HLL40.Cert.M0012.B0012.batch
 InfoTheory.HLL40.Cert.M0012.B0013.batch)
 InfoTheory.HLL40.Cert.M0012.B0014.batch)
 InfoTheory.HLL40.Cert.M0012.B0015.batch)))
 InfoTheory.HLL40.Cert.M0012.B0016.batch)
 (sp (sp (sp InfoTheory.HLL40.Cert.M0012.B0017.batch
 (sp InfoTheory.HLL40.Cert.M0012.B0018.batch
 InfoTheory.HLL40.Cert.M0012.B0019.batch))
 InfoTheory.HLL40.Cert.M0012.B0020.batch)
 InfoTheory.HLL40.Cert.M0012.B0021.batch))))
 InfoTheory.HLL40.Cert.M0012.B0022.batch)
 (sp InfoTheory.HLL40.Cert.M0012.B0023.batch
 InfoTheory.HLL40.Cert.M0012.B0024.batch)))

/-- **`G < τ` on the whole simplex for `map:0012`.** -/
theorem bound : JobBound model_map_0012 tauN tauD 4 :=
  jobBound_of_coveredAt covered

end InfoTheory.HLL40.Cert.M0012
