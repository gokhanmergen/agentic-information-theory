import HLL40.Cert.M0002.B0000
import HLL40.Cert.M0002.B0001
import HLL40.Cert.M0002.B0002
import HLL40.Cert.M0002.B0003
import HLL40.Cert.M0002.B0004
import HLL40.Cert.M0002.B0005
import HLL40.Cert.M0002.B0006
import HLL40.Cert.M0002.B0007
import HLL40.Cert.M0002.B0008
import HLL40.Cert.M0002.B0009
import HLL40.Cert.M0002.B0010
import HLL40.Cert.M0002.B0011
import HLL40.Cert.M0002.B0012
import HLL40.Cert.M0002.B0013
import HLL40.Cert.M0002.B0014
import HLL40.Cert.M0002.B0015
import HLL40.Cert.M0002.B0016
import HLL40.Cert.M0002.B0017
import HLL40.Cert.M0002.B0018
import HLL40.Cert.M0002.B0019
import HLL40.Cert.M0002.B0020
import HLL40.Cert.M0002.B0021
import HLL40.Cert.M0002.B0022
import HLL40.Cert.M0002.B0023
import HLL40.Cert.M0002.B0024
import HLL40.Cert.M0002.B0025
import HLL40.Cert.M0002.B0026
import HLL40.Cert.M0002.B0027
import HLL40.Cert.M0002.B0028
import HLL40.Cert.M0002.B0029
import HLL40.Cert.M0002.B0030
import HLL40.Cert.M0002.B0031
import HLL40.Cert.M0002.B0032
import HLL40.Cert.M0002.B0033
import HLL40.Cert.M0002.B0034
import HLL40.Cert.M0002.B0035
import HLL40.Cert.M0002.B0036
import HLL40.Cert.M0002.B0037
import HLL40.Cert.M0002.B0038
import HLL40.Cert.M0002.B0039
import HLL40.Cert.M0002.B0040

/-! Assembly of the `map:0002` certificate (9285 leaves, 41 batches). -/

namespace InfoTheory.HLL40.Cert.M0002

open InfoTheory.HLL40

set_option maxRecDepth 100000

theorem covered : CoveredAt model_map_0002 tauN tauD (rootBox 4) [] :=
  (sp (sp (sp (sp InfoTheory.HLL40.Cert.M0002.B0000.batch
 InfoTheory.HLL40.Cert.M0002.B0001.batch)
 (sp (sp (sp (sp InfoTheory.HLL40.Cert.M0002.B0002.batch
 (sp (sp (sp (sp InfoTheory.HLL40.Cert.M0002.B0003.batch
 (sp (sp (sp InfoTheory.HLL40.Cert.M0002.B0004.batch
 InfoTheory.HLL40.Cert.M0002.B0005.batch)
 InfoTheory.HLL40.Cert.M0002.B0006.batch)
 InfoTheory.HLL40.Cert.M0002.B0007.batch))
 (sp (sp (sp (sp InfoTheory.HLL40.Cert.M0002.B0008.batch
 (sp (sp (sp (sp InfoTheory.HLL40.Cert.M0002.B0009.batch
 (sp (sp (sp InfoTheory.HLL40.Cert.M0002.B0010.batch
 InfoTheory.HLL40.Cert.M0002.B0011.batch)
 InfoTheory.HLL40.Cert.M0002.B0012.batch)
 InfoTheory.HLL40.Cert.M0002.B0013.batch))
 (sp (sp (sp InfoTheory.HLL40.Cert.M0002.B0014.batch
 InfoTheory.HLL40.Cert.M0002.B0015.batch)
 InfoTheory.HLL40.Cert.M0002.B0016.batch)
 InfoTheory.HLL40.Cert.M0002.B0017.batch))
 InfoTheory.HLL40.Cert.M0002.B0018.batch)
 InfoTheory.HLL40.Cert.M0002.B0019.batch))
 (sp (sp (sp (sp InfoTheory.HLL40.Cert.M0002.B0020.batch
 (sp (sp (sp InfoTheory.HLL40.Cert.M0002.B0021.batch
 InfoTheory.HLL40.Cert.M0002.B0022.batch)
 InfoTheory.HLL40.Cert.M0002.B0023.batch)
 InfoTheory.HLL40.Cert.M0002.B0024.batch))
 InfoTheory.HLL40.Cert.M0002.B0025.batch)
 InfoTheory.HLL40.Cert.M0002.B0026.batch)
 InfoTheory.HLL40.Cert.M0002.B0027.batch))
 InfoTheory.HLL40.Cert.M0002.B0028.batch)
 InfoTheory.HLL40.Cert.M0002.B0029.batch))
 InfoTheory.HLL40.Cert.M0002.B0030.batch)
 InfoTheory.HLL40.Cert.M0002.B0031.batch))
 (sp (sp (sp InfoTheory.HLL40.Cert.M0002.B0032.batch
 InfoTheory.HLL40.Cert.M0002.B0033.batch)
 InfoTheory.HLL40.Cert.M0002.B0034.batch)
 InfoTheory.HLL40.Cert.M0002.B0035.batch))
 InfoTheory.HLL40.Cert.M0002.B0036.batch)
 InfoTheory.HLL40.Cert.M0002.B0037.batch))
 InfoTheory.HLL40.Cert.M0002.B0038.batch)
 (sp InfoTheory.HLL40.Cert.M0002.B0039.batch
 InfoTheory.HLL40.Cert.M0002.B0040.batch))

/-- **`G < τ` on the whole simplex for `map:0002`.** -/
theorem bound : JobBound model_map_0002 tauN tauD 4 :=
  jobBound_of_coveredAt covered

end InfoTheory.HLL40.Cert.M0002
