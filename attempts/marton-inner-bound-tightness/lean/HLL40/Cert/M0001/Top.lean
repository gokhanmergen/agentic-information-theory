import HLL40.Cert.M0001.B0000
import HLL40.Cert.M0001.B0001
import HLL40.Cert.M0001.B0002
import HLL40.Cert.M0001.B0003
import HLL40.Cert.M0001.B0004
import HLL40.Cert.M0001.B0005
import HLL40.Cert.M0001.B0006
import HLL40.Cert.M0001.B0007
import HLL40.Cert.M0001.B0008
import HLL40.Cert.M0001.B0009
import HLL40.Cert.M0001.B0010
import HLL40.Cert.M0001.B0011
import HLL40.Cert.M0001.B0012
import HLL40.Cert.M0001.B0013
import HLL40.Cert.M0001.B0014
import HLL40.Cert.M0001.B0015
import HLL40.Cert.M0001.B0016
import HLL40.Cert.M0001.B0017
import HLL40.Cert.M0001.B0018
import HLL40.Cert.M0001.B0019
import HLL40.Cert.M0001.B0020
import HLL40.Cert.M0001.B0021
import HLL40.Cert.M0001.B0022
import HLL40.Cert.M0001.B0023
import HLL40.Cert.M0001.B0024
import HLL40.Cert.M0001.B0025
import HLL40.Cert.M0001.B0026
import HLL40.Cert.M0001.B0027
import HLL40.Cert.M0001.B0028
import HLL40.Cert.M0001.B0029
import HLL40.Cert.M0001.B0030
import HLL40.Cert.M0001.B0031
import HLL40.Cert.M0001.B0032
import HLL40.Cert.M0001.B0033
import HLL40.Cert.M0001.B0034
import HLL40.Cert.M0001.B0035
import HLL40.Cert.M0001.B0036
import HLL40.Cert.M0001.B0037

/-! Assembly of the `map:0001` certificate (9885 leaves, 38 batches). -/

namespace InfoTheory.HLL40.Cert.M0001

open InfoTheory.HLL40

set_option maxRecDepth 100000

theorem covered : CoveredAt model_map_0001 tauN tauD (rootBox 4) [] :=
  (sp (sp (sp (sp InfoTheory.HLL40.Cert.M0001.B0000.batch
 InfoTheory.HLL40.Cert.M0001.B0001.batch)
 InfoTheory.HLL40.Cert.M0001.B0002.batch)
 (sp (sp (sp (sp InfoTheory.HLL40.Cert.M0001.B0003.batch
 (sp (sp (sp (sp InfoTheory.HLL40.Cert.M0001.B0004.batch
 (sp (sp InfoTheory.HLL40.Cert.M0001.B0005.batch
 InfoTheory.HLL40.Cert.M0001.B0006.batch)
 InfoTheory.HLL40.Cert.M0001.B0007.batch))
 InfoTheory.HLL40.Cert.M0001.B0008.batch)
 (sp (sp (sp (sp InfoTheory.HLL40.Cert.M0001.B0009.batch
 (sp (sp (sp (sp InfoTheory.HLL40.Cert.M0001.B0010.batch
 (sp (sp InfoTheory.HLL40.Cert.M0001.B0011.batch
 InfoTheory.HLL40.Cert.M0001.B0012.batch)
 InfoTheory.HLL40.Cert.M0001.B0013.batch))
 InfoTheory.HLL40.Cert.M0001.B0014.batch)
 (sp (sp (sp (sp InfoTheory.HLL40.Cert.M0001.B0015.batch
 InfoTheory.HLL40.Cert.M0001.B0016.batch)
 InfoTheory.HLL40.Cert.M0001.B0017.batch)
 InfoTheory.HLL40.Cert.M0001.B0018.batch)
 InfoTheory.HLL40.Cert.M0001.B0019.batch))
 InfoTheory.HLL40.Cert.M0001.B0020.batch))
 InfoTheory.HLL40.Cert.M0001.B0021.batch)
 (sp (sp (sp (sp InfoTheory.HLL40.Cert.M0001.B0022.batch
 (sp (sp InfoTheory.HLL40.Cert.M0001.B0023.batch
 InfoTheory.HLL40.Cert.M0001.B0024.batch)
 InfoTheory.HLL40.Cert.M0001.B0025.batch))
 InfoTheory.HLL40.Cert.M0001.B0026.batch)
 InfoTheory.HLL40.Cert.M0001.B0027.batch)
 InfoTheory.HLL40.Cert.M0001.B0028.batch))
 InfoTheory.HLL40.Cert.M0001.B0029.batch))
 InfoTheory.HLL40.Cert.M0001.B0030.batch))
 InfoTheory.HLL40.Cert.M0001.B0031.batch)
 (sp (sp InfoTheory.HLL40.Cert.M0001.B0032.batch
 InfoTheory.HLL40.Cert.M0001.B0033.batch)
 InfoTheory.HLL40.Cert.M0001.B0034.batch))
 InfoTheory.HLL40.Cert.M0001.B0035.batch))
 (sp InfoTheory.HLL40.Cert.M0001.B0036.batch
 InfoTheory.HLL40.Cert.M0001.B0037.batch))

/-- **`G < τ` on the whole simplex for `map:0001`.** -/
theorem bound : JobBound model_map_0001 tauN tauD 4 :=
  jobBound_of_coveredAt covered

end InfoTheory.HLL40.Cert.M0001
