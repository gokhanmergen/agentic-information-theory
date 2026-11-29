import HLL40.Cert.M0102.B0000
import HLL40.Cert.M0102.B0001
import HLL40.Cert.M0102.B0002
import HLL40.Cert.M0102.B0003
import HLL40.Cert.M0102.B0004
import HLL40.Cert.M0102.B0005
import HLL40.Cert.M0102.B0006
import HLL40.Cert.M0102.B0007
import HLL40.Cert.M0102.B0008
import HLL40.Cert.M0102.B0009
import HLL40.Cert.M0102.B0010
import HLL40.Cert.M0102.B0011
import HLL40.Cert.M0102.B0012
import HLL40.Cert.M0102.B0013
import HLL40.Cert.M0102.B0014
import HLL40.Cert.M0102.B0015
import HLL40.Cert.M0102.B0016
import HLL40.Cert.M0102.B0017
import HLL40.Cert.M0102.B0018
import HLL40.Cert.M0102.B0019
import HLL40.Cert.M0102.B0020
import HLL40.Cert.M0102.B0021
import HLL40.Cert.M0102.B0022
import HLL40.Cert.M0102.B0023
import HLL40.Cert.M0102.B0024
import HLL40.Cert.M0102.B0025
import HLL40.Cert.M0102.B0026
import HLL40.Cert.M0102.B0027
import HLL40.Cert.M0102.B0028
import HLL40.Cert.M0102.B0029
import HLL40.Cert.M0102.B0030
import HLL40.Cert.M0102.B0031
import HLL40.Cert.M0102.B0032
import HLL40.Cert.M0102.B0033

/-! Assembly of the `map:0102` certificate (6798 leaves, 34 batches). -/

namespace InfoTheory.HLL40.Cert.M0102

open InfoTheory.HLL40

set_option maxRecDepth 100000

theorem covered : CoveredAt model_map_0102 tauN tauD (rootBox 4) [] :=
  (sp (sp (sp InfoTheory.HLL40.Cert.M0102.B0000.batch
 (sp (sp (sp (sp InfoTheory.HLL40.Cert.M0102.B0001.batch
 (sp (sp (sp (sp InfoTheory.HLL40.Cert.M0102.B0002.batch
 (sp (sp (sp InfoTheory.HLL40.Cert.M0102.B0003.batch
 InfoTheory.HLL40.Cert.M0102.B0004.batch)
 InfoTheory.HLL40.Cert.M0102.B0005.batch)
 InfoTheory.HLL40.Cert.M0102.B0006.batch))
 (sp (sp (sp (sp InfoTheory.HLL40.Cert.M0102.B0007.batch
 (sp (sp (sp (sp InfoTheory.HLL40.Cert.M0102.B0008.batch
 (sp (sp (sp InfoTheory.HLL40.Cert.M0102.B0009.batch
 InfoTheory.HLL40.Cert.M0102.B0010.batch)
 InfoTheory.HLL40.Cert.M0102.B0011.batch)
 InfoTheory.HLL40.Cert.M0102.B0012.batch))
 (sp (sp (sp InfoTheory.HLL40.Cert.M0102.B0013.batch
 InfoTheory.HLL40.Cert.M0102.B0014.batch)
 InfoTheory.HLL40.Cert.M0102.B0015.batch)
 InfoTheory.HLL40.Cert.M0102.B0016.batch))
 InfoTheory.HLL40.Cert.M0102.B0017.batch)
 InfoTheory.HLL40.Cert.M0102.B0018.batch))
 (sp (sp (sp (sp InfoTheory.HLL40.Cert.M0102.B0019.batch
 InfoTheory.HLL40.Cert.M0102.B0020.batch)
 InfoTheory.HLL40.Cert.M0102.B0021.batch)
 InfoTheory.HLL40.Cert.M0102.B0022.batch)
 InfoTheory.HLL40.Cert.M0102.B0023.batch))
 InfoTheory.HLL40.Cert.M0102.B0024.batch)
 InfoTheory.HLL40.Cert.M0102.B0025.batch))
 InfoTheory.HLL40.Cert.M0102.B0026.batch)
 InfoTheory.HLL40.Cert.M0102.B0027.batch))
 (sp InfoTheory.HLL40.Cert.M0102.B0028.batch
 InfoTheory.HLL40.Cert.M0102.B0029.batch))
 InfoTheory.HLL40.Cert.M0102.B0030.batch)
 InfoTheory.HLL40.Cert.M0102.B0031.batch))
 InfoTheory.HLL40.Cert.M0102.B0032.batch)
 InfoTheory.HLL40.Cert.M0102.B0033.batch)

/-- **`G < τ` on the whole simplex for `map:0102`.** -/
theorem bound : JobBound model_map_0102 tauN tauD 4 :=
  jobBound_of_coveredAt covered

end InfoTheory.HLL40.Cert.M0102
