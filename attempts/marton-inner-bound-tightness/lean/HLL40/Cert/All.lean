import HLL40.Cert.M0001.Top
import HLL40.Cert.M0002.Top
import HLL40.Cert.M0012.Top
import HLL40.Cert.M0102.Top
import HLL40.Cert.M0110.Top
import HLL40.Cert.M0111.Top
import HLL40.Cert.M0112.Top
import HLL40.Cert.M0120.Top
import HLL40.Cert.M0121.Top
import HLL40.Cert.M0122.Top
import HLL40.Cert.M0211.Top
import HLL40.Cert.M0212.Top
import HLL40.Cert.M0220.Top
import HLL40.Cert.M0221.Top
import HLL40.Cert.M0222.Top
import HLL40.Cert.M1112.Top
import HLL40.Cert.M1221.Top
import HLL40.Cert.M1222.Top
import HLL40.Cert.SupU.Top
import HLL40.Cert.SupV.Top

/-! All 20 jobs of the HLL40 one-letter certificate: on the reduced domain
(18 two-sided map orbits on the closed 3-simplex, two branches on the closed 2-simplex),
`G_T < τ = T5 + 7·10⁻⁷`. -/

namespace InfoTheory.HLL40.Cert

open InfoTheory.HLL40

theorem wf_M0001 : model_map_0001.WF 4 := by decide
theorem wf_M0002 : model_map_0002.WF 4 := by decide
theorem wf_M0012 : model_map_0012.WF 4 := by decide
theorem wf_M0102 : model_map_0102.WF 4 := by decide
theorem wf_M0110 : model_map_0110.WF 4 := by decide
theorem wf_M0111 : model_map_0111.WF 4 := by decide
theorem wf_M0112 : model_map_0112.WF 4 := by decide
theorem wf_M0120 : model_map_0120.WF 4 := by decide
theorem wf_M0121 : model_map_0121.WF 4 := by decide
theorem wf_M0122 : model_map_0122.WF 4 := by decide
theorem wf_M0211 : model_map_0211.WF 4 := by decide
theorem wf_M0212 : model_map_0212.WF 4 := by decide
theorem wf_M0220 : model_map_0220.WF 4 := by decide
theorem wf_M0221 : model_map_0221.WF 4 := by decide
theorem wf_M0222 : model_map_0222.WF 4 := by decide
theorem wf_M1112 : model_map_1112.WF 4 := by decide
theorem wf_M1221 : model_map_1221.WF 4 := by decide
theorem wf_M1222 : model_map_1222.WF 4 := by decide
theorem wf_SupU : model_sup_u.WF 3 := by decide
theorem wf_SupV : model_sup_v.WF 3 := by decide

theorem all_jobs :
    JobBound model_map_0001 tauN tauD 4 ∧
    JobBound model_map_0002 tauN tauD 4 ∧
    JobBound model_map_0012 tauN tauD 4 ∧
    JobBound model_map_0102 tauN tauD 4 ∧
    JobBound model_map_0110 tauN tauD 4 ∧
    JobBound model_map_0111 tauN tauD 4 ∧
    JobBound model_map_0112 tauN tauD 4 ∧
    JobBound model_map_0120 tauN tauD 4 ∧
    JobBound model_map_0121 tauN tauD 4 ∧
    JobBound model_map_0122 tauN tauD 4 ∧
    JobBound model_map_0211 tauN tauD 4 ∧
    JobBound model_map_0212 tauN tauD 4 ∧
    JobBound model_map_0220 tauN tauD 4 ∧
    JobBound model_map_0221 tauN tauD 4 ∧
    JobBound model_map_0222 tauN tauD 4 ∧
    JobBound model_map_1112 tauN tauD 4 ∧
    JobBound model_map_1221 tauN tauD 4 ∧
    JobBound model_map_1222 tauN tauD 4 ∧
    JobBound model_sup_u tauN tauD 3 ∧
    JobBound model_sup_v tauN tauD 3 :=
  ⟨M0001.bound, M0002.bound, M0012.bound, M0102.bound, M0110.bound, M0111.bound, M0112.bound, M0120.bound, M0121.bound, M0122.bound, M0211.bound, M0212.bound, M0220.bound, M0221.bound, M0222.bound, M1112.bound, M1221.bound, M1222.bound, SupU.bound, SupV.bound⟩

end InfoTheory.HLL40.Cert

#print axioms InfoTheory.HLL40.Cert.all_jobs
