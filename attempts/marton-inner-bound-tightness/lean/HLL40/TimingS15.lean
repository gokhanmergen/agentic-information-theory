import HLL40.CertScale

/-! Timing: one subtree of the anchored `map:0120` certificate (scaling test). -/

namespace InfoTheory.HLL40

theorem cs15_ok : checkCert model_map_0120 tauN tauD cs15 cs15_box.1 cs15_box.2 = true := by
  decide +kernel

end InfoTheory.HLL40
