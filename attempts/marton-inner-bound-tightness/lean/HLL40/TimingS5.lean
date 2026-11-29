import HLL40.CertScale

/-! Timing: one subtree of the anchored `map:0120` certificate (scaling test). -/

namespace InfoTheory.HLL40

theorem cs5_ok : checkCert model_map_0120 tauN tauD cs5 cs5_box.1 cs5_box.2 = true := by
  decide +kernel

end InfoTheory.HLL40
