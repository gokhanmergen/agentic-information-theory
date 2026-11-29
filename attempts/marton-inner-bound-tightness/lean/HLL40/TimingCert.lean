import HLL40.CertSub

/-! Timing: a 300-leaf subtree of the anchored `map:0120` certificate, checked by
`checkCert` (splits recomputed in the kernel, anchors supplied). -/

namespace InfoTheory.HLL40

theorem cert_map_0120_ok :
    checkCert model_map_0120 tauN tauD cert_map_0120 cert_map_0120_box.1 cert_map_0120_box.2 = true := by
  decide +kernel

end InfoTheory.HLL40
