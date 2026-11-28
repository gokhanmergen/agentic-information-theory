import HLL40.Boxes

/-! Timing: one leaf box of map 0120 checked by kernel evaluation. -/

namespace InfoTheory.HLL40

theorem box0_ok : checkBox model_map_0120 box_map_0120_0.1 box_map_0120_0.2 tauN tauD = true := by
  decide +kernel

end InfoTheory.HLL40
