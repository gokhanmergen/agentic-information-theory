import HLL40.Models

/-! Controls for the kernel checker on a box of width `2^-32` around HLL's optimiser (19)
(map 0120). The scheme-K bound on this box exceeds `G(19)` by only `1.5·10⁻¹⁰`, so:
* with target `G(19) + 10⁻⁹` the check succeeds (`plus_ok`);
* with target `G(19) - 10⁻⁹` it must fail, since `G(19)` is attained in the box; `minus_fails`
  proves (by kernel evaluation) that `checkBox` returns `false` there. -/

namespace InfoTheory.HLL40

def p19box : List Int × List Int :=
  ([249070375179776703, 3183227123018734074, 2267696539433529965, 12746750027487576280],
   [249070379474743999, 3183227127313701370, 2267696543728497261, 12746750031782543576])

theorem plus_ok : checkBox model_map_0120 p19box.1 p19box.2
    (-1064713408442773850) 1000000000000000000 = true := by
  decide +kernel

theorem minus_fails : checkBox model_map_0120 p19box.1 p19box.2
    (-1064713410442773850) 1000000000000000000 = false := by
  decide +kernel

end InfoTheory.HLL40

#print axioms InfoTheory.HLL40.plus_ok
#print axioms InfoTheory.HLL40.minus_fails
