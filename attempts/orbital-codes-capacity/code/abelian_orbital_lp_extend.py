"""Extension runs for abelian_orbital_lp.py: (a) forcing a larger block cutoff S than required (the LP value must not
change if the J3/3 optimum is genuine); (b) larger crossovers p, to locate where C_ab(p) departs from J3(p)/3."""
import time
from abelian_orbital_lp import lp_value, J3, h2
print("(a) forced cutoffs")
for p, S in [(0.01, 6), (0.05, 7)]:
    v, S_, L, nb = lp_value(p, S=S)
    print(f"  p={p} S={S_} #blocks={nb}: LP={v:.6f}  J3/3={J3(p)/3:.6f}  diff={v - J3(p)/3:+.2e}", flush=True)
print("(b) larger p (auto cutoff)")
for p in [0.1, 0.12, 0.15, 0.2]:
    t0 = time.time(); v, S, L, nb = lp_value(p)
    print(f"  p={p} S={S} #blocks={nb}: LP={v:.6f}  J3/3={J3(p)/3:.6f}  diff={v - J3(p)/3:+.2e}  C={1-h2(p):.5f}  ({time.time()-t0:.0f}s)", flush=True)
