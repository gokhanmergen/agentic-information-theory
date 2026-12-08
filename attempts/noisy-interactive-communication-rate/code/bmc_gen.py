"""Emit the pair table for bmc_dp.cpp:  python3 bmc_gen.py T | ./bmc_dp"""
import sys; from bmc_tree import build
Xs, Ys, P, TAU = build(int(sys.argv[1])); taus = sorted(set(TAU.values()))
print(len(Xs), len(Ys), len(P))
for p in P: print(p[0], p[1], taus.index(TAU[p]))
