#!/usr/bin/env python3
"""Full 30-direction transverse-Hessian threshold at tau = (I + rt Z)/2, omega = I/2, H = X,
for rt -> 0.  Compare with the closed-form root p_* = 0.2355448120816... of the 2026-12-06 file."""
import numpy as np
import hessian as H

for rt in [0.1, 0.03, 0.01, 0.003]:
    print(rt, H.threshold(rt, 0.0, 0.0, lo=0.2354, hi=0.2357, tol=1e-9, rel=1e-11))
