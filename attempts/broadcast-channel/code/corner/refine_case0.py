#!/usr/bin/env python3
"""Re-run instance 0 of `corner_scan.py 8 7 weak` with larger auxiliary
alphabets / more restarts, to test whether the UVc - Marton gap persists."""
import numpy as np
from corner_scan import Corner, random_channel
rng0 = np.random.default_rng(7)
W1K = random_channel(rng0, 2, 2); W2 = random_channel(rng0, 3, 3)
e = rng0.uniform(0.0, 0.1, size=2)
W1K = np.array([[1 - e[0], e[0]], [e[1], 1 - e[1]]])
t = rng0.uniform(0.2, 0.8); W2[0] = t * W2[1] + (1 - t) * W2[2]
c = Corner(W1K, W2)
print("W1K=", W1K.round(6).tolist(), "W2=", W2.round(6).tolist())
print("G =", c.G()[0])
print("UVc (grid 41) =", c.uv_corner(grid=41))
print("Marton (|W|=|V|=4, 40 restarts) =", c.marton_corner(nw=4, nv=4, restarts=40))
