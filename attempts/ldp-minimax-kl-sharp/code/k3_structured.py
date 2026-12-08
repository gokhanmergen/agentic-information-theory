"""Structured asymmetric k=3 families (see k3_asym_search.py): RR mixed with the pair query
{1,2} vs {0} (b = (0,0,s)) and with two pair queries (b = (s,s,0)).  Usage: python3 k3_structured.py E"""
import sys
import numpy as np
from k3_asym_search import channel, C_value, lower_screen
E = float(sys.argv[1])
Crr = C_value(channel((0, 0, 0), E))[0]
print("E=%g C(RR)=%.7f" % (E, Crr), flush=True)
for b in [(0, 0, 0.05), (0, 0, 0.2), (0, 0, 0.5), (0, 0, 0.9), (0.1, 0.1, 0), (0.3, 0.3, 0), (0.5, 0.5, 0)]:
    Q = channel(b, E)
    C, v, e = C_value(Q)
    print("b=%s lb=%.6f C=%.7f ratio=%.6f vertices=%s maxedge=%.6f" % (b, lower_screen(Q), C, C / Crr, np.round(v, 6), max(e)), flush=True)
