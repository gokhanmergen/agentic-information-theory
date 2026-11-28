"""Asymptotic upper bound on C_rho(C5) from the per-codeword Lovasz argument.

R2 <= 1/2 log2 5 - gap(rho),
gap(rho) = max_{0<q<=q*} min( rho - h(q) - q log2(2g), q log2(1/g) ),  q* = 2g/(1+2g),
where g = (sqrt5-1)/2.  Also prints Hu-Shayevitz's time-sharing lower bound 1/2(log2 5 - rho).
"""
import math

g = (math.sqrt(5) - 1) / 2
qstar = 2 * g / (1 + 2 * g)
L = 0.5 * math.log2(5)


def h(q):
    return 0.0 if q <= 0 or q >= 1 else -q * math.log2(q) - (1 - q) * math.log2(1 - q)


def gap(rho, steps=200000):
    best = 0.0
    for i in range(1, steps + 1):
        q = qstar * i / steps
        val = min(rho - h(q) - q * math.log2(2 * g), q * math.log2(1 / g))
        best = max(best, val)
    return best


print(f"g = {g:.6f}, q* = {qstar:.4f}, 1/2 log2 5 = {L:.6f}")
print("rho     upper bound   gap        lower bound (time sharing)")
for rho in [0.001, 0.01, 0.05, 0.1, 0.2, 0.3, 0.5, 0.58, 0.8, 1.0]:
    G = gap(rho)
    print(f"{rho:<7} {L - G:.6f}     {G:.6f}   {0.5 * (math.log2(5) - rho):.6f}")
