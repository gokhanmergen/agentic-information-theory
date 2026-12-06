"""Direct evaluation of the counterexample in Claim 1 of 2026-12-03-codex-attack-conditional-epi.md:
X ~ U[0,1], W ~ U[0,4], S = X + W, V = quantizer of S: plateau cell [1,4] plus n equal bins on each tail [0,1], [4,5].
Courtade's arbitrary-auxiliary form:  N(S) e^{-2 I(X;V)} >= N(X) e^{-2 I(S;V)} + N(W)  (nats, d = 1).
I(S;V) = H(V);  I(X;V) = H(V) - H(V|X), with S | X=x uniform on [x, x+4].  Integrals over x by fine midpoint rule."""
import numpy as np
c = 2*np.pi*np.e
NX, NW, NS = 1/c, 16/c, 16*np.exp(0.25)/c
def H(p):
    p = p[p > 0]; return -np.sum(p*np.log(p))
for n in [4, 16, 64, 256, 1024]:
    edges = np.r_[np.linspace(0, 1, n+1), np.linspace(4, 5, n+1)]   # cells: n lower bins, [1,4], n upper bins
    cells = [(edges[i], edges[i+1]) for i in range(n)] + [(1.0, 4.0)] + [(edges[n+1+i], edges[n+2+i]) for i in range(n)]
    xs = (np.arange(20000) + 0.5)/20000
    Pcond = np.array([[max(0, min(b, x+4) - max(a, x))/4 for (a, b) in cells] for x in xs])
    PV = Pcond.mean(0)
    HV = H(PV); HVgX = np.mean([H(r) for r in Pcond])
    IXV, ISV = HV - HVgX, HV
    lhs = NS*np.exp(-2*IXV); rhs = NX*np.exp(-2*ISV) + NW
    print(f"n={n}: I(X;V)={IXV:.6f}, H(V)={HV:.4f};  LHS={lhs:.6f}  RHS={rhs:.6f}  -> {'VIOLATED' if lhs < rhs else 'holds'} (LHS-RHS={lhs-rhs:+.3e})")
