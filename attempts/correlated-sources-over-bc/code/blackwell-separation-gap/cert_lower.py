"""Certified LOWER bounds from explicit rational distributions (ball arithmetic).

(I)  rho_sep >= value of an explicit separation scheme for the triangular source over Blackwell:
     Gray-Wyner auxiliary Ws with p(ws|u,v) = M, and a Blackwell input p(w,x) = pw * S, give
     rho = min{ m/a, H(Y1)/(a+H(U|Ws)), H(Y2)/(a+H(V|Ws)), (m+H(Y|W))/(log2 3 + I(U;V|Ws)) },
     m = min(I(W;Y1), I(W;Y2)), a = I(UV;Ws)   (Gray-Wyner 1974 + Han 1981 / Claim 3).
(II) rho* >= value of an explicit p(w,x) for the common-part source (q = 1/8) over Blackwell:
     rho = min{ m/H(C), H(Y1)/H(U), H(Y2)/H(V), (m+H(Y|W))/H(UV) }   (Claim 6, separation with Ws=C).
(III) cut-set value rho_cs >= min{ h(p)/H(U), H(p,1-2p,p)/H(UV) } at an explicit symmetric input.
Distributions: rationals from explore/search_lower.py (seed 5), each row re-normalised exactly.
"""
from flint import arb, fmpq
from infoarb import H, hb, normalize_row, blackwell_quantities, amin
F = lambda s: fmpq(*map(int, s.split('/'))) if '/' in s else fmpq(int(s))
log3 = arb(3).log()/arb(2).log()

# ---------- (I) separation scheme, triangular source over Blackwell ----------
M = [normalize_row([F(x) for x in r]) for r in
     [['213699/250000', '141127/1000000', '4077/1000000'],
      ['456457/1000000', '263597/500000', '4087/250000'],
      ['19037/200000', '17537/20000', '5593/200000']]]      # rows: (u,v) = 00, 01, 11
pw = normalize_row([F(x) for x in ['455623/1000000', '19071/250000', '468093/1000000']])
S = [normalize_row([F(x) for x in r]) for r in
     [['5619/100000', '8483/31250', '336177/500000'],
      ['234869/500000', '344917/1000000', '92673/500000'],
      ['630261/1000000', '283503/1000000', '21559/250000']]]
P = [fmpq(1, 3)]*3
K = 3
pws = [sum(P[i]*M[i][k] for i in range(3)) for k in range(K)]
sig = [[P[i]*M[i][k]/pws[k] for i in range(3)] for k in range(K)]   # p(uv | ws=k) on (00,01,11)
HUVw = sum((arb(pws[k])*H(sig[k]) for k in range(K)), arb(0))
HUw = sum((arb(pws[k])*hb(sig[k][2]) for k in range(K)), arb(0))     # U=1 iff uv=11
HVw = sum((arb(pws[k])*hb(sig[k][0]) for k in range(K)), arb(0))     # V=0 iff uv=00
a = log3 - HUVw; b = HUw + HVw - HUVw
I1, I2, H1, H2, HYW = blackwell_quantities(pw, S)
m = I1.min(I2)
rhoI = amin([m/a, H1/(a + HUw), H2/(a + HVw), (m + HYW)/(log3 + b)])
print('(I)  a=%s b=%s  I1=%s I2=%s' % (a, b, I1, I2))
print('(I)  certified: rho_sep >=', rhoI.lower(), '  [enclosure', rhoI, ']')

# ---------- (II) common-part source, explicit p(w,x) ----------
pw2 = normalize_row([F('125091/250000'), F('124909/250000')])
S2 = [normalize_row([F(x) for x in ['676667/1000000', '67867/250000', '10373/200000']]),
      normalize_row([F(x) for x in ['51523/1000000', '271277/1000000', '1693/2500']])]
HC = hb(fmpq(1, 8)); HU = HC + arb(fmpq(7, 8)); HUV = HC + arb(fmpq(7, 4))
I1, I2, H1, H2, HYW = blackwell_quantities(pw2, S2)
m = I1.min(I2)
rhoII = amin([m/HC, H1/HU, H2/HU, (m + HYW)/HUV])
print('(II) certified: rho* >=', rhoII.lower(), '  [enclosure', rhoII, ']')

# ---------- (III) cut-set value at explicit symmetric input ----------
p = fmpq(3824, 10000)
pi = [p, 1 - 2*p, p]
rcs = amin([hb(p)/HU, H(pi)/HUV])
print('(III) certified: rho_cs >=', rcs.lower(), '  [enclosure', rcs, ']')
