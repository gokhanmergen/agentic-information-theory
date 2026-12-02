#!/usr/bin/env python3
"""Exact data of the Huang-Liu-Liu (HLL, arXiv:2608.19869v1) channels, in nats.

Base channel T (HLL (14)-(15)): input {0,1,2}, outputs Y, Z in {0,1,2}.
Lifted channel T~ (HLL (30)-(35)): input (x,k) in {0,1,2} x [N], N = 2^M, M = 2*10^6; each use
draws a selector Q in {0,1,2} with P(Q=0)=lam, P(Q=1)=d0, P(Q=2)=d1, revealed to both receivers;
Q=0: (Y,Z) ~ T(.|x);  Q=j+1: both receivers see G_j(x,k) = k if x = j, else an erasure symbol
(j = 0, 1).  Weights (32) are exact rationals with lam + d0 + d1 = 1.

The decimals are those printed in HLL, as transcribed in
attempts/marton-inner-bound-tightness/code/hll_check.py and
attempts/marton-inner-bound-tightness/code/lifting/lifted_instance_arb.py (both cross-checked
against the arXiv PDF by earlier reviewers).  If those files are present, `crosscheck()`
re-asserts equality (read-only).
"""
from __future__ import annotations

import os
import re
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
MARTON = os.path.join(HERE, "..", "..", "..", "marton-inner-bound-tightness", "code")

TY_S = [["0.385361043864", "0.358548005177", "0.256090950959"],
        ["0.790302113033", "0.091025394735", "0.118672492232"],
        ["0.113168779849", "0.520687239901", "0.366143980250"]]
TZ_S = [["0.390396602690", "0.207292393713", "0.402311003597"],
        ["0.293627666338", "0.040944965497", "0.665427368165"],
        ["0.396880111705", "0.507497881167", "0.095622007128"]]
PSTAR_S = ["0.704504835923", "0.172563088231", "0.122932075846"]

LAM = Fr(99999977198527428838942, 10**23)
D0 = Fr(20970790337007940, 10**23)
D1 = Fr(1830682234153118, 10**23)
MEXP = 2_000_000                      # N = 2^MEXP, L = MEXP ln 2

TY = [[Fr(x) for x in r] for r in TY_S]
TZ = [[Fr(x) for x in r] for r in TZ_S]
PSTAR = [Fr(x) for x in PSTAR_S]
assert LAM + D0 + D1 == 1 and min(LAM, D0, D1) > 0
for _M in (TY, TZ):
    for _r in _M:
        assert sum(_r) == 1 and min(_r) > 0
assert sum(PSTAR) == 1

# Certified values quoted (not recomputed here) from
# attempts/marton-inner-bound-tightness/code/lifting/lifted_instance_arb.out:
#   M_{T~ (x) 2} >= 0.6016862422970873920420 (exact M*, exact C; lower endpoint of the ball
#   [0.6016862422970873920420 +/- 2.24e-23]) and M_{T~} <= 0.3008413661002684696681 (+/- 3.07e-23)
# exact two-letter functional at HLL's Appendix-A law and its I(U;V|W) (same file, lower / upper
# endpoints of [0.1833045943278075898887487 +/- 1.38e-26] and [0.009264735029677910031689355 +/- 2.95e-29])
MSTAR_LO = "0.18330459432780758988873"
C_UV_HI = "0.0092647350296779100317"
TWO_LETTER_LB_STR = "0.6016862422970873920420"
TWO_LETTER_LB_RAD = "2.24e-23"
ONE_LETTER_UB_STR = "0.3008413661002684696681"
ONE_LETTER_UB_RAD = "3.07e-23"


def crosscheck():
    """Return a list of human-readable cross-check results against the sibling attempt's files."""
    out = []
    p = os.path.join(MARTON, "hll_check.py")
    if os.path.exists(p):
        src = open(p, encoding="utf-8").read()
        ns: dict = {}
        exec(src[src.index("TY = [["):src.index("TABLE = [")], ns)  # noqa: S102 (repo file, constants only)
        ok = ns["TY"] == TY_S and ns["TZ"] == TZ_S and ns["PSTAR"] == PSTAR_S
        out.append(("channel/p* identical to marton-inner-bound-tightness/code/hll_check.py", ok))
    p = os.path.join(MARTON, "lifting", "lifted_instance_arb.py")
    if os.path.exists(p):
        src = open(p, encoding="utf-8").read()
        lam = Fr(int(re.search(r"LAM = Fr\((\d+), 10\*\*23\)", src).group(1)), 10**23)
        d0 = Fr(int(re.search(r"D0 = Fr\((\d+), 10\*\*23\)", src).group(1)), 10**23)
        d1 = Fr(int(re.search(r"D1 = Fr\((\d+), 10\*\*23\)", src).group(1)), 10**23)
        mexp = int(re.search(r"MEXP = ([0-9_]+)", src).group(1).replace("_", ""))
        out.append(("weights (32) and M identical to lifting/lifted_instance_arb.py",
                    (lam, d0, d1, mexp) == (LAM, D0, D1, MEXP)))
    p = os.path.join(MARTON, "lifting", "lifted_instance_arb.out")
    if os.path.exists(p):
        src = open(p, encoding="utf-8").read()
        ok = ("(42) with M*, exact C      : M_T~(x)2 >= [%s +/- %s]" % (TWO_LETTER_LB_STR, TWO_LETTER_LB_RAD) in src
              and "U = T12  : M_T~ <= lambda U + shaping + eps <= [%s +/- %s]" % (ONE_LETTER_UB_STR, ONE_LETTER_UB_RAD) in src
              and "M*  = M_{T(x)2}(P*) >= [0.1833045943278075898887487 +/- 1.38e-26]" in src
              and "C = I(U;V|W) = [0.009264735029677910031689355 +/- 2.95e-29]" in src)
        out.append(("quoted two-letter / one-letter / M* / C values present in lifted_instance_arb.out", ok))
    return out


if __name__ == "__main__":
    for name, ok in crosscheck():
        print("PASS " if ok else "FAIL ", name)
