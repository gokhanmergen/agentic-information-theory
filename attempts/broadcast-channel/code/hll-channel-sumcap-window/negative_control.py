#!/usr/bin/env python3
"""Negative controls for certlib.certify_nonpos: perturb each kind of certified inequality so that
it becomes FALSE, and check that the branch-and-bound refuses to certify it (it must raise).
A certifier that "passes" these would have no power.

  B1-  : base tangent plane l lowered by 1e-9      (I1 - I2 <= l - 1e-9 is false at the contact point)
  U1-  : UV plane l_a lowered by 1e-8
  J1-  : first inner plane of list inner1 lowered by 1e-8 (false at its contact point)
  J3-  : outer plane l_1 lowered by 1e-7

Usage: python -I negative_control.py
"""
from __future__ import annotations

import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import certify as C  # noqa: E402
import certlib as CL  # noqa: E402


def must_fail(name, fn):
    try:
        fn()
    except AssertionError as e:
        print("PASS  %-4s refused, as required (%s)" % (name, e))
        return True
    print("FAIL  %-4s was certified although false" % name)
    return False


def main():
    P = C.PAR
    ok = True
    lb = C.aff(P["base"]["l"]).shifted("-1e-9")
    ok &= must_fail("B1-", lambda: CL.certify_nonpos([(1, C.CH_Y), (-1, C.CH_Z)], [C.neg_aff(lb)], max_nodes=200_000))
    la = C.aff(P["UV"]["l_a"]).shifted("-1e-8")
    ok &= must_fail("U1-", lambda: CL.certify_nonpos([(1, C.CH_Y), (-1, C.CH_Z)], [C.neg_aff(la)], max_nodes=200_000))
    # inner plane with the smallest float margin is the one whose contact is tightest; any plane works
    m0 = C.aff(P["Jbound"]["inner1"][0]).shifted("-1e-8")
    ok &= must_fail("J1-", lambda: CL.certify_nonpos([(1, C.CH_J), (-1, C.CH_Y)], [C.neg_aff(m0)], max_nodes=200_000))
    inner = [C.aff(x) for x in P["Jbound"]["inner1"]]
    outer = C.aff(P["Jbound"]["outer1"]).shifted("-1e-7")
    affs = [C.diff_aff(m, outer) for m in inner]
    ok &= must_fail("J3-", lambda: CL.certify_nonpos([(CL.fmpq(1, 2), C.CH_Y), (CL.fmpq(-1, 2), C.CH_J)], affs,
                                                     max_nodes=200_000))
    print("ALL NEGATIVE CONTROLS BEHAVED" if ok else "NEGATIVE CONTROL FAILURE")


if __name__ == "__main__":
    main()
