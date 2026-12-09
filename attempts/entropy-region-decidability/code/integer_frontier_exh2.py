"""Claim 5: try every two-step copy scheme (<= 7 variables) against point(1, d). Usage: python3 integer_frontier_exh2.py 0,0,1,0,0,0,1,0,1,1"""
import sys, time
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from itertools import combinations
from integer_frontier_cuts import lp_feasible, subsets
from integer_frontier_core import point
d = [int(x) for x in sys.argv[1].split(',')]
h = point(1, d)
t0=time.time(); cnt=0
def steps(n, maxA):
    for a in range(1, maxA+1):
        for A in combinations(range(n), a):
            rest=[x for x in range(n) if x not in A]
            for B in subsets(rest):
                if B: yield (A, B)
for s1 in steps(4, 2):
    n1 = 4+len(s1[0])
    if not lp_feasible(h, [s1]): print("1-step cut", s1); sys.exit()
    for s2 in steps(n1, 1 if n1==6 else 2):
        if n1 + len(s2[0]) > 7: continue
        cnt+=1
        if not lp_feasible(h, [s1, s2]):
            print("cut", [s1, s2], cnt, time.time()-t0); sys.exit()
print("no 2-step cut; tried", cnt, time.time()-t0)
