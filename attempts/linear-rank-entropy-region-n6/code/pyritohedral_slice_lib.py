import itertools, sys, json
from fractions import Fraction
from math import gcd
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from verify_symmetric_phase_transition import dd_exact_dual, shannon_ineqs_full, cond_ingleton_dict, generate_group, orbits_of_group, rank_exact_rat
from verify_dihedral_five_variable import INEQUALITIES
N=6; FULL=63
def norm_int(v):
    g=0
    for x in v: g=gcd(g,abs(int(x)))
    return tuple(int(x)//g for x in v) if g else tuple(v)
def mi(left,right,given=0):
    c={}
    for m,a in ((left|given,1),(right|given,1),(left|right|given,-1),(given,-1)):
        if m: c[m]=c.get(m,0)+a
    return c
def addto(c,d,s=1):
    for k,v in d.items(): c[k]=c.get(k,0)+s*v
def dfz_form(num, mapping, given=0):
    left,right=INEQUALITIES[num]
    c={}
    for expr,sgn in ((right,1),(left,-1)):
        for term in expr.split():
            co=1
            if term[0].isdigit(): co=int(term[0]); term=term[1:]
            masks=[sum(mapping[l] for l in grp) for grp in term.split('/')]
            if len(masks)==2: masks.append(0)
            addto(c, mi(masks[0],masks[1],masks[2]|given), sgn*co)
    return {k:v for k,v in c.items() if v}
def orbit_sum(c, orbs):
    idx={}
    for j,o in enumerate(orbs):
        for m in o: idx[m]=j
    v=[0]*len(orbs)
    for m,a in c.items(): v[idx[m]]+=a
    return v
def lift(f, orbs):
    h=[0]*64
    for j,o in enumerate(orbs):
        for m in o: h[m]=f[j]
    return h
def ev(c,h): return sum(a*h[m] for m,a in c.items())
def all_groupings5():
    """yield (mapping letters->masks of 6 labels, given) for 5-variable minors: deletions, contractions, mergers"""
    out=[]
    labels=[1<<i for i in range(6)]
    for i in range(6):
        rest=[l for j,l in enumerate(labels) if j!=i]
        out.append((rest,0)); out.append((rest,1<<i))
    for i,j in itertools.combinations(range(6),2):
        rest=[l for k,l in enumerate(labels) if k not in (i,j)]+[(1<<i)|(1<<j)]
        out.append((rest,0))
    return out
def candidate_cuts(orbs):
    seen=set(); out=[]
    def push(c,prov):
        v=norm_int(orbit_sum(c,orbs))
        if any(v) and v not in seen: seen.add(v); out.append((v,prov))
    for c in shannon_ineqs_full(6): push(c,('shannon',sorted(c.items())))
    for groups,given in all_groupings5():
        for perm in itertools.permutations(groups):
            mp=dict(zip('ABCDE',perm))
            for num in INEQUALITIES:
                push(dfz_form(num,mp,given),('dfz',num,perm,given))
    # Ingleton on 4 disjoint groups, conditioned on a 5th disjoint group (incl. empty)
    for assign in itertools.product(range(6),repeat=6):  # 0..3 = A,B,C,D ; 4 = E ; 5 = unused
        g=[0]*6
        for i,a in enumerate(assign): g[a]|=1<<i
        if not all(g[:4]): continue
        if g[0]>g[1] or g[2]>g[3] : continue
        push(cond_ingleton_dict(g[0],g[1],g[2],g[3],g[4]),('ing',tuple(g[:5])))
    return out
