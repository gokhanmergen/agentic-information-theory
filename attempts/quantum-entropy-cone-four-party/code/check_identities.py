"""Symbolic check of the linear entropy identities (1), (2) [all 5-party states] and (6), (7) [5-party pure states]
claimed in 2026-12-05-gemini-4-neon-quantum-copy-matus-and-purification.md (Claims 1, 4).
Entropies are formal symbols S(X) for nonempty X; for pure states S(X) = S(complement) and S(ABCDE) = 0.
Conventions tried:  Ing(A,B;C,D) = I(A:B|C)+I(A:B|D)+I(C:D)-I(A:B)   [pair (A,B) first]
                    Ing'(A,B;C,D) = I(C:D|A)+I(C:D|B)+I(A:B)-I(C:D)  [pair (C,D)]
                    ZY(A,B;C,D) = I(A:B)+I(A:CD)+3I(C:D|A)+I(C:D|B)-2I(C:D)  (Zhang-Yeung; and swapped variant)
A conditional entropy S(X|Y) = S(XY) - S(Y)."""
from collections import defaultdict
from itertools import permutations
P = 'ABCDW'
def S(X, pure=False, coef=1):
    X = ''.join(sorted(set(X)))
    v = defaultdict(float)
    if not X: return v
    if pure:
        comp = ''.join(c for c in 'ABCDE' if c not in X)
        if len(X) > len(comp) or (len(X) == len(comp) and X > comp): X = comp
        if not X: return v
    v[X] += coef; return v
def add(*vs):
    out = defaultdict(float)
    for c, v in vs:
        for k, x in v.items(): out[k] += c*x
    return out
def I(X, Y, Z='', pure=False):
    return add((1, S(X+Z, pure)), (1, S(Y+Z, pure)), (-1, S(X+Y+Z, pure)), (-1, S(Z, pure)))
def Sc(X, Y, pure=False): return add((1, S(X+Y, pure)), (-1, S(Y, pure)))
def zero(v): return all(abs(x) < 1e-12 for x in v.values())
def Ing(a, b, c, d, pure=False): return add((1, I(a, b, c, pure)), (1, I(a, b, d, pure)), (1, I(c, d, '', pure)), (-1, I(a, b, '', pure)))
def IngP(a, b, c, d, pure=False): return Ing(c, d, a, b, pure)
def ZY(a, b, c, d, pure=False):
    return add((1, I(a, b, '', pure)), (1, I(a, c+d, '', pure)), (3, I(c, d, a, pure)), (1, I(c, d, b, pure)), (-2, I(c, d, '', pure)))
def ZYs(a, b, c, d, pure=False): return ZY(c, d, a, b, pure)
W = 'W'
# identity (1): Ing(C,D;A,B) + I(A:C|W) - I(A:C|DW) + I(A:W|C) + I(C:W|A)  ==  RHS
def rhs1():
    return add((1, I('A','B',W)), (1, I('A',W,'BCD')), (1, I('B',W,'C')), (1, I('B',W,'D')), (1, I('C','D','BW')),
               (1, I('C',W,'AB')), (1, I('D',W,'A')), (1, I('D',W,'C')), (-1, I(W,'B','AC')), (-1, I(W,'D','AC')), (-1, I(W,'BD','AC')))
for name, ing in [('Ing', Ing), ("Ing'", IngP)]:
    lhs = add((1, ing('C','D','A','B')), (1, I('A','C',W)), (-1, I('A','C','D'+W)), (1, I('A',W,'C')), (1, I('C',W,'A')))
    print(f"(1) with {name}(C,D;A,B): identity holds = {zero(add((1,lhs),(-1,rhs1())))}")
def rhs2():
    return add((1, I('A','B',W)), (1, I('A',W,'C')), (1, I('A',W,'D')), (1, I('B',W,'C')), (1, I('B',W,'D')),
               (1, I('C','D','A'+W)), (1, I('C','D','B'+W)), (1, I('C',W,'AB')), (1, I('D',W,'ABC')),
               (1, S(W)), (-1, S('A')), (-2, S('CW')), (2, S('AC')), (-2, S('DW')), (2, S('AD')), (3, S('CDW')), (-3, S('ACD')),
               (-1, I(W,'A','CD')), (-1, I(W,'B','CD')), (-1, I(W,'AB','CD')))
for name, zy in [('ZY', ZY), ('ZY-swapped', ZYs)]:
    print(f"(2) with {name}(A,B;C,D): identity holds = {zero(add((1, zy('A','B','C','D')), (-1, rhs2())))}")
# (6), (7) for pure ABCDE
r6 = add((1, I('A','D','BC',True)), (1, I('C','D','A',True)), (1, Sc('A','BD',True)), (1, Sc('A','CD',True)))
r7 = add((1, I('A','B','CD',True)), (1, I('B','C','A',True)), (1, Sc('C','B',True)), (1, Sc('C','ABD',True)))
for name, ing in [('Ing', Ing), ("Ing'", IngP)]:
    print(f"(6) {name}(A,E;C,D) pure: {zero(add((1, ing('A','E','C','D',True)), (-1, r6)))};  "
          f"(7) {name}(A,B;C,E) pure: {zero(add((1, ing('A','B','C','E',True)), (-1, r7)))}")
