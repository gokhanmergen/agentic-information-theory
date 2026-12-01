"""The n=18 record function (Numaro 2026, C > 6.521845710923046575) rebuilt from scratch as
AG(2,3) "2-vs-2" design core on 9 variables + 9 hosted edges, in the core+blocks Model form."""
import numpy as np, pickle, sys
from blocks import Model
from certify import core_from_design, ag23_classes
EDGES = [(27, 283), (45, 173), (195, 227), (360, 362), (216, 220), (54, 118), (325, 341), (390, 398), (432, 433)]
def record_core():
    cl = ag23_classes(); return core_from_design(9, cl[(0, 1)] + cl[(1, 0)], cl[(1, 1)] + cl[(1, 2)])
def record_model():
    mo = Model(9, [1] * 9); mo.cval = record_core().astype(float)
    for j, (a, b) in enumerate(EDGES):
        for x in (a, b): mo.gid[x] = j; mo.ftab[x] = 2      # value -1 iff z_j = 1
    return mo
if __name__ == '__main__':
    mo = record_model(); H, I, mu = mo.evaluate(); print('H', H, 'I', I, 'mean', mu, 'H/(I-1)', H / (I - 1))
    pickle.dump(mo, open(sys.argv[1] if len(sys.argv) > 1 else 'record_model.pkl', 'wb'))
