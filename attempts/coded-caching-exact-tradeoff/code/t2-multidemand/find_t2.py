"""Two/three-demand t=2 search with small generating sets for partial symmetry.

Run from this directory. For example
    python3 find_t2.py 8 6 112345 111678 --out /tmp/rebuilt.json
"""
import argparse
from fractions import Fraction
from itertools import combinations, permutations
from pathlib import Path
import sparsify_lib as sl
import caching_lp as lp


class PartialSymmetryLP(lp.CachingLP):
    def _relevant_group(self):
        # For each broadcast subset generate its pointwise stabilizer.
        # Then one transporter to each ordered image suffices.
        identity = tuple(range(self.K))
        files = tuple(range(self.N))
        out = set()
        for count in range(1, len(self.D)+1):
            for src in combinations(self.D, count):
                free = sorted(set(files).difference(*src))
                for i,j in zip(free,free[1:]):
                    f = list(files)
                    f[i],f[j] = j,i
                    out.add((tuple(f), identity))
                for dst in permutations(self.D, count):
                    generated = {identity}
                    gens = []
                    for user in permutations(identity):
                        if dst == src and user in generated:
                            continue
                        f = {}
                        if any(f.setdefault(d[i], e[user[i]]) != e[user[i]]
                               for d,e in zip(src,dst) for i in identity):
                            continue
                        if len(set(f.values())) < len(f):
                            continue
                        f.update(zip(free,sorted(set(files)-set(f.values()))))
                        out.add((tuple(f[i] for i in files), user))
                        if dst != src:
                            break
                        gens.append(user)
                        todo = list(generated)
                        while todo:
                            h = todo.pop()
                            for g in gens:
                                t = tuple(h[i] for i in g)
                                if t not in generated:
                                    generated.add(t)
                                    todo.append(t)
        yield from sorted(out)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('N', type=int)
    p.add_argument('K', type=int)
    p.add_argument('demands', nargs='+')
    p.add_argument('--out', type=Path)
    args = p.parse_args()
    N,K = args.N,args.K
    D = [tuple(int(i)-1 for i in d) for d in args.demands]
    assert all(len(d)==K and min(d)>=0 and max(d)<N for d in D)
    base = lp.linprog
    def ipm(*a, **kw):
        kw['method'] = 'highs-ipm'
        return base(*a, **kw)
    sl.linprog = lp.linprog = ipm
    model = PartialSymmetryLP(N,K,D)
    memory = Fraction(2*N,K)
    target = Fraction(K-2,3)
    v,res = model.solve(float(memory))
    assert res.success, res.message
    slope = -sum(x for x,y in zip(res.ineqlin.marginals,model.ub_labels) if y[0]=='cache')
    a = Fraction(slope).limit_denominator(10000)
    b = target+a*memory
    print(N,K,args.demands,model.m,len(model.ineq_ids),v,a,b,flush=True)
    if args.out and abs(v-float(target))<1e-8:
        sl.sparsify(model,N,K,D,a,b,args.out)


if __name__ == '__main__':
    main()
