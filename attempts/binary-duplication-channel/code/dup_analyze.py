#!/usr/bin/env python3
"""Post-process certified bounds written by dup_certify.py.

    python3 dup_analyze.py grid1.jsonl grid2.jsonl ...

Prints (a) the certified intervals [L, U] (bits), (b) certified second differences on every
equally spaced triple p-h, p, p+h found in the data, using
      C(p-h) + C(p+h) - 2 C(p)  >=  L(p-h) + L(p+h) - 2 U(p)        (certified lower bound)
      C(p-h) + C(p+h) - 2 C(p)  <=  U(p-h) + U(p+h) - 2 L(p)        (certified upper bound)
and (c) a comparison with Table 1 of Cheraghchi-Ribeiro (arXiv:1806.06218), whose columns are
the Mercier-Tarokh-Labeau lower/upper bounds [their ref 14] and the analytic bound (30).
Only runs with an empty exclusion set are used.  All comparisons are done in arb.
"""
import sys, json
from fractions import Fraction
from flint import arb, ctx

ctx.prec = 192

CR_TABLE1 = {  # p: (MTL lower, MTL upper, CR analytic upper (30)), bits per input bit, 6 decimals
    '0.05': ('0.814457', '0.814464', '0.814464'), '0.10': ('0.714096', '0.714114', '0.714114'),
    '0.15': ('0.640901', '0.643267', '0.640930'), '0.20': ('0.583575', '0.583611', '0.583611'),
    '0.25': ('0.537038', '0.537076', '0.537076'), '0.30': ('0.498427', '0.498463', '0.498463'),
    '0.35': ('0.465925', '0.465957', '0.465957'), '0.40': ('0.438291', '0.438318', '0.438318'),
    '0.45': ('0.414637', '0.414659', '0.414660'), '0.50': ('0.394311', '0.394331', '0.394333'),
    '0.55': ('0.376821', '0.376849', '0.376855'), '0.60': ('0.361775', '0.361794', '0.361875'),
    '0.65': ('0.348491', '0.348575', '0.349152'), '0.70': ('0.336593', '0.336946', '0.338551'),
    '0.75': ('0.325900', '0.326678', '0.330062'), '0.80': ('0.316257', '0.317317', '0.323856'),
    '0.85': ('0.307560', '0.308767', '0.320448'), '0.90': ('0.299601', '0.300952', '0.321210'),
    '0.95': ('0.292373', '0.293788', '0.330824'), '0.99': ('0.287036', '0.288476', '0.368459'),
}

def load(files):
    data = {}
    for fn in files:
        for line in open(fn):
            d = json.loads(line)
            if d.get('exclude'):
                continue
            p = Fraction(d['p'])
            L = arb(d['L_lo']).lower()
            U = arb(d['U_hi']).upper()
            assert L < U
            data[p] = (L, U, d)
    return dict(sorted(data.items()))

def main(files):
    data = load(files)
    ps = list(data)
    print('# certified intervals (bits per input bit)')
    print('%-8s %-22s %-22s %-9s %s' % ('p', 'L', 'U', 'gap', 'Rmax'))
    for p in ps:
        L, U, d = data[p]
        print('%-8s %-22s %-22s %.1e %d' % (p, L.str(16, radius=False), U.str(16, radius=False),
                                           float(U - L), d['Rmax']))
    print('\n# certified second differences')
    pset = set(ps)
    n_pos = n_neg = n_und = 0
    worst = None
    rows = []
    for p in ps:
        for h in sorted({abs(p - x) for x in ps if x != p}):
            if p - h in pset and p + h in pset and h <= Fraction(1, 20):
                Lm, Um, _ = data[p - h]; L0, U0, _ = data[p]; Lp, Up, _ = data[p + h]
                lo = Lm + Lp - 2 * U0
                hi = Um + Up - 2 * L0
                if lo > 0:
                    n_pos += 1
                elif hi < 0:
                    n_neg += 1
                    print('CERTIFIED MIDPOINT-CONVEXITY VIOLATION at p=%s h=%s' % (p, h))
                else:
                    n_und += 1
                if h == Fraction(1, 100):
                    rows.append((p, lo, hi))
                    if worst is None or lo < worst[1]:
                        worst = (p, lo)
    print('triples with certified positive 2nd difference: %d, negative: %d, undecided: %d'
          % (n_pos, n_neg, n_und))
    print('h = 0.01 triples: %d; smallest certified lower bound on 2nd difference: %s at p=%s'
          % (len(rows), worst[1].str(5), worst[0]))
    for p, lo, hi in rows:
        print('  p=%-7s 2nd diff in [%s, %s]' % (p, lo.str(8, radius=False), hi.str(8, radius=False)))
    print('\n# comparison with Cheraghchi-Ribeiro Table 1 (6-decimal values)')
    for key, (mlo, mup, cr) in CR_TABLE1.items():
        p = Fraction(key)
        if p not in data:
            continue
        L, U, _ = data[p]
        # table entries are printed to 6 decimals (rounded or truncated: unknown), so an entry t
        # is only flagged if it is incompatible with every real number in [t, t + 1e-6).
        tol = arb('1e-6')
        flags = []
        if arb(mup) + tol < L:
            flags.append('MTL "upper" %s < certified L by >= %.2e (beyond 6-decimal rounding)'
                         % (mup, float(L - arb(mup))))
        elif arb(mup) < L:
            flags.append('MTL "upper" %s below L only within 6-decimal rounding' % mup)
        if arb(cr) + tol < L:
            flags.append('CR(30) %s < certified L beyond rounding' % cr)
        if arb(mlo) - tol > U:
            flags.append('MTL lower > certified U')
        print('p=%s  C in [%s, %s]  MTL=(%s, %s) CR30=%s  %s' % (
            key, L.str(10, radius=False), U.str(10, radius=False), mlo, mup, cr,
            '; '.join(flags) if flags else 'consistent'))

def support(files, rmax=12, thr=1e-6):
    """Certified support information for small run lengths r <= rmax.
    negligible: cost share r P_r / E[R] <= thr for EVERY input law P with rate >= L(p)
                (pi_bound from a full run);
    essential:  a run with input r excluded has certified U_{-r}(p) < L(p), so every input law
                with rate > U_{-r}(p) (in particular any capacity-achieving law) has P_r > 0."""
    full, excl = {}, {}
    for fn in files:
        for line in open(fn):
            d = json.loads(line)
            p = Fraction(d['p'])
            if d.get('exclude'):
                excl[(p, tuple(d['exclude']))] = arb(d['U_hi']).upper()
            else:
                full.setdefault(p, d)
                if 'pi_bound' in d:
                    full[p] = d
    print('\n# certified support information (r <= %d)' % rmax)
    for p in sorted(full):
        d = full[p]
        L = arb(d['L_lo']).lower()
        neg = [int(r) for r, v in d.get('pi_bound', {}).items() if int(r) <= rmax and v <= thr]
        ess = [ex[0] for (pp, ex), U in excl.items() if pp == p and len(ex) == 1 and U < L]
        noness = [ex[0] for (pp, ex), U in excl.items() if pp == p and len(ex) == 1 and not U < L]
        if 'pi_bound' in d or ess or noness:
            print('p=%-7s negligible(share<=%.0e): %s  essential: %s  exclusion-undecided: %s'
                  % (p, thr, neg, sorted(ess), sorted(noness)))
            for (pp, ex), U in sorted(excl.items()):
                if pp == p:
                    print('      C restricted to Z>=1 minus %s <= %s  <  L(p) = %s by %.2e'
                          % (list(ex), U.str(12, radius=False), L.str(12, radius=False), float(L - U)))


if __name__ == '__main__':
    if sys.argv[1] == '--support':
        support(sys.argv[2:])
    else:
        main(sys.argv[1:])
