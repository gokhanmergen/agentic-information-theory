# Independent 60-digit re-evaluation of the closed-form bounds of Theorem 3 (uniform grid).
from mpmath import mp, mpf, sqrt, log, npdf, ncdf, ceil
mp.dps = 60
def T(s, L):
    t = L/s
    return 2*s**2*(t*npdf(t) + 1 - ncdf(t))
def run(Delta, L):
    Delta=mpf(Delta); L=mpf(L)
    M = int(ceil(L/Delta - mpf('1e-30'))); Le = M*Delta; K=2*M+1
    TX, TY, TZ = T(1,Le), T(sqrt(2),Le), T(1/sqrt(2),Le/2)
    eX = sqrt(Delta**2/4 + TX); eY = sqrt(Delta**2/4 + TY); eZ = sqrt(Delta**2/4 + TZ/4)
    sDd = mpf(1)/2 + eX/2 + eY/4 + eZ
    R1 = log(1 + 2*(1/sqrt(2) + eX + eY/2)**2, 2)/2
    R2 = log(1 + 8*(sqrt(mpf(5)/8) + eX/2 + eY/4)**2, 2)/2
    DG = (sDd + eX)**2
    v0 = 2**(-2*R1)/2
    basic = log(v0**2/(DG - v0), 2)/2
    add = log(1 + 2**(-2*R1), 2)/2
    return dict(K=K, Le=Le, TX=TX, TY=TY, TZ4=TZ/4, eX=eX, eY=eY, eZ=eZ, R1=R1, DG=DG, v0=v0, slack=DG-v0, R2=R2,
                basic=basic, add=add, epi=basic+add, gapb=basic-R2, gape=basic+add-R2)
r = run('5e-3', 9)
for k,v in r.items(): print(k, mp.nstr(v, 15) if not isinstance(v,int) else v)
print("--- printed claims check (ub: printed >= true ; lb: printed <= true)")
claims = [('eX','ub','2.50001e-3'),('eY','ub','2.50334e-3'),('eZ','ub','2.50021e-3'),('R1','ub','0.50383'),('DG','ub','0.25693'),
          ('v0','lb','0.24867'),('slack','ub','0.00825'),('R2','ub','1.29534'),('basic','lb','1.45337'),('add','lb','0.29120'),
          ('epi','lb','1.74457'),('gapb','lb','0.15803'),('gape','lb','0.44924')]
for k,t,p in claims:
    ok = (mpf(p) >= r[k]) if t=='ub' else (mpf(p) <= r[k])
    print(k,t,p,'true=',mp.nstr(r[k],12),'OK' if ok else 'FAIL')
print("--- tails", mp.nstr(r['TX'],5), mp.nstr(r['TY'],5), mp.nstr(r['TZ4'],5))
print("--- table")
for D,L in [('1e-2',8),('5e-3',9),('2e-3',10),('1e-3',10),('5e-4',11),('1e-4',12)]:
    q=run(D,L); print(D,L,q['K'],*[mp.nstr(q[k],7) for k in ['R1','slack','R2','basic','gapb','gape']])
# asymptotic constant check: gap - 0.5log2(1/Delta) -> -0.5 log2(6(22+3sqrt2))
for D in ['1e-4','1e-6','1e-8']:
    q=run(D, 1/mpf(D)); print('asym',D, mp.nstr(q['gapb'] - log(1/mpf(D),2)/2, 10), mp.nstr(-log(6*(22+3*sqrt(2)),2)/2,10))
print('--- table 5dp nearest')
for D,L in [('1e-2',8),('5e-3',9),('2e-3',10),('1e-3',10),('5e-4',11),('1e-4',12)]:
    q=run(D,L); print(D,L,q['K'],*['%.5f'%float(mp.nstr(q[k],20)) for k in ['R1','slack','R2','basic','gapb','gape']], *[mp.nstr(q[k],9) for k in ['basic','gapb','gape']])
