"""High-precision threshold: private information of the equiprobable antipodal pair with Bloch radius t
through the depolarizing channel is f(p,t) = a(p) t^2 + O(t^4); the P1>0 threshold of this family is the
root of a(p) (the optimal radius -> 0 at threshold).  a(p) = lim f/t^2, evaluated at t=1e-20 with 80 digits."""
import mpmath as mp
mp.mp.dps = 80
def S(M):
    w = mp.eighe(M, eigvals_only=True) if hasattr(mp, 'eighe') else mp.eigh(M, eigvals_only=True)
    return -mp.fsum(x*mp.log(x, 2) for x in w if x > mp.mpf(10)**-70)
I2 = mp.eye(2); X = mp.matrix([[0,1],[1,0]]); Y = mp.matrix([[0,-1j],[1j,0]]); Z = mp.matrix([[1,0],[0,-1]])
def f(p, t):
    K = [mp.sqrt(1-p)*I2, mp.sqrt(p/3)*X, mp.sqrt(p/3)*Y, mp.sqrt(p/3)*Z]
    rho = lambda s: (I2 + s*t*Z)/2
    B = lambda r: sum((k*r*k.H for k in K), mp.zeros(2))
    E = lambda r: mp.matrix([[mp.fsum([(K[i]*r*K[j].H)[a, a] for a in range(2)]) for j in range(4)] for i in range(4)])
    r1, r2, avg = rho(1), rho(-1), I2/2
    return (S(B(avg)) - (S(B(r1)) + S(B(r2)))/2) - (S(E(avg)) - (S(E(r1)) + S(E(r2)))/2)
t = mp.mpf(10)**-20
a = lambda p: f(p, t)/t**2
root = mp.findroot(a, mp.mpf('0.2116'))
print("a(0.20) =", mp.nstr(a(mp.mpf('0.2')), 10), " a(0.22) =", mp.nstr(a(mp.mpf('0.22')), 10))
print("threshold p* =", mp.nstr(root, 20))

# Claim 1 defining equation 2b + 2ab ln(a/b)/(a-b) = (a-b)^2, a=1-p, b=p/3
eq1 = lambda p: 2*(p/3) + 2*(1-p)*(p/3)*mp.log((1-p)/(p/3))/((1-p)-(p/3)) - ((1-p)-(p/3))**2
print("root of Claim-1 equation     =", mp.nstr(mp.findroot(eq1, mp.mpf('0.2116')), 20))
# Claim 2 two-Pauli centered threshold: 2L(a,b) = a^2, a=1-p, b=p/2, L(u,v)=uv ln(u/v)/(u-v)
L = lambda u, v: u*v*mp.log(u/v)/(u-v)
eq2 = lambda p: 2*L(1-p, p/2) - (1-p)**2
print("root of Claim-2 (two-Pauli)  =", mp.nstr(mp.findroot(eq2, mp.mpf('0.26')), 20))
