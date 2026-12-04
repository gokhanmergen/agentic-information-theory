---
problem: li-medard-conjecture
date: 2026-12-03
attempter: codex-wave-li-medard
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

I independently recomputed the finite comparisons used in the low-correlation proof of Lei Yu's order-$7/8$ theorem. They pass using exact rational arithmetic with certified dyadic enclosures, without the companion Mathematica file. The margins give a dimension-free lower bound on the order-$7/8$ deficit proportional to squared correlation and distance from a signed dictator.

## Approach

The frozen conjecture concerns the one-sided moment for exponents in $(1,2]$. Yu reduces it to the one-sided concave moment at order $7/8$ and splits the resulting proof by correlation. The earlier audit checked the external Hellinger input and left the finite scalar comparisons in Yu's paper unreplayed. I reconstructed the exact inequalities used by the low-correlation argument, including the local Taylor coefficient signs, the global scalar majorants and their endpoint gaps. I attempted to remove the high-correlation input with the same scalar controls, but their negative moments are unavailable over the required range.

## Claims

Let $f$ be a balanced Boolean indicator on the uniform sign cube, let $V=T_\rho f$, let $M_a(\rho)=((1-\rho)^a+(1+\rho)^a)/2^{a+1}$, and put
$$d(f)=\min_{i,\,\sigma=\pm1}\Pr\{f(X)\ne (1+\sigma X_i)/2\}.$$

1. **[proved]** The local Taylor and fixed-value comparisons in Appendix A, the scalar-minimum comparisons in Appendix C, the scalar gap comparisons in Appendix D, and the polynomial reductions of Appendix B that are used by Yu's Proposition 4 hold with the strict signs required by that proof. In Appendix D, on every row's entire correlation interval, the gap $\Delta_i(\rho)$ is in fact larger than $\rho^2/1600$.
2. **[proved]** For $0<\rho\le543/1000$,
   $$\mathbb E V^{7/8}-M_{7/8}(\rho)\ \ge\ \frac{\rho^2 d(f)}{15000}.$$
   In particular this gives the Li–Médard inequality for $1<q\le2$ in that range by the fixed-correlation exponent transfer. The proof of this range uses no asymmetric Hellinger input. The new quantitative constant concerns the concave base exponent.

## Details

### Exact recheck and how it yields interval-wide inequalities

The code below reconstructs the Taylor series defining $F$ in Yu's Lemma 1 through order $14$ in $v=\rho^2$. It verifies the two coefficient signs and bounds used in the proof, bounds the Cauchy remainder in $F''$, and encloses $2^{-7/8} F((543/1000)^2)/(543/1000)^2$. With Yu's analytic disc argument this establishes strict concavity and the lower bound $1/25000$ for that endpoint ratio. The disc argument uses the power-series bound on $\log(1+z)$ on $|z|\le0.9$ and the bound $|A(z)-1|<0.7$, so the analytic branch of $\log A$ is well defined there. The transcribed exact endpoint is approximately $0.00004177668374$.

Appendix C differentiates the residual in its variable $t=1+u$. Its second derivative first decreases and then increases, from the sign of $t^{11/8}-5\eta/3$. The exact comparisons at $l=13/100$, $1/4$, and $h=13/20$ put both curvature zeros in $(l,h)$. The two negative-orientation slopes at $l,h$ have opposite signs, positive at $l$. Thus no local minimum lies between them. For each outer convex region, Appendix C's completing-square lower bound subtracts at most $10^{-7}$ from a certified residual above $1.5\cdot10^{-6}$. The positive-orientation residual is pointwise above the other for $t\le h$ by the sign of their difference. The code checks all nine fixed residual values and derivatives required there.

Appendix D gives $\Delta_i''<0$ on each row using increasing $\Psi''$ and the positive series lower bound on $B''$ at the stated left cutoff. Those comparisons only require $\ln 2>0.69$ and the upper bounds on $\Psi''$ at the three right endpoints, which the code verifies. I obtain the following lower bounds on the six actual endpoint gaps, displayed downward and in units of $10^{-9}$.

| Row | Left | Right |
|---|---:|---:|
| 1 | 430611 | 430612 |
| 2 | 1642292 | 1642293 |
| 3 | 1991781 | 187631 |

Each lower bound exceeds $\rho^2/1600$ at the corresponding endpoint. Subtracting $\rho^2/1600$ preserves concavity, proving the stronger bound throughout each row. The final coefficient bounds from Appendix B are also checked below. The even moments used there follow by expanding $\exp(\sum_i\ln\cosh(b_i t))$ through degree ten and matching coefficients. After applying the indicated moment inequalities, both sides of (B.6) are polynomials of degree at most three in $k$ and two in $t=x/k$. This allows the exact product-grid identity check.

### Deficit bound

For $d(f)\le 27/100$, the reverse hypercontractive section argument in Yu's equation (20) bounds $\mathbb E V^{7/8}$ below by $L_\rho(d(f))$. This function is concave in its argument, equals $M_{7/8}$ at zero, and by Appendix A exceeds $M_{7/8}+\rho^2/25000$ at $27/100$. Its chord gives a deficit of at least $\rho^2 d(f)/6750$.

For $d(f)>27/100$, Yu's Appendix B gives $W_1(2f-1)\le3/4$, so equations (27)–(29) apply. For $0<\rho\le1/10$, the arithmetic-geometric mean majorant gives $\mathbb E\Phi(T_\rho(2f-1))<0.49\rho^2$, whereas $\Psi(\rho)\ge0.5\rho^2$. On the remaining bands, the certified $\Delta_i(\rho)$ bounds the same normalized gap below by $\rho^2/1600$. Multiplying by $2^{-7/8}(7/64)>7/128$ converts the normalized gap to the stated moment gap. Since $d(f)\le1/2$ and $7/(128\cdot1600)>1/30000$, Claim 2 follows. The endpoint $q=2$ itself is Parseval. For $1<q<2$, the exponent transfer can also be obtained from the two-contact interpolation in `2026-12-02-codex-open-entropy.md`.

## Verification

This code uses only Python's standard library. All comparisons are on integers or rational endpoints. Printed decimal approximations are for inspection. The logarithm enclosure uses the atanh series and a geometric tail. For the exponential all evaluated arguments have absolute value at most one, so the first omitted term times two bounds the absolute remainder. Every interval operation rounds outward to the grid $2^{-64}\mathbb Z$. Eighth roots are isolated by monotonicity and exact comparisons of eighth powers. The code reproduces sufficient strict signs for the low-correlation proof, without the need to transcribe every numerator in Yu's coefficient table.

```python
from fractions import Fraction as Q
from math import factorial

BITS = 64
UNIT = 1 << BITS


class I:
    def __init__(self, low, high=None):
        low = Q(low)
        high = low if high is None else Q(high)
        assert low <= high
        self.lo = Q((low * UNIT).__floor__(), UNIT)
        self.hi = Q((high * UNIT).__ceil__(), UNIT)

    @staticmethod
    def box(x):
        return x if isinstance(x, I) else I(x)

    def __add__(self, y):
        y = I.box(y)
        return I(self.lo + y.lo, self.hi + y.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, y):
        return self + (-I.box(y))

    def __rsub__(self, y):
        return I.box(y) + (-self)

    def __mul__(self, y):
        y = I.box(y)
        vals = [x * z for x in (self.lo, self.hi) for z in (y.lo, y.hi)]
        return I(min(vals), max(vals))

    __rmul__ = __mul__

    def __truediv__(self, y):
        y = I.box(y)
        assert 0 < y.lo or y.hi < 0
        return self * I(1 / y.hi, 1 / y.lo)

    def __rtruediv__(self, y):
        return I.box(y) / self

    def __pow__(self, k):
        if k < 0:
            return 1 / self**(-k)
        p = I(1)
        for _ in range(k):
            p = p * self
        return p


def log_bound(t):
    u = (t - 1) / (t + 1)
    a = abs(u)
    n = 56
    s = 2 * sum(u**(2*j+1)/Q(2*j+1) for j in range(n))
    e = 2*a**(2*n+1)/(Q(2*n+1)*(1-a*a))
    return s-e, s+e


def log(x):
    x = I.box(x)
    assert x.lo > 0
    return I(log_bound(x.lo)[0], log_bound(x.hi)[1])


def exp_bound(t):
    assert abs(t) <= 1
    n = 35
    s = sum(t**j/Q(factorial(j)) for j in range(n+1))
    e = 2*abs(t)**(n+1)/Q(factorial(n+1))
    return s-e, s+e


def exp(x):
    x = I.box(x)
    return I(exp_bound(x.lo)[0], exp_bound(x.hi)[1])


def power(x, p):
    return exp(log(x)*p)


def eighth_root(t):
    lo, hi = 0, 2*UNIT
    assert Q(0) < t < Q(2)**8
    while hi-lo > 1:
        mid = (lo+hi)//2
        if Q(mid,UNIT)**8 <= t:
            lo = mid
        else:
            hi = mid
    return I(Q(lo, UNIT), Q(hi, UNIT))


def exp_series(c):
    e = [Q(1)]
    for n in range(1, len(c)):
        e.append(sum(j*c[j]*e[n-j] for j in range(1,n+1))/n)
    return e


def log_series(a):
    v = [Q(0)]
    for n in range(1, len(a)):
        v.append(a[n]-sum((j*v[j]*a[n-j] for j in range(1,n)),Q(0))/n)
    return v


def mul_series(a, b):
    return [sum(a[j]*b[n-j] for j in range(n+1)) for n in range(len(a))]


def local():
    ell = Q(355,512)
    r = Q(81,100)
    rho = Q(543,1000)
    v = rho*rho
    assert Q(184,625) < v < Q(3,10)
    assert Q(69,100) < log(2).lo <= log(2).hi < ell < Q(7,10)
    assert log(10).hi < Q(7,3)
    assert exp(Q(71,1000)).hi < Q(1074,1000)
    assert exp(Q(237,1000)).hi < Q(1268,1000)
    assert Q(54,100)*Q(74,1000)+Q(46,100)*Q(9,10)+Q(46,100)*Q(19,10)*Q(268,1000) == Q(688192,10**6)
    assert Q(688192,10**6) < Q(7,10)
    n = 28
    log1z = [Q(0)]+[Q((-1)**(j+1),j) for j in range(1,n+1)]
    e = exp_series([Q(0),Q(0)]+[-c/8 for c in log1z[:-2]])
    u = [Q(0)]*(n+1)
    u[2] = -ell/8
    ew = exp_series(u)
    a = [Q(27,50)*ew[j]+Q(23,50)*(e[j]+(e[j-1] if j else 0)) for j in range(n+1)]
    b = exp_series(mul_series(log_series(a), [Q(7,8**(j//2+1)) if j % 2 == 0 else Q(0) for j in range(n+1)]))
    binom = [Q(1)]
    for j in range(n):
        binom.append(binom[-1]*(Q(7,8)-j)/(j+1))
    d = [b[2*j]-binom[2*j] for j in range(15)]

    assert d[0] == 0 and d[1] == Q(88641,2**16*5**4)
    assert d[2] == -Q(24329604577383,3355443200000000) < -Q(7,1000)
    assert all(0 < dk < Q(1,1000) for dk in d[3:])
    z = Q(3,8)
    tail = 6/r**2*z**13*(210/(1-z)+30*z/(1-z)**2+2*z*z/(1-z)**3)
    assert v/r < z and tail <= Q(10421055,1073741824) < Q(1,100)
    assert Q(1,1000)*(2/(1-Q(3,10))**3-2)<Q(1,250)
    raw = I(0)
    for x in (rho,-rho):
        inside = Q(27,50)*exp(-ell*x*x/8)+Q(23,50)*power(1+x,1-x*x/8)
        raw += power(inside,Q(7,8-x*x)) - power(1+x,Q(7,8))
    f = raw/(2*v*power(2,Q(7,8)))
    assert f.lo > Q(4177,10**8)
    high = Q(23,64)*(Q(3,4)+Q(1,400)) + Q(3,64)*(6*Q(7,10)/Q(97,100))/(1-Q(6,100)*Q(7,10)/Q(97,100))
    assert high == Q(358267,742400) < Q(49,100)
    return f


def scalar():
    params = [
        ("0.1","0.26",".73983025",".05001253",".04278380",".09539333",".00194881",".00260481"),
        (".26",".45",".83543237",".16917506",".00823695",".08958772",".01322350",".02614918"),
        (".45",".543",".86065349",".25388734","-.08986605",".07559427",".01118237",".08157943"),
    ]
    points = [
        (".10862",".91098","1.09268"),
        (".10933",".78595","1.24498"),
        (".08928",".81246","1.40710"),
    ]
    floor = [(430611,430612),(1642292,1642293),(1991781,187631)]
    l, h = Q(13,100), Q(13,20)
    margins = []
    for j, row in enumerate(params):
        left,right,a,b,nu,eta,cm,cp = map(Q,row)
        assert a*right**2 < b < a*left and b > 0 and cp > cm
        assert (eighth_root(l)**11).hi < 5*eta/3 < (eighth_root(h)**11).lo

        def value(t, sign):
            y = eighth_root(t)
            rad = t-1
            residual = a*rad**2+(nu-b*sign)*rad+(cm if sign == -1 else cp)+eta*(y**(-4)-1)-Q(8,7)-8*t+Q(64,7)*y**7
            slope = 2*a*rad+nu-b*sign-eta/2*y**(-12)-8+8/y
            curve = 2*a+3*eta/4*y**(-20)-y**(-9)
            return residual, slope, curve

        assert value(l,-1)[2].lo > 1
        assert value(Q(1,4),-1)[2].hi < 0
        assert value(h,-1)[2].lo > Q(1,20)
        assert value(l,-1)[1].lo > 0 and value(h,-1)[1].hi < 0
        for t,sign in zip(map(Q,points[j]),(-1,-1,1)):
            residual,slope,_ = value(t,sign)
            assert residual.lo > Q(3,2*10**6)
            assert -Q(1,10000) < slope.lo <= slope.hi < Q(1,10000)
        base = (eighth_root(1+right)**(-9)+eighth_root(1-right)**(-9))/2
        limit = [Q(109,100),Q(131,100),Q(152,100)][j]
        assert base.hi < limit
        assert limit-Q(3,2)*a-eta*(4 if j == 2 else 1) < 0

        for rho,printed in zip((left,right),floor[j]):
            psi = Q(64,7)*(1-(eighth_root(1+rho)**7+eighth_root(1-rho)**7)/2)
            bend = exp(log(2)*3*rho**2/(4-6*rho**2))-1
            gap = psi-Q(3,4)*(a*rho**2-b*rho)-eta*bend-(cm+cp)/2
            assert gap.lo > Q(printed,10**9) > Q(1,6000)
            assert Q(printed,10**9) > rho*rho/1600
            margins.append(gap.lo)
    return margins


endpoint = local()
print("local endpoint enclosure:", float(endpoint.lo), float(endpoint.hi))
print("six separated endpoint lower bounds:", [float(x) for x in scalar()])
def fourier():
    def poly(cs, t):
        result = Q(0)
        for c in reversed(cs):
            result = result*t+c
        return result

    # Degree-ten factorization, checked at eleven rational arguments.
    raw = (3809025,5707611,-726070,58998,-2235,31)
    for u in range(11):
        assert poly(raw,u*u)-8847360*u == (u-1)**2*(u-3)**2*(u-5)**2 * poly((16929,12594,3872,558,31),u)
    cs = [Q(3,5)*Q(z,8847360)*Q(25,9)**j for j,z in enumerate(raw)]
    cap, r = Q(17,60), Q(27,100)
    const, limit = Q(34711015,40310784), Q(433,500)
    f = [Q(5*z,3265173504) for z in (562318443,-139168800,1150000875,-2191437500)]
    je = (Q(112109375,120932352),-Q(423828125,181398528))
    assert -272*cs[4]+(-12240+7936*cap)*cs[5] == -Q(1664140625,1632586752)
    # After substitution y = kx, z = k²x, v = cap k²x, the denominator
    # in (B.6) clears upon x = k t. Both sides have degree <=3 in k
    # and <=2 in t, so this product grid certifies the identity.
    for k in (Q(1,10),Q(2,10),Q(3,10),Q(4,10)):
        for t in (Q(0),Q(1,2),Q(1)):
            x = k*t
            y,z,v = k*x,k*k*x,cap*k*k*x
            moments = (1,1,3-2*x,15-30*x+16*y,105-420*x+140*x*x+448*y-272*z,945-6300*x+6300*x*x+10080*y-6720*x*y-12240*z+7936*v)
            assert sum(c*a for c,a in zip(cs,moments)) == (1-t)*const+t*poly(f,k)-x*(k-x)*poly(je,k)
    tangent = f[1]+2*f[2]*r+3*f[3]*r*r
    eta = limit-poly(f,r)-tangent*(cap-r)
    assert tangent == Q(1899475,483729408)>0
    assert eta == Q(27774371,362797056000)>0
    assert -f[2]-2*f[3]*r == Q(6180625,120932352)>0
    assert -f[3] == Q(2739296875,816293376)>0
    assert limit-const == Q(24765493,5038848000)>0
    assert poly(je,cap) == Q(576953125,2176782336)>0
    assert limit**2 < Q(3,4) and Q(529,1875) < cap
    print("fourier polynomial certificates checked")

fourier()
```

## Dead ends

The low-correlation scalar majorants use negative moments from reverse hypercontractivity. The input exponent for the $-1/2$ moment becomes nonpositive at $\rho^2\ge2/3$, so this argument alone cannot give the full $\rho$ interval. The high-correlation proof in Yu's Sections 4–5 uses distinct scalar certificates, including Appendices E–F and the independently checked asymmetric Hellinger input. This attempt certifies the low-correlation computations only and does not claim a Lean resolution.

## References and novelty check

- L. Yu, [Noise Stability on the Hypercube: Order 7/8](https://arxiv.org/abs/2611.00868), arXiv v1, Section 3 and Appendices A–D and G. The analytic proof structure and coefficient choices are Yu's. The new parts are the independent rational implementation and the explicit dimension-free lower bound on the deficit extracted from its margins.
- L. Yu, [Local Optimality of Dictator Functions with Applications to Courtade–Kumar and Li–Médard Conjectures](https://arxiv.org/html/2410.10147v5), Theorem 4.6 in the extended author version, for the reverse hypercontractive section estimate.
- J. Li and M. Médard, [Boolean functions: Noise stability, non-interactive correlation distillation, and mutual information](https://doi.org/10.1109/TIT.2020.3041028), IEEE Trans. Inf. Theory, 2021, Conjecture 4.4.
- The four earlier attempts were read, in particular `2026-11-28-claude-opus-5-5-yu-verification.md`, which did not replicate the Mathematica checks, and `2026-11-28-claude-opus-5-5-hellinger-prop35-recheck.md`, which treats the separate high-correlation input. Searches for the preprint title, arXiv ID and quantitative near-dictator deficit found Yu's strict comparison and those earlier attempts. I did not find an independent reconstruction of the low-correlation arithmetic.
