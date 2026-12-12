"""Numerics for attempts/bsc-reliability-function/2026-12-12-claude-opus-5-5-shortening-turan.md.

Standard library only, double precision (not a certified computation).

1. Salmon's exact asymptotic Delsarte LP rate J(delta) (arXiv:2610.21263, Thm 1.1,
   elliptic-integral parametrization) and MRRW1 / MRRW2, checked against Salmon's Table 1.
2. The shortening-Turan energy bound
      Psi(theta, delta) = max_{0<=xi<=theta*delta} phi_theta(xi) - h(theta) + 1 - theta
                          + theta*R_UB(delta) - R,
      phi_theta(xi) = b*xi + (1-xi)*h((1-theta)/(1-xi)),
   minimised over admissible (theta, delta) [theta*(1-R_UB(delta)) > 1-R], with
   R_UB in {LP = min(MRRW1, MRRW2), J}; compared with Burnashev's bound
      U_B(R) = G_z(max(q_x, omega_R)) - R,  G_z(d) = b d + 1 - h(d),
   and with the hypothetical spectral-LP bound  G_z(max(q_x, delta_J(R))) - R.
3. Smallest b (largest p) at which the shortening-Turan bound with J beats U_B.
4. Where Burnashev's threshold R_2(p) = R_LP(q_x) would move under the
   spectral-companion hypothesis: R_2^J(p) = J(q_x).
Run: python3 shortening_turan_vs_burnashev.py   (about 1-2 minutes)
"""
import math

log2 = math.log2
LN2 = math.log(2)


def h(x):
    if x <= 0 or x >= 1:
        return 0.0
    return -x * log2(x) - (1 - x) * log2(1 - x)


def bisect(f, lo, hi, it=200):
    flo = f(lo)
    for _ in range(it):
        mid = (lo + hi) / 2
        fm = f(mid)
        if (fm > 0) == (flo > 0):
            lo, flo = mid, fm
        else:
            hi = mid
    return (lo + hi) / 2


def hinv(y):  # inverse of h on [0, 1/2]
    if y <= 0:
        return 0.0
    if y >= 1:
        return 0.5
    return bisect(lambda x: h(x) - y, 1e-300, 0.5)


def golden_min(f, lo, hi, it=100):
    g = (math.sqrt(5) - 1) / 2
    a, b_ = lo, hi
    c, d = b_ - g * (b_ - a), a + g * (b_ - a)
    fc, fd = f(c), f(d)
    for _ in range(it):
        if fc < fd:
            b_, d, fd = d, c, fc
            c = b_ - g * (b_ - a)
            fc = f(c)
        else:
            a, c, fc = c, d, fd
            d = a + g * (b_ - a)
            fd = f(d)
    return min(fc, fd, f(lo), f(hi))


def grid_then_golden(f, lo, hi, n=200):
    xs = [lo + (hi - lo) * k / n for k in range(n + 1)]
    k = min(range(n + 1), key=lambda i: f(xs[i]))
    a, c = xs[max(k - 1, 0)], xs[min(k + 1, n)]
    return min(golden_min(f, a, c), f(xs[k]))


# ---------- rate-distance bounds ----------
def mrrw1(d):
    return h(0.5 - math.sqrt(d * (1 - d)))


def _g(x):
    return h((1 - math.sqrt(1 - x)) / 2)


def mrrw2(d):
    # R <= min_{0<=u<=1-2d} 1 + g(u^2) - g(u^2 + 2 d u + 2 d)
    f = lambda u: 1 + _g(u * u) - _g(min(1.0, u * u + 2 * d * u + 2 * d))
    return grid_then_golden(f, 0.0, 1 - 2 * d, 400)


def rlp(d):
    return min(mrrw1(d), mrrw2(d))


def agm(a, b):
    for _ in range(60):
        a, b = (a + b) / 2, math.sqrt(a * b)
    return a


def ellipK(k):
    return math.pi / (2 * agm(1.0, math.sqrt(1 - k * k)))


def ellipE(k):
    # Carlson-free: E via AGM with the c_n sum
    a, b, c = 1.0, math.sqrt(1 - k * k), k
    s, pw = c * c / 2, 0.5
    for _ in range(60):
        a, b, c = (a + b) / 2, math.sqrt(a * b), (a - b) / 2
        pw *= 2
        s += pw * c * c
    return math.pi / (2 * a) * (1 - s)


def salmon_point(kap):
    kc = math.sqrt(1 - kap * kap)
    K, E, Kc = ellipK(kap), ellipE(kap), ellipK(kc)
    B = 0.25 * math.log(kap) + kc * kc * K * Kc / (2 * math.pi)
    dplus = 0.5 - E / math.pi
    dminus = 0.5 - (E - kc * kc * K) / (math.pi * kap)
    return dplus, 0.5 + B / LN2, dminus, 0.5 - B / LN2


def J(d):
    """Salmon's exact asymptotic Delsarte rate."""
    split = 0.5 - 1 / math.pi
    if abs(d - split) < 1e-13:
        return 0.5
    if d < split:  # delta_+ branch, increasing in kappa
        kap = bisect(lambda k: salmon_point(k)[0] - d, 1e-12, 1 - 1e-15)
        return salmon_point(kap)[1]
    kap = bisect(lambda k: salmon_point(k)[2] - d, 1e-12, 1 - 1e-15)
    return salmon_point(kap)[3]


def inverse_rate(rate, R):  # delta with rate(delta) = R, rate decreasing on (0,1/2)
    return bisect(lambda d: rate(d) - R, 1e-9, 0.5 - 1e-12)


# ---------- channel quantities ----------
def params(p):
    z = 2 * math.sqrt(p * (1 - p))
    b = -log2(z)
    return z, b, z / (1 + z), 1 - log2(1 + z)


def Gz(b, d):
    return b * d + 1 - h(d)


def psi(b, z, R, theta, delta, rub):
    """Shortening-Turan energy-exponent upper bound, or None if inadmissible."""
    if theta * (1 - rub) <= 1 - R + 1e-12:
        return None
    xistar = (theta - z) / (1 - z)
    xi = max(0.0, min(theta * delta, xistar))
    phi = b * xi + (1 - xi) * h((1 - theta) / (1 - xi))
    return phi - h(theta) + 1 - theta + theta * rub - R


def shortening_bound(b, z, R, rate, tgrid=120, dgrid=120):
    best = float("inf")
    arg = None
    # theta = 1 (plain Turan) near the hard-distance threshold delta_UB(R)
    d0 = inverse_rate(rate, R)
    for k in range(1, 400):
        delta = min(0.5, d0 + (0.5 - d0) * (k / 400) ** 3)
        v = psi(b, z, R, 1.0, delta, rate(delta))
        if v is not None and v < best:
            best, arg = v, (1.0, delta)
    for i in range(1, tgrid + 1):
        theta = i / tgrid
        for j in range(1, dgrid + 1):
            delta = 0.5 * j / dgrid
            r = rate(delta)
            v = psi(b, z, R, theta, delta, r)
            if v is not None and v < best:
                best, arg = v, (theta, delta)
    # local refinement
    th, de = arg
    st, sd = 1 / tgrid, 0.5 / dgrid
    for _ in range(40):
        improved = False
        for dt in (-st, 0, st):
            for dd in (-sd, 0, sd):
                t2, d2 = min(1.0, max(1e-6, th + dt)), min(0.5, max(1e-6, de + dd))
                v = psi(b, z, R, t2, d2, rate(d2))
                if v is not None and v < best - 1e-15:
                    best, th, de, improved = v, t2, d2, True
        if not improved:
            st, sd = st / 2, sd / 2
    return best, (th, de)


if __name__ == "__main__":
    # 1. check against Salmon Table 1
    table = [(0.05, 0.82513681, 0.82511283), (0.10, 0.69274074, 0.69252461),
             (0.5 - 1 / math.pi, 0.50177980, 0.5), (0.25, 0.35371054, 0.34959895),
             (0.35, 0.15813294, 0.15745731), (0.45, 0.02526613, 0.02525727)]
    print("delta     MRRW1      MRRW2(ours) Salmon-MRRW2  J(ours)    Salmon-J   R_GV")
    for d, m2, jj in table:
        a2, aj = mrrw2(d), J(d)
        print(f"{d:.5f}  {mrrw1(d):.8f} {a2:.8f}  {m2:.8f}    {aj:.8f} {jj:.8f} {1-h(d):.8f}")
        assert abs(a2 - m2) < 2e-6 and abs(aj - jj) < 2e-7, (d, a2, aj)

    Jcache = {}

    def Jc(d):
        k = round(d, 10)
        if k not in Jcache:
            Jcache[k] = J(d)
        return Jcache[k]

    LPcache = {}

    def LPc(d):
        k = round(d, 10)
        if k not in LPcache:
            LPcache[k] = rlp(d)
        return LPcache[k]

    # 2. shortening-Turan vs Burnashev
    print("\n p      R      U_B(Burnashev) ST[LP]   ST[J]    (theta,delta)_J   specJ     GV-lower")
    for p, Rs in [(0.01, [0.15, 0.30, 0.40, 0.45, 0.50]), (0.05, [0.05, 0.13, 0.20]),
                  (0.1, [0.03, 0.08, 0.11]), (0.001, [0.3, 0.6, 0.7, 0.75])]:
        z, b, q, a = params(p)
        for R in Rs:
            wR = inverse_rate(LPc, R)
            dJ = inverse_rate(Jc, R)
            UB = Gz(b, max(q, wR)) - R
            stlp, _ = shortening_bound(b, z, R, LPc, 60, 60)
            stj, arg = shortening_bound(b, z, R, Jc, 60, 60)
            spec = Gz(b, max(q, dJ)) - R
            low = Gz(b, max(q, hinv(1 - R))) - R
            print(f" {p:<6} {R:<6} {UB:.5f}        {stlp:.5f}  {stj:.5f}  ({arg[0]:.3f},{arg[1]:.3f})     {spec:.5f}   {low:.5f}")
            assert stj >= UB - 1e-9 or p < 1e-6

    # 3. crossover: smallest b at which ST[J] < U_B, for fixed R
    print("\n R     b_cross(ST[J] < U_B)   log10 p_cross   b_cross(min-dist bJ<U_B)")
    for R in [0.4, 0.6, 0.8]:
        wR = inverse_rate(LPc, R)
        dJ = inverse_rate(Jc, R)

        def gap(bb):
            zz = 2 ** (-bb)
            UB = Gz(bb, max(zz / (1 + zz), wR)) - R
            st, _ = shortening_bound(bb, zz, R, Jc, 40, 40)
            return st - UB
        his = [2 ** k for k in range(1, 16)]
        bc = None
        for lo_, hi_ in zip(his, his[1:]):
            if gap(hi_) < 0:
                bc = bisect(gap, lo_, hi_, 40) if gap(lo_) > 0 else lo_
                break
        bmd = (R + h(wR) - 1) / (wR - dJ)
        lp = -2 * (bc + 1) * math.log10(2) if bc else float("nan")
        print(f" {R}   {bc if bc is None else round(bc, 2)}                 {lp:.1f}          {bmd:.1f}")

    # 4. where R_2 would move under the spectral hypothesis, and the Samorodnitsky
    #    barrier r_S(q_x) below which the Delsarte energy LP exceeds a_z - R
    def r_S(d):
        return (1 - h(d) + h(0.5 - math.sqrt(d * (1 - d)))) / 2
    print("\n p       q_x     R_x=R_GV(q)  r_S(q)      R_2^J=J(q)  R_2=R_LP(q)  R_1=MRRW1(q) R_crit   shrink   blocked-frac")
    for p in [0.001, 0.01, 0.02, 0.05, 0.1, 0.2]:
        z, b, q, a = params(p)
        Rc = 1 - h(math.sqrt(p) / (math.sqrt(p) + math.sqrt(1 - p)))
        r2, r2j, rs, rx = LPc(q), Jc(q), r_S(q), 1 - h(q)
        assert rx < rs < r2j < r2 <= mrrw1(q) + 1e-12
        print(f" {p:<7} {q:.5f} {rx:.6f}     {rs:.6f}    {r2j:.6f}    {r2:.6f}     {mrrw1(q):.6f}    {Rc:.5f}  {r2-r2j:.2e} {(rs-rx)/(r2-rx):.3f}")
