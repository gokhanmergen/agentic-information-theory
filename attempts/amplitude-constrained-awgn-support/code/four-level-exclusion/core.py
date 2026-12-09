"""Ball-arithmetic KKT quantities with mean-value enclosures over parameter boxes.
Input P = (1-al) B_A + al B_a, a = rho*A, unit noise, nats.
i(x) = x^2/2 - E log M(x+Z), M(y) = (1-al) g_A(y) + al g_a(y), g_s(y)=e^{-s^2/2}cosh(sy).
Trapezoid rule, step h = 1/(CS*L), nodes |y| <= L+T, explicit error radii."""
from flint import arb, ctx
ctx.prec = 120
L, CS, T = 6, 23, 24
H = arb(1) / (CS * L)
N = (L + T) * CS * L
SQ2PI = (2 * arb.pi()).sqrt()

def _radii():
    pi = arb.pi(); e = arb(1).exp()
    den = (2 * pi * CS).exp() - 1
    # values: |kernel| <= 2 phi(t) 3(1+t^2), |log M| <= 2048(1+|t|)  (L<=26)
    strip_v = 2 * arb(61440 * 3) / den
    t = arb(T); phiT = (-(t * t) / 2).exp() / SQ2PI
    g = (1 + t) ** 3 * phiT       # (1+|t|)^3 >= (1+|t|)(1+t^2)/... crude, decreasing for t>=2
    integ = ((1 + t) / t) ** 3 * (t * t * phiT + 2 * phiT)   # >= int_T^inf t^3 phi * ((1+T)/T)^3
    tail_v = 2 * 2048 * 3 * (H * g + integ)
    # parameter derivatives: |d log M| <= 15 (2L+1+|t|) e^{L^2/2 + L|u|}, |u|<=|t|+L
    Lr = arb(L); a0 = 2 * Lr + 1
    EW2 = 1 + Lr**2; EW4 = Lr**4 + 6 * Lr**2 + 3
    # int (1+t^2)(a0+1+t^2) phi(t) (e^{Lt}+e^{-Lt}) dt
    mom = 2 * (Lr**2 / 2).exp() * ((a0 + 1) + (a0 + 2) * EW2 + EW4)
    strip_d = 2 * (6 * 15 * (1.5 * Lr**2).exp() * mom) / den
    # tail: |F| <= 3(1+t^2)*15*(a0+|t|)*e^{1.5L^2}*phi(t)e^{L|t|} = C*poly*e^{2L^2}... phi(|t|-L)
    s = t - Lr; phis = (-(s * s) / 2).exp() / SQ2PI
    # for |t|>=T: (1+t^2)(a0+|t|) <= (1+T^2)(a0+T)*(|t|/T)^3 and phi(t)e^{L|t|}=e^{L^2/2}phi(|t|-L)
    # int_{T}^inf t^3 phi(t-L) dt <= ((T)/(s))^3 * int_s^inf w^3 phi(w) dw = (T/s)^3 (s^2+2)phi(s)
    cpoly = (1 + t * t) * (a0 + t) / t**3
    tail_d = 2 * 45 * (1.5 * Lr**2).exp() * (Lr**2 / 2).exp() * cpoly * (t**3 * phis * H * 2 + (t / s)**3 * (s * s + 2) * phis)
    return (strip_v + tail_v).upper(), (strip_d + tail_d).upper()
EV, ED = _radii()
PV, PD = arb(0, EV), arb(0, ED)
NODES = [arb(k) * H for k in range(N + 1)]

def sums(A, a, al, pts, want_grad):
    """For each x in pts: [E logM(x+Z), E Z logM(x+Z), E (Z^2-1) logM(x+Z)] and, if want_grad,
    E[d_theta logM(x+Z)] and E[Z d_theta logM(x+Z)] for theta = A, a, al."""
    # balls may overshoot [0,1] by mag rounding; the error radii are applied only to the
    # genuine parameters (0<=al<=1) inside the ball, so the enclosure stays valid for them.
    assert A.upper() <= L and a.upper() <= L and al.lower() > -1e-6 and al.upper() < 1 + 1e-6
    for x in pts: assert x.lower() > -1e-6 and x.upper() <= L, x
    eA2 = (-(A * A) / 2).exp() / 2; ea2 = (-(a * a) / 2).exp() / 2
    nv = 3 + (6 if want_grad else 0)
    acc = [[arb(0)] * nv for _ in pts]
    for k, y in enumerate(NODES):
        eA = (A * y).exp(); ea = (a * y).exp()
        cA = eA2 * (eA + 1 / eA); ca = ea2 * (ea + 1 / ea)
        sA = eA2 * (eA - 1 / eA); sa = ea2 * (ea - 1 / ea)
        M = (1 - al) * cA + al * ca
        lm = M.log()
        if want_grad:
            dA = (1 - al) * (y * sA - A * cA) / M
            da = al * (y * sa - a * ca) / M
            dl = (ca - cA) / M
        wk = 1 if k else arb(1) / 2
        for j, x in enumerate(pts):
            z1 = y - x; z2 = -y - x
            p1 = (-(z1 * z1) / 2).exp() * wk; p2 = (-(z2 * z2) / 2).exp() * wk
            k0 = p1 + p2; k1 = z1 * p1 + z2 * p2; k2 = (z1 * z1 - 1) * p1 + (z2 * z2 - 1) * p2
            r = acc[j]
            r[0] += k0 * lm; r[1] += k1 * lm; r[2] += k2 * lm
            if want_grad:
                r[3] += k0 * dA; r[4] += k0 * da; r[5] += k0 * dl
                r[6] += k1 * dA; r[7] += k1 * da; r[8] += k1 * dl
    f = H / SQ2PI
    out = []
    for r in acc:
        out.append([v * f + PV for v in r[:3]] + [v * f + PD for v in r[3:]])
    return out

def quantities(A, rho, al, xt, want_grad):
    """Return dict with G(0), G(a), i'(a), G(x) for x in xt (fixed reals),
    and if want_grad their gradients w.r.t. (A, rho, al)."""
    a = rho * A
    if a.rad() > 0:  # tighter hull of {rho*A}: rho, A >= 0 on genuine parameters
        lo = max(rho.lower(), arb(0)) * A.lower(); hi = rho.upper() * A.upper()
        a = arb(lo).union(arb(hi))
    pts = [arb(0), a, A] + list(xt)
    S = sums(A, a, al, pts, want_grad)
    i = [x * x / 2 - s[0] for x, s in zip(pts, S)]
    ip = [x - s[1] for x, s in zip(pts, S)]
    ipp = [1 - s[2] for s in S]
    res = {}
    iA = i[2]
    vals = [i[0] - iA, i[1] - iA, ip[1]] + [v - iA for v in i[3:]]
    if not want_grad:
        return vals
    # partials at fixed x: D_theta i(x) = -E[d_theta logM]; D_theta i'(x) = -E[Z d_theta logM]
    Di = [[-s[3], -s[4], -s[5]] for s in S]       # wrt (A, a, al)
    Dip = [[-s[6], -s[7], -s[8]] for s in S]
    def tot(Dv, extra_dx):  # convert (A,a,al) partials to (A,rho,al)
        dA, da, dl = Dv
        return [dA + da * rho + extra_dx[0], da * A + extra_dx[1], dl]
    gA = tot(Di[2], [ip[2], 0])  # x = A moves with A
    grads = []
    g0 = tot(Di[0], [0, 0]); grads.append([u - v for u, v in zip(g0, gA)])
    g1 = tot(Di[1], [ip[1] * rho, ip[1] * A]); grads.append([u - v for u, v in zip(g1, gA)])
    g2 = tot(Dip[1], [ipp[1] * rho, ipp[1] * A]); grads.append(g2)
    for j in range(3, len(pts)):
        gj = tot(Di[j], [0, 0]); grads.append([u - v for u, v in zip(gj, gA)])
    return vals, grads
