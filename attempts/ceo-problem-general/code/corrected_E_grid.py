"""Grid check of the CORRECTED scalar inequality (E) of the binary CEO Berger-Tung reduction
(2026-12-01-claude-opus-5-5-bt-sumrate-reduction.md had the two log-sinh weights uncrossed; see 2026-12-03-codex-wave-ceo.md):
  Delta_k(tau) = psi(tau/rho) - psi(rho tau) + ln2 + P0 ln sinh(k b1/2) + P1 ln sinh(k b0/2) - ln sinh(k(b0+b1)/2) + ln cosh(k rho/2)
on region (ii) (P0 e^{k b0} + P1 e^{-k b1} > 1), nats, 50 digits.  Also reports the uncrossed (old) expression minus the corrected
one, which must be >= 0 (rearrangement: P1 > P0 and b1 > b0), so the old grid evidence did not bear on the corrected inequality."""
import mpmath as mp
mp.mp.dps = 50
L2 = mp.log(2)
h = lambda x: -x*mp.log(x) - (1-x)*mp.log(1-x) if 0 < x < 1 else mp.mpf(0)
psi = lambda s: L2 - h((1+s)/2)
def terms(rho, k, tau):
    P0 = (1 - rho*tau)/2; P1 = 1 - P0; b0 = (rho - tau)/(1 - rho*tau); b1 = (rho + tau)/(1 + rho*tau)
    region2 = P0*mp.e**(k*b0) + P1*mp.e**(-k*b1) > 1
    common = psi(tau/rho) - psi(rho*tau) + L2 - mp.log(mp.sinh(k*(b0+b1)/2)) + mp.log(mp.cosh(k*rho/2))
    new = common + P0*mp.log(mp.sinh(k*b1/2)) + P1*mp.log(mp.sinh(k*b0/2))
    old = common + P0*mp.log(mp.sinh(k*b0/2)) + P1*mp.log(mp.sinh(k*b1/2))
    return region2, new, old
mn, arg, n, oldminusnew_min = mp.inf, None, 0, mp.inf
for rho in [mp.mpf(x)/100 for x in (1, 5, 10, 20, 30, 50, 70, 90, 95, 99)]:
    for e in range(-3, 13):
        k = mp.mpf(10)**(mp.mpf(e)/4)
        for i in range(1, 40):
            tau = rho*i/40
            r2, new, old = terms(rho, k, tau)
            if not r2: continue
            n += 1; v = new/tau**2
            if v < mn: mn, arg = v, (rho, k, tau)
            oldminusnew_min = min(oldminusnew_min, old - new)
print(f"{n} region-(ii) grid points; min corrected Delta/tau^2 = {mp.nstr(mn, 8)} at rho={mp.nstr(arg[0],3)}, k={mp.nstr(arg[1],4)}, tau={mp.nstr(arg[2],4)}")
print(f"min (old uncrossed - corrected) = {mp.nstr(oldminusnew_min, 6)}  (>= 0 confirms the old expression dominates)")
