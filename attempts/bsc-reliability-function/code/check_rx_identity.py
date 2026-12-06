"""Check the junction identity used in Claim 2 of 2026-12-03-codex-attack-bsc.md:
 at q_x = z/(1+z), R_x = 1 - h(q_x):  b*q_x = 1 - log2(1+z) - R_x,  with z = 2 sqrt(p(1-p)), b = -log2 z,
 and R_x <= R_crit, where R_crit = 1 - h(p_c), p_c = sqrt(p)/(sqrt(p)+sqrt(1-p)).  40 digits."""
import mpmath as mp
mp.mp.dps = 40
h = lambda t: -t*mp.log(t, 2) - (1-t)*mp.log(1-t, 2)
for p in [mp.mpf('0.001'), mp.mpf('0.01'), mp.mpf('0.05'), mp.mpf('0.11'), mp.mpf('0.25'), mp.mpf('0.4')]:
    z = 2*mp.sqrt(p*(1-p)); b = -mp.log(z, 2); qx = z/(1+z); Rx = 1 - h(qx)
    pc = mp.sqrt(p)/(mp.sqrt(p)+mp.sqrt(1-p)); Rc = 1 - h(pc)
    print(f"p={mp.nstr(p,3)}: b*q_x - (1-log2(1+z)-R_x) = {mp.nstr(b*qx - (1 - mp.log(1+z,2) - Rx), 5)};  R_x={mp.nstr(Rx,6)} <= R_c={mp.nstr(Rc,6)}: {Rx <= Rc}")
