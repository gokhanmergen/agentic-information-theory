"""Kabatiansky-Levenshtein kissing exponent.  KL: (1/n)log2 A(n,phi) <= f(phi) with
 f(phi) = (1+s)/(2s) log2((1+s)/(2s)) - (1-s)/(2s) log2((1-s)/(2s)),  s = sin phi.
Combined with the cap-ratio inequality A(n,theta) <= A(n,phi)/ [cap-ratio], whose exponent gives
 (1/n)log2 A(n,theta) <= min_{phi >= theta} [ f(phi) + 0.5 log2(1-cos phi) ] - 0.5 log2(1-cos theta),
i.e. for theta < theta*:  -0.5 log2(1-cos theta) - c,  c = -min_phi g(phi).  Kissing: theta = pi/3."""
import mpmath as mp
mp.mp.dps = 30
def f(phi):
    s = mp.sin(phi); a = (1+s)/(2*s); b = (1-s)/(2*s)
    return a*mp.log(a, 2) - b*mp.log(b, 2)
g = lambda phi: f(phi) + mp.log(1 - mp.cos(phi), 2)/2
ts = mp.findroot(lambda x: mp.diff(g, x), 1.1)
c = -g(ts)
print(f"theta* = {ts} rad = {mp.degrees(ts)} deg,  c = {c}")
print(f"kissing exponent bound = 0.5 - c = {mp.mpf(1)/2 - c}")
print(f"direct KL at pi/3 (no cap trick) = {f(mp.pi/3)}")
print(f"lower bound log2(2/sqrt3) = {mp.log(2/mp.sqrt(3), 2)}")
