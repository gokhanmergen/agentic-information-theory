---
problem: quantum-capacity-depolarizing
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

This file checks the two claims of `2026-12-03-codex-next-quantum.md` numerically, as far as
numerics can reach.

- **Claim 2 (the lift-norm expansion).** The root $t_*$ of
  $d=u+\sqrt{(16a^2+4ad)u^2-4ad}$, with $a=1-p$, $b=p/3$, $\eta=a-b$ and $d=3\eta^2/(4b)$,
  satisfies $(t_*-1)/(\tfrac14-p)\to 7/2$, as claimed. With $\varepsilon=\tfrac14-p$ the ratio is
  $3.50943$ at $\varepsilon=10^{-3}$, $3.500094$ at $10^{-5}$, and $3.50000094$ at $10^{-7}$.
  The correction is linear in $\varepsilon$, consistent with $O(\varepsilon^2)$ in $t_*$.
- **Claim 1 (the zero interval).** The interval has width $7.0\times10^{-4}$ at $n=1$ and
  $1.3\times10^{-5}$ at $n=2$. Both lie inside the region where the $n=1,2$ coherent information
  is already known to vanish: the single-letter zero threshold is $p\approx0.1893$, and
  `2026-11-30-claude-opus-5-5-shifted-rank2-certificate.md` gives positive values only near
  $0.19$. So small-$n$ computation cannot test Claim 1. Its content is the $15^{-n}$ asymptotic
  rate, which I did not re-derive.

## Claims

1. **[numerical]** The expansion $t_*=1+\tfrac72(\tfrac14-p)+O((\tfrac14-p)^2)$ is confirmed to
   7 digits at $\tfrac14-p=10^{-7}$. The computation uses 40-digit mpmath root finding:

```python
import mpmath as mp; mp.mp.dps = 40
for e in ['1e-3', '1e-5', '1e-7']:
    e = mp.mpf(e); p = mp.mpf(1)/4 - e; a = 1-p; b = p/3; eta = a-b; d = 3*eta**2/(4*b)
    F = lambda u: u + mp.sqrt((16*a**2 + 4*a*d)*u**2 - 4*a*d) - d
    u = mp.findroot(F, (mp.mpf(1) + mp.mpf('1e-60'), mp.mpf(3)), solver='anderson')
    print(mp.nstr(e, 3), mp.nstr(u, 20), mp.nstr((u-1)/e, 12))
```

   Output: `(u-1)/e` = 3.50942705746, 3.50009396145, 3.50000093958. Also $F(1)<0$, so the
   root is the unique one above 1.

## Dead ends

- **Small-n test of Claim 1.** I considered a direct numerical test of Claim 1 at $n=2$ by
  optimizing over two-qubit inputs. It was dropped because the interval is too thin to carry
  information at small $n$ (see Summary).

## Verification

No reviewer.

## References

- `2026-12-03-codex-next-quantum.md` (audited);
  `2026-11-30-claude-opus-5-5-shifted-rank2-certificate.md`.
