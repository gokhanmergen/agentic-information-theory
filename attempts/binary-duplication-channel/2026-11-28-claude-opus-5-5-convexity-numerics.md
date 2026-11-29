---
problem: binary-duplication-channel
date: 2026-11-28
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

I computed the run-length capacity $\sup_P I(R;S)/\mathbb{E}[R]$ of the geometric sticky channel
by Blahut–Arimoto with a cost term and Dinkelbach iteration. Run lengths are truncated at
$R \le 40$, and the computation covers $p \in [0.02, 0.8]$. Every second difference on the grid
of step $0.05$ is positive, from $+0.027$ at $p = 0.1$ down to $+0.0009$ at $p = 0.75$. This is
consistent with the convexity asked by the frozen `Statement`. It is not a proof.

Separately, a provenance audit (recorded in the problem file) found no source that poses the
convexity question. Mitzenmacher (2008) and his 2009 survey do not, and the cited
Kirshner–Farnoud paper could not be located.

## Claims

1. **[heuristic]** The computed values $\hat C(p)$, in bits per input bit, are lower bounds on
   $C_{\mathrm{dup}}(p)$, up to a truncation effect of order $10^{-14}$:

   | $p$ | 0.02 | 0.05 | 0.1 | 0.2 | 0.3 | 0.4 | 0.5 | 0.6 | 0.7 | 0.8 |
   |---|---|---|---|---|---|---|---|---|---|---|
   | $\hat C(p)$ | 0.9017 | 0.8145 | 0.7141 | 0.5836 | 0.4985 | 0.4383 | 0.3943 | 0.3618 | 0.3369 | 0.3173 |

   They are not rigorous lower bounds: the truncated rows are renormalised, and floating-point
   error is not controlled.
2. **[heuristic]** On $p \in \{0.05, 0.10, \dots, 0.80\}$ all second differences of $\hat C$ are
   positive. They decrease monotonically from $0.0272$ to $0.0009$. No violation of convexity is
   visible.
3. **[heuristic]** Re-running with $R \le 60$, $3000$ inner and $30$ outer iterations changes
   $\hat C$ by at most $10^{-5}$ at $p \in \{0.3, 0.5, 0.7, 0.75, 0.8\}$. That is well below the
   smallest second difference.

## Details

Script (`python3 dup.py 0.05 0.1 ...`, about 1 s per point):

```python
import sys
import numpy as np
from scipy.special import gammaln

def chan(p, Rmax, Smax):              # W(s|r) = C(s-1,r-1)(1-p)^r p^(s-r), s >= r >= 1
    r = np.arange(1, Rmax + 1)[:, None]; s = np.arange(1, Smax + 1)[None, :]
    with np.errstate(divide='ignore', invalid='ignore'):
        lw = gammaln(s) - gammaln(r) - gammaln(s - r + 1) + r*np.log1p(-p) + (s - r)*np.log(p)
    return np.where(s >= r, np.exp(lw), 0.0)

def ba_cost(M, cost, lam, iters):     # maximise I(P) - lam * E_P[R]
    P = np.ones(M.shape[0]) / M.shape[0]; logM = np.log(np.where(M > 0, M, 1e-300))
    for _ in range(iters):
        q = P @ M
        D = np.sum(M * (logM - np.log(np.where(q > 0, q, 1e-300))[None, :]), axis=1)
        a = D - lam * cost; P = P * np.exp(a - a.max()); P /= P.sum()
    q = P @ M
    D = np.sum(M * (logM - np.log(np.where(q > 0, q, 1e-300))[None, :]), axis=1)
    return P @ D, P @ cost

def cdup(p, Rmax=40, iters=1500, outer=25):   # Dinkelbach on lam = I/E
    M = chan(p, Rmax, int(Rmax/(1 - p)*3 + 60)); M = M / M.sum(axis=1, keepdims=True)
    cost = np.arange(1, Rmax + 1, dtype=float); lam = 0.5
    for _ in range(outer):
        I, E = ba_cost(M, cost, lam, iters); lam = I / E
    return lam / np.log(2)

for x in sys.argv[1:]:
    print(x, cdup(float(x)))
```

What this does not establish:
- **Behaviour near the ends.** It says nothing about $p > 0.8$, where longer runs matter and
  the truncation at $R \le 40$ bites, or about $p \to 0$.
- **Rigour.** The values are not certified. A rigorous Lean disproof or proof would need
  certified lower bounds, from explicit input distributions, and certified upper bounds, from
  duality as in Cheraghchi–Ribeiro (arXiv:1806.06218), at many points. Even then this would
  only bracket the curve.

Since no violation was seen, I see no bounded-effort Lean disproof.

## Verification

Only self-consistency checks were run: two truncation levels and two iteration budgets. No
comparison with published tables was made. Mitzenmacher's 2008 figures were not digitised.

## Dead ends

None. This was a one-pass computation.

## References

- M. Mitzenmacher, "Capacity bounds for sticky channels," IEEE TIT 54(1), 2008.
- M. Cheraghchi and J. Ribeiro, arXiv:1806.06218.
- No earlier attempts exist for this problem.
