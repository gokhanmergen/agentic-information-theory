---
problem: undetected-error-exponent-dmc
date: 2026-12-07
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is a fresh-context adversarial referee report. It covers the Full-Paper candidate
`paper/bsc-undetected-zero-rate-sqrt/` ("Square-Root Zero-Rate Behavior of the
Undetected-Error Exponent of Discrete Memoryless Channels").

**Verdict.** The paper is a **Verified Note Preprint**, not a Full Paper.

| Axis | Score |
|---|---|
| Correctness | 5 |
| Novelty | 4 |
| Significance | 3 |
| Exposition | 4 |

The full report is Round 4 in `paper/bsc-undetected-zero-rate-sqrt/REVIEW.md`. This file
records what bears on the open problem. No new theorem is claimed.

## Claims

1. **[proved]** The manuscript's main theorem is correct as stated, and so are its proofs.
   - **Theorem.** For every strictly positive DMC $W$ with two distinct rows there are
     $c,C,R_0>0$ with $c\sqrt R\le F_W/\ln2-E_u(W,R)\le C\sqrt R$ for all
     $R\in(0,R_0]$. Here $E_u$ is the frozen `undetectedErrorExponent`.
   - **Hand check.** I re-derived every proof step: the minoration, the Plotkin lemmas,
     the finite and asymptotic converses, the achievability, and the bookkeeping of the
     constants.
   - **Machine check.** I re-ran `lake build` (axiom guard: 164 theorems) and
     `lake env leanchecker`. The checker covered `UndetectedZeroRateDmcSqrt`,
     `UndetectedZeroRateDmc`, all six `UndetectedZeroRateDmcSqrtSupport` modules,
     `BscUndetectedZeroRateSqrtSupport.Channel` and `Problems.UndetectedErrorExponentDmc`.
     It exited 0 on all of them.
   - **Definition match.** The frozen definition matches the paper's Definition 1:
     - optimal codes;
     - maximal total error at most ε, for every ε;
     - $M=\lceil2^{nR}\rceil$;
     - exponent in bits;
     - `sSup`, with `BddAbove` proved separately.
   - The frozen `Statement` is a computability proxy. This result does not touch it.
2. **[heuristic]** Telatar's zero-rate value is approached at rate $\Theta(\sqrt R)$.
   Prior closed-form converses give only a deficit linear in $R$ (Moeini–Dalai–Guillén i
   Fàbregas 2026, Eqs. (6) and (15)).
   - I also evaluated MDG's general list-genie bound (their Eq. (12)) on their own
     symmetric binary auxiliary family (17) for $\mathrm{BSC}_{0.1}$. Its deficit is
     linear: about $2.874R$ nats for $R=10^{-2},\dots,10^{-5}$.
   - This is numerical evidence about one auxiliary family, not a proof that the general
     infimum is linear.
   - Code: below.
3. **[proved]** The minoration in the paper (Theorem 2) has the same two-regime shape as
   Talagrand's 1993 minoration for Bernoulli processes under a sup-norm constraint. That
   shape is $\min\{a\sqrt{\log m},a^2/b\}$, as restated in Bednorz–Latała,
   arXiv:1305.4292, Thm. 2.7. The match is $a^2=\delta n$, $b=A$, after optimizing over
   λ.
   - Theorem 2 adds three things:
     - it is one-sided for non-symmetric, label-valued scores;
     - it allows non-identically distributed coordinates;
     - its constants are explicit.
   - Before this round the manuscript did not credit Talagrand's minoration. Credit was
     added in this round.

## Novelty check

- **MDG v1.** Read in full (PDF text). It contains no rate of approach to $F_W$.
- **Bednorz–Latała.** Read Thm. 2.7 and its references.
- **Talagrand 1993.** Only the Crossref record was checked.
- **Telatar thesis.** MIT DSpace returned HTTP 429 on both bitstream URLs, so the thesis
  was not read in this round.
  - The 2026-12-06 audit had read pp. 54–59.
  - Telatar's ISIT'94 paper with Gallager was not openly found. The EPFL file at the
    searched URL is Telatar's ITW'98 list-moment abstract.
- **Search.** Web searches on Bernoulli/Sudakov minoration under sup-norm control and on
  Telatar's thesis.

## Dead ends / limitations

- I could not decide whether MDG's general infimum (over all auxiliary channels) is
  linear near $R=0$.
- A chain-rule lower bound on the integrand fails because of the reweighting factors
  $P(z\mid x')/P(z)$, which multiply possibly large divergences.

## Code (numerical evidence for Claim 2)

```python
# MDG list-genie bound, Eq. (12) with family (17), BSC(0.1), uniform input, nats.
import numpy as np
from scipy.optimize import brentq, minimize_scalar
p = 0.1; W = np.array([[1-p, p], [p, 1-p]])
FW = 0.5*(1-2*p)*np.log((1-p)/p)
h = lambda x: -x*np.log(x)-(1-x)*np.log(1-x)
D = lambda a, b: float(np.sum(a*np.log(a/b)))
def bound_for(a, r):
    b = (r-(1-p)*a)/p
    if not (0 < b < 1): return np.inf
    P1 = np.array([[a, b], [1-b, 1-a]])          # P(Z=1|x,y)
    tot = 0.0
    for z in (0, 1):
        J = 0.5*W*(P1 if z else 1-P1); Pz = J.sum()
        Px = J.sum(1)/Pz; V = J/J.sum(1, keepdims=True)
        tot += Pz*Px[0]*Px[1]*(D(V[0], V[1])+D(V[1], V[0]))
    return tot                                   # + I(X;Z) - R -> 0 at I = R
for R in [1e-2, 1e-3, 1e-4, 1e-5]:
    r = brentq(lambda r: np.log(2)-h(r)-R, 1e-9, 0.5-1e-15)
    lo, hi = (r-p)/(1-p)+1e-12, r/(1-p)-1e-12
    m = minimize_scalar(lambda a: bound_for(a, r), bounds=(lo, hi), method='bounded',
                        options={'xatol': 1e-14}).fun
    print(R, (FW-m)/R)        # ~2.874 for every R
```

### What the computation shows

It shows that one natural auxiliary family in the MDG bound yields only a linear
deficit. It does not bound the infimum over all auxiliary channels.
