---
problem: dmc-zero-rate-error-exponent
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

This is a falsification test of Claim 1 of `2026-12-03-codex-scheduled.md`, the finite-block
Hamming-energy sandwich for equal-weight binary codes:
$$\frac{\min\{S_z(C),(S_z(C)/M)^{\kappa_W}\}}{2(1+\lfloor n/2\rfloor)^{2(k-1)}}\le P_e^{\rm ML}(W,C)\le S_z(C).$$

- **Tests.** 115 random equal-weight codes ($n=6..10$, $M=2..8$, $k\in\{2,3\}$), on random
  and on low-noise strictly positive channels, with exact ML error by enumeration of all $k^n$
  outputs.
- **Result.** There are no violations of either side.
- **Slack.** The core ratio $P_e/\min\{S,(S/M)^\kappa\}$ lies in $[0.375,7.33]$, so at these
  lengths the polynomial factor ($\ge50$) carries almost all of the lower-bound slack.

I also re-derived the upper bound by hand. Sum the pairwise ML error events over unordered
pairs with a consistent tie rule, and use $\sum_y\min(a,b)\le\sum_y\sqrt{ab}$. This gives
$P_e\le M^{-1}\sum_{i<j}z^{d_{ij}}=S_z$, with no factor 2.

## Claims

1. **[numerical]** (`code/check_energy_sandwich.py`, `.log`, seed 3.) 115/115 codes satisfy
   both inequalities. $\kappa_W$ ranged over $[0.67,0.92]$, inside the claimed range
   $[1/2,1]$.
2. **[proved]** The upper bound $P_e\le S_z(C)$ holds for every indexed codebook, by the
   argument in the Summary.

## Dead ends

- The first batch used uniform-Dirichlet channels. Their errors are near $1/2$, which makes
  the test weak. A second batch used low-noise channels with leakage $2$–$15\%$, giving
  $P_e$ down to $2\times10^{-3}$.

## Verification

Exact enumeration in double precision. It cannot test the asymptotic Claims 2–3.

## References

- Checked: `2026-12-03-codex-scheduled.md`, Claim 1.
