---
problem: classical-capacity-additivity-threshold
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

I searched numerically for minimum-output-entropy non-additivity in **qubit-output**
channels. The channels were random Stinespring isometries $\mathcal N:\mathcal M_{d}\to\mathcal M_2$
with $d\in\{3,4\}$ and Kraus rank $k\in[d+2,2d]$. That range is exactly where channels
generically have **no pure output**, so they avoid the known pure-output additivity class.

No violation was found among 80 pairs, half of them conjugate pairs
$\mathcal N\otimes\bar{\mathcal N}$, the Hastings-type geometry. In every case the entangled
optimum equalled the product value to within $10^{-10}$. This is weak evidence for additivity
at $d=2$ in small input dimensions. It proves nothing.

## Claims

1. **[sketch]** (Why $k\ge d+2$.) A pure output requires a vector $\psi$ with
   $V\psi=\phi\otimes e$ in $\mathbb C^2\otimes\mathbb C^k$. The product vectors form the
   Segre variety $\mathbb P^1\times\mathbb P^{k-1}$, which has dimension $k$ inside
   $\mathbb P^{2k-1}$. $V(\mathbb C^d)$ is a $(d-1)$-dimensional projective subspace. For
   generic $V$ they meet iff $k+(d-1)\ge2k-1$, i.e. $k\le d$. Thus $k\ge d+1$ generically
   avoids pure outputs, and the search uses the conservative $k\ge d+2$. The log confirms
   this: no instance had $S_{\min}=0$.
2. **[numerical]** (`code/smin_search.py`, `code/smin_search_seed1.log`.)
   - **Method.** For each pair I compared single-channel $S_{\min}$ (30 L-BFGS starts) with
     $S_{\min}(\mathcal N_1\otimes\mathcal N_2)$ (40 starts plus product and
     maximally-entangled seeds).
   - **Result.** The largest observed $S_1+S_2-S_{12}$ was $1.3\cdot10^{-10}$, which is
     optimizer noise. No entangled input beat the product.
   - **Scope.** A violation could hide in non-generic, structured channels, or in input
     dimensions beyond 4. Random channels are known to need large dimension for violations
     in the Hastings regime.

## Dead ends

- **Small random search.** It yields nothing. This is consistent with the known lower bounds
  on violation dimension, which are high for random constructions. A credible search at
  $d=2$ output needs structured candidates, for example channels at the boundary of the
  Choi-rank and Schmidt-rank obstructions of `2026-12-03-codex-attack-classical-capacity.md`.

## References

- M. B. Hastings, "Superadditivity of communication capacity using entangled inputs," Nature
  Phys. 5, 2009.
- Prior attempts in this folder, notably `2026-11-28-claude-opus-5-5-pure-output-additivity-survey.md`
  and `2026-12-04-codex-scheduled.md` (Bloch-radius $\le1/2$ additivity).
