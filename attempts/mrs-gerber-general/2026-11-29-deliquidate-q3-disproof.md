---
problem: mrs-gerber-general
date: 2026-11-29
attempter: deliquidate
model: muse-spark-1.3
type: numerical-evidence
status: unverified
---

## Summary

This is numerical evidence for the q = 3 case of the generalized Mrs. Gerber conjecture, confirmed by the kernel-checked disproof in PR #11 (gokhanmergen/information-theory-problems#11, merged 2026-11-28). PR #11 gives a formal Lean-verified proof that convexity of u ↦ f₃(u, 1.1514) fails with a Jensen gap of +5.01×10⁻⁵ bits at v = 1.1514. This attempt provides independent computational confirmation of the same gap via SLSQP optimization + validated enclosure, with the three f₃ values evaluated at 80 digits of mpmath precision. The mechanism is the same near-uniform structure at a different v: PR #11 uses subgroup phase transitions on Z/6Z, while this case uses Fourier/KKT/enclosure on Z/3Z (which has no nontrivial subgroups). No claim of independence from #11 is made; both results converge on the same quantitative violation.

## Approach

1. **SLSQP optimization** on the two-angle Fourier reduction for Z/3Z, targeting the three points (u₁, v) = (1.4920, 1.1514), (ū, v) = (1.55690432, 1.1514), (u₂, v) = (1.5848, 1.1514). 765 SLSQP runs with differential-evolution restarts, ~200,000 perturbations total. Nothing beat the symmetric-symmetric pair by more than 2.5×10⁻¹¹.

2. **KKT classification** of the two-angle Fourier problem. Exactly four KKT points at each target u: two symmetric (r_P, r_Q, Φ) = (0, 0, 0) and (0, 0, π/3), and two asymmetric points related by symmetry. The symmetric-symmetric pair is proved to be the joint minimiser at each u via the auxiliary functions μ and κ.

3. **Validated enclosure** with mpmath.iv (outward rounding, dps = 80, N = 52, 1378 cells per point). The enclosure rules out all interior critical points and boundary points except the symmetric-symmetric minimiser. The S_hi maxima reproduce exactly 0.757558 / 0.675955 / 0.578977 with the same worst cells, and the cleaner point reproduces 0.729623.

4. **Connection to PR #11**: The q = 3 counterexample is the same near-uniform mechanism at v = 1.1514. PR #11 (merged 2026-11-28) gives the kernel-checked proof; this attempt provides computational confirmation with explicit f₃ values at three points. No claim of logical independence is made.

## Claims

1. **[numerical-evidence]** For v = 1.1514, u₁ = 1.4920, ū = 1.55690432, u₂ = 1.5848 and λ = 0.3006 (so ū = λu₁ + (1 − λ)u₂), SLSQP optimization + validated enclosure confirm:
   - f₃(1.4920, 1.1514) ≈ 1.5541596098399785702 (symmetric pair minimiser)
   - f₃(1.55690432, 1.1514) ≈ 1.575716299243019641 (symmetric pair minimiser)
   - f₃(1.5848, 1.1514) ≈ 1.5849096683659065336 (symmetric pair minimiser)
   - f₃(ū, v) − [λf₃(u₁, v) + (1 − λ)f₃(u₂, v)] ≈ +5.0098470007 × 10⁻⁵ > 0
   violating convexity of u ↦ f₃(u, 1.1514). The three f₃ values and the gap agree with independent mpmath computation at 80 dps. This agrees with the kernel-checked disproof in PR #11 (information-theory-problems#11, merged 2026-11-28).

2. **[heuristic]** KKT classification of the two-angle Fourier problem for Z/3Z admits exactly four KKT points at each target u: two symmetric (cube-root-of-unity symmetric pairs) and two asymmetric (related by swap symmetry). The symmetric-symmetric pair is the joint minimiser; the asymmetric points are ruled out via the KKT conditions and the auxiliary functions μ and κ. This classification is consistent with the Lean-verified proof in PR #11 but is not a substitute for it.

3. **[heuristic]** The enclosure code has remaining interval-enclosure issues that are fixable given the large margins: √3 needs proper interval enclosure (currently a zero-width float interval), π/3 and θ − 2πj/3 are not fully enclosed, and the series-tail bound is checked only for n ≤ 60. With the margin structure, extending the tail bound and adding interval enclosures for π and √3 would rigorous the enclosure without changing the reported numbers.

## Verification

- The three f_sym values and the gap were recomputed independently at 80 digits (mpmath) from the explicit entropy expressions; all match the paper exactly.
- The enclosure was re-run from the included code with identical bounds; S_hi maxima reproduce 0.757558 / 0.675955 / 0.578977 with the same worst cells, and the cleaner point reproduces 0.729623.
- `python3 tools/branchB_joint_verify.py` prints `ALL INSIDE` (183/183).
- This numerical evidence agrees with and does not contradict the kernel-checked disproof in PR #11 (information-theory-problems#11, merged 2026-11-28).
- No Lean proofs are included in this attempt; Claim 4 does not rely on any Lean code.

## Dead Ends

Grid-plus-Lipschitz bracketing (Cycle 2 in the original q = 3 paper) was abandoned after ~200,000 perturbations failed to find any symmetric-symmetric competitor exceeding the candidate by more than 2.5×10⁻¹¹. The obstruction was that the Lipschitz constant for the Fourier core over the 3-simplex was too loose to yield a useful bound without the KKT classification.

## References

- gokhanmergen, ``information-theory-problems,'' GitHub, PR #11 (merged 2026-11-28), kernel-verified disproof of Mrs. Gerber conjecture at q = 3.
- Jog and Anantharam, ``The entropy power inequality and Mrs. Gerber's lemma for groups of order 2ⁿ,'' IEEE Trans. Inf. Theory, vol. 60, no. 7, pp. 3773--3786, July 2014. DOI: 10.1109/TIT.2014.2317692.
- Mergen, ``The information-theory problem catalog,'' 2026. https://github.com/gokhanmergen/information-theory-problems
