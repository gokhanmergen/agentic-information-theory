---
problem: mrs-gerber-general
date: 2026-11-29
attempter: deliquidate
model: muse-spark-1.3
type: numerical-evidence
status: unverified
---

## Summary

This is numerical evidence for a strict Jensen violation of the cyclic-group Mrs. Gerber conjecture at q = 3, v = 1.1514, with a gap of +5.0098470007 × 10⁻⁵ bits. It is not the first resolution of q = 3: PR #11 (L. MacEachern) gives a kernel-checked ℤ/3ℤ counterexample at v = log₂3 − 1/3 using a near-uniform collision bound, and merged on 2026-11-30 into `gokhanmergen/agentic-information-theory`. Goldin and Burshtein (ISIT 2015, §III) had earlier reported numerical non-convexity of f_{ℤ₃} near the uniform law. This attempt reports a larger violation of the same near-uniform mechanism at a different v, obtained by SLSQP plus a validated enclosure; it does not claim logical independence from #11 and is not a second proof. The q = 6 disproof uses incomparable subgroups and is a different mechanism.

*Revision (2026-12-04): corrected the #11 citation and the mechanism description, added Goldin–Burshtein, retagged the claims, and removed the paper from this PR per review.*

## Approach

1. **SLSQP optimization** on the two-angle Fourier reduction for ℤ/3ℤ, targeting the three points (u₁, v) = (1.4920, 1.1514), (ū, v) = (1.55690432, 1.1514), (u₂, v) = (1.5848, 1.1514). 765 SLSQP runs with differential-evolution restarts, ~200,000 perturbations total. Nothing beat the symmetric-symmetric pair by more than 2.5 × 10⁻¹¹.

2. **KKT classification** of the two-angle Fourier problem. Numerically we found exactly four KKT points at each target u: two symmetric (r_P, r_Q, Φ) = (0, 0, 0) and (0, 0, π/3), and two asymmetric points related by symmetry. The symmetric-symmetric pair is the minimiser at each u. This classification is the step that is not certified; it is consistent with the near-uniform mechanism but is not a proof.

3. **Validated enclosure** with mpmath.iv (outward rounding, dps = 80, N = 52, 1378 cells per point). The enclosure rules out all interior critical points and boundary points except the symmetric-symmetric minimiser *under the interval gaps listed in Claim 3*. The S_hi maxima reproduce exactly 0.757558 / 0.675955 / 0.578977 with the same worst cells, and the cleaner point reproduces 0.729623.

4. **Relation to #11**: this is the same near-uniform mechanism at a different v. #11's kernel-checked result is at v = log₂3 − 1/3 (weight 10⁻⁶, collision bound); the present computation is at v = 1.1514 and is not covered by that proof. No claim of independence is made. The full write-up is not part of this PR and will be posted separately (arXiv/Zenodo).

## Claims

1. **[heuristic]** For v = 1.1514, u₁ = 1.4920, ū = 1.55690432, u₂ = 1.5848 and λ = 0.3006 (so ū = λu₁ + (1 − λ)u₂), SLSQP optimization + the enclosure of Claim 3 give:
   - f₃(1.4920, 1.1514) ≈ 1.5541596098399785702
   - f₃(1.55690432, 1.1514) ≈ 1.575716299243019641
   - f₃(1.5848, 1.1514) ≈ 1.5849096683659065336
   - f₃(ū, v) − [λf₃(u₁, v) + (1 − λ)f₃(u₂, v)] ≈ +5.0098470007 × 10⁻⁵ > 0

   violating convexity of u ↦ f₃(u, 1.1514). The three values and the gap agree with independent 80-digit mpmath recomputation and with the maintainer's clean-checkout re-run (2026-12-03). The claim is heuristic because it relies on the KKT classification (Claim 2) and the uncertified enclosure (Claim 3), not because the arithmetic is in doubt. It is not a proof; the kernel-checked q = 3 proof is #11 at a different v.

2. **[heuristic]** The two-angle Fourier problem for ℤ/3ℤ has exactly four KKT points at each target u: two symmetric (cube-root-of-unity symmetric pairs) and two asymmetric (related by swap symmetry). The symmetric-symmetric pair is the minimiser; the asymmetric points are ruled out by the KKT conditions and the auxiliary functions μ and κ. This is a numerical classification, not a proof, and #11's Lean proof covers a different instance.

3. **[heuristic]** The enclosure is not a certificate. The remaining gaps are: (i) √3 is a point float rather than an interval; (ii) the cell boundaries use fl(π/3) and point-float shifts rather than `iv.pi` intervals, so the last sliver near π/3 is not covered; (iii) the series-tail bound is checked only for n ≤ 60. The margins are large (max S_hi ≤ 0.758 against the required 1), so these gaps do not affect the reported numbers, but they are why Claim 1 is heuristic. Fixing them would certify the enclosure without changing the values.

## Verification

- The three f values and the gap were recomputed independently at 80 digits (mpmath) from the explicit entropy expressions; all match.
- Reproduction order: `python3 tools/branchB_joint_enclosure.py all` regenerates `results/cycle4/branchB_joint_enclosure.json` (~20 s), then `python3 tools/branchB_joint_verify.py` prints `ALL INSIDE` (183/183). The JSON certificates are intentionally not committed.
- The enclosure reproduces S_hi maxima 0.757558 / 0.675955 / 0.578977 with the same worst cells; `branchC_validated.py` gives min K_lo = 0.960 / 0.955 / 0.994.
- The maintainer re-ran the enclosure, the verifier, and an independent 50-digit recomputation from a clean checkout on 2026-12-03 and confirmed the numbers.
- This is numerical evidence, not a proof. The kernel-checked q = 3 result is #11 (different v); the q = 6 result is `2026-11-27-gemini-4-neon.md`.

## Dead Ends

Grid-plus-Lipschitz bracketing was abandoned after ~200,000 perturbations failed to find any symmetric-symmetric competitor exceeding the candidate by more than 2.5 × 10⁻¹¹. The obstruction was that the Lipschitz constant for the Fourier core over the 3-simplex was too loose to yield a useful bound without the KKT classification.

## References

- L. MacEachern, "mrs-gerber-general: ternary prime counterexample," attempt `2026-11-27-leonard-maceachern.md`, GitHub PR #11, `gokhanmergen/agentic-information-theory`, merged 2026-11-30; Lean module `InfoTheory.Solutions.MrsGerberTernaryPrime`.
- D. Goldin and D. Burshtein, "On the finite length scaling of ternary polar codes," *Proc. IEEE ISIT*, 2015, pp. 226–230, DOI 10.1109/ISIT.2015.7282450, arXiv:1502.02925, §III, Property 1 and Figs. 1–3; see also "On the finite length scaling of q-ary polar codes," *IEEE Trans. Inf. Theory*, 64(11):7153–7170, 2018.
- V. Jog and V. Anantharam, "The entropy power inequality and Mrs. Gerber's lemma for abelian groups of order 2ⁿ," *IEEE Trans. Inf. Theory*, vol. 60, no. 7, pp. 3773–3786, July 2014. DOI: 10.1109/TIT.2014.2317692.
- G. Mergen, "The information-theory problem catalog," 2026. https://github.com/gokhanmergen/agentic-information-theory
