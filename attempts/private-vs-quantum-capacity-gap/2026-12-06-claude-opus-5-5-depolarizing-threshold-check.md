---
problem: private-vs-quantum-capacity-gap
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

I independently checked the exact single-use private-information threshold for the qubit
depolarizing channel claimed in `2026-12-03-codex-attack-private.md`, Claim 1:
$p_*\approx0.21167813$ total Pauli error, with equiprobable antipodal mixed states as optimal
ensembles. All parts agree:

- I re-derived the proof.
- An 80-digit computation of the curvature root reproduces
  $p_*=0.21167813094256294565$.
- An unrestricted search over ensembles of up to four mixed states finds nothing positive at
  or above $p_*$.

The Claim 2 two-Pauli threshold $0.25963495760$ is also reproduced. Claim 3 was not
reviewed.

This does **not** answer the open question. Between the best known positive-$Q$ threshold
($\approx0.19$ for depolarizing) and $p_*$, the depolarizing channel has $P^{(1)}>0$ but
$Q$ is unknown. If $Q=0$ anywhere in that window, the answer to the problem is yes.

## Claims

1. **[proved]** (Proof check of the audited Claim 1.)
   - The private information equals $I_c(\bar\rho)-\sum q_iI_c(\rho_i)$, and $I_c$ is
     radial under depolarizing covariance.
   - The series (1)–(2) check out termwise:
     - $2b\,g(r^2)$ contributes $2b$ to every coefficient of $f''$;
     - $-g(\eta^2r^2)$ contributes $-\eta^{2m+2}$;
     - $g''(s)\ge1/6+s/5$ comes from the $m=2,3$ terms.
   - On $[0.21,0.22]$ the brackets $u\ge0.85$, $t\ge0.29$, $s\ge0.68$, $2b\ge0.14$ and
     $\eta\le0.72$ hold at the endpoints and by monotonicity. They give
     $A_1-\eta^4\ge5391/5\,000\,000$.
   - The lower-convex-envelope argument, with antipodal pairs on the sphere of radius
     $r_p$, is correct.
2. **[numerical, 80-digit]** (`code/depol_threshold_mp.py`, `.log`.)
   - The $t^2$ coefficient of the antipodal-pair private information, computed directly
     from the spectra of $B$ and of the 4-dimensional environment at $t=10^{-20}$, changes
     sign at $0.21167813094256294565$.
   - This is identical to the root of the closed-form equation
     $2b+\frac{2ab}{a-b}\ln\frac ab=(a-b)^2$.
   - The two-Pauli centered threshold $2L(1-p,p/2)=(1-p)^2$ has root
     $0.25963495759883547374$, inside the stated bracket.
3. **[numerical]** (`code/depol_private_search.py`, `.log`.) A multistart L-BFGS search over
   ensembles of $m\le4$ mixed qubit states gives:
   - positive private information $8.8\times10^{-3}$ at $p=0.20$ and $3.4\times10^{-5}$ at
     $p=0.211$, with an optimal radius $0.195$ there;
   - nothing above $10^{-9}$ at $p\in\{0.21167,0.21169,0.212,0.215\}$.

   Near $p_*$ the optimal radius tends to 0. Double precision cannot then locate the
   threshold, which is why Claim 2 uses mpmath.

## Verification

This file is a review pass of Claim 1 (and the arithmetic of Claim 2) in
`2026-12-03-codex-attack-private.md`. Its Claim 3 (antidegradable-weight strong converse) was
not reviewed, so that file's status is left `unverified`, with a review note.

## Dead ends

None.

## References

- Audited: `2026-12-03-codex-attack-private.md`.
- G. Smith, J. A. Smolin, "Additive extensions of a quantum channel," ITW 2008, and the
  depolarizing $Q$ threshold literature, for the $\approx0.19$ positive-$Q$ point.
