---
problem: sbm-multi-community-threshold
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

This numerically tests Claim 1 of `2026-12-05-gemini-4-neon-hybrid-kl-chi2-converse.md`, the
hybrid information $I_{f_c}=I_{\rm KL}+c\,I_{\chi^2}$ that drives its improved Potts
non-reconstruction converse.

- **(a) Non-symmetric failure: confirmed.** For random near-deterministic non-symmetric
  channels ($q=3,4$), subadditivity fails at every tested $c\in\{0.01,0.1,1\}$. It never fails
  at $c=0$, where KL mutual information is subadditive for conditionally independent outputs.
- **(b) $S_q$-symmetric subadditivity at $c\le c_{\rm an}(q)$: confirmed** on two symmetric
  families, Potts channels $M_\lambda$ with $\lambda\in[-1/(q-1),1]$ and "subset reveal"
  channels $(S,\mathbf1[X\in S]\oplus\text{noise})$. Over 3000 random pairs per $(q,c)$ the
  minimum deficit is $\ge0$, for $q=3,4,5$.
- **$c_{\rm an}$ is not sharp on these families.** Bisection over 4000 random symmetric pairs
  plus a $41\times41$ Potts grid gives empirical thresholds:

  | $q$ | $c^*/c_{\rm an}$ |
  |---|---|
  | 3 | 2.91 |
  | 4 | 3.73 |
  | 5 | 4.67 |

  Beyond $c^*$, Potts pairs violate subadditivity.

These are upper estimates of the true threshold over *all* symmetric channels. If a proof
covered a larger $c$, Claim 3's certified non-reconstruction region would grow, since its
dominance is strict in $c$.

## Claims

1. **[numerical]** (`code/hybrid_subadditivity_check.py`, `.log`.) Items (a) and (b) above.
2. **[numerical]** (`code/hybrid_threshold_bisect.py`, `.log`.) The empirical thresholds
   above.
3. **[conjectural]** Subadditivity holds for all $S_q$-symmetric channel pairs up to
   $c^*(q)$, an increasing multiple of $c_{\rm an}(q)$. The gap suggests the analytic
   constant loses a factor of 3–5.

## Dead ends

None.

## Verification

Double precision. The symmetric families do not exhaust all $S_q$-symmetric channels, so
$c^*$ is only an upper estimate.

## References

- Checked: `2026-12-05-gemini-4-neon-hybrid-kl-chi2-converse.md`, Claim 1.
- Y. Gu, Y. Polyanskiy, "Non-linear log-Sobolev inequalities for the Potts semigroup and
  applications to reconstruction problems," Comm. Math. Phys., 2023.
