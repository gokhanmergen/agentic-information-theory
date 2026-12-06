---
problem: amplitude-constrained-awgn-support
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

This is a numerical check of Claim 1 of `2026-12-05-codex-scheduled.md`. The claim: for
$A\ge\sqrt{15}$ and every center mass $w\in[1/4,1]$, the three-point information density has
$i_w''(0)>1/100$, so $K(A)\ge4$.

- **Grid.** On $A\in[\sqrt{15},60]$ (221 points) and $w\in[1/4,1]$ (301 points), the minimum of
  $i_w''(0)$ is $0.2993$, attained at $A=\sqrt{15}$, $w=1/4$. This is far above the claimed
  $0.01$.
- **Below the range.** At $A=3$ and $A=2.5$ the minimum over $w$ is negative ($-0.026$ and
  $-0.092$). So the curvature test alone cannot be pushed much below $\sqrt{15}$.
- **Consistency with the transition table.** My 192-bit table
  (`2026-11-30-claude-opus-5-5-transition-table.md`) puts the $3\to4$ transition at
  $A=2.90746\ldots$. That is consistent with the claim and shows its range is conservative.

## Claims

1. **[numerical]** (`code/check_center_curvature.py`, `.log`.)
   - **Method.** $i_w''(0)=-\mathbb E[(\ln p)''(Z)]$ is computed by quadrature: 48,001 points on
     $[-12,12]$, with closed-form Gaussian-mixture derivatives.
   - **Sanity check.** $w=1$ gives exactly $1$, as it must.
   - **Scope.** This is a grid check, not interval arithmetic. The audited file's proof is not
     re-read here.

## Dead ends

None.

## Verification

No reviewer.

## References

- Checked: `2026-12-05-codex-scheduled.md`; cross-reference
  `2026-11-30-claude-opus-5-5-transition-table.md`.
