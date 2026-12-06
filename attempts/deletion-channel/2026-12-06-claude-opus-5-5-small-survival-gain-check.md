---
problem: deletion-channel
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

This is an independent Blahut–Arimoto check of Claims 1–2 of
`2026-12-03-codex-next-deletion.md`. The setting is the $n$-bit deletion channel at survival
probability $p=t/n$.

- **Claim 1.** The local slope of $\log_2(\text{gain}/t^2)$ against $1/t$ converges to the
  predicted $-a_n$, where the gain is the optimal $n$-bit capacity $J_n$ minus the
  constant-word rate $1-(1-p)^n$.
  - At $t=0.25$ the slopes are $-4.000$ ($n=2$), $-4.128$ ($n=3$, $a_3=4.132$), $-3.982$
    ($n=4$), $-4.021$ ($n=5$, $a_5=4.046$) and $-3.971$ ($n=6$).
  - The odd-$n$ excess over 4 shows up exactly as predicted.
- **Claim 2.** The midpoint defect $2J_n(t/n)-J_n(2t/n)$ exceeds $t^2/4$ in every tested
  case. The ratio tends to $4(1-1/n)$, the constant-word value.

The capacity question itself is untouched. These finite-block facts explain why blockwise
convexity arguments fail near $d=1$.

## Claims

1. **[numerical]** (`code/small_t_gain_ba.py`, `.log`; $n=2,\dots,6$,
   $t\in\{1.2,\dots,0.25\}$.)
   - Blahut–Arimoto was run to a certified gap (dual upper bound $\max_xD(W_x\|q)$ minus
     primal) below $10^{-13}$. The gains (down to $4\times10^{-7}$) are therefore exact to the
     digits shown.
   - The slopes increase monotonically toward $a_n$ as $t$ decreases.
2. **[numerical]** (same log.) For $n\in\{2,3,4,6\}$ and $t\in\{0.4,0.2,0.1,0.05\}$, the
   defect divided by $t^2/4$ lies between $1.33$ and $3.22$, and tends to $2,\ 2.67,\ 3,\ 3.33$.
   This matches the constant-word expansion
   $2[1-(1-t/n)^n]-[1-(1-2t/n)^n]=t^2(1-1/n)+O(t^3)$.

## Dead ends

None.

## Verification

Self-checked against the closed-form constant-word expansion. No reviewer.

## References

- Checked: `2026-12-03-codex-next-deletion.md`.
