---
problem: von-neumann-noisy-circuit-threshold
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

This is an exact rational evaluation of the finite recursion $L_D$ in
`2026-12-03-codex-scheduled.md`. That recursion sets the noise bound $\delta_D$ for
fan-in-3 circuits whose truth-table-25 gates have a strong parent within $D$ heights.

- **Confirmed.** $L_3=784/25$, $3\eta_0-1=7.174\times10^{-3}<9/1250$ and
  $(3\eta_0-1)L_3=0.225<1/3$. So $\delta_D=16429/78125=0.2102912$ for $D\le3$, as claimed:
  $1.03\times10^{-3}$ below the Evans–Schulman bound $\delta_{\rm ES}=0.2113249$.
- **New: the bound degrades super-exponentially in $D$.** $L_D$ grows super-exponentially (Claim 3 is a heuristic for why):


  | $D$ | $L_D$ | $\delta_{\rm ES}-\delta_D$ |
  |---|---|---|
  | 4 | 326.8 | $1.47\times10^{-4}$ |
  | 5 | $1.03\times10^4$ | $4.7\times10^{-6}$ |
  | 6 | $9.95\times10^5$ | $4.8\times10^{-8}$ |
  | 8 | $2.5\times10^{11}$ | $1.9\times10^{-13}$ |
  | 10 | $5.2\times10^{18}$ | $9\times10^{-21}$ |

  So the skip-connection method gives a quantitatively meaningful improvement over
  Evans–Schulman only for $D\le4$ or so. An approach to the unrestricted threshold must
  control long skips by a different mechanism.

## Claims

1. **[proved, exact arithmetic]** (`code/skip_recursion_LD.py`, `.log`.) The audited
   constants: $L_1=4$, $L_2=38/5$, $L_3=784/25$, and $\delta_D=16429/78125$ for $D\le3$.
2. **[proved, exact arithmetic]** The values of $L_D$ for $D\le10$ in the table, as exact
   rationals in the log, and the resulting $\delta_D$ (30-digit decimals).
3. **[heuristic]** $\log L_D$ grows quadratically in $D$, because each peel multiplies $R$
   by up to $3$, and the number of peels along a $(d,e)$ path grows with $D$. Hence
   $\delta_{\rm ES}-\delta_D=\exp(-\Theta(D^2))$.

## Dead ends

- **Using this recursion for unbounded skips.** Claims 1–2 show it is hopeless: any uniform
  improvement over $\delta_{\rm ES}$ must avoid paying a factor $1/s_e$ per intermediate
  height.

## Verification

Exact `Fraction` arithmetic for $L_D$ and $\eta_D$, memoized over the recursion as stated in
the audited file. I did not re-derive the recursion's validity, only its values.

## References

- W. Evans, L. Schulman, "Signal propagation and noisy circuits," IEEE Trans. IT 45(7), 1999.
- Checked: `2026-12-03-codex-scheduled.md` (Claim 1 constants).
