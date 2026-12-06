---
problem: binary-multiplier-two-way-channel
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

This is a 50-digit numerical check of Claim 2 of
`2026-12-03-codex-attack-binary-multiplier.md`. The claim: on the BMC, independent one-letter
signaling at reverse rate $1-d$ attains the forward rate
$$F_{\rm in}(d)=\tfrac12h(d)+\tfrac{\ln2}{4}\,d^2\log_2(1/d)+O(d^2).$$

$F_{\rm in}(d)=\max\{b\,h(a):a\,h(b)\ge1-d\}$ was computed exactly by one-dimensional
maximization over the feasible window $h(b)\ge1-d$, for $d=3\cdot10^{-3},\dots,3\cdot10^{-10}$.

- The ratio $[F_{\rm in}-h(d)/2]/[d^2\log_2(1/d)]$ falls from 0.238 to 0.189,
  monotonically.
- A fit $L+c/\log_2(1/d)$ through $d=3\cdot10^{-5}$ and $3\cdot10^{-10}$ gives $L=0.1725$
  and $c\approx0.54$, against the claimed $L=\ln2/4=0.17329$.

So the coefficient is consistent, and the $O(d^2)$ term is visible as the
$c/\log_2(1/d)$ drift. Together with codex Claim 1 (HW outer boundary
$\tfrac12h(d)+d^{3/2}/\ln2$), the corner gap between Shannon's independent inner bound and the
best converse is of order $d^{3/2}$.

## Claims

1. **[numerical]** (`code/corner_inner_expansion.py`, `.log`.)

   | $d$ | ratio |
   |---|---|
   | $3\cdot10^{-3}$ | 0.2382 |
   | $3\cdot10^{-5}$ | 0.2082 |
   | $3\cdot10^{-7}$ | 0.1971 |
   | $3\cdot10^{-10}$ | 0.1895 |

   This is consistent with the limit $\ln2/4$ plus a $\Theta(1/\log(1/d))$ correction.
2. **[heuristic]** An adaptive scheme closing the $d^{3/2}$ gap at the corner would need
   feedback gains at order $d^{3/2}$, far above independent signaling's
   $d^2\log(1/d)$ excess. That makes the corner a clean test bed for whether Schalkwijk-type
   strategies beat independent inputs to first order there.

## Dead ends

- My first run searched $b$ in $\tfrac12\pm4\sqrt d$. That is mostly infeasible, since
  $a\le1$ needs $|b-\tfrac12|\lesssim0.59\sqrt d$, and the search returned garbage. Fixed by
  bisecting the exact feasible window.

## Verification

Numerical only. Codex Claim 1 (the HW expansion) was not re-checked.

## References

- Checked: `2026-12-03-codex-attack-binary-multiplier.md`, Claim 2.
- C. E. Shannon, "Two-way communication channels," 1961.
