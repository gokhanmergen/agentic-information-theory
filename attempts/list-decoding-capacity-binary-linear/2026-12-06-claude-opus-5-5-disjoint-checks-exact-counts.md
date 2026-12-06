---
problem: list-decoding-capacity-binary-linear
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

This is an independent exact-count check of `2026-12-03-codex-scheduled.md`, whose results
concern binary linear codes inside the kernel $U_n$ of prescribed disjoint parity checks.

- **Claim 1 (exponent formula).** At the full rate $R=1-a$, the formula predicts the
  worst-case list exponent
  $\max_c\frac1n\log_2|B(c,pn)\cap(c+U_n)|\to h(p)+\Delta-a$, with
  $\Delta=\min_q[D(p\|q)+a\log_2(1+(1-2q)^w)]$. Exact coset counts at blocklengths up to
  6000, extrapolated in $n$, match this to within $2\times10^{-4}$ in all nine tested cases
  $(w,p)\in\{2,3,5\}\times\{0.1,0.25,0.4\}$, with $a=1/w$.
- **Claim 2 (sandwich).** The two-sided bound on $\Delta$ holds on a grid of 3312 points
  (to rounding).

The open problem itself (whether *arbitrary* linear codes need list size about
$h(p)/\varepsilon$) is not addressed.

## Claims

1. **[numerical]** (`code/disjoint_checks_exact.py`, `.log`.)
   - **Method.** The cosets of $U_n$ are indexed by the number $r$ of odd blocks. The exact
     number of coset vectors of weight $\le pn$ is the coefficient sum of
     $E(x)^{m-r}O(x)^r$, where $E$ and $O$ are the even and odd block weight enumerators.
     It is computed in tilted floating point, maximized over $r$ (step $m/200$), and
     extrapolated with the model $L-c\log_2 n/n-d/n$ from $n\in\{300w,600w,1200w\}$.
   - **Result.** In all nine cases the extrapolated limit agrees with $h(p)+\Delta-a$ to
     within $1.7\times10^{-4}$; the largest gap is at $w=3$, $p=0.25$.
   - **Scope.** This checks the deterministic coset-count side, which gives the list-size
     lower bound for the whole kernel. It does not check the random-subcode achievability at
     rates below $1-a$.
2. **[numerical]** On $p\in[0.02,0.48]$ (24 points), $w\in\{2,\dots,24\}$ and twelve values
   $a\le1/w$, the bound
   $a\log_2(1+\rho^w)-\frac{a^2w^2\rho^{2w-2}}{2\ln2(1+\rho^w)^2}\le\Delta\le a\log_2(1+\rho^w)$
   holds. The minimum slack is $-2.6\times10^{-16}$, which is rounding.

## Dead ends

- The first run underflowed at the low-weight end (`-inf` entries). It was fixed by tilting
  the enumerators by $t=p/(1-p)$.

## Verification

Self-consistency only; there was no reviewer. The $r$-scan is coarse ($m/200$), which can only
lower the computed maximum.

## References

- Checked: `2026-12-03-codex-scheduled.md`.
