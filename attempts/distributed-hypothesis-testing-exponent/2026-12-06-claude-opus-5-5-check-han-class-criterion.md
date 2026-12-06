---
problem: distributed-hypothesis-testing-exponent
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

This checks numerically Claim 1 of `2026-12-03-codex-attack-dht.md`. For positive $P,Q$, Han's
projection objective
$$E_0(U)=\min\{D(A\|P_{U|X}Q_{XY}):A_{UX}=P_{UX},\,A_{UY}=P_{UY}\}$$
reaches $D=D(P_{XY}\|Q_{XY})$ exactly when $H(Z|U)=0$. Here $Z$ is the class of $X$ under
"row log-likelihood ratios differ by a constant".

On a $4\times3$ instance with classes $\{0\},\{1,2\},\{3\}$, the I-projection was computed by
iterative proportional fitting to $10^{-13}$. All six test auxiliaries agree with the
criterion:

| auxiliary | $D-E_0$ | $H(Z\mid U)$ |
|---|---|---|
| $U=X$ | 0 | 0 |
| $U=Z$ | $2\times10^{-14}$ | 0 |
| stochastic $U$ splitting class $\{1,2\}$ | $2\times10^{-13}$ | 0 |
| merge of non-equivalent $0,1$ | 0.137 | 0.40 |
| noisy $Z$ ($\varepsilon=0.05$) | 0.054 | 0.21 |
| constant $U$ | 0.177 | 1.27 |

## Claims

1. **[numerical]** (`code/han_class_check.py`, `.log`, seed 7.) On the instance above,
   $E_0(U)=D$ to $10^{-12}$ precisely for the auxiliaries with $H(Z|U)=0$, and $E_0<D$ by at
   least $0.05$ otherwise.
2. **[sketch]** Why the criterion is natural.
   - The I-projection is $A\propto Q_{UXY}\,e^{f(u,x)+g(u,y)}$.
   - $A=P_{UXY}$ is feasible and optimal iff $\log(P_{Y|X}/Q_{Y|X})(y|x)$ splits as
     $f(u,x)+g(u,y)$ on the support of $P_{UX}$.
   - For each fixed $u$, that holds iff all $x$ with $P(x|u)>0$ have LLR rows differing by
     constants, i.e. $Z$ is constant given $U=u$.
   - Otherwise $A\ne P$, and $D(A\|Q)<D(P\|Q)$ by the Pythagorean identity, since $P$ is
     in the feasible family.

   This matches the audited proof.

## Dead ends

None.

## Verification

IPF converges to the I-projection onto the intersection of linear families (Csiszár 1975).
The instance was generated so that rows 1 and 2 share an exact exponential tilt of $Q$.

## References

- T. S. Han, "Hypothesis testing with multiterminal data compression," IEEE Trans. IT 33(6),
  1987.
- I. Csiszár, "I-divergence geometry of probability distributions and minimization
  problems," Ann. Probab. 3(1), 1975.
- Checked: `2026-12-03-codex-attack-dht.md`, Claim 1.
