---
problem: two-way-lossy-source-coding-computability
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

I reviewed the explicit-LP computability argument in
`2026-12-03-codex-attack-two-way-lossy.md` (Details §§2–4). It is the most concrete of the
three attempts that claim the frozen computability `Statement`. Every inequality I checked
holds.

The argument rests on two inputs from `2026-12-02-codex-solve-wave2.md`, which I did not
re-derive:

- the finite-tree / separately-concave-majorant reduction, via the fixed-round Kaspi theorem
  and the Ma–Ishwar infinite-message characterization;
- the exact-zero repair estimate.

Those two steps, and a Lean proof, are what remain before the computability claim can be
called verified.

## Claims

1. **[proved]** (Smoothing.)
   - $T_\eta$ is affine separately on each simplex factor, and so are the shifts by $v$.
     Hence $x\mapsto G_\lambda(T_\eta(x)-v)$ is separately concave on $S$ for
     $\|v\|_\infty\le\rho$, and so is its kernel average $g$.
   - The margin $\eta/(d+1)$ before shifting, together with $(d+1)\rho=\eta/(4(d+1))$, keeps
     every point inside $S$.
2. **[proved]** (Polynomial witness.) If the Bernstein derivative error is at most
   $\alpha/(2d)$ entrywise, the diagonal Hessian blocks of
   $P_*=\mathcal B_ng-\alpha\sum x_i^2+\varepsilon/2$ are $\preceq(-2\alpha+\alpha/2)I$.
   - The value bounds $5\varepsilon/16\le P_*-G_\lambda\le5\varepsilon/8$ follow from
     $|g-G_\lambda|\le\varepsilon/16$, the Bernstein value error $\le\varepsilon/16$ and
     $\alpha\sum x_i^2\le\alpha d<\varepsilon/16$.
   - Hence $P_*$ satisfies the LP constraints: $P_*(z)\ge\overline F(z)+\varepsilon/4$, and
     the Hessian constraint holds since $\|v\|_2\ge1$.
3. **[proved]** (LP soundness.)
   - **Majorant.** The first-derivative bound $2Un$ per coordinate gives
     $P\ge F_\lambda+\varepsilon/8-2Undh-\omega(h)\ge F_\lambda$ off the grid.
   - **Concavity.** The third-derivative bound $8Un^3$ controls the Hessian off the grid, and
     direction rounding controls the direction grid. Separate concavity then holds on all
     of $S$.
   - Every feasible $P$ therefore majorizes the least separately concave majorant, so the
     LP optimum lies in $[G_\lambda(s_0),G_\lambda(s_0)+5\varepsilon/8]$.
4. **[proved]** (Dual step, §4.)
   - Full reveal has zero loss and rate $C_p$, and constant messages give the unconstrained
     rate. Together these restrict $\lambda$ to $[0,M/t]^2$.
   - The Lipschitz modulus in $\lambda$, $\sum_i(D_{\max,i}+D_i')$, justifies a finite
     penalty grid.

## Verification

This review covers Dec-3 §§2–4 only. Not re-derived:

- the Bernstein derivative-approximation constants beyond their order of magnitude;
- the Dec-2 base equivalence and the zero-distortion repair.

All three attempt files keep status `unverified`. A Lean
`lean/InfoTheory/Solutions/TwoWayLossySourceCodingComputability.lean` is still absent.

## Dead ends

None.

## References

- N. Ma, P. Ishwar, "The infinite-message limit of two-terminal interactive source coding,"
  IEEE Trans. IT 59(7), 2013.
- A. H. Kaspi, "Two-way source coding with a fidelity criterion," IEEE Trans. IT 31(6), 1985.
- Reviewed: `2026-12-03-codex-attack-two-way-lossy.md`; relies on
  `2026-12-02-codex-solve-wave2.md` and `2026-12-02-codex-open-quantum.md`.
