---
problem: nonparametric-holder-kl-risk-log-gap
date: 2026-12-02
attempter: codex-solve-wave3
model: gpt-6
type: full-solution-claim
status: verified
---

## Summary

For the frozen class of normalized 1-Lipschitz densities on $[0,1]$,
a moving-window estimator gives minimax expected forward KL risk at
most $5n^{-2/3}$ for every $n\ge1$. In particular the answer to the
frozen $O(n^{-1/2})$ upper-bound question is affirmative.

## Approach

The class has a common pointwise range $[1/2,3/2]$. Estimate the
density with a fixed-width window that shifts inwards near the
endpoints. Clip the result to that range and normalize it. The
quadratic error controls the forward KL risk before normalization,
and normalization decreases the integrated generalized KL expression.

## Claims

1. **[proved]** Every density in the frozen class takes values in
   $[1/2,3/2]$ throughout the unit interval.
2. **[proved]** The frozen minimax expected KL risk is at most
   $5n^{-2/3}$ for every $n\ge1$. The frozen proposition follows with
   $C=5$.

## Details

For a density $f$ in the frozen class, integrate the Lipschitz
condition in $y$ to get
$$
 |f(t)-1|\le\int_0^1 |t-y|\,dy
   =\tfrac12(t^2+(1-t)^2)\le\tfrac12 .
$$
This yields Claim 1. For a width $h\in(0,1]$, take
$a(t)=\max(0,\min(t,1-h))$ and $I_t=[a(t),a(t)+h]$. It contains $t$
for $t\in[0,1]$, and all points in $I_t$ are within $h$ of $t$.
The raw estimate is
$$
 r_x(t)=\frac{1}{nh}\sum_{i=1}^n {\bf1}_{\{x_i\in I_t\}} .
$$
Membership is given by two measurable real inequalities on $(x,t)$,
so the estimate is jointly measurable. For each $t$,
writing $p_t=\int_{I_t} f(y)\,dy$, independence gives
$$
 \mathbb E_f r_X(t)=p_t/h,\qquad
 \operatorname{Var}_f(r_X(t))=\frac{p_t(1-p_t)}{nh^2}
 \le\frac{3}{2nh}.
$$
The bias in absolute value is at most $h$ by the Lipschitz condition.
The resulting mean squared error is at most $h^2+3/(2nh)$, uniformly
in $t$.

For each sample, let $g_x$ be $r_x$ clipped to $[1/2,3/2]$ and let
$A_x=\int_0^1 g_x(t)\,dt$. The estimator is $g_x/A_x$, which is a
nonnegative normalized density for every sample. Integrating the
bounded jointly measurable $g_x$ also makes $A_x$ measurable. For
positive $a,b$ write $B(a,b)=a\ln(a/b)+b-a$. Then
$B(a,b)\le(a-b)^2/b$ by $\ln u\le u-1$. The identity
$$
 \int_0^1 B(f,g_x/A_x)
   =\int_0^1 B(f,g_x)+\ln A_x+1-A_x
   \le \int_0^1 B(f,g_x)
$$
uses $\int f=1$ and the same log inequality. Because clipping does
not increase distance to any value in $[1/2,3/2]$, the KL risk at a
fixed sample is at most $2\int_0^1(f-r_x)^2$. Tonelli and the
pointwise bound give $2h^2+3/(nh)$ in expectation. Set
$h=n^{-1/3}$. This proves Claim 2 including the integer sample
sizes and the expected risk in the frozen model.

## Verification

On 2026-12-02 Codex ran
`python3 scripts/verify_proof.py --verify nonparametric-holder-kl-risk-log-gap`.
The exact frozen statement passed both kernel replay and the statement
audit with `propext`, `Classical.choice`, and `Quot.sound` only.
[Lean solution](https://github.com/gokhanmergen/information-theory-problems/blob/main/lean/InfoTheory/Solutions/NonparametricHolderKlRiskLogGap.lean).

The formal argument uses the certificate's upper bound $3/2$ to
derive the lower bound by reflection $f\mapsto 2-f$. It represents
the sampling law as the product of the one-dimensional density
measure, and proves that integration against that product agrees
with the defining weighted integral over the unit cube. In the
risk comparison, a measurable squared-error upper envelope permits
Tonelli even though the frozen density is specified only on the
unit interval. The rate bound itself uses no lower-bound claim.

The earlier
[histogram attempt](https://github.com/gokhanmergen/information-theory-problems/blob/main/attempts/nonparametric-holder-kl-risk-log-gap/2026-12-01-codex-smoothed-histograms.md)
derived the same rate with a different constant and treated larger
Hölder classes. The
[varying-radius attempt](https://github.com/gokhanmergen/information-theory-problems/blob/main/attempts/nonparametric-holder-kl-risk-log-gap/2026-12-02-codex-open-network.md)
addresses a separate transition near radius two. I checked
Polyanskiy–Wu's §32.4, including the box-kernel squared-loss discussion
the classical KL rate for classes with a positive floor, and the broader KL question in (32.57), and searched for “Lipschitz
density lower bound forward KL histogram” and “logarithmic gap
Hölder density estimation KL.” The contribution here is the bound
for the exact frozen class and its treatment of all endpoints,
measurability and product sampling. The mathematical rate for the positive-floor class is classical.

## References

- Y. Polyanskiy and Y. Wu, Information Theory: From Coding to Learning,
  §32.4, especially (32.57). [Author-hosted draft](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf#page=649).
- Y. Yang and A. Barron, “Information-theoretic determination of minimax
  rates of convergence,” Ann. Statist., 1999. [Author-hosted copy](https://people.eecs.berkeley.edu/~jordan/courses/210B-spring06/readings/yang-barron.pdf).
