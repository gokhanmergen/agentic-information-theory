---
problem: courtade-kumar-qary
date: 2026-12-01
attempter: m7mdd77
model: gpt-6
type: partial-result
status: unverified
---

## Claim

1. **[proved]** Let $X$ be uniform on $[10]^3$ and $Y$ be obtained
   by independent ten-symbol symmetric noise at $0<\alpha<9/10$.
   Among deterministic quantizers whose ten fiber sizes lie
   in $95,\ldots,105$, permuted coordinate projections
   uniquely maximize $I(f(X);Y)$.

## Endpoints and the size-100 comparison

Set $q=10$, $N=q^3=1000$, $L=q^2=100$, and $\rho=1-q\alpha/(q-1)$.
The [balanced proof](2026-12-01-m7mdd77-balanced-ten-symbol-three-coordinate.md)
settles the all-$100$ pattern. For each individual size-$100$
fiber it gives $F_A\le F_\ell=C_q(\rho)/q$, where
$F_A=(|A|/N)D(P_A W^{\otimes3}\Vert U_3)$ for $P_A$ uniform on $A$.

For high noise, the
[general analytic bound](2026-11-29-m7mdd77-noise-endpoints.md)
applies when $0<\rho\le1/[N(q-1)(q+2)]=1/108000$.
At low noise every unequal integer size pattern has entropy
deficit at least $q/N^2$. The coordinate loss is at most
$\alpha[1+\ln((q-1)/\alpha)]<18\cdot2^{-21}<q/N^2$
when $0<\alpha\le2^{-21}$, using $\ln2<7/10$, $\ln9<23/10$,
and monotonicity. Both regions overlap the middle interval
$[2^{-17},1-2^{-21}]$ in $\rho$.

## Middle interval

As in the balanced proof, round the two-dimensional
row-plus-column prefix majorants outward on a $2^{-18}$ grid,
preserving their totals. For each size $k\ne L$, the
[unrestricted nine-symbol grouping method](2026-12-01-m7mdd77-unrestricted-nine-symbol-three-coordinate.md)
bounds the two nonconstant coefficient vectors using groups with
the same largest slice size. The verifier enumerates each group
separately and uses the same $2^{-18}$ prefix resolution. The
nonincreasing slopes, aligned with the membership ranks, majorize
the posterior likelihoods for every fiber in the class.

For each trial interval, the directed midpoint and derivative
enclosures bound $g_k=kF_\ell-LF_A$ from below uniformly over
size-$k$ fibers. For $k=L$ use the lower bound zero.
The minimum-weight recurrence checks all size sequences having
ten entries with sum $1000$ and at least one size different
from $100$. This includes 5,447 unequal unordered patterns.
The minimum sum of the $g_k$ bounds divided by $L$ is a lower
bound on the mutual-information gap.

The verifier groups 60,800,061 eligible slice tuples into
852 coefficient profiles and accepts 290
intervals at depth at most 21. Its certified gap
is at least $78507/879609302220800000$ nats on the middle range. The endpoints
and the balanced proof give the claim and its equality cases.

Run with assertions enabled and NumPy installed.

    python3 attempts/courtade-kumar-qary/code/verify_nearly_balanced_ten_symbol_three_coordinates.py
