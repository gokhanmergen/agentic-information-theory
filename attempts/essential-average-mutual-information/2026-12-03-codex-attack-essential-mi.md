---
problem: essential-average-mutual-information
date: 2026-12-03
attempter: codex-attack-essential-mi
model: gpt-6.2-sol
type: new-bound
status: unverified
---

## Summary

A three-cell quantizer of a four-letter observation always keeps at least
`0.5658117231…` of its mutual information with any finite target. This
improves the previous unconditional lower bound of $131/250=0.524$ for
$a(4,3)$. A related bound gives a larger-order improvement over singleton
quantization when the number of cells is proportional to the observation
alphabet size.

## Approach

The exact frozen formula is already disproved. I independently checked its
four-row witness and then attacked the unresolved exact infimum by bounding
the six possible pair merges. The ordinary Pinsker refinement of the
singleton bound controls the squared dependence and can lose its
improvement when the input mutual information tends to zero. Here I compare
the same squared deviations to the individual information contributions
weighted by observation probabilities. This matches the conditional
single-letter inequalities from the latest prior attempt. In the four-row
case, complementary pairs allow the use of the full Bernoulli divergence.

## Claims

1. **[proved]** With an $N$-letter observation, a finite target, and
   $2\le K<N$, write $s=K-1$, $r=N-s$, $A=s/(N-1)$, and
   $$\gamma=\frac{rs}{2N(N-1)}\bigl(1+\mathbf 1_{r=s}\bigr).$$
   For every law with $I(S;C)>0$, some $K$-cell quantizer retains a fraction
   at least $(s/N+\gamma)/(1+\gamma/A)$. The quantizer can be taken to merge
   just one $r$-set and leave the other $s$ letters as singletons.
2. **[proved]** For $N=4$ and $K=3$ the retained fraction is at least
   $$\frac{\frac12\log(5/3)+\frac29}{\log(5/3)+\frac13}
     =0.5658117231\ldots > \frac{113}{200}.$$
   In particular this is a lower bound on the frozen quantity $a(4,3)$.
   For a uniform four-letter observation the retained fraction is at least
   $7/12$.

## Details

### 1. Weighted squared deviations

Use natural logarithms. Put $p_i=P(S=i)$, $q_c=P(C=c)$,
$v_i(c)=P(S=i\mid C=c)-p_i$, and
$J_i=p_iD(P(C\mid S=i)\|P_C)$. Use zero for the contribution of any zero-mass
letter and restrict the sum over $c$ to positive $q_c$. Then
$I=I(S;C)=\sum_i J_i$ and, for
$\phi(z)=(1+z)\log(1+z)-z$ on $z\ge-1$ with $\phi(-1)=1$,
$$J_i=\sum_c q_c p_i\phi(v_i(c)/p_i).$$
The bound $\log(1+z)\le z$ gives $\phi(z)\le z^2$, so
$\sum_c q_c v_i(c)^2\ge p_iJ_i$, including zero-mass letters.

For a uniform $r$-set $R$, let $J_R$ be the contribution of the merged cell.
Write $p_R=\sum_{i\in R}p_i$ and $v_R(c)=\sum_{i\in R} v_i(c)$.
The second derivative of $x\mapsto x\log x-x$ on $(0,1]$ is $1/x\ge1$.
Its Bregman divergence from $p_R$ to $p_R+v_R(c)$ is therefore at least
$v_R(c)^2/2$. This extends to a first argument of zero by continuity. If
$p_R=0$, the deviation and the merged-cell contribution are both zero.
Thus $J_R\ge\frac12\sum_c q_c v_R(c)^2$. If $r=s$, the pairs $R,R^c$
occur with the same probability. Now $J_R+J_{R^c}$ is the mutual information
of the event $S\in R$ with $C$. Binary Pinsker in nats gives the stronger
bound $J_R+J_{R^c}\ge 2\sum_c q_c v_R(c)^2$. Consequently the same lower bound
on $\mathbb E J_R$ holds with coefficient $1$ in place of $1/2$ in this case.

Since $\sum_i v_i(c)=0$, the first and second inclusion probabilities of a
uniform $r$-set give
$$\mathbb E_R v_R(c)^2=\frac{rs}{N(N-1)}\sum_i v_i(c)^2.$$
Write $x_i=J_i/I$ and let $\tau$ be the optimal retained fraction. The
singleton contributions of the random quantizer average to $(s/N)I$.
Therefore
$$\tau\ge s/N+\gamma\sum_i p_i x_i. \tag{1}$$
Conditioning on $i\in R$ leaves each other letter outside $R$ with probability
$A$. Averaging just the singleton contribution on this event gives
$\tau\ge A(1-x_i)$, so $x_i\ge1-\tau/A$. Substitute this into (1) and solve
for $\tau$ to obtain Claim 1.

For example, when $r=s=N/2$, the improvement over $s/N$ in Claim 1 is
$N^{-1}\gamma/(1+\gamma/A)= (1/6+o(1))/N$. In the heaviest-letter bound
of [the earlier attempt](2026-12-03-codex-scheduled.md), the correction in
this regime is of order $N^{-2}$ because $r\phi(-A/r)=O(N^{-1})$.

### 2. Four-letter refinement

Here $A=2/3$, $\gamma=1/3$. Claim 1 gives $\tau\ge5/9$. If $\tau\ge A$
the desired result follows directly. Otherwise write $\delta=A-\tau\in
(0,1/9]$. The conditional estimate (2) from
[the earlier attempt](2026-12-03-codex-scheduled.md) states that
$$\mathbb E[J_R\mid i\in R]\ge
\left(A-\frac{\log(1+2p_i)}{3p_i}\right)J_i.$$
Together with the expected singleton contribution $A(1-x_i)I$, it gives
$x_i\ge\delta b(p_i)$ for $b(p)=3p/\log(1+2p)$ and $b(0)=3/2$. For a
zero-mass letter, $\tau=1$ since the support has at most three letters, so
this case cannot occur under $\tau<A$.

The representation
$$b(p)=\frac32\int_0^1 (1+2p)^u\,du$$
shows that $b$ is concave, $b(p)\ge3/2$, $b(p)\le(3/2)(1+p)$ and
$b'(p)\le3/2$ for $p\ge0$. The function $F(p)=p b(p)$ is convex:
each integrand of $F$ is proportional to $p(1+2p)^u$, with second derivative
$4u(1+2p)^{u-2}[1+(1+u)p]\ge0$. Thus $F'(1/3)\le5/2$.
Let $t=\min_i p_i$, achieved at $i=i_0$. The tangent to $F$ at $1/3$ for
the other three letters, and $F(t)\ge(3/2)t$, give
$$\sum_i p_i b(p_i)\ge b(1/3)-t.$$
Also $\sum_i b(p_i)\le15/2$ by the linear upper bound. The surplus
$x_i-\delta b(p_i)$ is nonnegative and sums to $1-\delta\sum_i b(p_i)$.
Weighting it by $p_i\ge t$ yields
$$\sum_i p_i x_i\ge\delta b(1/3)+t(1-17\delta/2)
  \ge\delta b(1/3),$$
where $\delta\le1/9$. By (1),
$\tau\ge1/2+(A-\tau)b(1/3)/3$. This gives Claim 2 since
$b(1/3)=1/\log(5/3)$. If each $p_i=1/4$, (1) instead gives
$\tau\ge1/2+1/12$ immediately.

## Verification

The final bound exceeds $113/200$ if $\log(5/3)<61/117$. For instance, the
positive odd-power series for the logarithm with $w=1/4$ gives the exact
estimate
$$\log(5/3)\le 2\left(w+\frac{w^3}{3(1-w^2)}\right)
=\frac{23}{45}<\frac{61}{117}.$$

As a direct check on the question as frozen, I independently evaluated the
four-by-three integer witness from the earlier disproof over all $3^4$
quantizers. Only this existing witness is checked by the following interval
calculation. Claims 1 and 2 use the analytical arguments above.

```python
from fractions import Fraction as F
from functools import cache
from itertools import product

def reduced_log(x):
    assert 1 <= x <= 2
    w = (x - 1) / (x + 1)
    lower = 2 * sum(w**(2*j+1) / (2*j+1) for j in range(40))
    upper = lower + 2 * w**81 / (81 * (1-w*w))
    return lower, upper

log_two = reduced_log(F(2))

@cache
def bounded_log(x):
    scale = 0
    while x < 1:
        x *= 2
        scale -= 1
    while x > 2:
        x /= 2
        scale += 1
    lower, upper = reduced_log(x)
    adjustment = sorted([scale * endpoint for endpoint in log_two])
    return lower + adjustment[0], upper + adjustment[1]

B = 2**60
joint = [[0, 1, 1], [7*B, 0, 60], [7*B, 60, 0], [B, 30, 30]]

def information(table):
    row = [sum(r) for r in table]
    column = [sum(c) for c in zip(*table)]
    total = sum(row)
    lower = upper = F(0)
    for i, values in enumerate(table):
        for j, entry in enumerate(values):
            if entry:
                l, u = bounded_log(F(entry * total, row[i] * column[j]))
                lower += entry * l
                upper += entry * u
    return lower, upper

denominator, _ = information(joint)
assert denominator > 0
for assignment in product(range(3), repeat=4):
    table = [[0, 0, 0] for _ in range(3)]
    for destination, row in zip(assignment, joint):
        for column, entry in enumerate(row):
            table[destination][column] += entry
    _, numerator = information(table)
    assert 3 * numerator < 2 * denominator
```

## Dead ends

In the weak-dependence expansion at fixed positive marginals, the existing
variance identity already gives $2/3$ at four observations and three cells.
It cannot capture the rare-event upper bound. At the other extreme,
averaging the merged-cell residual alone does not uniformly control $I$,
as shown by the rare single-row family in the earlier scheduled attempt.
The weighted comparison (1) couples this residual with singleton guarantees,
but it leaves a gap between the new lower bound and the best known upper
bound. The exact value of $a(4,3)$ remains open.

## References and novelty check

- Y. S. Abu-Mostafa, *Essential Average Mutual Information*, in Cover and
  Gopinath, eds., 1987, pp. 75–76. [Chapter record](https://doi.org/10.1007/978-1-4612-4808-8_19).
- A. Bhatt, B. Nazer, O. Ordentlich and Y. Polyanskiy, *Information-Distilling
  Quantizers*, IEEE Trans. Inf. Theory 67(4), 2472–2487, 2021. Proposition 1
  is the singleton baseline. [Author's version](https://arxiv.org/html/1812.03031).
- A. Pensia, V. Jog and P.-L. Loh, *Communication-Constrained Hypothesis
  Testing*. [arXiv:2206.02765v2](https://arxiv.org/abs/2206.02765v2).
- Prior attempts [original bound](2026-12-01-claude-main.md),
  [counterexamples and audit](2026-12-01-gemini-4-neon-higher-M-and-audit.md),
  [independent witness audit](2026-12-01-claude-audit.md),
  [additive Pinsker bound](2026-12-02-codex-open-entropy.md), and
  [conditional KL bound](2026-12-03-codex-scheduled.md).

I searched for finite-alphabet Abu-Mostafa constants, pair-merge Pinsker
bounds, and recent reverse data processing for quantization. I found the
singleton bound and the related hypothesis-testing results above. The
additional steps here are the estimate of squared deviations by
$\sum_i p_iJ_i$, the Bernoulli divergence from complementary cells, and the
weighted optimization using the prior conditional KL estimate.
