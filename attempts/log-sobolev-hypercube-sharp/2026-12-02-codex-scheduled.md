---
problem: log-sobolev-hypercube-sharp
date: 2026-12-02
attempter: codex-scheduled
model: gpt-6
type: new-bound
status: unverified
---

## Summary

For every Boolean gate on $k\ge2$ inputs and every product distribution, the
O'Donnell–Tan Fourier entropy–influence inequality (FEI+) holds with factor
$2\log_2(k-1)+4/\ln 2+\log_2 36$. This improves the exponential dependence on
arity in their general gate bound and applies at every depth of a read-once
formula. A more precise bound uses the conditional entropy of two distinct
coordinates sampled from a Fourier set. The existence of a universal constant
in the original uniform-cube conjecture remains open.

## Approach

The frozen Lean statement measures entropy in bits and uses the uniform
distribution. I first looked for an entropy bound independent of dimension on
that cube. The derivative of a Boolean function has a three-point integer
range. Centering it at a nearby integer gives an $L^1$ bound in terms of its
variance, and its Fourier coefficients control the interaction terms of the
original function. I split the weight of each nonsingleton Fourier set evenly
among its coordinates. The resulting entropy estimate charges each coordinate
against the distribution of its partners, with the same argument available for
arbitrarily skewed product measures.

## Claims

Throughout the proof all logarithms and entropies are in nats. Let
$f:\{-1,1\}^k\to\{-1,1\}$ and let the independent inputs have means
$\mu_i\in(-1,1)$. Set $\sigma_i^2=1-\mu_i^2$,
$\psi_i(x)=(x_i-\mu_i)/\sigma_i$, and
$w_S=(\mathbb E[f\prod_{i\in S}\psi_i])^2$. Use
$\sigma_S^2=\prod_{i\in S}\sigma_i^2$. Write
$$
H_\mu^+(f)=\sum_{S\ne\varnothing}w_S\ln(\sigma_S^2/w_S),\qquad
\Delta= I_\mu(f)-\operatorname{Var}_\mu(f)
      =\sum_{|S|\ge2}(|S|-1)w_S,\qquad
W=\sum_{|S|\ge2}w_S,
$$
where $I_\mu(f)=\sum_S|S|w_S$. Zero weights contribute zero.

1. **[proved]** For $W>0$, put $A_{ij}=\sum_{S\ni i,j}w_S/|S|$ for $i\ne j$,
   and draw $(U,V)$ with probabilities $A_{ij}/\Delta$. Equivalently,
   draw a set with weight proportional to $(|S|-1)w_S$ and then a uniform
   ordered pair of distinct coordinates from it. Then
   $$
   \begin{split}
   H_\mu^+(f)\le {}&
       2\Delta H(V\mid U)+2\sum_{i\ne j}A_{ij}\ln(1+|\mu_j|)\\
       &+2(\Delta+W)+2W\ln\!\left(\frac{3(\Delta+W)}{2W}\right).
   \end{split} \tag{1}
   $$
   If $W=0$, then $H_\mu^+(f)=0$.
2. **[proved]** In bits, $H_\mu^+(f)/\ln2\le C_k\Delta$ for $k\ge2$ and
   $C_k=2\log_2(k-1)+4/\ln2+\log_2 36$. The same factor holds
   for a read-once formula with maximum gate arity $k$, under any independent
   input biases and at any depth. Under uniform input this gives
   $H(\hat f^2)\le C_k I(f)$ in the conventions of the frozen statement.
   At the single-gate or formula level, $2\log_2(k-1)$ can be replaced by
   $2\log_2 d$ when each coordinate at each gate shares a nonzero Fourier
   set with at most $d\ge1$ other coordinates, using the induced biases
   at that gate.
3. **[proved]** The partner entropy in (1) can grow as $\ln k-o(1)$ even
   for balanced functions under uniform input with $I(f)\to1$.

## Details

**Claim 1.** For coordinate $i$ set
$g_i=(f|_{x_i=1}-f|_{x_i=-1})/2$, $a_i=\mathbb E g_i$, and
$b_i=\operatorname{Var}(g_i)$. Expectations concerning $g_i$ use only the
other coordinates. In the orthonormal product basis on those coordinates,
the coefficient of $g_i$ at $T$ is $\tilde f(T\cup\{i\})/\sigma_i$.
Indeed, averaging $f(x)(x_i-\mu_i)$ over $x_i$ gives $\sigma_i^2 g_i$.
Consequently
$$
\sum_i\sigma_i^2 b_i=\sum_{|S|\ge2}|S|w_S=\Delta+W.
$$
Also $g_i\in\{-1,0,1\}$ gives
$b_i=\mathbb E|g_i|-a_i^2\ge |a_i|-a_i^2$. Since
$-t\ln t\le1-t$ for $0<t\le1$, the singleton entropy contribution at $i$ is
$\sigma_i^2 a_i^2\ln(1/a_i^2)\le 2\sigma_i^2 b_i$, including $a_i=0$.
If $W=0$, all $b_i=0$, proving the zero case.

Choose the integer $c_i$ nearest $a_i$ and let $h_i=g_i-c_i$,
$M_i=\mathbb E h_i^2$. For $t=\operatorname{dist}(a_i,\mathbb Z)\le1/2$,
$|a_i|(1-|a_i|)=t(1-t)\ge t^2$, so $M_i=b_i+t^2\le2b_i$.
Since $h_i$ is integer valued, $\mathbb E|h_i|\le M_i$.
For $T\ne\varnothing$ its Fourier coefficient agrees with that of $g_i$.
Using $\sigma_j|\psi_j|\le1+|\mu_j|$ gives
$$
\sigma_T\frac{|\tilde f(T\cup\{i\})|}{\sigma_i}
  \le M_i\prod_{j\in T}(1+|\mu_j|).
$$
Squaring and taking logarithms for positive $w_S$ with $S=T\cup\{i\}$
therefore gives
$$
\ln\frac{\sigma_S^2}{w_S}
   \le 2\ln\frac{\sigma_i^2 M_i}{w_S}
       +2\sum_{j\in T}\ln(1+|\mu_j|). \tag{2}
$$

Let $\theta_{ij}=\Pr(V=j\mid U=i)$ whenever the row of $A$ is positive.
Only those rows can have $w_{T\cup\{i\}}>0$ for nonempty $T$, and each
$j\in T$ then has $\theta_{ij}>0$. For these rows and nonempty $T$ define
$$
r_{i,T}=\frac{w_{T\cup\{i\}}}{|T|+1},\qquad
\lambda_{i,T}=\frac{\sigma_i^2 M_i}{|T|+1}\prod_{j\in T}\theta_{ij}.
$$
The $r$ weights sum to $W$. The $\lambda$ weights in row $i$ sum to
$$
\sigma_i^2M_i\int_0^1\!\left(\prod_{j\ne i}(1+t\theta_{ij})-1\right)dt
  \le \sigma_i^2 M_i(e-2)\le \tfrac34\sigma_i^2 M_i.
$$
Here $\sum_j\theta_{ij}=1$, $1+x\le e^x$, and $e<11/4$ by the
exponential series. In (2), replace $\ln(\sigma_i^2 M_i/w_S)$ by
$\ln(\lambda_{i,T}/r_{i,T})+\sum_{j\in T}\ln(1/\theta_{ij})$. Multiply by
$r_{i,T}$ and sum for positive $r$. Concavity of $\ln$ bounds the first
part before the factor of two by $W\ln(\sum_{i,T}\lambda_{i,T}/W)$, which
is at most $W\ln(3(\Delta+W)/(2W))$. The other parts sum using
$\sum_{T\ni j}r_{i,T}=A_{ij}$. Thus the $\theta$ terms give
$\Delta H(V\mid U)$ before the factor of two. Adding the singleton estimate
proves (1).

**Claim 2.** For $W>0$ let $s=W/\Delta\in(0,1]$. Since $1+s\le2$ and
$-s\ln s\le1-s$, we have
$$
s\ln(3(1+s)/(2s))\le s\ln 3+1-s\le\ln3 .
$$
Also $\sum A_{ij}=\Delta$ and $\ln(1+|\mu_j|)\le\ln2$. The bound becomes
$H_\mu^+(f)\le [2H(V\mid U)+4+\ln36]\Delta$. Each row of the conditional
distribution has support at most $k-1$, or at most $d$ under the stated
support hypothesis. At zero or one input the inequality holds with zero
left side by Claim 1. Deterministic coordinates can be removed by restriction
and all the quantities computed on the remaining coordinates.

Apply O'Donnell–Tan's composition theorem (Theorem 1) with each gate's
induced product distribution to obtain the same constant throughout a
read-once formula. A dictator leaf has $H_\mu^+=\Delta=0$. Constant gate
outputs can be substituted in the parent, with the support hypothesis on
the resulting gate under the product distribution of its nonconstant
inputs. Under uniform inputs put $v=\operatorname{Var}(f)$. The missing
empty-set entropy in nats is $-(1-v)\ln(1-v)\le v$. Thus
$H(\hat f^2)\le C_k\Delta+v/\ln2\le C_k I(f)$ in bits, since
$C_k\ge1/\ln2$. The same argument works with the bound using $d$.

**Claim 3.** For $m\ge3$ let
$f=x_0(1-2\mathbf{1}_{\{x_1=\cdots=x_m=1\}})$ on $m+1$ uniform inputs.
It is balanced and for each nonempty $T\subseteq[m]$ the Fourier set
$\{0\}\cup T$ has weight $4^{1-m}$. The other possible nonzero
coefficient is at $\{0\}$. Hence $I=1+\Delta$ with
$\Delta=m2^{1-m}$. Given $\{0\}\cup T$, the pair touches coordinate zero
with probability $2/(|T|+1)$. The total probability of touching zero is
at most
$$
\frac{2(2^m-1)4^{1-m}}{\Delta}<\frac4m.
$$
For each fixed nonzero $U$, conditional on $V\ne0$, the other $m-1$
nonzero coordinates are equally likely by symmetry. The entropy chain rule,
separating the event $V=0$, gives $H(V\mid U)\ge (1-4/m)\ln(m-1)$.
Together with $H(V\mid U)\le\ln m$ this gives the claimed growth.

## Verification

The argument above is an analytic proof. The following independent check
computes the centered-basis coefficients by rational transforms directly
from truth tables. It checks Parseval, the pair normalization, both bounds
in Claims 1 and 2, and includes constant gates, dictators, mixed biases and
probabilities close to zero. For each logarithm it uses the rational
$\operatorname{arctanh}$ series after reducing its argument to $[1,2]$.
All 807 finite checks passed. The executable block below exercises the
formulas and the outward rounding.

```python
from fractions import Fraction as F
from functools import lru_cache
from math import prod


def log_on_1_to_2(x):
    z = (x - 1) / (x + 1)
    partial = 2 * sum(z ** (2*j + 1) / (2*j + 1) for j in range(16))
    tail = 2 * z**33 / (33 * (1 - z*z))
    return partial, partial + tail


@lru_cache(maxsize=4096)
def log_bounds(x):
    assert x > 0
    shift = 0
    while x > 2:
        x /= 2
        shift += 1
    while x < 1:
        x *= 2
        shift -= 1
    lower, upper = log_on_1_to_2(x)
    low2, high2 = log_on_1_to_2(F(2))
    return (lower + min(shift * low2, shift * high2),
            upper + max(shift * low2, shift * high2))


def verify(truth, probabilities):
    k = len(probabilities)
    indices = range(1 << k)
    members = [tuple(i for i in range(k) if s & (1 << i)) for s in indices]
    centered = list(map(F, truth))
    for i, p in enumerate(probabilities):
        bit = 1 << i
        for s in indices:
            if not s & bit:
                minus, plus = centered[s], centered[s | bit]
                centered[s] = (1 - p) * minus + p * plus
                centered[s | bit] = (plus - minus) / 2

    variances = [4 * p * (1 - p) for p in probabilities]
    scales = [prod(variances[i] for i in subset) for subset in members]
    weights = [scale * a*a for scale, a in zip(scales, centered)]
    assert sum(weights) == 1
    high = [s for s in indices if len(members[s]) >= 2 and weights[s]]
    mass = sum(weights[s] for s in high)
    excess = sum((len(members[s]) - 1) * weights[s] for s in high)
    upper = sum(weights[s] * log_bounds(scales[s] / weights[s])[1]
                for s in indices if s and weights[s])
    if not mass:
        assert upper == 0
        return

    pairs = [[F(0) for _ in range(k)] for _ in range(k)]
    for s in high:
        for i in members[s]:
            for j in members[s]:
                if i != j:
                    pairs[i][j] += weights[s] / len(members[s])
    assert sum(map(sum, pairs)) == excess

    lower = 2 * (excess + mass)
    lower += 2 * mass * log_bounds(3 * (excess + mass) / (2 * mass))[0]
    for row in pairs:
        for j, a in enumerate(row):
            if a:
                lower += 2 * a * log_bounds(sum(row) / a)[0]
                lower += 2 * a * log_bounds(1 + abs(2 * probabilities[j] - 1))[0]
    assert upper <= lower
    assert upper <= excess * (4 + log_bounds(F(36 * (k - 1)**2))[0])


profiles = [
    (F(1, 1009),),
    (F(1, 2), F(1, 2)),
    (F(1, 17), F(18, 19)),
    (F(1, 2), F(1, 2), F(1, 2)),
    (F(1, 3), F(1, 2), F(7, 9)),
    (F(1, 1009), F(256, 257), F(1, 17)),
]
count = 0
for profile in profiles:
    size = 1 << len(profile)
    for table in range(1 << size):
        verify([1 if table & (1 << x) else -1 for x in range(size)], profile)
        count += 1

for m in (3, 5, 7):
    all_plus = (1 << (m + 1)) - 2
    verify([(1 if x & 1 else -1) * (-1 if x & all_plus == all_plus else 1)
            for x in range(1 << (m + 1))], (F(1, 2),) * (m + 1))
    count += 1
print(f"{count} rational gate checks passed")
```

## Dead ends

The constant-factor attempt was to bound the conditional entropy in (1)
from a uniform bound on total influence. Claim 3 rules this out even as
influence approaches its minimum for balanced functions. This example has
a small Fourier entropy itself. A dimension-free proof would need to use
more information than the marginal law of a partner coordinate in (1).
Bounding the entropy by a fixed linear cost at each restriction is also
obstructed by the balanced examples in
[2026-12-02-codex-open-entropy.md](2026-12-02-codex-open-entropy.md).

## References and novelty check

- R. O'Donnell and L.-Y. Tan, “A composition theorem for the Fourier
  Entropy-Influence conjecture,” ICALP 2013. I read the author-hosted
  conference version, particularly the composition theorem and exponential
  general-arity estimate (Theorems 1–3). The comparison here is for their
  bias-independent FEI+ constant over all Boolean gates, including the
  subtraction of the variance. The usual $O(\log k)$ bound for uniform
  ordinary FEI has a different scope. [Conference paper](https://www.cs.cmu.edu/~odonnell/papers/fei-composition.pdf)
- I compared the approach with Wan, Wright and Wu's spectral coding and
  composition, Xiao Han's marginal-influence bound and its entropy
  reformulation, and recent preprints on restriction trees and spectral
  approximation. I searched for “biased FEI+ logarithmic arity,”
  “Fourier entropy read-once formulas logarithmic arity,” and
  “Fourier entropy influence weighted derivative conditional entropy pair.”
  These sources did not give the logarithmic general gate bound for FEI+
  with heterogeneous biases. Shmalo's November 2026 abstract uses a
  related derivative granularity argument on the uniform cube. The
  available abstract describes prediction from the remaining set, while
  (1) uses prediction from one coordinate of a pair. The linked full text
  was inaccessible in the search session. The recent Bellman–Lyapunov
  preprint gives much smaller constants for specified small gate families.
  [Spectral coding](https://arxiv.org/abs/1312.3003),
  [Han](https://link.springer.com/article/10.1007/s00493-024-00133-z),
  [entropy reformulation](https://arxiv.org/html/2512.03117v1),
  [restriction trees](https://arxiv.org/html/2606.00246v2),
  [spectral approximation](https://arxiv.org/html/2611.06451v1),
  [Shmalo abstract](https://aixiv.online/abs/2611.01208),
  [Bellman–Lyapunov preprint](https://airr.science/papers/ARR-2026-65BYD2V21B97SAMY/).
- Prior repository attempts read in full.
  [2026-11-30-claude-opus-5-5-fei-constant-search.md](2026-11-30-claude-opus-5-5-fei-constant-search.md),
  [2026-12-02-codex-open-entropy.md](2026-12-02-codex-open-entropy.md).

This attempt has a hand proof and finite checks. It has no Lean proof or
independent referee review.
