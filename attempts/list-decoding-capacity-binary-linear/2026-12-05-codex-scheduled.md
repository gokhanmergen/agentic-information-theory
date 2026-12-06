---
problem: list-decoding-capacity-binary-linear
date: 2026-12-05
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For binary linear subcodes of the cycle spaces of locally tree-like
$d$-regular graphs, the worst-case list-decoding capacity and optimal
exponential list size are determined by a scalar equation. The theorem
applies to deterministic graph sequences, including expanders. At fixed
error fraction $p$, the capacity loss is asymptotic to
$2(1-2p)^d/(d\ln 2)$ as the degree grows, and the next term is explicit.

## Approach

The frozen problem asks for a lower bound of $c/\varepsilon$ on the list
size for every near-capacity binary linear code, with $c<h_2(p)$. I first
tried to transfer the affine configurations in the random-linear-code
converse to a deterministic syndrome map. The transfer needs control of
the coincidence counts inside a hard Hamming ball. For a prescribed graph
incidence kernel those counts can instead be approached through the
largest syndrome fiber. The zero-field Ising partition function gives its
tilted count, and the regular-tree fixed point gives the differentiability
needed to convert the tilted count to an exact ball exponent.

## Claims

Let $(G_j)$ be a sequence of finite simple $d$-regular graphs for a fixed
integer $d\ge3$, with $N_j=|E(G_j)|\to\infty$. Assume that for every fixed
radius, the fraction of vertices whose rooted neighborhood agrees with
the infinite $d$-regular tree tends to one. Let $U_j\le\mathbb F_2^{N_j}$
be the binary cycle space, the edge sets with even degree at every vertex.
All rates and list exponents are in bits per edge.

1. **[proved]** Fix $0<p<1/2$. Set $a=d-1$ and define
   $m(u)=\tanh(a\operatorname{atanh}u)$ for $0<u<1$.
   There is a unique $u\in(0,1)$ with $um(u)=p/(1-p)$.
   With $m=m(u)$ and $z=u/m$, put
   $$
   f_d(z)=\frac{2}{d}\ln\frac{(1+zm)^d+(1-zm)^d}{2}
            -\ln(1+zm^2),\qquad
   F_d(p)=\frac{f_d(z)-p\ln z}{\ln2}.
   $$
   The exponential growth rate of the largest radius-$\lfloor pN_j\rfloor$
   Hamming intersection of $U_j$ is $F_d(p)$. The ball centered at zero
   has the same exponent. The supremum of rates of linear subcodes with
   uniformly bounded worst-case lists is
   $R_d(p)=1-2/d-F_d(p)$. At any feasible sequence of subcode dimensions
   $k_j/N_j\to R$, the optimal list exponent is $(R-R_d(p))_+$.
2. **[proved]** In degree three the capacity is
   $$
   R_3(p)=-\frac13-(1-p)\log_2(1-p)
                +\left(\frac23-p\right)\log_2(2-3p).
   $$
   For every fixed $d\ge3$, $R_d(p)=1-2/d-p\log_2(d-1)+o(p)$ as
   $p\downarrow0$. For every $0<p<1/2$ the capacity satisfies
   $0<R_d(p)<\min\{1-2/d,1-h_2(p)\}$.
3. **[proved]** For fixed $p\in(0,1/2)$ and $\rho=1-2p$, the loss
   $\Delta_d(p)=1-h_2(p)-R_d(p)$ satisfies, as $d\to\infty$,
   $$
   \Delta_d(p)=\frac{1}{\ln2}
     \left[\frac{2}{d}\ln(1+\rho^d)
       -4p(1-p)\rho^{2d-2}
       +o_p(\rho^{2d-2})\right].
   $$
   In particular, for every fixed $d$ and every $\varepsilon<\Delta_d(p)$,
   graph-constrained codes at rate at least $1-h_2(p)-\varepsilon$ have
   lists of exponent at least $\Delta_d(p)-\varepsilon$.

## Details

**1. The Ising limit and the ball exponent.** The incidence map has rank
$|V(G_j)|-c(G_j)$, where $c(G_j)$ is the number of components. Indeed, a
subset of incidence rows sums to zero precisely when it includes both
endpoints of each edge or neither. For any fixed $M$, all vertices in
components of size at most $M$ fail the tree-neighborhood condition at
radius $M$. There are $o(|V(G_j)|)$ such vertices and at most
$|V(G_j)|/M$ larger components. Letting $M$ grow gives
$c(G_j)=o(|V(G_j)|)$. Thus the cycle-space dimension divided by $N_j$
tends to $1-2/d$.

Let $A_{U_j}(z)=\sum_{x\in U_j}z^{\operatorname{wt}(x)}$. For inverse
temperature $\beta\ge0$ and $z=\tanh\beta$, expand each edge factor of the
zero-field Ising partition function as
$\exp(\beta s_vs_w)=\cosh(\beta)(1+zs_vs_w)$. Summing the spin variables
kills all edge subsets with an odd-degree vertex. Consequently
$Z_{G_j}(\beta,0)=2^{|V(G_j)|}\cosh(\beta)^{N_j}A_{U_j}(z)$.
Theorem 2.4 and (2.9) of the published Dembo–Montanari paper apply
because the degrees are bounded and the limiting degree and
size-biased degree laws are both point masses at $d$.
After division by edges and substitution in this identity, their
formula gives $N_j^{-1}\ln A_{U_j}(z)\to f_d(z)$ for $0<z<1$,
where the message $m$ is the largest nonnegative solution of
$m=\tanh(a\operatorname{atanh}(zm))$.

For the zero-field selection, first solve the positive field equation
$m_B=\tanh(B+a\operatorname{atanh}(zm_B))$. If the zero-field equation
has a positive root, the positive field map lies strictly above that
root and below one at one, so its unique nonnegative fixed point
lies above the zero-field root. As $B\downarrow0$ any accumulation
point solves the zero-field equation. To check uniqueness among
positive roots write $u=zm$ and $m=m(u)$. The derivative
$m'=a(1-m^2)/(1-u^2)$ is positive, and
$m''=2m'(u-am)/(1-u^2)<0$ since $m(u)\ge u$. Hence $u/m(u)$ has
positive derivative and ranges strictly increasingly from $1/a$ to
one. The field limit therefore gives $m=0$ for $z\le1/a$ and the
unique positive root for $z>1/a$.

Write $S=(1+zm)^a+(1-zm)^a$ on the root branch. The corresponding
difference of the two powers is $mS$, and
$(1+zm)^d+(1-zm)^d=(1+zm^2)S$. Differentiating the displayed $f_d$
with $m$ temporarily held fixed gives $\partial_z f_d=m^2/(1+zm^2)$,
and $\partial_m f_d=0$ at the root. Consequently
$$
\frac{d f_d(z)}{d\ln z}=\frac{zm^2}{1+zm^2}.
$$
This derivative tends to zero at $z=1/a$ from above and is zero
below that point, where $f_d=0$. The mean-value theorem and continuity
there give differentiability across the critical point. The derivative
then increases strictly from zero to $1/2$ on $(1/a,1)$ because
$zm^2=um(u)$ increases strictly from zero to one. At $z=1$ the
enumerator gives $f_d(1)=(1-2/d)\ln2$, also the continuous extension
of the formula.

The weight-enumerator principle in Claim 1 of
[the previous attempt](2026-12-04-codex-scheduled.md) now applies.
In that result, the character expansion bounds each translated tilted
enumerator by the zero-syndrome enumerator, giving the upper ball
exponent. Differentiability gives concentration around the tilted
mean, yielding the matching lower exponent by approaching $p$ from
below. The resulting infimum of $f_d(z)-p\ln z$ is attained at
the unique interior saddle $zm^2=p/(1-p)$. The same earlier result
gives the optimal exponent and bounded-list achievability by random
linear thinning, with the converse obtained by partitioning a largest
ball intersection into cosets of the subcode. Its hypotheses require
only the dimension and tilt limits verified above. For an edge-expander
sequence this is beyond the sublinear-component argument in that
attempt. If removing $o(|V(G_j)|)$ vertex checks produced sublinear
components, a union of remaining components of size between a third
and two thirds of the vertices would have only $o(|V(G_j)|)$ boundary
edges, since every boundary edge would meet a removed vertex.

**2. Cubic graphs and the endpoint.** For $d=3$ the root equation
reduces to $z^2m^2=2z-1$. Its saddle is $z=(1-p)/(2-3p)$.
Then
$$
f_3(z)=\frac23\ln 2-\frac13\ln(3z-1)+\ln z.
$$
Substituting the saddle and subtracting the resulting $F_3(p)$ from
$1/3$ gives the displayed formula. For general $d$, the derivative
of the saddle value in bits is $F_d'(p)=-\log_2 z(p)$. As $p\downarrow0$,
$z(p)\downarrow1/(d-1)$ and the value tends to zero. This proves
the small-radius expansion. The value $F_d(p)$ is positive because
$z(p)<1$ and $f_d(z)\ge0$. It is strictly below $1-2/d$ because the
derivative of $f_d(z)-p\ln z$ with respect to $\ln z$ is positive
between the saddle and one, where its value is $(1-2/d)\ln 2$.

To see the strict loss from the unconstrained capacity, put
$q=z/(1+z)$ at the saddle and take the $|V(G_j)|-c(G_j)$ independent
incidence rows obtained by dropping one row per component. Every
sum of $s$ such rows has weight at most $ds$, so the dual weight
enumerator at $\eta\in[0,1]$ is at least
$(1+\eta^d)^{|V(G_j)|-c(G_j)}$. The binary character identity gives
$$
A_{U_j}(z)=2^{-(|V(G_j)|-c(G_j))}(1+z)^{N_j}
           A_{U_j^\perp}(1-2q).
$$
Taking the limit and using
$\log_2(1+z)-p\log_2 z=h_2(p)+D_2(p\|q)$ yields
$\Delta_d(p)\ge D_2(p\|q)+(2/d)\log_2(1+(1-2q)^d)>0$,
where $D_2$ is binary relative entropy in bits and $q<1/2$.

**3. Large degree expansion.** Put $b=p/(1-p)$, so that
$zm^2=b$ and $u=b/m$ at the saddle. Define
$\sigma(m)=(m-b)/(m+b)$ and
$g(m)=\ln((m+b)/(1+b))-(1-p)\ln m$.
Substitution in the saddle value gives the exact identity
$$
(\ln2)\Delta_d(p)=2g(m)+\frac{2}{d}\ln(1+\sigma(m)^d).
$$
Here $b<m<1$ because $u<1$. Also $\sigma(1)=\rho$ and the root
equation says
$$
1-m=\frac{2\sigma(m)^{d-1}}{1+\sigma(m)^{d-1}}
       \le 2\rho^{d-1}.
$$
The bound gives $\sigma(m)=\rho+O_p(\rho^{d-1})$. Since
$d\rho^{d-2}\to0$, raising $\sigma(m)/\rho$ to power $d-1$ gives
$1+o_p(1)$. Thus $\delta=1-m=2\rho^{d-1}(1+o_p(1))$.
The equalities $g(1)=g'(1)=0$ and $g''(1)=p(1-p)$ yield
$2g(m)=p(1-p)\delta^2+o_p(\delta^2)$.
On $[m,1]$ the derivative of $(2/d)\ln(1+\sigma(x)^d)$ is
$2\sigma(x)^{d-1}\sigma'(x)/(1+\sigma(x)^d)$, uniformly
$4p(1-p)\rho^{d-1}(1+o_p(1))$. Subtracting its integral from its
value at one gives the term $-8p(1-p)\rho^{2d-2}$ up to
$o_p(\rho^{2d-2})$. Adding $2g(m)$ gives the claimed coefficient
$-4p(1-p)$. All degree asymptotics here follow the graph-size limit
at each fixed degree.

## Verification

The proofs use the inclusive Hamming radius and the linear code convention
of the [frozen statement](../../lean/InfoTheory/Problems/ListDecodingCapacityBinaryLinear.lean).
The statements are analytic partial results. The exact arithmetic check below
enumerates all labeled simple graphs on one through five vertices and
compares the even-subgraph enumerator with both the spin and the cut
expansions at two fugacities. It also verifies the stationary derivatives
and the cubic simplification over rational cavity parameters.
The script passed 4,396 exact graph identities and 480 exact cavity
identities. The limits follow from the cited theorem and the analytic
arguments above.

```python
from fractions import Fraction
from itertools import combinations


def graph_checks(vertices, z):
    possible = list(combinations(range(vertices), 2))
    checked = 0
    for mask in range(1 << len(possible)):
        edges = [(i, j) for e, (i, j) in enumerate(possible) if mask >> e & 1]
        powers = [z**m for m in range(len(edges) + 1)]
        cycles = 0
        for subgraph in range(1 << len(edges)):
            parity = 0
            for e, (i, j) in enumerate(edges):
                if subgraph >> e & 1:
                    parity ^= (1 << i) | (1 << j)
            if parity == 0:
                cycles += powers[subgraph.bit_count()]

        spin_sum = 0
        cuts = set()
        for spins in range(1 << vertices):
            cut = sum(
                ((((spins >> i) ^ (spins >> j)) & 1) << e)
                for e, (i, j) in enumerate(edges)
            )
            cuts.add(cut)
            size = cut.bit_count()
            spin_sum += (1 - z)**size * (1 + z)**(len(edges) - size)
        assert cycles * 2**vertices == spin_sum
        eta = (1 - z) / (1 + z)
        dual = sum(eta**cut.bit_count() for cut in cuts)
        assert cycles * len(cuts) == (1 + z)**len(edges) * dual
        checked += 2
    return checked


def cavity_checks(d, u):
    plus = (1 + u)**(d - 1)
    minus = (1 - u)**(d - 1)
    m = (plus - minus) / (plus + minus)
    z = u / m
    p = z * m**2 / (1 + z * m**2)
    site = (1 + z*m)**d + (1 - z*m)**d

    derivative_z = 2*m*(plus - minus)/site - m**2/(1 + z*m**2)
    derivative_m = 2*z*(plus - minus)/site - 2*z*m/(1 + z*m**2)
    assert z * derivative_z == p
    assert derivative_m == 0
    if d == 3:
        assert z == (1 - p) / (2 - 3*p)
        assert (site/2)**2 / (1 + z*m**2)**3 == 4*z**3/(3*z - 1)
        return 4
    return 2


finite = sum(
    graph_checks(vertices, z)
    for vertices in range(1, 6)
    for z in (Fraction(1, 3), Fraction(3, 4))
)
cavity = sum(
    cavity_checks(d, Fraction(i, 17))
    for d in range(3, 17)
    for i in range(1, 17)
)
print(finite, "exact graph identities;", cavity, "exact cavity identities")
```

## Dead ends

In the random-code converse, summing over affine configurations in the
ball gives an incidence probability depending only on affine rank.
For a fixed code, a configuration $T$ lies in one syndrome fiber
exactly when $\operatorname{span}(T-T)\le C$. The count is a weighted
sum over directions contained in $C$, where the weight is the number
of embeddings of that direction into the ball. Rank by itself does
not determine this weight. Already for two points, the weight of a
direction $v$ is zero at Hamming weight above $2\lfloor pn\rfloor$
and positive at weight one for $\lfloor pn\rfloor\ge1$. Averaging
uniformly over codes therefore does not supply the required lower
bound for the least favorable fixed code. The cycle-space result
controls the exponential list scale under extra structure. At or below
the constrained capacity the exponent gives no matching reciprocal-gap
list bound. The unrestricted Lean statement remains open.

## References and novelty check

- Read the [provenance audit](2026-11-28-claude-opus-5-5-provenance-audit.md),
  [syndrome entropy bound](2026-12-02-codex-open-codes.md),
  [even-sphere bound](2026-12-03-codex-attack-linear-list-decoding.md),
  [disjoint-check formula](2026-12-03-codex-scheduled.md), and
  [differentiable weight-enumerator criterion](2026-12-04-codex-scheduled.md).
  This attempt applies the last criterion to locally tree-like regular
  graphs with potentially extensive connected components and evaluates
  the resulting worst-case capacity and its high-degree loss.
- Dembo and Montanari, *Ising Models on Locally Tree-Like Graphs*,
  Ann. Appl. Probab. 20(2), 565–592 (2010), published Theorem 2.4 and
  Eq. (2.9), give the limiting canonical free entropy. Montanari,
  Mossel, and Sly, *The Weak Limit of Ising Models on Locally
  Tree-Like Graphs*, Probab. Theory Relat. Fields 152, 31–51 (2012),
  published Theorem 2.4(I) gives a local spin limit at zero field
  without the expansion hypothesis used in part (II).
  [Dembo–Montanari](https://doi.org/10.1214/09-AAP627)
  [Montanari–Mossel–Sly](https://doi.org/10.1007/s00440-010-0315-6)
- I checked Guruswami–Narayanan's author copy for the universal
  logarithmic list bound, Silas v2 and Yuan–Zhu v3 for the random
  thresholds, and the July 2026 Griesmer-type preprint for the
  generalized-weight converse. I searched for “list decoding binary
  cycle space graph locally tree-like Ising model” and “regular graphs
  asymptotic number even subgraphs prescribed size high girth Ising.”
  The Ising limit is established prior work. I did not find the
  optimized worst-case subcode rate, its cubic formula, or the
  second-order high-degree loss in the primary sources checked.
  [Guruswami–Narayanan](https://www.cs.cmu.edu/~venkatg/pubs/papers/avg-ld-lb.pdf)
  [Silas v2](https://arxiv.org/html/2609.06570v2)
  [Yuan–Zhu v3](https://arxiv.org/html/2609.01070v3)
  [Griesmer-type bound](https://arxiv.org/html/2607.18941)
