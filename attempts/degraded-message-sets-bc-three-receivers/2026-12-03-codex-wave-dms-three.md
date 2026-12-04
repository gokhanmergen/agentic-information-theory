---
problem: degraded-message-sets-bc-three-receivers
date: 2026-12-03
attempter: codex-wave-dms-three
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

The capacity region of the erasure–Blackwell channel has an
exact three-constraint formula for every erasure probability
at least $0.1843276\ldots$. The formula becomes a triangle at
$0.4206198\ldots$. Below the first threshold, a converse
strictly excludes a corner of the three-constraint region.
These results extend to channels with any equal number of
nonzero symbols on the two public outputs.

## Approach

The common message can be recovered separately from both
public output sequences. This yields a sum constraint that
subtracts their remaining conditional dependence. Sampling the
public output histories with the private receiver's erasure
pattern keeps part of that dependence in a single-letter
converse. The same auxiliary controls the private rate.

## Claims

1. **[proved]** Suppose $Y_2=A$ and $Y_3=B$ are deterministic
   functions of $X$ and the pair $(A,B)$ identifies $X$. Let
   $Y_1$ reveal $X$ with probability $a=1-e$ and emit a
   distinguished erasure otherwise, independently on each
   use. Every achievable rate pair admits one finite law
   $P_{UX}$ with $|\mathcal U|\le |\mathcal X|+2$ satisfying
   $$
   \begin{aligned}
   R_0 &\le \min\{H(A),H(B)\},&
   R_0+R_1 &\le aH(X),\\
   R_1 &\le aH(X\mid U),&
   2R_0+R_1 &\le H(A)+H(B)-aI(A;B\mid U).
   \end{aligned}
   \tag{1}
   $$
2. **[proved]** Fix an integer $m\ge1$ and take the input
   alphabet
   $\{(0,0)\}\cup\{(i,0):1\le i\le m\}
     \cup\{(0,i):1\le i\le m\}$. The public receivers see
   the respective coordinates and receiver 1 is the erasure
   channel of Claim 1. This is the erasure–Blackwell channel
   when $m=1$. Let $q_*=m/(2m+1)$ and define
   $$
   J(q)=h_2(2q)+2q\log_2(2m),\qquad
   B(q)=h_2(q)+q\log_2 m,\qquad
   L(q)=h_2(2q)+2q\log_2 m.
   $$
   Put $J_*=J(q_*)$, $B_*=B(q_*)$, $L_*=L(q_*)$.
   For $e\ge e_*:=1-B_*/(J_*-L_*/2)$, the capacity region
   is exactly
   $$
   \bigcup_{q_*\le q\le 1/2}
   \{(R_0,R_1)\ge0:
       R_0\le B(q),\quad R_0+R_1\le (1-e)J(q),\quad
       2R_0+R_1\le 2B(q)\}.
   \tag{2}
   $$
   Both versions of the Nair–El Gamal region attain it.
   For $e<e_*$, (2) remains an outer bound and strictly
   exceeds capacity. For $m=1$ this extends the exact
   regime below the previously known triangle threshold
   $1-B_*/J_*$.
3. **[proved]** On the maximum-sum face of the channel in
   Claim 2 with $a>0$, writing $r=R_0$ gives the explicit bound
   $$
   r+\frac{a}{4(1-q_*)\ln 2}
       \left[2q_* - \frac{r}{a}\right]_+^2
       \le 2B_*-aJ_*.
   \tag{3}
   $$
   In particular, on the ternary counterexample at $e=1/16$,
   every point with $R_0+R_1=(15/16)\log_2 3$ has
   $R_0<157/500=0.314$.

## Scope of the existing disproof

The frozen `Statement` compares operational capacity
with the region encoded from arXiv:0712.3327v2, equation (14).
The journal's Proposition 5, page 4486, equation (18), omits the
two separate private-rate constraints. It adds the constraint
$$
2R_0+2R_1\le I(V_2;Y_2)+I(V_3;Y_3)-I(V_2;V_3\mid U)
              +I(X;Y_1\mid U)+I(X;Y_1\mid V_2,V_3).
$$
The journal proof uses $S_0$ to send some private bits in the
cloud. The existing Lean solution disproves the frozen
equality, and a separate existing Lean theorem disproves
equality with the published region on the same channel. The
certified hyperplane converse uses two inequalities present
in both versions. In Claim 2 the achievability uses auxiliary
laws that obey both versions.
[Journal Proposition 5](https://www.mit.edu/~medard/Itpaperaward/The%20Capacity%20Region.pdf#page=8)
· [Frozen disproof](../../lean/InfoTheory/Solutions/DegradedMessageSetsBcThreeReceivers.lean)
· [Published-region disproof](../../lean/InfoTheory/PaperProofs/Dms3PublishedRegion.lean).

## Details

### 1. Sample the public histories using the private receiver's erasures

Let $M=M_0$ and $X^n$ be a vanishing-error code transmission.
Let $S$ be the independent random set of retained coordinates.
The private output is equivalent to $(S,X_S)$, and the pair
$(A^n,B^n)$ determines $X^n$. Fano at the public receivers gives
$I(M;A^n),I(M;B^n)\ge nR_0-o(n)$. Fano at the private receiver,
followed by data processing, gives
$H(X^n)\ge n(R_0+R_1)-o(n)$. Since
$I(M;A^n,B^n)\le H(M)$, the chain rule yields
$$
\begin{aligned}
H(A^n)+H(B^n)-I(A^n;B^n\mid M)
 &= H(X^n)+I(M;A^n)+I(M;B^n)-I(M;A^n,B^n)\\
 &\ge n(2R_0+R_1)-o(n).
\end{aligned}
\tag{4}
$$
For any fixed subset $s$, data processing and expansion of the
entropies in coordinate order give
$$
\begin{aligned}
 I(A^n;B^n\mid M)&\ge I(A_s;B_s\mid M)\\
 &\ge\sum_{i\in s} I(A_i;B_i\mid M,A_{s\cap[i-1]},B_{s\cap[i-1]}).
\end{aligned}
$$
In the second inequality the joint entropy expands with the
joint past, and adding the other output history to each
separate conditioning can only decrease its entropy.
Average this inequality over $S$. Since $i\in S$ is
independent of the past retention flags, and the two public
outputs jointly reveal the input, this gives
$$I(A^n;B^n\mid M)\ge a\sum_i I(A_i;B_i\mid U_i),
\qquad U_i=(M,Y_1^{i-1}).\tag{5}$$
For the private rate, Fano and the erasure entropy identity
give
$$
 nR_1\le I(X^n;Y_1^n\mid M)+o(n)
       = a\sum_i H(X_i\mid M,Y_1^{i-1})+o(n).
$$
Indeed the independent retention bit at coordinate $i$ contributes
no conditional information, and a retained symbol contributes
$H(X_i\mid M,Y_1^{i-1})$. This is the same $U_i$ as in (5).

Let $Q$ be uniform on the coordinates and set $U=(U_Q,Q)$,
$X=X_Q$. By concavity, $H(A^n)/n\le H(A)$ and $H(B^n)/n\le H(B)$
under this average input law. Combining (4) and (5) proves
the last bound in (1) with this $U$ up to vanishing terms.
The first two bounds are the usual marginal Fano bounds with
the same average input law. Preserve that input law, $H(X\mid U)$,
and $I(A;B\mid U)$ by reducing the mixture over conditional
input laws with Carathéodory's theorem. This gives the
cardinality in the claim and compactness for the code limit
and the operational closure.

The conditional bounds in (1) also follow from the published
Proposition 6. For example, using its convention that the
satellite $V_2$ contains $U$, its public bound is
$R_0\le I(V_2;A)-aI(V_2;X\mid U)$. By the chain rule
the right-hand side is at most
$H(A)-aH(A\mid U)$, with equality when $V_2=(U,A)$.
Likewise $R_0\le H(B)-aH(B\mid U)$, and Proposition 6
gives $R_1\le aH(X\mid U)$. Adding these inequalities
yields the conditional dependence term in (1). Equations
(4)–(5) give a direct proof that exposes its origin in
the two recoveries of the common message.
[Journal Proposition 6](https://www.mit.edu/~medard/Itpaperaward/The%20Capacity%20Region.pdf#page=9).

### 2. Exact region at and above the threshold

On the alphabet of Claim 2, averaging an input law over
permutations within each family of nonzero labels and over
interchange of the two coordinates can only improve the
three unconditional bounds from (1). For the public rate,
concavity bounds each new output entropy below by the
average of the two old output entropies. The new prior
places nonzero mass $q$ on each family and shares it uniformly
among its $m$ symbols. It has $H(X)=J(q)$ and
$H(A)=H(B)=B(q)$. For $q<q_*$, raising $q$ to $q_*$ increases
both entropies, since $J$ is maximized at the uniform input
and $B$ is increasing on $[0,1/2]$. This proves (2) as an
outer bound for every $e$.

For achievability, let $U$ be a fair bit. In one conditional
law only $A$ may be nonzero, with probability $2q$, and its
nonzero label is uniform. In the other law interchange $A$
and $B$. Hence $A$ and $B$ are independent given $U$ and
$H(X\mid U)=L(q)$, with each single-output conditional
entropy equal to $L(q)/2$. Take $V_2=(U,A)$ and $V_3=(U,B)$.
The terms in the two versions of Proposition 5 become
$$
\begin{aligned}
 I(V_2;Y_2)=I(V_3;Y_3)&=B(q),&
 I(V_2;V_3\mid U)&=0,\
 I(X;Y_1\mid V_2)=I(X;Y_1\mid V_3)&=aL(q)/2,&
 I(X;Y_1\mid V_2,V_3)&=0,\
 I(X;Y_1\mid U)&=aL(q),&
 I(X;Y_1)&=aJ(q).
\end{aligned}
$$
Write $K=aJ(q)$ and $b=B(q)$. If $K\le b$, a common code
at rate $K$ is achievable with the same prior by taking all
auxiliaries equal to $X$. The private-only point at rate $K$
uses constant auxiliaries. Their convex hull and downward
closure give the entire polygon in (2).

If $K>b$, then $K\le2b$ since $H(X)=H(A,B)\le H(A)+H(B)$.
The only corner of the polygon beyond the two axis points
is $(2b-K,2K-2b)$. Substituting the displayed terms shows
it is in both versions of the inner bound whenever
$$K\le b+aL(q)/2.\tag{6}$$
In particular (6) implies the separate private-rate constraint
$2K-2b\le aL(q)$ in the preprint. The common axis point
$(b,0)$ uses auxiliaries equal to $X$, and the private axis
point $(0,K)$ uses constant auxiliaries. Time sharing
gives the polygon. Time sharing is also allowed inside
both closed single-letter regions by including the
time-sharing variable in $U,V_2,V_3$.

Put $D(q)=J(q)-L(q)/2$.
The derivative of $D(q)-B(q)$ on $(1/3,1/2)$ is
$\log_2(2(1-2q)/(1-q))\le0$. This difference is zero
at $1/2$, so it is nonnegative on the relevant interval.
Since $B$ is increasing, $B(q)/D(q)$ is nondecreasing.
Therefore $a\le B_*/D(q_*)$ implies (6) for every
$q\ge q_*$. This proves achievability throughout (2)
for $e\ge e_*$.

For $e<e_*$, take the corner for the uniform prior,
$$
(R_0,R_1)=(2B_*-aJ_*,\ 2aJ_*-2B_*).
$$
Here $B_*<aJ_*\le2B_*$, so the corner is in (2).
If achievable, its maximum sum would force the average
input law in (1) to be uniform by the unique entropy
maximizer. Also $2R_0+R_1=2B_*$ forces $I(A;B\mid U)=0$
by (1), since $a>0$. Under any conditional law given $U=u$,
independence is possible only if at most one family of
nonzero labels has positive probability. Indeed, a nonzero
label from each family in the product law would produce a
forbidden pair. Thus, writing $s(u)=P(X\ne(0,0)\mid U=u)$,
$$
H(X\mid U)\le\mathbb E[h_2(s(U))+s(U)\log_2 m]\le L_*
$$
by concavity and $\mathbb Es(U)=2q_*$. The private rate
$2aJ_*-2B_*$ exceeds $aL_*$ precisely below the threshold,
contradicting (1).

For $0<e<1$, the channels in this class have no pairwise
more-capable ordering. To compare receiver 1 with either
public receiver, first vary the input on a family visible to
that public receiver, and then on the family invisible to it.
To compare the two public receivers, vary one family at a
time. These binary subalphabet tests give strict inequalities
in opposing directions.

### 3. A quantitative constraint on the maximum-sum face

In a conditional input law let $x=P(A\ne0\mid U=u)$,
$y=P(B\ne0\mid U=u)$ and $s=x+y$. Denote its indicator-output
mutual information by $i(x,y)$. With $g(t)=-t\ln t$,
$$
(\ln2)i(x,y)=g(1-x)+g(1-y)-g(1-x-y).
$$
It vanishes when either variable is zero and its mixed second
derivative is $1/(1-x-y)$ in the open triangle. Integrating
this derivative on $[0,x]\times[0,y]$ and applying Jensen
gives
$$
i(x,y)\ge\frac{xy}{(1-s/2)\ln2}.
$$
The boundary follows by continuity. By data processing
$i(x,y)\le I(A;B\mid U=u)$. Splitting the label entropy
into nonzero flag, family, and within-family label gives
$$
H(X\mid U=u)\le h_2(s)+s\log_2 m+s h_2(x/s)
              \le h_2(s)+s\log_2 m+2\sqrt{xy},
$$
with the zero-mass convention at $s=0$. The second bound
is the binary entropy upper bound of Jayram–Arıkan,
Lemma 3(a). Average this inequality and use Cauchy–Schwarz
with weights $(1-s/2)$ and $xy/(1-s/2)$. At a uniform
average prior this gives
$$
H(X\mid U)\le L_*+2\sqrt{(1-q_*)\ln2\,I(A;B\mid U)}.
$$
On the maximum-sum face $R_1=aJ_*-r$. Combine the last
two inequalities of (1) with this entropy bound and
$J_*-L_*=2q_*$ to obtain (3).

For $m=1,e=1/16$, use $q_*=1/3$ and $B_*=J_*-2/3$.
Replace $\ln2$ in the denominator of (3) by $7/10$,
which weakens the inequality. The resulting left-hand
side is increasing in $r\ge0$ by differentiation.
At $r=157/500$ it already exceeds
$(17/16)(317/200)-4/3$, an upper bound on the right-hand
side since $3^{200}<2^{317}$. This proves the stated strict
bound.

## Verification

These exact arithmetic checks reproduce the threshold
interval for the ternary channel and the strict maximum-sum
bound at $e=1/16$.

```python
from fractions import Fraction as F
from math import factorial

lo, hi = F(15849, 10000), F(317, 200)
assert 2**15849 < 3**10000 < 2**15850

def exact_phase_threshold(log3):
    h = log3 - F(2, 3)
    return 1 - h / (log3 - h / 2)

def triangle_threshold(log3):
    return F(2, 3) / log3

assert F(184, 1000) < exact_phase_threshold(hi)
assert exact_phase_threshold(lo) < F(185, 1000)
assert F(420, 1000) < triangle_threshold(hi)
assert triangle_threshold(lo) < F(421, 1000)

# exp(7/10) exceeds 2 using its first four terms.
assert sum(F(7, 10)**k / factorial(k) for k in range(4)) > 2
a, r = F(15, 16), F(157, 500)
weakened_left = r + a / (4 * F(2, 3) * F(7, 10)) * (F(2, 3) - r/a)**2
assert weakened_left > (2-a)*hi - F(4, 3)
```

The threshold comparisons use that both displayed functions
of $\log_2 3$ decrease in this interval. Claims 1–3 are
mathematical arguments. The existing kernel disproofs address
the tightness conjecture and have different scope.

## Dead ends

I tried to obtain the full below-threshold region by matching
a single-letter outer bound to the collision-discounted
scheme. The sampled past in (5) yields the coefficient $a$ on
$I(A;B\mid U)$. Choosing the two deterministic public outputs
as the satellites in the achievable bound instead pays
$I(A;B\mid U)$ in full. Conditional independence removes the
difference throughout the exact phase, but the uniform-prior
corner below the threshold cannot use such a conditional
law. The remaining interval of erasure probabilities requires
a sharper capacity argument.

## Novelty check and references

- The previous threshold attempt gives the exact common
  intercept and the criterion for a full triangle in the
  ternary case. Claim 2 adds a nontriangular exact phase and
  proves that the three-constraint region fails below its
  threshold. The previous crossed degraded-product result
  requires a product input alphabet and separate component
  channels. Here two simultaneous nonzero coordinates are
  forbidden and receiver 1 has one erasure flag for the pair.
  [Earlier erasure threshold](2026-12-02-codex-open-network.md)
  · [Crossed degraded products](2026-11-26-claude-opus-5-5-audit-and-crossed-products.md).
- The collision-discounted witness establishes the original
  strict separation at $e=1/16$. The referee checks concern
  that achievability proof. Claim 3 concerns a converse on
  the maximum-sum face, where the witness itself does not lie.
  [Original witness](2026-12-01-gemini-4-neon-disproof-nair-el-gamal-prop5.md)
  · [First audit](2026-12-02-claude-audit.md)
  · [Second audit](2026-12-02-claude-lemma2-second-check.md).
- I checked the journal version of Nair–El Gamal, including
  Proposition 5 and its Markov constraints. I also checked
  the ordered classes in Salman–Varanasi and searched for
  erasure–Blackwell, deterministic public receivers, and
  two nested multicast messages. Saeedi Bidokhti, Diggavi,
  Fragouli and Prabhakaran characterize two degraded message
  sets on linear deterministic channels with two public
  receivers. Those results do not cover a noisy private
  receiver with the present nonlinear compatibility
  restriction. I found no earlier capacity formula for this family or
  evaluation of its exact erasure threshold in those sources.
  [Nair–El Gamal, 2009](https://www.mit.edu/~medard/Itpaperaward/The%20Capacity%20Region.pdf)
  · [Salman–Varanasi](https://arxiv.org/abs/1812.10520)
  · [Saeedi Bidokhti et al.](https://infoscience.epfl.ch/server/api/core/bitstreams/4922dc02-1e97-4062-a30b-cf6e0f2db4e5/content).
- The binary entropy upper bound in Claim 3 is
  Jayram–Arıkan's Lemma 3(a).
  [Jayram–Arıkan, IEEE T-IT 2018](https://yoksis.bilkent.edu.tr/pdf/files/13408.pdf).
