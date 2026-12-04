---
problem: more-capable-bc-three-receivers
date: 2026-12-03
attempter: codex-wave-more-capable
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

A nonzero fraction of receiver 1's rate can be transferred to
receiver 2 in a two-receiver outer bound. This gives exact
weighted capacities inside the cone left open by the previous
weight reduction, including for a channel on which neither
adjacent comparison is less noisy. An explicit penalty gives
a computable upper bound outside the new exact cone.

## Approach

The residual mutual information at receiver 3 in the sum-rate
converse can pay for part of receiver 1's rate. To quantify
the payment for arbitrary correlated block inputs, compare
receiver 3 with receiver 1 followed by an independent erasure
at each coordinate. Entropy submodularity relates that
comparison to the original receiver 1.

## Claims

1. **[proved]** For any three-receiver more-capable chain, define
   $\Delta_j(t)=\max_p[tI_p(X;Y_1)-I_p(X;Y_j)]$ for $0\le t\le1$
   and $j=2,3$. Put $d=\Delta_3(t)$. If $Y_2$ is less noisy than
   $Y_3$, one can put $d=\Delta_2(t)$ instead. Every achievable
   triple satisfies
   $$
   \bigl([tR_1+R_2-d]_+,R_3\bigr)\in \mathcal C(Y_2,Y_3).
   \tag{1}
   $$
   For $0<\alpha_1\le\alpha_2$, put $t=\alpha_1/\alpha_2$.
   The weighted capacity lies in the computable interval
   $$
   h_{23}(\alpha_2,\alpha_3)
   \ \le\ C_\alpha(W)\ \le\ h_{23}(\alpha_2,\alpha_3)+\alpha_2 d,
   \tag{2}
   $$
   where $h_{23}$ is the two-receiver support function. Both
   endpoints are computable for rational channels and weights.
   In particular $d=0$ gives an exact capacity on a new cone.
2. **[proved]** For any finite channels $A,B$ on the same input
   alphabet, a positive constant $c$ satisfying
   $I_p(X;B)\ge c I_p(X;A)$ for every prior exists exactly when
   both of the following tests pass for every ordered input
   pair $(x,x')$:
   - $B_x=B_{x'}$ implies $A_x=A_{x'}$.
   - $\operatorname{supp} B_{x'}\subseteq\operatorname{supp}B_x$
     implies $\operatorname{supp} A_{x'}\subseteq\operatorname{supp}A_x$.

   An explicit positive rational constant can be extracted from
   rational channel tables whenever the tests pass. For rational
   channels, the largest allowed scaling in $[0,1]$ is computable
   and a rational comparison with it is decidable.
3. **[proved]** Take receivers $(Y_1,Y_2,Y_3)$ to be
   $\mathrm{BSC}(1/1000)$ retained with probability $11/25$,
   $\mathrm{BSC}(3/100)$ retained with probability $13/25$, and
   $\mathrm{BSC}(3/20)$, respectively. The erasure symbols are
   distinguished from the binary outputs. This is a more-capable
   chain with neither adjacent link less noisy. At weights
   $(3,8,9)$ its exact support is $h_{23}(8,9)$, and this value
   strictly exceeds each weighted single-receiver capacity.
   In particular an optimizing two-receiver point uses both
   receivers.

## Details

### 1. Independent erasure and rate transfer

Let $D\to X^n\to(A^n,B^n)$, with memoryless finite channels at
each coordinate. Suppose $tI_p(X;A)-I_p(X;B)\le d_0$ for every
single-letter prior. Independently retain each output of $A$ with
probability $t$ and disambiguate the erasure. Denote the single-letter
channel by $A_t$. Then $I_p(X;A_t)=tI_p(X;A)$. Replacing one
coordinate at a time in the mixed output vector gives
$$
 I(X^n;A_t^n\mid D)-I(X^n;B^n\mid D)\le nd_0.
$$
Indeed each replacement is a difference of the two one-letter
mutual informations conditioned on $D$ and the outputs on the
other coordinates of that mixed vector. The relevant conditional
input is $X_i$ by memorylessness. Apply the one-letter assumption
and sum the differences.

If $S$ is the random set of retained coordinates, then
$I(X^n;A_t^n\mid D)=\mathbb E_S I(X^n;A_S\mid D)$.
Expanding each $H(A_S\mid D)$ in coordinate order and replacing
its past by the entire past gives
$\mathbb E_S H(A_S\mid D)\ge tH(A^n\mid D)$. The conditional
output entropy given $(X^n,D)$ is additive, so its expectation
is exactly $tH(A^n\mid X^n,D)$. Consequently
$$
 tI(X^n;A^n\mid D)\le I(X^n;B^n\mid D)+nd_0.
\tag{3}
$$
There is no independent-input assumption. The converse for this
comparison follows by taking $n=1$, so the largest valid scaling
on all blocklengths is the one-letter scaling.

Consider a deterministic broadcast code with independent messages
and vanishing average joint error. All the following inequalities
suppress Fano terms of $o(n)$ for a fixed achievable triple.
Write $r=tR_1+R_2$. By (3) with $D=(M_2,M_3)$,
$$
\begin{aligned}
nr &\le tI(X^n;Y_1^n\mid M_2,M_3)+I(M_2;Y_2^n\mid M_3)\\
&\le I(X^n;Y_2^n\mid M_3)+n\Delta_2(t).
\end{aligned}
\tag{4}
$$
For the total, condition receiver 3 on $M_2$ and put its
conditional information into a difference:
$$
\begin{aligned}
 n(r+R_3) &\le tI(X^n;Y_1^n\mid M_2,M_3)+I(M_2;Y_2^n)
      +I(M_3;Y_3^n\mid M_2)\\
 &= I(M_2;Y_2^n)+I(X^n;Y_3^n\mid M_2)\\
 &\quad +tI(X^n;Y_1^n\mid M_2,M_3)-I(X^n;Y_3^n\mid M_2,M_3)\\
 &\le I(X^n;Y_2^n)+n\Delta_3(t).
\end{aligned}
\tag{5}
$$
The final step uses (3) for $(Y_1,Y_3)$ and the conditional
tensorization of the ordinary more-capable comparison
$Y_2\succeq_{\rm mc}Y_3$. If $Y_2\succeq_{\rm ln}Y_3$,
instead replace $I(M_3;Y_3^n\mid M_2)$ in the first line by
$I(M_3;Y_2^n\mid M_2)$ using less-noisy tensorization. Then
applying (3) for $(Y_1,Y_2)$ and the chain rule yields (5) with
$\Delta_2(t)$.

The weak-rate inequality is $nR_3\le I(M_3;Y_3^n)+o(n)$.
Use $U_i=(M_3,Y_3^{i-1},Y_{2,i+1}^n)$, the forward chain rule
for $I(M_3;Y_3^n)$, and the backward chain rule for
$I(X^n;Y_2^n\mid M_3)$. The first expansion is bounded by
$\sum_i I(U_i;Y_{3,i})$ minus the sum of
$I(Y_{2,i+1}^n;Y_{3,i}\mid M_3,Y_3^{i-1})$.
The second equals $\sum_i I(X_i;Y_{2,i}\mid U_i)$ plus the sum of
$I(Y_3^{i-1};Y_{2,i}\mid M_3,Y_{2,i+1}^n)$. These two sums
cancel by the conditional Csiszár identity. Apply this to (4)
and the weak-rate inequality together, and use (5) separately.
The usual uniform time index gives a common $(U,X)$. In the
limit the resulting constraints are
$$
R_3\le I(U;Y_3),\qquad
r+R_3\le I(U;Y_3)+I(X;Y_2\mid U)+\Delta_2(t),\qquad
r+R_3\le I(X;Y_2)+d.
\tag{6}
$$
For compactness one can preserve the input prior and the two
conditional output entropies with at most $|\mathcal X|+2$
values of $U$ by Carathéodory. The entropy expressions are
continuous, so the argument also includes the operational
closure.

Since $d\ge\Delta_2(t)$, if $r\ge d$ subtract $d$ from
the combined strong rate. For fixed $(U,X)$ write
$A_0=I(U;Y_3)$, $B_0=I(X;Y_2\mid U)$, $C_0=I(X;Y_2)$,
and $L=\min(A_0+B_0,C_0)$. More capable implies $A_0\le C_0$,
so $A_0\le L$. The pentagon
$u,v\ge0$, $v\le A_0$, $u+v\le L$ belongs to the
two-receiver capacity region. Its vertices $(0,A_0)$ and
$(L-A_0,A_0)$ meet El Gamal's superposition constraints
$u\le B_0$, $v\le A_0$, $u+v\le C_0$. The vertex $(L,0)$ is
achievable using the input law with the weak rate zero.
The origin and time-sharing complete the pentagon.
If $r<d$, then $[r-d]_+=0$ and $R_3$ is achievable
point-to-point. This proves (1). To see (2), observe that
$r\le [r-d]_++d$ and embed every two-receiver code by setting
$R_1=0$.

For rational data, the penalty is computable by a finite input
simplex grid with the entropy continuity modulus. The
two-receiver support is computable by El Gamal's formula
and the same grid argument with bounded auxiliary alphabet.
For an exact cone test, the face-stationarity comparison in
`2026-12-02-codex-open-network.md` decides
$I_p(X;Y_j)-tI_p(X;Y_1)\ge0$ for every $p$, including ties.
If using the stronger less-noisy hypothesis, it too is
decidable for rational channels. It is equivalent to concavity
of $p\mapsto I_p(X;Y_2)-I_p(X;Y_3)$ by the chain rule.
On the simplex interior, remove identically zero output
columns and check that the Hessian is nonpositive in every
tangent direction. The Hessian, multiplied by $\ln2$, is
rational in $p$ with positive denominators. Clearing the
denominators reduces this check to real quantifier elimination.
Continuity extends the resulting concavity to the boundary.

### 2. Exactly when the multiplicative comparison is positive

Necessity of the row equality test follows by a prior positive
on exactly $x,x'$. For the support test, take the prior that
puts mass $1-u$ on $x$ and $u$ on $x'$. For either channel $K$,
the entropy difference as $u\downarrow0$ is
$$I_p(X;K)=K_{x'}(\mathcal Y_K\setminus\operatorname{supp}K_x)\,u\log_2(1/u)+O(u).$$
Entropy
terms supported on $\operatorname{supp}K_x$ are smooth near
$u=0$. The other terms contribute exactly the displayed
leading term and a linear remainder. If the support test fails,
the quotient $I_p(X;B)/I_p(X;A)$ tends to zero.

For sufficiency, the case of constant $A$ is immediate. Otherwise
$B$ is nonconstant by the row test. Let $m$ be the input alphabet
size, $a_*$ and $b_*$ the smallest positive entries of $A$ and $B$,
and $\delta>0$ the minimum $\ell^1$ distance between distinct rows
of $B$. Choose a most probable input $x_0$, so $p_{x_0}\ge1/m$.
Let $S=\{x:B_x=B_{x_0}\}$, $\epsilon=p(S^c)$, and
$$
e_K=\sum_{x:\,\operatorname{supp}K_x\nsubseteq
                   \operatorname{supp}K_{x_0}}p_x .
$$
We have $e_A\le e_B\le\epsilon$ by the support and row tests.
Put $g(v)=v\log_2(e/v)$ with $g(0)=0$. This function is
increasing on $[0,1]$.

The output mixture of $A$ is at least $a_*/m$ on the support
of $A_{x_0}$. On that support, the function $-z\log_2 z$ is
Lipschitz with constant at most $m/a_*+2$. The mixture differs
from the base row by at most $2\epsilon$ in $\ell^1$ since all
rows in $S$ are identical for $A$. The mass $v$ outside the
base support is at most $e_A$, so its entropy contribution is
at most $v\log_2(|\mathcal Y_A|/v)\le
g(e_A)+\epsilon\log_2|\mathcal Y_A|$. Finally the averaged row
entropy differs from the entropy of the base row by at most
$\epsilon\log_2|\mathcal Y_A|$. Therefore
$$
I_p(X;A)\le C_A\epsilon+g(e_A),
\qquad C_A=2(m/a_*+2)+2|\mathcal Y_A|.
\tag{7}
$$

Let $q_B$ be the output mixture. The triangle inequality gives
$\delta^2\epsilon\le
2\sum_{x\in S^c} p_x\|B_x-q_B\|_1^2+
2\epsilon\|B_{x_0}-q_B\|_1^2$.
Multiply by $p_{x_0}/2$ and bound the result by the
full average squared distance. Pinsker's inequality in
bits now yields $I_p(X;B)\ge c_B\epsilon$ with
$c_B=\delta^2/(4m)$. Also consider the binary event that the
output lies outside the support of $B_{x_0}$. Its probability
$v_B$ lies between $b_* e_B$ and $e_B$, and its conditional entropy
given $X$ is at most $e_B$. Data processing gives
$$
I_p(X;B)\ge v_B\log_2(1/v_B)-e_B
  \ge b_*e_B\log_2(1/e_B)-e_B.
$$
Together these bounds and $g(e_A)\le g(e_B)$ give
$$
I_p(X;A)
\le \left[\frac1{b_*}+\frac{C_A+2+1/b_*}{c_B}\right] I_p(X;B).
$$
This proves the criterion including an explicit positive
scaling. For rational matrices the reciprocal of the bracket,
capped at one, is rational. The feasible scalings in $[0,1]$
form a closed interval starting at zero. The exact rational
comparison described above yields bisection of its endpoint.

### 3. A channel on which both adjacent less-noisy comparisons fail

For a binary symmetric channel let $s=1-2p$ and $u$ be the
absolute bias of the input. Its input-output mutual information is
$$J_s(u)=H_2((1-su)/2)-H_2((1-s)/2)
    =\frac{1}{\ln2}\int_u^1 s\operatorname{atanh}(sv)\,dv.$$
If $0<s_b<s_a<1$, the quotient
$s_b\operatorname{atanh}(s_b v)/(s_a\operatorname{atanh}(s_a v))$
decreases with $v$. For $0<v<1$, use the power series of
$\operatorname{atanh}$ and divide numerator and denominator
by the same leading power of $v$. The quotient is a weighted
mean of the decreasing sequence $(s_b/s_a)^{2k+2}$. Increasing
$v$ shifts its weights toward larger $k$, since the ratio of the
new to the old unnormalized weights is increasing in $k$.
Consequently $J_{s_b}(u)/J_{s_a}(u)$, the tail average of that
quotient with weight $s_a\operatorname{atanh}(s_a v)$, decreases
with $u$. It has its maximum at the uniform prior and its
infimum at the pure-prior limit $u\uparrow1$. Independent
retention with probability $a$ multiplies $J_s$ by $a$.

Set $(a_1,a_2,a_3)=(11/25,13/25,1)$ and
$(p_1,p_2,p_3)=(1/1000,3/100,3/20)$ as in the claim. Their capacities
satisfy $C_1>C_2>C_3$ by the entropy comparisons below.
The quotient property thus proves the more-capable chain.
Their curvature coefficients at the uniform prior satisfy
$a_1s_1^2<a_2s_2^2<a_3s_3^2$ by rational arithmetic.
Consequently each adjacent mutual-information difference is
strictly convex in a neighborhood of the uniform prior, so
each adjacent less-noisy comparison fails.

The exact positive scaling for the $(Y_1,Y_3)$ comparison is
$$
\inf_{u<1}\frac{a_3J_{s_3}(u)}{a_1J_{s_1}(u)}
=\frac{(7/10)\ln(17/3)}{(11/25)(499/500)\ln 999}
>\frac38.
$$
Here $(17/3)^2>2^5$ and $999<2^{10}$ give the strict
rational comparison. This proves $d=0$ at weights $(3,8,9)$.
For the two-receiver support, $9C_3>8C_2$ follows from
$H_2(3/20)<0.62$ and $H_2(3/100)>0.18$. For a uniform cloud
center and conditional input crossover $q\downarrow0$,
El Gamal's region achieves
$(a_2 I_q(X;\mathrm{BSC}(p_2)), C_3-I_q(X;\mathrm{BSC}(p_3)))$.
The sum-rate constraint has strict slack at $q=0$ since
$C_2>C_3$ and persists for small positive $q$. The ratio
of the subtracted to added information has limit
$$
\frac{(7/10)\ln(17/3)}{(13/25)(47/50)\ln(97/3)}
<\frac89.
$$
Use $17/3<2^3$ and $97/3>2^5$ for the last inequality.
Hence the weighted value strictly exceeds $9C_3$.
It also exceeds $3C_1$, since $C_1\le 11/25$ and
$C_3>0.38$. The optimum is attained by compactness.

## Verification

The logarithmic comparisons for the example can be reproduced
with exact integers. For $0<m<k$, the sign of $H_2(m/k)-a/b$
is the sign of $k^{kb}-2^{ka}(m^m(k-m)^{k-m})^b$.

```python
from fractions import Fraction as F

def entropy_sign(m, k, a, b):
    lhs = k ** (k * b)
    rhs = 2 ** (k * a) * (m ** m * (k - m) ** (k - m)) ** b
    return (lhs > rhs) - (lhs < rhs)

assert entropy_sign(1, 1000, 2, 100) < 0
assert entropy_sign(3, 100, 18, 100) > 0
assert entropy_sign(3, 100, 20, 100) < 0
assert entropy_sign(3, 20, 60, 100) > 0
assert entropy_sign(3, 20, 62, 100) < 0
retention = [F(11, 25), F(13, 25), F(1)]
bias = [F(499, 500), F(47, 50), F(7, 10)]
curvature = [a * s**2 for a, s in zip(retention, bias)]
assert curvature[0] < curvature[1] < curvature[2]
assert F(11, 25) * F(98, 100) > F(13, 25) * F(82, 100)
assert F(13, 25) * F(80, 100) > F(40, 100)
assert F(9) * F(38, 100) > F(8) * F(13, 25) * F(82, 100)
assert F(9) * F(38, 100) > F(3) * F(11, 25)
assert F(17, 3)**2 > 2**5 and 999 < 2**10
assert F(7, 10) * F(5, 2) > F(3, 8) * retention[0] * bias[0] * 10
assert F(17, 3) < 2**3 and F(97, 3) > 2**5
assert bias[2] * 3 < F(8, 9) * retention[1] * bias[1] * 5
```

The frozen Lean statement asks for one halting weighted-capacity
decision procedure on the entire promised class. This attempt
certifies an exact subset of those weights and channels
mathematically. It has no Lean proof.

## Dead ends

I first tried to construct the full decision procedure by running
finite-block coding inner bounds against a separable upper bound.
At fixed $n$, choose independent finite $U_j$ and a mapping
$X^n=f(U_1,U_2,U_3)$. Independent random codes over uses of the
$n$-symbol channel give rates $I(U_j;Y_j^n)/n$ with each receiver
treating the other inputs as noise. Conversely, the three code
messages and Fano's inequality give the matching supremum over
all such finite laws and $n$. Enumerating finite alphabets, maps,
and rational input laws gives computable lower approximations.
The available three-receiver converses do not give an effective
convergence modulus for those approximations. The recent auxiliary-receiver result of
Gohari, Liu and Nair is for sums of two-receiver broadcast
channels, so its matching Marton bound does not supply that
modulus here.

I also tried to fund the entire strong-rate transfer in (5)
using only $\Delta_2(t)$ under the more-capable promise.
This would require comparing
$I(M_3;Y_3^n\mid M_2)$ with $I(M_3;Y_2^n\mid M_2)$.
More capable compares the information about the channel input,
which leaves this auxiliary-message comparison unsupported.
The residual at receiver 3 is what proves (5) without a
less-noisy assumption. This leaves the high-weight part of the
earlier open cone unresolved.

## Novelty check and references

- The prior weight-cone reduction merges a lower receiver into
  receiver 1. Its erasure-family calculation also derives a
  weighted outer constraint in a specific BEC/BEC/BSC family.
  The rate transfer here goes from receiver 1 to receiver 2,
  yields membership in the actual two-receiver capacity
  region, and applies to arbitrary alphabets subject to the
  explicit scaling comparison. The positive-scaling support
  test handles coincident rows and singular supports.
  [Prior weight cones and erasure bounds](2026-12-02-gemini-4-neon-sandwiched-capacity-and-weight-cones.md)
  · [Prior rational comparison algorithm](2026-12-02-codex-open-network.md).
- Nair and Xia's Section III proves the strict suboptimality of
  natural-order superposition and solves its original
  BEC/BEC/BSC example with help from physical degradation of
  receiver 2 from receiver 1. Their modified example defeats
  both fixed orderings. The example above has neither adjacent
  less-noisy ordering, so it has neither adjacent degradation.
  [Nair–Xia, ISIT 2012, Sections III.A–C](https://chandra.ie.cuhk.edu.hk/pub/papers/BC/3rec-mc.pdf).
- The more-capable two-receiver capacity formula used for the
  pair is El Gamal's. Nair and Wang's result assumes a
  less-noisy chain.
  [El Gamal, IEEE T-IT 1979](https://www.seas.ucla.edu/csl/files/temp/GeneralDBC.pdf)
  · [Nair–Wang, IEEE T-IT 2011](https://chandra.ie.cuhk.edu.hk/pub/papers/BC/IT-lessnoisy.pdf).
- Kougang-Yombi and Hązła prove additive-defect tensorization
  for unscaled comparisons. The erasure step above gives the
  required multiplicative comparison, and the Fano residual
  turns it into exact support hyperplanes. I searched for
  scaled more-capable comparisons, support conditions for
  mutual-information ratios, and more-capable weighted capacity
  cones. I did not find the merging inequality (1) or the
  two-condition positivity criterion in the sources checked.
  [Kougang-Yombi–Hązła, Section 2](https://arxiv.org/abs/2401.14214)
  · [Gohari–Liu–Nair, 2026 author version](https://arxiv.org/abs/2606.12839).
