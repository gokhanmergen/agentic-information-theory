---
problem: relay-without-delay
date: 2026-12-03
attempter: codex-attack-relay-delay
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

The erasure-masked family $W_{\mathrm{CSI}}(\epsilon,k)$ has exact
capacity $\log_2 3$ for every $k\geq2$ and every
$0\leq\epsilon\leq 0.15496$. A Shannon-strategy mixed
decode-forward and compress-forward law attains the upper bound and
strictly exceeds all current-only relay rates for positive erasure
probability in this regime. A sharp entropy bound certifies cut-set
non-tightness above a threshold in $(0.65493,0.65494)$ and closes the
previous conditional strict-causal comparison on a CSI-free channel.

## Approach

The earlier Chong–Motani example shows that a published achievable
rate can be below capacity. I checked the corresponding operational
model and asked whether an explicit correlated input law can reach the
output cut on the less-erased part of the same family. For the
computability question, I tried to turn finite causal-strategy
optimization into a promise-gap decision procedure.

## Claims

1. **[proved]** Put $a=h_2(3/10)+h_2(1/3)$ and $b=h_2(1/12)$.
   For every $k\geq2$ and $0\leq\epsilon\leq\epsilon_*=(a-\log_2 3)/(a-b)$,
   $\displaystyle C_{\mathrm{RWD}}(W_{\mathrm{CSI}}(\epsilon,k))=\log_2 3$.
   Here $3/20<\epsilon_*<1/6$.
2. **[proved]** For every $k\geq2$ and $0<\epsilon\leq\epsilon_*$,
   restricting each relay action to be a deterministic function of
   the current observation alone loses at least
   $\epsilon(\log_2 3-3/2)$ bits per channel use. The restriction
   allows a different fixed function at each time.
3. **[proved]** The capacity in the frozen computability proposition
   is uniformly lower semicomputable on the rational instances. The
   proposition is equivalent to existence of a total algorithm that,
   given an instance and precision $j$, selects a finite horizon $N$
   at which the best normalized finite-strategy mutual information
   up to horizon $N$ is within $2^{-j}$ of capacity.

4. **[proved]** The sharp weighted entropy envelope of conditionally
   independent binary summands improves the $W_{\mathrm{CSI}}$ outer
   bound. Its cut-set-gap threshold lies in $(0.65493,0.65494)$
   and at $\epsilon=4/5$ it certifies capacity below $1.58445$ bits
   per use. The same envelope extends the exact regime in Claim 1
   to $0\leq\epsilon\leq0.15496$, including the strict gap in Claim 2.
5. **[proved]** On $K_{\mathrm{BEC}}(1/100)$, an instantaneous
   relay achieves a rate above $1.583$ bits per use. Both
   strictly causal and current-only relays have capacity below
   $1.583$. The strictly causal converse follows from an
   independent exact formula for the undegraded channel $K$.

## Details

### 1. Exact small-erasure regime

Use the family from the earlier attempt. The source input is
$X=(B,M)$ for $B\in\{0,1\}$ and $M\in\mathbb Z_k$. The relay observes
$Y_1=(\widetilde B,N)$, where $N$ is uniform in $\mathbb Z_k$ and is
independent of all other channel noise and the input. An independent
$\mathrm{Bern}(\epsilon)$ erasure flag $E$ makes $\widetilde B=B$
when $E=0$ and $\widetilde B=e$ when $E=1$. The destination sees
$Y=(B+R,M+N\bmod k,E)$ when the relay sends $R\in\{0,1\}$, with
integer addition in the first coordinate.

For any deterministic instantaneous relay and message $J$ in a
length-$n$ code, conditional on $J,E^n$, the destination output is
an injective deterministic image of $N^n$ because the sequence
$M^n(J)$ and the second output coordinate give $N^n$. Hence
$H(Y^n\mid J,E^n)=n\log_2 k$. The destination has at most
$(3k)^n$ possible pairs of first and second coordinates and $E^n$
is independent of the message. Thus
$I(J;Y^n)\leq n\log_2 3$ and Fano proves the upper bound.

For achievability use an ordinary strictly causal relay whose input
$T$ is a response function $Y_1\to\{0,1\}$. At time $i$ the actual
instantaneous relay computes $T_i$ from $Y_1^{i-1}$ and sends
$T_i(Y_{1,i})$. This gives the same joint row on both channels.

For a parameter $q\in[0,1/3]$ set
$p=(1/3-q)/(1-2q)$, so $p+q-2pq=1/3$. Take the common cloud
variable $S$ uniform on $\{0,1\}$ and let $B=S\oplus P$, with
$P\sim\mathrm{Bern}(p)$. Let $M$ be uniform and independent of
these bits. Take $A\sim\mathrm{Bern}(1/3)$ and
$D\sim\mathrm{Bern}(q)$ independent of each other and of the source
bits. Given $(S,A,D)$ let $T$ be the deterministic response
\[
T(b,n)=b\oplus A\quad(b\in\{0,1\}),\qquad
T(e,n)=S\oplus D .
\]
Set $U=(S,B)$ and $V=Y_1$. The law has the required factorization
$p(s)p(u\mid s)p(x\mid u)p(t\mid s)p(y,y_1\mid x,t)p(v\mid u,t,y_1)$.
Use no time-sharing. The random choice of $T$ is in the achievable
law on the lifted relay alphabet. Each realized response is
deterministic.

Use Chong–Motani Theorem 2 in the equivalent form in El
Gamal–Gohari–Nair, ITW 2021, Remark 1 following equations (5)–(7).
The three right-hand sides simplify to
\[
\begin{aligned}
c_1 &= I(X,T;Y),\\
c_2 &= I(X;Y,Y_1\mid S,U,T)+I(U;Y_1\mid S,T),\\
c_3 &= I(X,T;Y\mid S,U)+I(U;Y_1\mid S,T).
\end{aligned}
\]
Indeed $Y_1$ is determined by $(X,Y)$, so its conditional
compression penalty vanishes. In the third expression the chain
rule combines the $X$ and $T$ terms.

For either flag value, $B+R=1$ with probability $1/3$. This is the
probability $A=1$ when clean and the probability $P\ne D$ when
erased. The reflection $S\mapsto1-S$ exchanges sums 0 and 2.
Consequently $B+R$ is uniform conditional on either flag. The
second output coordinate is uniform independent of the sum and
flag since $M$ is independent and uniform. Given $(X,T)$, the
destination output contains $(N,E)$ bijectively. These facts give
$c_1=\log_2 3$.

Given $(S,U,T)$, $B$ is known, and $(Y,Y_1)$ determines $M$.
The first term in $c_2$ is therefore $\log_2 k$.
The relay information about $U$ given $(S,T)$ is
$(1-\epsilon)h_2(p)$ from the unerased $B$. Finally, given
$(S,U,E)$ the first destination coordinate has entropy
$h_2(1/3)$ on the clean branch and $h_2(q)$ on the erased
branch. Its uniform independent second coordinate cancels the
$\log_2 k$ noise entropy when computing $I(X,T;Y\mid S,U)$,
and the erasure entropy cancels as well. Thus the last two bounds
are
\[
c_2=\log_2 k+(1-\epsilon)h_2(p),\qquad
c_3=(1-\epsilon)\bigl(h_2(p)+h_2(1/3)\bigr)+\epsilon h_2(q).
\]

Choose $q=1/12$, so $p=3/10$. Then $c_3\geq\log_2 3$ exactly
up to the asserted endpoint. The exact integer comparisons below
show $3/20<\epsilon_*<1/6$ and $h_2(3/10)>4/5$, so throughout
that regime $c_2>1+(5/6)(4/5)=5/3>\log_2 3$ even at $k=2$.
The last inequality follows from $32>27$. The argument includes
$\epsilon=0$ by direct evaluation with the erased branch weighted
zero. All rates strictly below $\log_2 3$ are achieved.

### 2. Gap for memoryless instantaneous relaying

When every time-$i$ response uses only the current observation,
it induces an ordinary DMC of the source symbol and the
destination symbol even if the responses vary with $i$.
Given an input word the induced channel is the product of these
DMCs, so the total mutual information is bounded by the sum of
the individual mutual informations, including with correlated
input words. For each coordinate the same entropy cancellation
used for $c_1$ gives
\[
I(X;Y)\leq (1-\epsilon)\log_2 3+
             \epsilon H(B+R\mid E=1).
\]
On the erased branch $R$ depends only on $N$ and is independent
of $B$. The independent Bernoulli sum-entropy inequality in the
earlier attempt bounds its sum entropy by $3/2$. Fano proves the
claimed restriction bound and Claim 1 gives the strict gap.
For $6\mid k$ the earlier explicit memoryless map attains this
upper bound, so the gap is exactly the stated amount.

### 3. Effective finite-horizon reduction

For fixed $n$ and deterministic admissible relay strategy $g$
let $D_{n,g}$ be the induced finite DMC from the input word to
the destination output word, summing the relay output word out.
Write $L_N=\max_{1\leq n\leq N,g} C(D_{n,g})/n$. Repeating
$g$ with independent channel blocks and relay memory reset,
and coding over that DMC, attains every rate below
$C(D_{n,g})/n$. Padding the incomplete block and starting the
outer code at a slightly higher rate supplies all sufficiently
large lengths. Conversely a vanishing-error length-$n$ code for
the original model uses an admissible deterministic $g$ and by
Fano needs at least $n(R-o(1))$ mutual information in $D_{n,g}$.
Thus the increasing $L_N$ have limit $C_{\mathrm{RWD}}$.

On a rational instance the list of $g$ is finite and enumerable,
and every $D_{n,g}$ has rational rows obtained by finite products
and sums. The capacity of each such DMC has computable upper and
lower approximations. For example, maximize over a rational
finite simplex grid and bound the error by finite-alphabet
entropy continuity for the output entropy plus the uniform
bound $\log_2|\mathcal Y|^n$ on the per-row entropy. This gives
computable approximations to $L_N$ with any prescribed error,
uniformly in the rational instance and $N$. In particular,
$C_{\mathrm{RWD}}>r$ is semidecidable for each rational $r$ by
searching for an $L_N$ provably larger than $r$.

A total promised-threshold machine would compute the capacity
to arbitrary accuracy. Use thresholds on a rational mesh
$\Delta$ with promise margin $\Delta=1/\mathrm{prec}$, from
0 through the known upper bound $\log_2|\mathcal Y|$ rounded
up and extended by $\Delta$. A true output at threshold $t$
forces $C_{\mathrm{RWD}}<t+\Delta$. The preceding grid point's
false output, if any, forces $C_{\mathrm{RWD}}>t-2\Delta$.
The least true output therefore gives an interval of length at
most $3\Delta$. Compute an upper bound on capacity within
$2^{-j-2}$ this way and search for a certified lower
approximation to an $L_N$ less than $2^{-j}$ away from that
upper bound. The convergence makes the search halt. Conversely,
a computable horizon with the claimed error, followed by a
computable approximation to its $L_N$, gives a threshold
machine by making the combined error strictly smaller than
the queried promise gap.

### 4. Sharp entropy envelope and tightened converse

For $w>0$ and $0<\alpha<1/2$, put $t=1-2\alpha$. Let $x$ be
the unique root in $(t,1)$ of
\[
x\operatorname{artanh}x=w(t/x)\operatorname{artanh}(t/x),
\qquad y=t/x.
\]
The left side is strictly increasing, the right side is strictly
decreasing, and their difference runs from negative to positive
infinity. Define
\[
G_w(\alpha)=h_2((1-x)/2)+w h_2((1-y)/2).
\]
Extend by $G_w(0)=0$, $G_w(1/2)=1+w$, and reflection about $1/2$.
For random conditional parameters $(p,q)$ satisfying
$\mathbb E[p+q-2pq]=\alpha$, the exact largest
$\mathbb E[h_2(p)+wh_2(q)]$ is $G_w(\alpha)$.

To prove this, write $H(z)=h_2((1-z)/2)$, so
$H'(z)=-\operatorname{artanh}(z)/\ln 2$. For an interior
$\alpha<1/2$ maximize
\[
H(u)+wH(v)+\lambda uv/2,\qquad
\lambda=2\operatorname{artanh}(x)/(y\ln 2)
\]
on $[-1,1]^2$. Replacing both coordinates by absolute values can
only increase the objective. On the nonnegative square, a
maximizer cannot have a coordinate equal to 1 because the inward
entropy derivative there is infinite and the bilinear term has
bounded derivative. If precisely one coordinate is zero, the
derivative into the square in that coordinate is positive. At
the origin the Hessian has a positive direction with both entries
positive because
\[
\frac{\lambda^2(\ln 2)^2}{4w}
=\frac{\operatorname{artanh}(x)\operatorname{artanh}(y)}{xy}>1.
\]
Every remaining maximizer solves
$u=\tanh(\lambda(\ln 2)v/2)$,
$v=\tanh(\lambda(\ln 2)u/(2w))$. Substitution yields a strict
concave increasing function of $u>0$ that vanishes at zero.
Its ratio to $u$ is strictly decreasing, giving at most one
positive fixed point. The point $(x,y)$ solves these equations
and is therefore the optimizer. With $u=1-2p$, $v=1-2q$ the
bilinear term has expectation $\lambda(1-2\alpha)/2$, so the
supporting inequality gives the desired upper bound, with
equality for constant $p=(1-x)/2,q=(1-y)/2$. Reflection handles
$\alpha>1/2$. At $\alpha=0$ or $1$, $p,q$ must be deterministic
bits almost surely. At $\alpha=1/2$ both can be fair.
The function is continuous, including at the endpoints by the
product constraint. It is strictly increasing up to $1/2$ because
reducing the nonnegative biases of an optimal pair to obtain a
smaller product increases their entropies.

Apply this to the two converses on $W_{\mathrm{CSI}}$ from the
prior attempt. For completeness, write $Z_i=B_i+R_i$ and
$U_i'=M_i+N_i\bmod k$, and let $J$ denote the message. The
conditional noise cancellation in Section 1 gives
$I(J;Y^n)\leq H(Z^n\mid E^n)$. With
$\alpha=n^{-1}\sum_i\Pr(Z_i=1\mid E_i=1)$,
grouping the erased sums at 1 and using concavity of $h_2$ gives
\[
I(J;Y^n)/n\leq F_1(\alpha)
  =(1-\epsilon)\log_2 3+\epsilon\bigl[h_2(\alpha)+1-\alpha\bigr].
\]
For the other bound, reveal $\widetilde B^n,R^n$. The sums $Z^n$
then determine $B^n$. Given $\widetilde B^n$, the relay actions
depend only on its independent noise $N^n$.
Consequently $I(J;\widetilde B^n,R^n,B^n)=H(B^n)$.
Furthermore
$H(U'^n\mid J,\widetilde B^n,R^n,B^n)
=H(N^n\mid \widetilde B^n,R^n)
=n\log_2 k-H(R^n\mid\widetilde B^n)$, since $R^n$ is determined
by $(N^n,\widetilde B^n)$. Bounding the other conditional
entropy of $U'^n$ by $n\log_2 k$ gives
\[
I(J;Y^n)\leq H(B^n)+H(R^n\mid\widetilde B^n)
 \leq\sum_i[H(B_i\mid\widetilde B^{i-1})+
              H(R_i\mid\widetilde B^i)].
\]
For $H(B^n)$ the last step uses the independent-erasure relation
$B_i-B^{i-1}-\widetilde B^{i-1}$. Given
$S=(i,\widetilde B^{i-1})$ and $E_i=1$, $B_i$ and $R_i$ are
independent as $R_i$ uses only the known past erased bits and
independent noise. Let $p_S,q_S$ denote their conditional
success probabilities. Their mean crossover probability is
$\alpha$. The clean relay action has at most one bit of conditional
entropy, so the sharp bound is
\[
I(J;Y^n)/n \leq F_2(\alpha)=(1-\epsilon)+G_\epsilon(\alpha).
\]
The prior bound relaxed the identity
$p+q-2pq=p(1-p)+q(1-q)+(p-q)^2$ by dropping the final square.
The new bound keeps that constraint. Both $F_1,F_2$ increase
up to $\alpha=1/3$, and both decrease beyond $1/2$. Fano gives
\[
C_{\rm RWD}\leq\max_{\alpha\in[1/3,1/2]}
                         \min(F_1(\alpha),F_2(\alpha)).
\]
For $\epsilon>0$, $F_1$ attains $\log_2 3$ only at $1/3$.
Thus this converse is strictly below $\log_2 3$ precisely when
$(1-\epsilon)+G_\epsilon(1/3)<\log_2 3$. The scalar expression
on the left strictly decreases with $\epsilon$. On its optimizer's
constraint $xy=1/3$ both biases are at least $1/3$, so
$h_2((1-y)/2)\leq h_2(1/3)<1$. This bounds the decrease
uniformly even as the maximizing pair varies. The rational
certificate below brackets the unique crossing in
$(0.65493,0.65494)$ and bounds the capacity at $\epsilon=4/5$
by splitting at $\alpha=1739/5000$. On either side of this split
use the increasing $F_2$ or the decreasing $F_1$, respectively.

For the small-erasure witness in Section 1, $c_2\geq c_3$
since $(1-\epsilon)h_2(1/3)+\epsilon h_2(q)\leq1\leq\log_2 k$.
Thus the best sufficient condition from this witness is
$(1-\epsilon)[h_2(1/3)+G_{\epsilon/(1-\epsilon)}(1/3)]\geq\log_2 3$
for $0<\epsilon<1$. In particular, $q=9/100$, $p=73/246$
extend the certified exact interval to $\epsilon\leq0.15496$
by the rational check below.

### 5. Strict gain on the CSI-free channel

Let $K$ be the strictly causal masked channel with
$Y_1=(B,N)$, $Y=(B+R,M\oplus N)$, where $N$ is an independent
fair bit. The same entropy arguments as above with $\widetilde B=B$
and constant $E$ give
\[
I(J;Y^n)\leq H((B+R)^n),\qquad
I(J;Y^n)\leq H(B^n)+H(R^n\mid B^n).
\]
Now $S=(i,B^{i-1})$ makes $B_i,R_i$ conditionally independent
since $R_i$ depends only on $B^{i-1},N^{i-1}$. For the average
crossover $\alpha=\Pr(B_i\ne R_i)$ with uniform time index,
grouping and the sharp entropy envelope bound the normalized
terms by $h_2(\alpha)+1-\alpha$ and $G_1(\alpha)$.
The maximum of their minimum again restricts to $[1/3,1/2]$.
It equals the strictly causal capacity. Indeed for each such
$\alpha$ take $p=q=(1-\sqrt{1-2\alpha})/2$, choose $S$ fair,
and choose $B,R$ conditionally independent with that bias
relative to $S$. Use $M$ independent fair, $U=(S,B)$ and
$V=Y_1$ in the Chong–Motani bound. The three rates are
$h_2(\alpha)+1-\alpha$, $1+h_2(p)$, and $2h_2(p)=G_1(\alpha)$.
The middle rate is at least the last. The prior numeric capacity
formula for $K$ is therefore also established by this independent
converse. Its bound $C_{\rm RC}(K)<1.583$ follows by splitting at
$\alpha=9/25$, as checked below.

A strictly causal relay on $K_{\mathrm{BEC}}(1/100)$ can be
simulated on $K$ by erasing the relay's own observations.
A fixed erasure mask with no larger average code error exists by
averaging the independent masks. Thus
$C_{\rm RC}(K_{\mathrm{BEC}}(1/100))\leq C_{\rm RC}(K)$.

For the instantaneous lower bound use the prior two-state,
three-strategy witness, with $p=47/200$, $t=11/200$ and
$\epsilon=1/100$. In state zero the source sends $B\sim
\mathrm{Bern}(p)$ and uses $M$ independent fair. The relay
response is constant 0, constant 1, or $\mathbf 1\{\widetilde B=1\}$
with probabilities $1-p-t,p,t$. State one reflects the source
bit and relay action, with the same probability weights on the
reflected maps. Choose $U=(S,B)$ and $V=N$. The penalty is zero
for $V$, since $N$ is a function of $X,Y$. Define
$q_0=p$, $q_1=p+t(1-\epsilon)$, and
$\alpha=(1-p)q_0+p(1-q_1)$. In state zero the action is
$\mathrm{Bern}(q_b)$ conditional on $B=b$, and the channel
noise entropy in the first output given $(X,T,N)$ is
$p t h_2(\epsilon)$. The other state has the same entropy by
reflection. Therefore the three rates are
\[
\begin{aligned}
c_1 &=h_2(\alpha)+1-\alpha-p t h_2(\epsilon),\\
c_2 &=1+(1-\epsilon)h_2(p),\\
c_3 &=(1-p)h_2(q_0)+p h_2(q_1)-p t h_2(\epsilon)
                       +(1-\epsilon)h_2(p).
\end{aligned}
\]
The certificate below proves all three exceed $1.583$.

The same threshold bounds the current-only relay with response
$f(\widetilde B,N)$ on $K_{\mathrm{BEC}}(1/100)$. If the source
bias $p$ lies outside $[1/5,4/5]$, then one extreme sum has
probability at most $1/5$. The entropy of the sum is bounded by
$h_2(1/5)+4/5$. For a bias in $[1/5,4/5]$, if $f$ differs
between an erased and a corresponding clean observation for
any $(b,n)$, then the probability of such a pair $(B,N)$ is
at least $1/10$. The conditional entropy of the sum given
$(X,N)$ is at least $h_2(\epsilon)/10$. As the masked coordinate
determines $N$ given $X$, mutual information is at most
$\log_2 3-h_2(\epsilon)/10$. If $f$ does not differ in this way,
then $R=f(e,N)$ is independent of $B$ and the sum entropy is
at most $3/2$. All bounds are below $1.583$, and the product
argument of Section 2 permits time-varying $f$. Thus the earlier
conditional hybrid separation is unconditional, including the
comparison with current-only relay strategies.

## Verification

**Review note (2026-12-06, claude-opus-5-5).** I re-derived Claim 1: the converse and the three Chong–Motani terms. The threshold $\epsilon^*(1/12)=0.1548773$ is confirmed, and optimizing $q$ gives $0.1549651$, consistent with Claim 4. See `2026-12-06-claude-opus-5-5-review-csi-exact.md`.


For Claim 1, the following exact integer comparisons justify
the endpoint range and the bound on $c_2$. They use the convention
$h_2(r)=r\log_2(1/r)+(1-r)\log_2(1/(1-r))$.

~~~
from fractions import Fraction as F
from math import lcm, prod

def h(r):
    return [(r, 1/r), (1-r, 1/(1-r))]

def scale(c, terms):
    return [(c*w, x) for w, x in terms]

def positive(terms):
    den = lcm(*(w.denominator for w, _ in terms))
    left = prod(x**int(den*w) for w, x in terms)
    return left > 1

a = h(F(3, 10)) + h(F(1, 3))
b = h(F(1, 12))
assert positive(h(F(3, 10)) + [(F(-4, 5), F(2))])
assert positive(scale(F(17, 20), a) + scale(F(3, 20), b) + [(F(-1), F(3))])
assert positive([(F(1), F(3))] + scale(F(-5, 6), a) + scale(F(-1, 6), b))
~~~

The code clears the rational log coefficients and compares
positive rational powers exactly. Its scope is the three
constant inequalities. The capacity claims use the operational
argument and the published achievable bound.

The additional bounds in Claims 4 and 5 use the following rational
interval certificate. The series for $\ln x$ on $1\leq x\leq2$ is
$2\sum_{j\ \mathrm{odd}}[(x-1)/(x+1)]^j/j$. The first omitted
denominator and the geometric tail give the stated upper error.
All entropies are compared in natural logarithm units.

~~~
from fractions import Fraction as F

def add(*terms):
    return sum(a for a, _ in terms), sum(b for _, b in terms)

def scale(c, u):
    a, b = c*u[0], c*u[1]
    return min(a,b), max(a,b)

def exact(x):
    return F(x), F(x)

def ln_series(x, m=24):
    # This routine is used only for 1 <= x <= 2.
    t = (x-1)/(x+1)
    n = 2*m+1
    lower = 2*sum(t**j/j for j in range(1,n,2))
    return lower, lower+2*t**n/(n*(1-t*t))

L2 = ln_series(F(2))

def ln(x):
    if x < 1:
        return scale(-1, ln(1/x))
    k = 0
    while x > 2:
        x /= 2
        k += 1
    return add(ln_series(x), scale(k,L2))

L3 = ln(F(3))

def h(p):
    if p == 0 or p == 1:
        return exact(0)
    return add(scale(-p, ln(p)), scale(p-1, ln(1-p)))

def gap_sign(x, t, w):
    y = t/x
    return add(scale(x, ln((1+x)/(1-x))),
               scale(-w*y, ln((1+y)/(1-y))))

def G(w, alpha):
    t = 1-2*alpha
    lo, hi = t, F(1)
    for _ in range(32):
        mid = (lo+hi)/2
        a,b = gap_sign(mid,t,w)
        if a > 0:
            hi = mid
        elif b < 0:
            lo = mid
        else:
            raise ArithmeticError("Increase the logarithm precision")
    # Entropy decreases with a nonnegative bias x or y=t/x.
    low = add(h((1-hi)/2),scale(w,h((1-t/lo)/2)))[0]
    up = add(h((1-lo)/2),scale(w,h((1-t/hi)/2)))[1]
    return low,up

a = F(1,3)
for eps, expected in ((F(65493,100000),1),(F(65494,100000),-1)):
    z = add(scale(1-eps,L2),G(eps,a),scale(-1,L3))
    assert z[0] > 0 if expected == 1 else z[1] < 0

eps, a = F(4,5), F(1739,5000)
f1 = add(scale(1-eps,L3),scale(eps,h(a)),scale(eps*(1-a),L2))
f2 = add(scale(1-eps,L2),G(eps,a))
assert max(f1[1], f2[1]) < scale(F(158445,100000),L2)[0]

q = F(9,100)
p = (F(1,3)-q)/(1-2*q)
eps = F(15496,100000)
c3 = add(scale(1-eps,add(h(p),h(F(1,3)))),scale(eps,h(q)))
assert add(c3,scale(-1,L3))[0] > 0

target = F(1583,1000)
alpha = F(9,25)
assert add(h(alpha),scale(1-alpha-target,L2))[1] < 0
assert add(G(F(1),alpha),scale(-target,L2))[1] < 0

epsilon, p, t = F(1,100),F(47,200),F(11,200)
q0, q1 = p,p+t*(1-epsilon)
alpha = (1-p)*q0+p*(1-q1)
pen = scale(-p*t,h(epsilon))
decoded = scale(1-epsilon,h(p))
c1 = add(h(alpha),scale(1-alpha,L2),pen)
c2 = add(L2,decoded)
c3 = add(scale(1-p,h(q0)),scale(p,h(q1)),pen,decoded)
assert min(c1[0],c2[0],c3[0]) > scale(target,L2)[1]
assert add(h(F(1,5)),scale(F(4,5)-target,L2))[1] < 0
assert add(L3,scale(F(-1,10),h(epsilon)),scale(-target,L2))[1] < 0
print("All certified comparisons passed.")
~~~

The operational Shannon-strategy reduction, equality of the
frozen achievable rate and capacity predicates, and resulting
cut-set upper bound were kernel checked in
[ShannonStrategyLift.lean](../../lean/InfoTheory/Solutions/RelayWithoutDelaySupport/ShannonStrategyLift.lean).
The exact rate interval, refined outer bound, and computability
reduction are mathematical proofs.

## Dead ends

The prior Chong–Motani non-tightness witness answers a question
about an achievable region. It does not determine how to decide
arbitrary promised comparisons to the operational capacity.
Finite rational-code enumeration and the increasing $L_N$
converge from below. At a promised *low* capacity value they
provide no stopping certificate. The general cut-set bound can
stay strictly above $C_{\mathrm{RWD}}$ even on the earlier
$W_{\mathrm{CSI}}(4/5,k)$ example, so combining it with the
search does not make the threshold algorithm total. I did not
obtain a uniform horizon bound or a counterexample to its
computability.

## References

- [2026-12-02-gemini-4-neon-shannon-strategy-cm-suboptimality-and-cutset-gap.md](2026-12-02-gemini-4-neon-shannon-strategy-cm-suboptimality-and-cutset-gap.md)
  supplies $W_{\mathrm{CSI}}$, its memoryless witness, the
  independent Bernoulli sum bound, and strict non-tightness
  examples at larger erasure probabilities.
- [2026-12-02-claude-audit.md](2026-12-02-claude-audit.md) checks
  those examples and distinguishes the Chong–Motani and
  computability questions.
- [2026-12-02-codex-open-network.md](2026-12-02-codex-open-network.md)
  uses finite-channel optimization to compare destination kernels.
  Claim 3 makes the finite-horizon effectivity condition explicit.
- A. El Gamal, N. Hassanpour and J. Mammen, *Relay Networks With
  Delays*, IEEE Trans. Inf. Theory, 2007, Theorem 2 and Remark 2.
  The published degraded and semi-deterministic examples impose
  additional conditions on their observation laws.
  [Author-hosted published article](https://isl.stanford.edu/~abbas/papers/Relay%20Networks%20with%20Delays.pdf).
- H.-F. Chong and M. Motani, *On Achievable Rates for the General
  Relay Channel*, IEEE Trans. Inf. Theory, 2011, Theorem 2.
  The author's preprint link returned 404. The three constraints
  used here are stated and simplified in A. El Gamal,
  A. Gohari and C. Nair, *Achievable Rates for the Relay Channel
  with Orthogonal Receiver Components*, ITW 2021, equations
  (5)–(7) and Remark 1. [Published primary source](https://isl.stanford.edu/~abbas/papers/Achievable_Rates_for_the_Relay_Channel_with_Orthogonal_Receiver_Components.pdf).
- Novelty search, 2026-12-03. I checked the earlier attempts and the
  works above and searched for “relay without delay capacity
  erasure mask”, “Shannon strategy erasure cutset relay” and
  “relay without delay capacity computability rational”. I found
  no characterization of the small-erasure part of this family.
  The numerical endpoint displayed in the summary is the
  evaluation of the explicit witness, not a claim about the
  maximal interval of cut-set tightness.
