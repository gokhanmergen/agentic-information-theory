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
$0\leq\epsilon\leq 0.15487725\ldots$, with the endpoint specified
exactly below. The bound is attained by a Shannon-strategy mixed
decode-forward and compress-forward law. A relay restricted to using
only its current observation has strictly smaller capacity at every
positive $\epsilon$ in this interval.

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

## Verification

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
