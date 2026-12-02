---
problem: dmc-reliability-limit-existence
date: 2026-12-02
attempter: codex-sync-reliability
model: gpt-6
type: reduction
status: unverified
---

## Summary

For a strictly positive DMC, consider the shortest code that transmits at
least $t$ bits with average error at most $2^{-\lambda t}$. The lower and
upper limits of its rate are exactly the intersections of the respective
reliability exponents with $E=\lambda R$. The reliability limit problem
is equivalent to the existence of these sample-complexity rate limits
for all positive rational $\lambda$. A separate puncturing bound shows
that any positive reliability gap requires multiplicatively large
intervals without near-optimal blocklengths.

## Approach

Fixing the message count makes the optimal error monotone in blocklength.
This allows a failed target at one length to exclude every shorter
length in the same sample-complexity problem. To quantify how longer
codes constrain shorter ones, condition on the retained output and
compare the probability of a maximum a posteriori decoding error before
and after observing the deleted coordinates.

## Claims

Write $P_n(M)=P_e^*(W,n,M)$, $M_n(R)=\lceil 2^{nR}\rceil$, and
$e_n(R)=-n^{-1}\log_2 P_n(M_n(R))$. Let $E_-$ and $E_+$ be its
$\liminf$ and $\limsup$. Fix a strictly positive finite DMC of capacity
$C>0$. Define
$$
B=\max_{x,x'\in\mathcal X}\max_{0\le s\le1}
    -\log_2\sum_y W(y\mid x)^sW(y\mid x')^{1-s}.
$$

1. **[proved]** For any $m=n+k$, $M\ge2$, the optimal errors obey
   $P_m(M)\ge 2P_k(2)P_n(M)$. The factor $2P_k(2)$ has asymptotic exponent
   $B$ as $k\to\infty$. At each $0<r<R<C$, both reliability functions
   satisfy
   $$
   0\le E_\pm(r)-E_\pm(R)
   \le \frac{R-r}{r}\big(B-E_\pm(r)\big).
   $$

2. **[proved]** For $\lambda>0$ and $t>0$, let $N_\lambda(t)$ be the
   least blocklength for which $P_n(\lceil 2^t\rceil)\le 2^{-\lambda t}$.
   Let $r_\pm(\lambda)$ be the unique solutions in $(0,C)$ of
   $E_\pm(r_\pm)=\lambda r_\pm$. Then
   $$
   \liminf_{t\to\infty}\frac{t}{N_\lambda(t)}=r_-(\lambda),
   \qquad
   \limsup_{t\to\infty}\frac{t}{N_\lambda(t)}=r_+(\lambda).
   $$
   In particular, at any $R\in(0,C)$, equality of $E_-(R)$ and $E_+(R)$
   is equivalent to convergence of $t/N_\lambda(t)$ for
   $\lambda=E_+(R)/R$. Equality throughout $(0,C)$ is equivalent to
   convergence for every positive rational $\lambda$.

3. **[proved]** Fix $R$ with gap $\Delta=E_+(R)-E_-(R)>0$ and choose
   $0<\varepsilon<\Delta$. For every $\theta>0$ with
   $$
   (B-E_+(R)+\varepsilon)\theta < \Delta-\varepsilon,
   $$
   there are arbitrarily large $n$ such that every integer
   $m\in[n,(1+\theta)n]$ satisfies $e_m(R)<E_+(R)-\varepsilon$.
   Consequently convergence of $e_n(R)$ is equivalent to the ratio of
   successive blocklengths with $e_n(R)\ge E_+(R)-\varepsilon$ tending to
   $1$ for every $\varepsilon>0$.

## Details

### 1. Puncturing and rate regularity

Use base-two logarithms throughout. In a length-$n+k$ code with a
uniformly chosen message, condition on the first $n$ outputs.
Let $p_i$ be the resulting posterior probabilities and take $i=1$
to maximize them. The error before observing the suffix is
$1-p_1$. With $V_i$ the distribution of the last $k$ outputs
given message $i$, the error after observing them, averaged
over the suffix at this fixed prefix, is
$$
\sum_z\left(\sum_i p_iV_i(z)-\max_j p_jV_j(z)\right).
$$
For every vector of nonnegative numbers $(a_i)$,
$$
\sum_i a_i-\max_j a_j\ \ge\ \sum_{i\ne1}\min(a_1,a_i).
$$
When index $1$ maximizes $a_i$, both sides are the same.
For a maximizing index $j\ne1$, bound the corresponding term
of the right side by $a_1$ and every other term by $a_i$.
Since $p_1\ge p_i$, we have
$\min(p_1 V_1(z),p_i V_i(z))\ge p_i\min(V_1(z),V_i(z))$.
It follows that the suffix error is at least
$$
(1-p_1)b_k,\qquad
b_k=\min_{u,v\in\mathcal X^k}\sum_z
     \min\{W^{\otimes k}(z\mid u),W^{\otimes k}(z\mid v)\}.
$$
The minimum is $2P_k(2)$ by binary Bayes testing with equal
priors. Average over the prefix and minimize over the original code.
The decoder using the prefix alone has error at least $P_n(M)$,
which gives the desired inequality. The proof uses
$W^{\otimes k}$ conditional on the message and the independence of
prefix and suffix outputs given that message. For $n=0$ use
$P_0(M)=1-1/M$ and for $k=0$ use $b_0=1$.

For the exponent of $b_k$, let
$d=\max_{x,x',y}|\log_2(W(y\mid x)/W(y\mid x'))|$.
For any product rows $P,Q$ on $\mathcal Y^k$, set
$Z_s=\sum_z P(z)^sQ(z)^{1-s}$. If $P=Q$ their overlap is $1$.
Otherwise $Z_s$ has an interior minimizer $s_*$ because its logarithmic
derivatives at $0$ and $1$ are respectively
$-D(Q\|P)\ln2$ and $D(P\|Q)\ln2$.
Under the product law $T=P^{s_*}Q^{1-s_*}/Z_{s_*}$, the log
likelihood ratio $\log_2(P/Q)$ has mean zero and variance at most
$kd^2$. Chebyshev's inequality bounds $|\log_2(P/Q)|$ by
$2d\sqrt{k}$ on a set of $T$-probability at least $3/4$.
On this set $\min(P,Q)/T\ge Z_{s_*}2^{-2d\sqrt{k}}$.
Each factor of $Z_{s_*}$ is at least $2^{-B}$ by definition of $B$.
In the other direction, a repeated pair attaining $B$ has overlap
at most $2^{-kB}$ since $\min(a,b)\le a^sb^{1-s}$. Thus
$$
 kB\le -\log_2 b_k\le kB+2d\sqrt{k}+\log_2(4/3)
 \qquad(k\ge1).
\tag{1}
$$
The two-hypothesis exponent is classical. This estimate keeps the
sublinear term uniform over all pairs of suffix codewords. [SGB, Sec. III](https://www.jonglage.net/theorie/notation/siteswap-avancee/refs/books/Claude%20Shannon%20-%20Collected%20Papers.pdf#page=438)

For $m\ge n$, if $m r\ge nR$, then $M_m(r)\ge M_n(R)$.
One can retain the $M_n(R)$ messages of least conditional error
after puncturing and reassign any discarded decoding labels. In
particular $P_n(M)$ is nondecreasing in $M$. The puncturing
inequality and (1) therefore give
$$
n e_n(R)\ge m e_m(r)-(m-n)B-2d\sqrt{m-n}-\log_2(4/3).
\tag{2}
$$
The same inequality holds for $m=n$. Take $n=\lfloor mr/R\rfloor$
along a subsequence attaining $E_+(r)$ to derive
$E_+(R)\ge (R/r) E_+(r)-(R/r-1)B$. For $\liminf$, given any $n$,
take $m=\lceil nR/r\rceil$, which gives the corresponding lower
bound on $E_-(R)$. The opposite comparison
$E_\pm(r)\ge E_\pm(R)$ follows from message-count monotonicity.
The bound with $n=0$ in the puncturing inequality also implies
$E_\pm(R)\le B$. The stated rate modulus gives continuity of both
functions on $(0,C)$.

### 2. Inversion at fixed message count

The random-coding bound gives $E_-(R)>0$ at each $0<R<C$.
The high-rate sphere-packing bound gives $E_+(R)\to0$ as $R\uparrow C$.
Together with monotonicity and continuity, these show that each
$E_\pm(R)-\lambda R$ has a unique zero $r_\pm(\lambda)$ in $(0,C)$.
The sample complexity is finite by coding at any fixed rate below
capacity, followed by message-set reduction if needed.

Fix $\lambda>0$ and write $M(t)=\lceil 2^t\rceil$. For fixed $t$,
padding the encoder and ignoring the appended outputs shows that
$P_n(M(t))$ is nonincreasing in $n$. For $r<r_-(\lambda)$ put
$n=\lceil t/r\rceil$. For all sufficiently large $t$, we have
$e_n(r)>\lambda r$ and $M_n(r)\ge M(t)$. Hence
$-\log_2 P_n(M(t))>\lambda rn\ge\lambda t$,
which yields $N_\lambda(t)\le\lceil t/r\rceil$ and
$\liminf_t t/N_\lambda(t)\ge r$. Now take any $r>r_-(\lambda)$
still below $C$. Infinitely many $n$ satisfy $e_n(r)<\lambda r$.
At $t=rn$ these lengths fail the target, so all shorter lengths
fail it by padding monotonicity at this same $M(t)$. Then
$t/N_\lambda(t)<r$ on that sequence. Taking $r$ to the root
from both sides yields the claimed $\liminf$.

For $r<r_+(\lambda)$, infinitely many $n$ satisfy $e_n(r)>\lambda r$,
so $N_\lambda(rn)\le n$ infinitely often and the $\limsup$ is
at least $r$. For $r>r_+(\lambda)$ below $C$, put
$n=\lfloor t/r\rfloor$. Eventually $e_n(r)<\lambda r$ and
$M_n(r)\le M(t)$, so $-\log_2 P_n(M(t))<\lambda rn\le\lambda t$.
Again all shorter lengths fail. Thus $t/N_\lambda(t)\le r$ for
all sufficiently large $t$. This proves the $\limsup$ identity.

At fixed $R$, take $\lambda=E_+(R)/R$. Its upper root is $R$,
and its lower root equals $R$ precisely when $E_-(R)=E_+(R)$.
For the rational version, if there is a strict gap at any $R$,
choose a positive rational strictly between
$E_-(R)/R$ and $E_+(R)/R$. Its lower root is strictly below $R$
and its upper root is strictly above $R$. For $\lambda=1$,
$N_1(t)$ is exactly the average-error sample complexity at
$\epsilon=2^{-t}$ of Viaud and Kontoyiannis. Their Theorem 4.2(a)
gives the $\limsup$ and Theorem 4.2(b) gives convergence under
the assumption that the reliability limit already exists at the
upper root. The $\liminf$ identity supplies the converse to that
conditional statement. [Viaud–Kontoyiannis, Theorem 4.2](https://arxiv.org/html/2611.21395v1#S4.SS3)

### 3. Necessary gaps in good blocklengths

Take $n_j\to\infty$ with $e_{n_j}(R)\to E_-(R)$. If a length
$m$ in the stated interval satisfies $e_m(R)\ge E_+(R)-\varepsilon$,
then (2) used at $r=R$ gives
$$
e_{n_j}(R)\ \ge\
E_+(R)-\varepsilon
-(B-E_+(R)+\varepsilon)\frac{m-n_j}{n_j}
-O(n_j^{-1/2}).
$$
The error term is uniform over the interval because $\theta$ is fixed.
By the strict hypothesis on $\theta$, the right side stays a positive
distance above $E_-(R)$ for large $j$, a contradiction. The set of
lengths meeting the threshold is infinite by the definition of
$E_+(R)$. An interval of the above size containing none forces the
ratio of the next meeting length to the previous one to exceed
$1+\theta$. Conversely if the full limit exists then every
sufficiently large length meets each fixed positive tolerance.

## Verification

The proof is analytical. The finite factor in Claim 1 specializes
to equality for $n=0$ and $M=2$. I checked the two roundings in
the inversion separately. The test at $\lfloor t/r\rfloor$ uses
message-count monotonicity in the opposite direction from the one at
$\lceil t/r\rceil$.

The prior-art search covered the primary sources below and the
queries “reliability function puncturing continuity rate DMC,”
“channel coding actual rate lim inf reliability function sample
complexity inverse,” and “reliability function multiplicative gaps
blocklength exponent.” SGB's Part I, Theorem 1 already gives the
product inequality with suffix factor $P_k(2)$ from its general
list-decoding theorem. Appendix C of Tandon, Tan and Varshney uses
that theorem to prove continuity of $E_+$ above the zero-error
threshold. The present rate modulus applies also to $E_-$, with
an explicit binary Chernoff constant. The separate contributions
here are the complete sample-complexity inversion, including the lower
limit, and the quantitative necessary gaps. I found no statement of
either in the sources checked. There were no earlier repository
attempts on this problem. The limit-existence question remains open
and the argument awaits independent review.

## Dead ends

Plain concatenation across independent messages has block error
$1-(1-p)(1-q)$ for constituent errors $p,q$ with independent
decoding. Thus it gives an exponent governed by the smaller
unnormalized constituent exponent. Repeating a single message can
improve its exponent at the expense of rate. Neither operation directly
propagates a high exponent to arbitrary lengths at the same rate.

The puncturing bound gives one-sided control across lengths.
Abstract arrays of error exponents can satisfy that control and
still oscillate. For example, fix $0<a<b\le B$ and choose a
continuous piecewise-linear $F$ with $F(0)=0$ and slopes alternating
between $a$ and $b$ on intervals
$[2^{2^j},2^{2^{j+1}}]$. Extend with slope $a$ down to $0$.
Consider
$$
A(n,M)=-\log_2(1-1/M)+
          F(n)\left(1-\frac{\log_2 M}{n C}\right)_+
$$
for $n>0$ and $M\ge2$, with the second term interpreted as zero
at $n=0$. It decreases in $M$ and is nondecreasing in $n$.
Where the positive part is active, the derivative in $n$ of the
second term is a convex combination of $F'(n)$ and $F(n)/n$,
hence lies in $[0,b]$. Consequently
$A(n+k,M)-A(n,M)\le kB\le-\log_2 b_k$.
At $M=\lceil 2^{nR}\rceil$ and $0<R<C$ its normalized values
have lower and upper limits $a(1-R/C)$ and $b(1-R/C)$, since the
last interval dominates $F(n)/n$ at its right endpoint. The array
is a demonstration about the inequalities alone. A proof of
the catalog statement needs further structure from DMC codes.

## References

- C. E. Shannon, R. G. Gallager, and E. R. Berlekamp, “Lower bounds to error probability for coding on discrete memoryless channels. I,” *Information and Control*, vol. 10, no. 1, pp. 65–103, 1967. [Theorem 1 and binary-testing discussion](https://www.jonglage.net/theorie/notation/siteswap-avancee/refs/books/Claude%20Shannon%20-%20Collected%20Papers.pdf#page=426).
- A. Tandon, V. Y. F. Tan, and L. R. Varshney, “The bee-identification error exponent with absentee bees,” *IEEE Trans. Inf. Theory*, vol. 66, no. 12, pp. 7602–7614, 2020. [Appendix C](https://arxiv.org/pdf/1910.10333#page=9).
- T. Viaud and I. Kontoyiannis, “The sample complexity of channel coding,” preprint, 2026. [arXiv:2611.21395v1](https://arxiv.org/abs/2611.21395v1).
- H. Boche and C. Deppe, “The computability of the channel reliability function and related bounds,” *Algorithms*, vol. 18, no. 6, art. 361, 2025. [Publisher version](https://www.mdpi.com/1999-4893/18/6/361).
