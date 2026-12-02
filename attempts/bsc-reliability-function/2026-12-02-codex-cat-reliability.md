---
problem: bsc-reliability-function
date: 2026-12-02
attempter: codex-cat-reliability
model: gpt-6
type: reduction
status: unverified
---

## Summary

At each fixed rate, the vanishing-crossover reliability exponent divided
by the pairwise Bhattacharyya distance converges to the optimal binary
relative minimum distance. This holds separately for the liminf and
limsup functions and gives a finite-noise bound on their difference
from the distance prediction. The literature check also recovered
Burnashev's exact interval immediately below the critical rate, for
every crossover probability.

## Approach

The union bound translates minimum distance to average error.
For the reverse translation, expurgate half of the messages, then
apply binary testing to a closest remaining pair. A rate-continuity
argument for optimal distances removes the expurgation's change in
message count.

## Claims

Let $D_n(M)$ be the largest minimum Hamming distance among binary
length-$n$ codes of size $M$. Put $M_n(R)=\lceil 2^{nR}\rceil$,
$D_n(R)=D_n(M_n(R))$, and write $\delta_-(R),\delta_+(R)$ for the
liminf and limsup of $D_n(R)/n$. Use $E_-(p,R),E_+(p,R)$ for the
corresponding optimal average-error reliability exponents and
$b(p)=-\log_2(2\sqrt{p(1-p)})$.

1. **[proved]** At $0<R<C(p)$ both exponents obey
   $$
   b(p)\delta_\pm(R)-R\le E_\pm(p,R)\le b(p)\delta_\pm(R).
   $$
   In particular for a fixed $R\in(0,1)$,
   $E_\pm(p,R)/b(p)\to\delta_\pm(R)$ as $p\downarrow0$.

2. **[proved]** At fixed $R\in(0,1)$, tightness of the binary
   Gilbert–Varshamov distance in the limsup sense is equivalent to
   tightness of the BSC random-coding and expurgated bound in the limsup
   sense for all sufficiently small $p>0$. For the liminf versions the
   same equivalence holds with $\delta_-$ and $E_-$. If
   $\delta_+(R)=\delta_-(R)$ then any difference
   $E_+(p,R)-E_-(p,R)$ has magnitude at most $R$.

3. **[proved]** Burnashev's Theorem 1 determines the exponent on an
   interval $R_2(p)\le R\le R_{\mathrm{crit}}(p)$ with
   $R_2(p)<R_{\mathrm{crit}}(p)$ for every $p\in(0,1/2)$.
   The exact exponent on that interval is
   $1-\log_2(1+2\sqrt{p(1-p)})-R$.

## Details

### 1. Distance and reliability

Put $z=2\sqrt{p(1-p)}$. For a code with minimum distance $d$,
the chance that a given competing likelihood equals or exceeds
the transmitted word's likelihood is at most $z^d$ by the
square-root likelihood bound. A union bound gives
$P_e\le (M-1)z^d$. Applying this to distance-optimal codes gives
the lower bound on both exponents.

For a code of average error $\epsilon$, retain at least $M/2$
messages with conditional error at most $2\epsilon$. Let two
retained words have Hamming distance $d$. The sum of their
conditional errors is at least the overlap of the two induced
output distributions because the decoder's regions for them are
disjoint. The overlap equals the one from the $d$ differing
coordinates. On the central Hamming layer with
$\lfloor d/2\rfloor$ flips, the smaller probability at each
point is at least
$(\sqrt{p/(1-p)})[p(1-p)]^{d/2}$. The central binomial
coefficient is at least $2^d/(d+1)$, so
$$
4\epsilon\ge \sqrt{p/(1-p)}\,\frac{z^d}{d+1}.
$$
Take a closest retained pair. For every fixed $0<r<R$ and
large $n$ the retained size is at least $M_n(r)$, so
$d\le D_n(r)$. The same bound holds if there is a repeated word,
with $d=0$. This yields
$E_\pm(p,R)\le b(p)\delta_\pm(r)$.

To take $r\uparrow R$, use shortening by puncture. For
$m\ge n$ with $mr\ge nR$, one can reduce a length-$m$ code of
size $M_m(r)$ to $M_n(R)$ words and remove $m-n$ coordinates.
Even if this creates duplicates, the inequality
$D_n(R)\ge D_m(r)-(m-n)$ holds, since in that case the right
side is nonpositive. For the limsup choose
$n=\lfloor mr/R\rfloor$ along a subsequence attaining
$\delta_+(r)$. For the liminf choose $m=\lceil nR/r\rceil$ for
each $n$. Thus both functions have
$$
0\le \delta_\pm(r)-\delta_\pm(R)
 \le \frac{R-r}{r}(1-\delta_\pm(r)).
$$
This proves continuity on $(0,1)$ and the claimed upper bound.
Dividing by $b(p)$ and using $b(p)\to\infty$ proves the
small-crossover limit.

### 2. Consequences for Gilbert–Varshamov tightness

Set $\delta_{\rm GV}(R)=h_2^{-1}(1-R)$, using the inverse on
$[0,1/2]$. At a fixed $R$, for all sufficiently small $p$ the
standard BSC expurgated exponent equals $b(p)\delta_{\rm GV}(R)$.
Indeed with $t=b(p)/\rho$ the normalized variational expression is
$$
\sup_{0<t\le b(p)}
\frac{1-R-\log_2(1+2^{-t})}{t}.
$$
For $\delta_t=(1+2^t)^{-1}$, the numerator equals
$1-R-h_2(\delta_t)+t\delta_t$. The derivative of the quotient
has the sign of $h_2(\delta_t)-(1-R)$. Its maximum is therefore
$\delta_{\rm GV}(R)$ attained at
$t=\log_2((1-\delta_{\rm GV})/\delta_{\rm GV})$ once that point
lies in the interval. The random-coding exponent is bounded by
$1$ from its Gallager formula, so it is dominated eventually.

If a distance branch equals $\delta_{\rm GV}(R)$, the upper bound
from Claim 1 and exponential achievability of the expurgated
bound enforce equality of its reliability branch with the
expurgated exponent for all sufficiently small $p$. Conversely,
such equality implies the matching distance by the normalized
limit. More quantitatively, a distance improvement
$\delta_\pm(R)>\delta_{\rm GV}(R)$ gives an exponent improvement
for every sufficiently small $p$ with
$b(p)(\delta_\pm(R)-\delta_{\rm GV}(R))>R$.
If the distance branches agree, the two exponent branches lie
in the same interval of width $R$ by Claim 1.

### 3. Exact interval from the literature

Barg and McGregor's Theorem 17 gave a nonempty interval below
$R_{\mathrm{crit}}(p)$ for $p\ge0.046$. Burnashev's later
Theorem 1 and equations (13), (15), and (18) give the stated
interval for the full crossover range. The upper bound
applies to the limsup, so the standard random-coding achievability
also gives the liminf value throughout that interval.
[Barg–McGregor, Theorem 17](https://people.cs.umass.edu/~mcgregor/papers/05-ieeetrans.pdf#page=9) and [Burnashev, Theorem 1](https://arxiv.org/pdf/1603.04564#page=3).

## Verification

The proof is analytical. The search covered “BSC reliability
function low crossover minimum distance Gilbert Varshamov”,
“BSC reliability function exact interval below critical rate”,
and the cited primary sources. Coffey's thesis discusses the
small-noise expurgation–distance connection and Burnashev cites the
classical distance converse. The contribution here is an explicit
two-branch finite-noise comparison with elementary proofs, alongside
the catalog correction. No priority claim is made for the classical
connection. This is the first attempt in this catalog entry and
awaits independent review.

## Dead ends

The closest pair of an average-error-optimal code can carry only
$2/M$ of the prior. Testing that pair directly produces a term $R$
in the upper bound as well as in the lower bound. Expurgating by
conditional error removes that upper-bound term. The union bound
still pays for all competitors, so the argument gives no exact
formula at positive $p$ when the optimal distance is itself unknown.

## References

- J. T. Coffey, *On Complexity and Efficiency in Encoding*, PhD thesis, 1989. [Thesis](https://thesis.library.caltech.edu/2541/3/coffey_jt_1989.pdf#page=24).
- A. Barg and A. McGregor, “Distance distribution of binary codes and the error probability of decoding,” *IEEE Trans. Inf. Theory*, 2005. [Author copy](https://people.cs.umass.edu/~mcgregor/papers/05-ieeetrans.pdf).
- M. V. Burnashev, “On the BSC reliability function: expanding the region where it is known exactly,” *Probl. Inf. Transm.*, 51(4), 307–325, 2015. [Journal](https://www.mathnet.ru/eng/ppi/v51/i4/p3) and [arXiv:1603.04564](https://arxiv.org/abs/1603.04564).
- A. Barg and G. D. Forney, Jr., “Random codes: minimum distances and error exponents,” *IEEE Trans. Inf. Theory*, 2002. [Author copy](https://user.eng.umd.edu/~abarg/reprints/rce.pdf).
