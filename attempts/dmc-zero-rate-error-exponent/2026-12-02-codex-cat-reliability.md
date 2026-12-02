---
problem: dmc-zero-rate-error-exponent
date: 2026-12-02
attempter: codex-cat-reliability
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The reliability exponents of any two strictly positive binary-input
channels with the same Bhattacharyya coefficient differ by at most
$R$ at rate $R$, in either the liminf or the limsup convention.
In particular the general binary-input low-rate behavior through
any error term larger than order $R$ reduces to the BSC with
the same coefficient. Gallager's block-expurgated exponent is
exactly the single-letter exponent for every binary-input channel
in the stated class.

## Approach

For a binary input alphabet the pairwise affinity of two output laws
is determined by the Hamming distance. An upper bound on reliability
requires a lower bound on the overlap of the two output laws, which
can depend on the orientations of the differing coordinates. Taking
a constant-weight subcode balances those orientations with a
polynomial loss in code size.

## Claims

Let $W:\{0,1\}\to\mathcal Y$ be strictly positive with distinct
rows $P_0,P_1$, define $z=\sum_y\sqrt{P_0(y)P_1(y)}$ and
$b=-\log_2 z$, and let $\delta_\pm(R)$ be the two asymptotic
branches of optimal binary relative minimum distance as defined in
the [BSC attempt](../bsc-reliability-function/2026-12-02-codex-cat-reliability.md).
Write $E_\pm(W,R)$ for the liminf and limsup of the optimal
average-error exponent at rate $R$.

1. **[proved]** For $0<R<C(W)$, both exponents obey
   $$
   b\delta_\pm(R)-R\le E_\pm(W,R)\le b\delta_\pm(R).
   $$
   In particular if $V$ is any strictly positive binary-input DMC
   with the same $z$, then
   $|E_\pm(W,R)-E_\pm(V,R)|\le R$ at every common positive
   rate below capacity. This applies to the unique BSC with that
   $z$.

2. **[proved]** For every $\rho\ge 1$ and block size $n$, the
   normalized Gallager expurgation function, optimized over all
   distributions on $\{0,1\}^n$, is
   $$
   E_x^{(n)}(\rho)=-\rho\log_2\left(\frac{1+z^{1/\rho}}2\right).
   $$
   Consequently taking the supremum over block sizes cannot
   improve the single-letter expurgated exponent.

## Details

### 1. Comparison at fixed Bhattacharyya coefficient

Let a binary code have minimum distance $d$. The square-root
likelihood bound gives at most $z^d$ for the event that a fixed
competitor's likelihood equals or exceeds the transmitted word's
likelihood under $W$. Thus the optimum error among binary codes
of size $M$ is at most $(M-1)z^{D_n(M)}$, where $D_n(M)$ is the
optimal minimum distance. At $M=\lceil2^{nR}\rceil$ this proves
the lower bound on both branches.

For an $(n,M)$ code of average error $\epsilon$, at least $M/2$
messages have conditional error at most $2\epsilon$. Partition
these messages by the Hamming weight of the corresponding word
and retain one class of size at least $M/[2(n+1)]$. Suppose two
retained words have Hamming distance $d$ and let $P,Q$ be their
product output laws. The number of coordinates changing $0$ to $1$
equals the number changing $1$ to $0$. Therefore the product tilt
$T=\sqrt{PQ}/z^d$ has mean log likelihood ratio zero. At each
differing coordinate its log likelihood ratio has one of two
opposite signs with the same tilted marginal
$\sqrt{P_0 P_1}/z$. At each agreeing coordinate the ratio is $1$.

Set $a=\max_y|\log_2(P_0(y)/P_1(y))|<\infty$. The independence
under $T$ bounds $\operatorname{Var}_T(\log_2(P/Q))$ by $da^2$.
For $d>0$, a set of $T$-probability at least $3/4$ satisfies
$|\log_2(P/Q)|\le 2a\sqrt{d}$. By
$\min(P,Q)=\sqrt{PQ}\,2^{-|\log_2(P/Q)|/2}$, this gives
$$
\sum_{y^n}\min\{P(y^n),Q(y^n)\}
 \ge \tfrac34\,z^d\,2^{-a\sqrt d}.
$$
The same inequality for $d=0$ follows because $P=Q$.
The sum of the two conditional errors is at least this overlap,
since the decoder's two decision regions are disjoint. It is
also at most $4\epsilon$ by the selection of retained messages.

For each $0<r<R$ and all large $n$, the retained class has at
least $\lceil 2^{nr}\rceil$ messages. Take the closest pair
in the class. Its distance is at most $D_n(\lceil 2^{nr}\rceil)$,
including the case of repeated words, in which its distance
is zero. The overlap estimate therefore gives
$E_\pm(W,R)\le b\delta_\pm(r)$. The puncturing argument in
the BSC attempt proves continuity of $\delta_\pm$ on $(0,1)$,
so taking $r\uparrow R$ gives the upper bound. Each channel with
coefficient $z$ has its two branches in the same respective
intervals of width $R$. The BSC coefficient $2\sqrt{p(1-p)}$
is strictly increasing from $0$ to $1$ for $p\in(0,1/2)$.

### 2. Exact block expurgation objective

For $t=z^{1/\rho}\in(0,1)$ let
$$
K=\begin{pmatrix}1&t\\t&1\end{pmatrix}.
$$
The objective in the expurgation function for $W^{\otimes n}$
is $\mu^\mathsf T K^{\otimes n}\mu$ for a probability vector
$\mu$ on binary words of length $n$. The eigenvalues of $K$
are $1+t$ and $1-t$. Hence $K^{\otimes n}$ is positive definite.
Its row sums are all $(1+t)^n$. If $u$ is uniform and
$v=\mu-u$, then $\sum_i v_i=0$, so $v^\mathsf T K^{\otimes n}u=0$.
It follows that
$$
\mu^\mathsf T K^{\otimes n}\mu
 = \left(\frac{1+t}{2}\right)^n+v^\mathsf T K^{\otimes n}v,
$$
with equality to the first term precisely at $\mu=u$. Taking
$-\rho/n$ times the logarithm gives Claim 2, and optimizing
$E_x^{(n)}(\rho)-\rho R$ gives block-independent expurgation.
This is a direct binary-input instance of Jelinek's
positive semidefinite criterion. [Dalai, Remark 1](https://marco-dalai.unibs.it/pub/D-COMLETT-2017.pdf#page=2)

## Verification

This is an analytical attempt. I checked the effect of repeated
words, the $d=0$ case and the rate loss from the joint type and
error expurgation. The novelty search covered “binary input
channel reliability pairwise Bhattacharyya minimum distance
constant composition”, “matched Bhattacharyya coefficient
reliability BSC binary input”, and the primary sources below.
The constituent testing, type selection and expurgation facts
are classical. The contribution here is the operational comparison
between arbitrary strictly positive binary-input channels at
matched affinity, with explicit width $R$ and both exponent
conventions. The same objective for all block sizes is prior art.
This entry had no previous attempt. The exact exponent inside the
comparison window awaits further work.

## Dead ends

A global minimum over the pairwise Chernoff information can lose
the Bhattacharyya coefficient when the two rows are asymmetric.
The equal-weight restriction removes that orientation issue.
The union bound still loses a term $R$ through the number of
competitors. Matching affinities alone therefore leaves an
interval of possible exponents at every positive rate.

## References

- C. E. Shannon, R. G. Gallager, and E. R. Berlekamp, “Lower bounds to error probability for coding on discrete memoryless channels. I,” *Inf. Control*, 1967. [Section III, binary testing](https://www.jonglage.net/theorie/notation/siteswap-avancee/refs/books/Claude%20Shannon%20-%20Collected%20Papers.pdf#page=438).
- M. Dalai, “An Elias bound on the Bhattacharyya distance of codes for channels with a zero-error capacity,” *Proc. IEEE ISIT*, 2014. [Author copy](https://marco-dalai.unibs.it/pub/D_ISIT_2014.pdf).
- M. Dalai, “Bounding Gallager's expurgated bound,” *IEEE Commun. Lett.*, 2017. [Author copy](https://marco-dalai.unibs.it/pub/D-COMLETT-2017.pdf).
- M. Dalai and Y. Polyanskiy, “Bounds on the reliability of typewriter channels,” *IEEE Trans. Inf. Theory*, 2018. [arXiv:1702.07703](https://arxiv.org/abs/1702.07703).
