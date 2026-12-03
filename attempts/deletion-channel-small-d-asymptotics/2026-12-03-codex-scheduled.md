---
problem: deletion-channel-small-d-asymptotics
date: 2026-12-03
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The fair i.i.d. input's excess information rate is analytic at zero
deletion. For the affine renewal input of Kanoria and Montanari, the
actual information rate has a right-hand asymptotic expansion to every
finite order after subtracting $1-h(d)$. In particular it supplies a
cubic coefficient for an achievable rate, and the known quadratic
capacity polynomial minus $O(d^3)$ is a lower bound on capacity.

## Approach

A retained input coordinate at the same output rank in every embedding
splits the embedding count. A second difference of four log counts
therefore vanishes whenever there is such a coordinate in the interior.
Long intervals without a splitting coordinate require disjoint
intervals of alternative alignments. Counting the independent bit
equalities on these intervals gives a bound strong enough to sum the
second differences at complex deletion probabilities. The output
entropy for the renewal input follows from the generating function of
its output run lengths.

## Claims

Use bits for entropy and relative entropy. Let $g_\ell=2^{-\ell}$ for
$\ell\ge1$, let $G\sim g$, and put
$$
a=\tfrac12\mathbb E[G\ln G],\qquad z_\ell=\ell\ln\ell-a\ell,
\qquad p_\ell(t)=g_\ell(1+t z_\ell).
$$
Write $X(t)$ for the stationary alternating binary process with
independent run lengths from $p(t)$, taken for nonnegative $t$ near
zero. Its information rate at deletion probability $d$ is $I(t,d)$.
For a finite interval, $N$ is the number of embeddings of the trace
into the input word, including the actual embedding. Set
$F_n(t,d)=\mathbb E_{t,d}\log_2 N$ for that interval of length $n$,
with $F_0=0$. Set $B_1=F_1$ and $B_n=F_n-2F_{n-1}+F_{n-2}$ for $n\ge2$.

1. **[proved]** There is $\tau>0$ such that
   $$
   A(t,d)=\lim_{n\to\infty}\frac{F_n(t,d)}n
          =\sum_{n\ge1}B_n(t,d)
   $$
   extends holomorphically to $|t|<\tau$, $|d|<10^{-4}$. On closed
   smaller polydisks the sum converges exponentially, as do its
   Taylor coefficients at $(0,0)$. In particular,
   $I(0,d)-(1-h(d))=-d+A(0,d)$ is analytic at zero.
2. **[proved]** The function $I(d,d)-(1-h(d))$ has an asymptotic
   expansion to every finite order at $0^+$. With $c_1,c_2$ the
   quadratic capacity coefficients in the problem statement, the
   cubic expansion is
   $$
   I(d,d)=1-h(d)+c_1d+c_2d^2+\beta_3 d^3+O(d^4).
   $$
   An absolutely convergent expression for $\beta_3$ appears below.
   Consequently
   $\liminf_{d\downarrow0}(C(d)-1+h(d)-c_1d-c_2d^2)/d^3\ge\beta_3$.
   In particular, the negative part of the capacity remainder is
   $O(d^3)$.

## Details

### 1. Localizing the log embedding count

Fix an input word and its actual kept set. For each subinterval $J$,
let $N_J$ count the embeddings in $J$ of the trace of the actual kept
set restricted to $J$. Take $N_\varnothing=1$. Call an actual
survivor $i$ in $[1,n]$ fixed if every embedding uses $i$ at the
same rank as the actual embedding. If a fixed $i$ lies in $[2,n-1]$,
it is also fixed in each of $[1,n-1],[2,n],[2,n-1]$, with the rank
adjusted by the number of actual survivors removed on the left.
Indeed an embedding on any of these intervals extends to a full
embedding by using the actual kept set outside it.

At each of these four intervals the count factors into the product
of the counts strictly to the left and strictly to the right of
$i$. Every pair of embeddings of these two traces can be joined
with $i$, and every embedding must arise this way. Hence the sample
second difference
$$
\Phi_n=\log_2 N_{[1,n]}-\log_2 N_{[1,n-1]}
       -\log_2 N_{[2,n]}+\log_2 N_{[2,n-1]}
$$
vanishes when there is an interior fixed coordinate.
Always $|\Phi_n|\le4n$ because $1\le N_J\le2^{|J|}$.
By stationarity $\mathbb E\Phi_n=B_n$.

For an interval $J$ of length $\ell$, let $E_J$ be the following
event. At least one coordinate in $J$ is deleted, and there is
a kept set on $J$ with the same trace such that no pair of
survivors of equal rank coincides. The all-deleted singleton satisfies
this condition with the empty kept set. If there is no interior fixed
coordinate, events $E_J$ cover $[2,n-1]$. A deleted site uses its
singleton. For an actual survivor of rank $j$ that is not fixed,
choose an embedding with a different site at rank $j$. Move to the
previous and next matching ranks, using sentinel sites $0,n+1$
if needed. Between the two matching sites each alignment has the
same number of survivors, every equal-rank pair is different, and
their traces agree. The interval strictly between those sites
contains the survivor at rank $j$ and has at least one deletion,
since a full kept set there would be the unique alignment.

For two fixed, equal-size kept sets of length $\ell$ with $k$
deletions and with no pair of equal ranks at the same site, equality
of their traces imposes $\ell-k$ independent bit equalities on fair
bits. Direct an edge from each actual survivor to the alternative
site of the same rank. In- and out-degree are at most one, and the
map along edges is strictly increasing on its domain. A directed
cycle would be an increasing permutation of its vertices and
therefore a union of loops, which the rank condition excludes.
An undirected cycle would have one incoming and one outgoing edge
at each vertex and would be directed. This also excludes a pair of
opposite edges. The graph is thus a forest, and each edge costs a
factor of $1/2$.

Write $r=10^{-4}$. Under fair bits, sum absolute mask weights
$|d|^k|1-d|^{\ell-k}$ over $E_J$ and call the result $W_\ell$.
For $|d|\le r$ the union over kept-set pairs gives
$$
\begin{aligned}
W_\ell
 &\le \sum_{k=1}^{\ell}\binom{\ell}{k}^2
             |d|^k(|1-d|/2)^{\ell-k}\\
 &\le \sqrt r\left(r^{1/4}+\sqrt{(1+r)/2}\right)^{2\ell}
 \le \tfrac1{100}(2/3)^\ell .
\end{aligned}
$$
The middle step uses $|d|^k\le\sqrt r\,(\sqrt r)^k$ for $k\ge1$,
then bounds a sum of squares by the square of the sum. The last
step uses $\sqrt{(1+r)/2}<71/100$.

From any cover by witness intervals, select a longest interval,
discard all intervals intersecting it, and repeat. Every discarded
interval is contained in the selected interval enlarged by its
length on each side. Thus some disjoint collection of witness
intervals has total length $L\ge(n-2)/3$. For a specified
disjoint collection the absolute weights over bits and masks
factor over its intervals. The contribution of the uncovered sites
is at most $(101/100)^n$, since $|d|+|1-d|\le1+2r$. To bound
the sum over collections, insert $(5/4)^{L-(n-2)/3}\ge1$.
Allow a length choice independently at each starting position to
upper-bound the resulting sum. The absolute weight of the event
with no interior fixed survivor is bounded by
$$
(5/4)^{-(n-2)/3}(101/100)^n
 \left(1+\tfrac1{100}\sum_{\ell\ge1}(5/6)^\ell\right)^n
 \le (5/4)^{2/3}(99/100)^n.
$$
Here $(2121/1980)^3<5/4$. This estimate treats complex deletion
weights directly and makes no assertion about complex-valued
conditional probabilities.

To extend the estimate to $X(t)$, let $\mu(t)=\sum_\ell\ell
p_\ell(t)$ and $\bar p_j(t)=\sum_{\ell\ge j}p_\ell(t)$. A word
with at least two runs of lengths $a_1,\ldots,a_s$ has probability
$$
\frac{\bar p_{a_1}(t)\,\bar p_{a_s}(t)}{2\mu(t)}
       \prod_{j=2}^{s-1}p_{a_j}(t).
$$
The first factor uses the stationary residual length law
$\bar p_j/\mu$, and the last run is observed only up to its
displayed length. A word consisting of one run of length $n$ has
probability $(2\mu(t))^{-1}\sum_{\ell\ge n}(\ell-n+1)p_\ell(t)$.
These formulas extend holomorphically near $t=0$. With
$\eta=1/200$, choose $\tau>0$ so that $|\mu(t)|\ge1$ and
$|1+t z_\ell|\le(1+\eta)^\ell$ for every $\ell$ when $|t|\le\tau$.
The latter is possible because $|z_\ell|=O(\ell\ln(\ell+1))$ and
$(1+\eta)^\ell-1$ grows exponentially. Bounding the two tails
by geometric sums (or the single sum by a differentiated geometric
sum) now gives, for every word $x$ of length $n$,
$$
|\Pr_t(X^n=x)|\le 3\cdot 2^{-n}(1+\eta)^n .
$$
The identity $B_n=\mathbb E\Phi_n$ extends to complex $t,d$ by
the identity theorem applied in each variable to the finite sums.
Consequently $|B_n|\le12n(5/4)^{2/3}((1+\eta)99/100)^n$
for $n\ge2$, with a base strictly below one. The analytic series
follows by uniform convergence. The sum to $M$ equals
$F_M-F_{M-1}$, so $F_n/n$ converges by averaging those successive
differences. Cauchy's formula on any smaller polydisk gives
exponential convergence for each fixed Taylor coefficient. Each
finite coefficient uses only masks with at most as many deletions
as its degree in $d$.

For real probabilities, conditional on the input and trace, the
deletion mask is uniform over the embeddings because the trace
fixes the number of deletions. Hence
$H(Y_n|X^n)=nh(d)-F_n(t,d)$. At $t=0$, the trace is fair
i.i.d. conditional on its length, and the entropy of that length
is at most $\log_2(n+1)$. This proves the rate identity in Claim 1.

### 2. The renewal input's actual information rate

Define $P_t(s)=\sum_{\ell\ge1}p_\ell(t)s^\ell$, and let
$q_{\ell}(t,d)$ be the distribution of a complete output run.
Its generating function is
$$
Q_{t,d}(s)=\sum_{\ell\ge1}q_\ell(t,d)s^\ell
 =\frac{P_t(d+(1-d)s)-P_t(d)}
        {1-P_t(d)P_t(d+(1-d)s)}.                       \tag{1}
$$
To see this, the shortened lengths of complete input runs are
independent with generating function $P_t(d+(1-d)s)$. Put
$u=P_t(d)$, the probability of shortening a run to length zero.
Conditional on positive length the generating function is
$H_+(s)=(P_t(d+(1-d)s)-u)/(1-u)$. Between consecutive
positive runs the gap in raw run indices is geometric with success
probability $1-u$. These gaps are independent of the positive
lengths and of each other. Their parity is odd with probability
$(1+u)^{-1}$. An odd gap starts a new output run. Thus a complete
output run sums an independent geometric number of positive
lengths with success probability $(1+u)^{-1}$. Different complete
output runs are independent by regeneration at odd gaps, with
the gaps independent of all positive lengths. Summing the geometric
series proves (1). The same parity calculation appears in
Khodaiemehr, Feng, and Duman [4, Lemma 8(ii)].

Write $\nu(t,d)=\sum_\ell \ell q_\ell(t,d)$. For the continuous
trace of a one-sided infinite input, the possibly exceptional
first output run has finite expected length. Its raw residual
length has finite mean, and subsequent shortened complete lengths
have exponential tails with a geometric number in the merged run.
After this initial run, the trace is an alternating sequence
with independent lengths $q(t,d)$. The entropy rate of that
sequence is $H(q)/\nu$. One way to obtain the formula is to
start it in stationarity: the age $j$ of the current run has
law $\bar q_j/\nu$, and the conditional flip probability given
the infinite past is $q_j/\bar q_j$. The sum
$\sum_j \bar q_j h(q_j/\bar q_j)$ equals $H(q)$ by applying
the entropy chain rule to the successive decisions whether the
run ends at age $j$. A delayed first run with finite expected
length does not change the rate. Couple the runs following
the first one to an ordinary renewal sequence. The two length-$m$
prefixes determine each other given the delay and at most the
delay's worth of missing binary symbols, along with an initial
bit if needed. Their entropies differ by at most the entropy
of the delay plus its mean and one bit. The stationary residual
delay has finite mean as well.

The finite trace $Y_n$ is a prefix of that infinite trace of
random length $K_n\sim\mathrm{Bin}(n,1-d)$. Compare it to the
deterministic prefix of length $m=\lfloor(1-d)n\rfloor$.
Giving $K_n$ and the missing symbols in either direction costs
at most $\log_2(n+1)+\mathbb E|K_n-m|=O(\sqrt n+\log n)$
bits. Therefore
$$
I(t,d)=(1-d)\left(1-\frac{D(q(t,d)\Vert g)}{\nu(t,d)}\right)
          -h(d)+A(t,d),                               \tag{2}
$$
using $-\log_2 g_\ell=\ell$. This rate is at most $C(d)$,
since each block mutual information is at most the corresponding
maximum and the normalized maxima converge to the capacity in
the frozen definition.

For the all-orders assertion, write $q_\ell(d)=q_\ell(d,d)$.
For each $1<R<2$, (1) is holomorphic and uniformly bounded
on $|s|\le R$, $|d|\le r_R$ for sufficiently small $r_R>0$.
Indeed $P_t$ is holomorphic for $|s|<2$, and the denominator
is uniformly near one. By two Cauchy estimates, for each $j$
and $0\le d\le r_R/2$ we have
$|q_\ell^{(j)}(d)|\le C_{R,j}R^{-\ell}$. On the real
axis $p_\ell(d)\ge g_\ell/2$ for all $\ell$ and sufficiently small
$d$, since $z_\ell$ is bounded below. The case with a single
positive length in the output run and no deletion in that
raw run gives
$$
q_\ell(d)\ge \frac{p_\ell(d)(1-d)^\ell}{1-P_d(d)^2}
             \ge \tfrac12\left(\frac{1-d}{2}\right)^\ell .
$$

For any fixed derivative order $J$, choose $R$ close enough to
$2$, then $0<\delta\le r_R/2$ small enough that
$$
R^{-j} \big((1-\delta)/2\big)^{-(j-1)}<1
\qquad(1\le j\le J).
$$
The $k$th derivative ($1\le k\le J$) of
$q_\ell(d)\ln(q_\ell(d)/g_\ell)$ has a term with
$q_\ell^{(k)}(d)(1+\ln(q_\ell(d)/g_\ell))$ and terms with products
of $j$ positive-order derivatives divided by $q_\ell(d)^{j-1}$
for $2\le j\le k$. The estimates above dominate all terms by
summable geometric tails, with an additional linear factor in
$\ell$ for the logarithm. This proves continuous differentiability
through order $J$ from the right on $[0,\delta]$, including termwise
differentiation. The mean $\nu(d,d)$ is analytic by (1) and equals
$2$ at zero. Taking $J$ arbitrarily large proves the finite-order
Taylor claims for (2), allowing a smaller neighborhood for each
order.

For the cubic coefficient let
$$
v=\mathbb E z_G^2,\qquad w=\mathbb E z_G^3,\qquad
m_1=\mathbb E[G z_G],\qquad b_\ell=\frac{[d^2]q_\ell(d)}{g_\ell}.
$$
Since $Q_{0,d}=P_0$ and $Q_{t,0}=P_t$, the linear coefficient of
$q_\ell(d)$ is $g_\ell z_\ell$. The quadratic coefficient
generating function is
$$
\sum_{\ell\ge1}g_\ell b_\ell s^\ell
 =(1-s) Z'(s)+g_1 z_1(P_0(s)^2-1)+2g_1 P_0(s) Z(s),
\qquad Z(s)=\sum_{\ell\ge1}g_\ell z_\ell s^\ell .
$$
Indeed it is the mixed $t,d$ derivative of (1) at zero.
Mass normalization cancels the linear term of
$(1+x)\ln(1+x)$ when expanding the divergence, and thus
$$
D(q(d,d)\Vert g)
 =\frac1{\ln2}
   \left(\frac v2 d^2+\big(\mathbb E[z_G b_G]-w/6\big)d^3\right)
   +O(d^4),\qquad
\nu(d,d)=2+m_1d+O(d^2).
$$
Substitution into (2) gives the convergent coefficient formula
$$
\boxed{\displaystyle
\beta_3 =
 \sum_{n\ge1}[d^3]B_n(d,d)
 +\frac{v}{4\ln2}+\frac{m_1 v}{8\ln2}
 -\frac{\mathbb E[z_G b_G]-w/6}{2\ln2}.}
$$
All the expectations converge by the source and generating
function tail estimates. For the lower coefficients, one deletion
has exactly as many embeddings as the length of its run.
The mean reward from run starts in a length-$n$ window is
$n\sum_\ell p_\ell(t)\ell\log_2\ell/\mu(t)$. Using the
truncated runs of the window changes the count by at most the
rewards of the two boundary runs, whose size-biased lengths have
uniformly bounded mean reward at each real $t$ near zero. This gives
$\partial_d A(t,0)=\sum_\ell p_\ell(t)\ell\log_2\ell/\mu(t)$.
In particular $c_1=a/\ln2-1$. The mixed derivative of $A$ is
$v/(2\ln2)$, so the renewal input improves on the fixed fair input's
quadratic coefficient by $v/(4\ln2)$. The quadratic coefficient
of the renewal rate is exactly the catalog's $c_2$ by comparison
with Kanoria and Montanari's achievable expansion for this
same input [1, Lemma IV.1]. The remainders there are $o(d^2)$,
which suffices to identify it. Taking $C(d)\ge I(d,d)$
gives the asserted one-sided cubic bound.

## Verification

The bounds and coefficient formulas are analytic. The
[finite checker](code/check_alignment_localization.py) enumerates
embedding groups for every binary word and mask through length
eight (87,380 word–mask cases). It checks the integer factorization
at fixed sites, the
absence-of-fixed-site witness cover, the greedy disjoint interval
bound, and the independent bit-equality count for all ordered
kept-set pairs without a matching rank. It also checks the rational
constants and the output run generating function on rational
finite-support examples. These checks support the finite steps
of the proof. The convergence and rate results are proved above.

I checked the published statement of [1, Theorem I.1 and Lemma IV.1]
and the detailed renewal achievability analysis and open questions
in its author preprint.
I also reviewed [2, Appendix B], [3, Sections II–III], and
[4, Lemma 8(ii)]. Searches
for “deletion channel analytic symmetric information rate
embedding all orders,” “deletion channel small deletion rate
third order capacity,” and “deletion channel independent run
generating function” did not locate the exponential localization
estimate or the cubic achievable coefficient. [1] gives
$O(d^{3-\varepsilon})$ for the actual renewal rate. [2] gives
certified fair-input lower bounds using selected compatible masks.
[4] gives independent-run rate bounds and derives the parity law
for gaps between surviving runs. The estimate here controls the
full embedding count and lets
the blocklength tend to infinity before expanding. Lean
formalization and independent review are pending.

## Dead ends

The finite-block optimized Taylor series in
`2026-12-02-codex-cat-sync.md` could settle the original question
if its coefficients and complex radii could be controlled uniformly
as blocklength grows. The localization argument controls the
embedding term for laws with the displayed cylinder domination.
For arbitrary near-capacity inputs, high entropy rate alone cannot
give that domination. For example alternating renewal laws with
an arbitrarily small admixture of a polynomial-tail run distribution
of finite mean can have entropy rate arbitrarily close to one by
concavity of run entropy and convergence of the mean. Their
stationary residual life still makes constant words of length $n$
polynomially likely. The fair-word
likelihood ratio for such words is nearly $2^n$, beyond the
weight comparison used here. This leaves the converse at cubic
order and convergence of the optimized capacity expansion open.

`2026-12-02-codex-open-entropy.md` showed that the affine law has
zero Taylor radius for its input entropy, so differentiating that
entropy as an analytic function would not justify an information-rate
series. Equation (2) uses the actual output renewal entropy. Its
finite-order estimates do not give a common holomorphic
neighborhood for the logarithms. The cubic coefficient is given
by a convergent formula and has yet to be evaluated numerically.

## References

- [1] Y. Kanoria and A. Montanari, “Optimal coding for the binary deletion
  channel with small deletion probability,” *IEEE Trans. Inf. Theory*,
  vol. 59, no. 10, pp. 6192–6219, 2013.
  [Published version](https://business.columbia.edu/sites/default/files-efs/citation_file_upload/Deletion_paper.pdf).
  [Author preprint](https://arxiv.org/abs/1104.5546).
- [2] D. Papailiopoulos, “Binary Deletion Channel Capacity to Within
  One Hundredth of a Bit,” 2026.
  [arXiv:2609.19412v1](https://arxiv.org/html/2609.19412v1).
- [3] H. Khodaiemehr and C. Feng, “Orbit Reduction and Learned Run
  Distributions for Finite-Blocklength Binary Deletion Channels,” 2026.
  [arXiv:2609.24889v2](https://arxiv.org/html/2609.24889v2).
- [4] H. Khodaiemehr, C. Feng, and T. M. Duman, “Improved Lower Bounds
  on the Capacity of the Binary Deletion Channel via a Learning
  Approach to Run-Length Inputs,” 2026.
  [arXiv:2609.24908v1](https://arxiv.org/html/2609.24908v1).
