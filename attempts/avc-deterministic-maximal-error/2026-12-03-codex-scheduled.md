---
problem: avc-deterministic-maximal-error
date: 2026-12-03
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

Appending one arbitrarily weak binary output to an arbitrarily varying channel
(AVC) can raise its deterministic maximal-error capacity to the classical
row-convex mutual-information bound in the limit. This bound is exactly the
upper semicontinuous envelope at the channel with an independent appended bit.
For every row-hull intersection graph, a deterministic AVC attains the largest
possible envelope given that graph. Fully supported rational AVCs with zero
capacity can have jumps arbitrarily close to $\log_2(q/2)$ bits for $q\ge3$ inputs,
and this is the sharp supremum at zero capacity. For the graph construction,
codes at rates strictly inside the jump can require blocklength proportional to
the inverse square of the binary signal amplitude.

## Approach

Start with the exact-rational computability question. The earlier finite-code
certificates [1] give lower bounds, so the missing ingredient is an effective
upper approximation. The row-hull converse of Csiszár and Körner [4] gives a
continuous upper bound. To determine how tight this bound can be in arbitrarily
small neighborhoods, append a bit whose marginal separates all row hulls.
For a fixed intersection graph, pairwise common laws then yield a finite
linear program for the largest value of the upper bound. A bounded-size list
from the original output, followed by likelihood decoding on the binary
output, gives a quantitative version for the graph example.

## Claims

Write $C(W)$ for deterministic maximal-error capacity. Let $K_x$ be the convex
hull of the state rows of input $x$, let $G$ join distinct inputs with
intersecting hulls, and put
$$U(W)=\max_P\min_{V:\,V(\cdot|x)\in K_x\ \forall x} I(P,V).$$
All information quantities use bits unless explicitly stated otherwise.

1. **[proved]** Fix distinct numbers $a_x\in[0,1/4]$. Write $W_t$ for $W$
   with an independent conditional bit of mean $1/2+t a_x$ appended to
   each row, $0\le t\le1$. Then $C(W_0)=C(W)$ and, for $t>0$,
   $$
   U(W)\le C(W_t)=U(W_t)\le U(W)+\frac{t^2}{4\ln2}.
   $$
   Consequently, in the space of AVCs on the alphabets of $W_0$, with the
   same state alphabet and entrywise topology,
   $$
   \lim_{r\downarrow0}\sup_{\|W'-W_0\|_\infty<r} C(W')=U(W).
   $$
   The equality also holds with rational perturbations when $W$ and the
   $a_x$ are rational. Capacity is continuous at the augmented channel
   $W_0$ exactly when $C(W)=U(W)$.
2. **[proved]** Given the graph $G$, the largest possible $U(W)$ is
   $\log_2\beta(G)$, where
   $$
   \beta(G)=\max\left\{\sum_x w_x: 0\le w_x\le1,\    w_x+w_{x'}\le1\quad(\{x,x'\}\in E(G))\right\}.
   $$
   A rational deterministic AVC attains it and has capacity
   $\log_2\Theta(G)$. Its binary perturbation therefore has an exact
   limiting jump of $\log_2[\beta(G)/\Theta(G)]$. At capacity zero, the
   jump for any AVC with $q\ge 2$ inputs is at most $\log_2(q/2)$.
   For $q\ge3$ this upper bound is the supremum even if all the rows,
   including the limiting rows, must have full support and be rational.
3. **[proved]** For the graph AVC in Claim 2, replace each output label
   independently by a uniformly sampled label with probability $\rho$,
   then append the bit with $a_x=x/(4q)$ for $x=0,\ldots,q-1$. Fix
   $\log_2\Theta(G)<R<\log_2\beta(G)$ and $0<\varepsilon<1/2$. For all
   sufficiently small fixed $\rho\ge0$, the minimum blocklength at rate
   at least $R$ and maximal error at most $\varepsilon$ is of order
   $t^{-2}$ as $t\downarrow0$. This holds with $\rho>0$, hence with full
   support on fixed input, output and state alphabets.
4. **[proved]** A single terminating procedure given access only to successive
   approximations of the transition entries cannot answer capacity queries
   with a fixed positive promise gap on all such AVCs, even when the entries
   are rational and strictly positive. The exact integer input in the
   cataloged statement distinguishes the perturbation parameter $t=0$ from
   $t>0$ in the explicit family, so that statement remains open.

## Details

### 1. Appending a binary output

For any row selection $V$ in the definition of $U$, the maximal AVC error
bounds the maximal error on the memoryless channel $V$. For each transmitted
word, mix the states independently using the representations of its
symbol-specific rows. The fact that we may choose different mixtures for
different codewords uses maximal error over both message and state. The DMC
converse gives $C(W)\le\min_V\max_P I(P,V)=U(W)$, with the last equality
by the finite-dimensional minimax theorem (compact convex domains and
concavity in $P$, convexity in $V$). Also, $U$ is continuous on each fixed
set of alphabets. Parametrize $V$ by the same product of simplices of
state mixtures for every $W$ and use uniform continuity of mutual
information on the finite-dimensional probability simplices.

At $t=0$, the appended independent bit cannot increase the capacity.
For any augmented decoder and base output word $y$, let $g_m(y)$ be the
conditional probability of decoding $m$ over the independent bits. Define
a deterministic decoder that chooses $m$ if $g_m(y)>1/2$, and a default
message if no such $m$ exists. For each true $m$ and state sequence its
error probability is at most $\mathbb{P}\{g_m(Y)\le1/2\}\le
2\mathbb{E}[1-g_m(Y)]$. Ignoring the bit gives the reverse inequality
for capacity.

At $t>0$, every row in the hull for $x$ has appended-bit marginal
$\operatorname{Bern}(1/2+t a_x)$, so the hulls are pairwise disjoint.
Csiszár and Körner [4, Eq. (1.5) and Theorem 3] prove $C=U$ in this case.
Their operational definition takes the supremum of all-large-blocklength
rates with arbitrarily small rate slack. This gives the same capacity
with the catalog's floor convention by discarding messages at any
strictly smaller rate.

All row selections of $W_t$ have the form $V(y|x)B_t(b|x)$, where $B_t$
is the binary channel and $V$ ranges over the original row selections.
For every $P,V$, under this conditional product,
$$
0\le I(X;Y,B)-I(X;Y)
 =H(B|Y)-H(B|X)\le I(X;B)
 \le\sum_x P(x)D(B_t(\cdot|x)\|\operatorname{Bern}(1/2))
 \le\frac{t^2}{4\ln2}.
$$
The last step is $D_{\rm nats}\le\chi^2$ and $4(t a_x)^2\le t^2/4$.
Taking the minimum and maximum preserves the bounds. Continuity of $U$
and $C\le U$ give the envelope upper bound for *all* nearby channels,
and the family $W_t$ attains it along $t\downarrow0$. For the lower
semicontinuity needed in the continuity criterion, use [1, Claim 1].
For every real $r<C(W)$ with $r\ge0$, one fixed finite code certifies
a lower bound strictly above $r$ at maximal error below $1/4$. The
error of this code is a maximum of finitely many continuous functions
of the entries. Its error stays below $1/4$ and its lower bound stays
above $r$ in a neighborhood. At zero capacity lower semicontinuity
follows from nonnegativity.

### 2. The graph extremum and sharp zero-capacity jump

Use the label family $\mathcal{L}$ containing all edges and all singleton
vertices. The dual of the displayed linear program minimizes $\sum_{e}z_e$
over $z_e\ge 0$ with $a(x):=\sum_{e\ni x}z_e\ge1$. Take an optimum
and define the DMC $T(e|x)=\mathbf{1}_{x\in e} z_e/a(x)$ and the output
law $Q(e)=z_e/\beta(G)$. Then $D(T(\cdot|x)\|Q)=\log_2(\beta(G)/a(x))$.
The average of these divergences over $P$ is $I(P,T)+D(PT\|Q)$, so
$C_{\rm DMC}(T)\le\log_2\beta(G)$. For any $W$ having graph $G$,
choose a common row-hull point $q_e$ for each edge and any row-hull
point for each singleton. The channel $V= T q$, which postprocesses
label $e$ with law $q_e$, is an admissible row selection for $W$.
Data processing gives $U(W)\le\log_2\beta(G)$.

For attainment, let $W^G$ be the deterministic AVC where the jammer
can choose any label $e\ni x$ at input $x$. A finite state alphabet
consists of all selections of one incident label at each vertex.
The hull intersection graph and the support-overlap graph are both $G$.
Indeed, for distinct $x,x'$ the only possible common label is their
edge. Zero-error codes are exactly the independent sets of $G^{\boxtimes n}$.
At any maximal error below $1/2$, codes still must be independent since
the jammer can send both codewords to one common output, using a
different state sequence for each. Thus $C(W^G)=\log_2\Theta(G)$.

For an optimal primal vector $w$, put $P(x)=w_x/\beta(G)$. Every
row selection of $W^G$ has its $X$ posterior at label $e$ supported on
$e$. Since $P(e)\le1/\beta(G)$, its divergence from $P$ is at least
$-\log_2 P(e)\ge\log_2\beta(G)$ by conditioning $P$ on $e$.
This applies to each positive-probability label, so $I(P,V)$ is at
least $\log_2\beta(G)$ for every row selection $V$.

If $C(W)=0$, all the row hulls intersect pairwise by the classical
positivity condition. One way to see the needed direction is to
restrict to two disjoint hulls if they exist. The result of [4] gives
$C=U$ on this binary restriction, and compactness and mutual-information
positivity at the uniform input give $U>0$. Thus the graph at zero
capacity is complete. For $q\ge2$, summing the pair constraints and
using $w_x=1/2$ gives $\beta(K_q)=q/2$. The graph extremum bounds any
nearby capacity limsup by $\log_2(q/2)$, using continuity of $U$.

For strictly positive examples take $W^{K_q}$ and apply the common
output replacement of Claim 3 with rational $0<\rho<1$. The affine
map $p\mapsto(1-\rho)p+\rho\operatorname{Unif}(\mathcal L)$ is
injective and preserves all hull intersections and disjointness, so
the graph is still complete. Every two distinct length-$n$ codewords
can then be given the same output law by separate product state
mixtures, forcing maximal error at least $1/2$. Hence the capacity
at $t=0$ is zero. By continuity, $U$ for the contaminated base tends
to $\log_2(q/2)$ as $\rho\downarrow0$. Claim 1 attains this envelope
at each such base point. The transition entries on the entire
rational-parameter path are strictly positive.

### 3. Blocklength for the graph example

Use $\beta=\beta(G)>1$ and the primal law $P$ from Claim 2. At $t>0$,
two codewords whose vertex pairs are equal or adjacent at every
coordinate can still be given a common *label* law by separate state
mixtures. Under both mixtures the labels are independent of the
appended bits, and thus the total variation distance between the full
output laws is that between the product bit laws. Their bit parameters
are in $[1/2,3/4]$ and differ by at most $t/4$ at each position. Since
$D_{\rm nats}(\operatorname{Bern}(p)\|\operatorname{Bern}(p'))
\le(p-p')^2/[p'(1-p')]$, the full product divergence in nats is at
most $nt^2/3$. Pinsker bounds total variation by $t\sqrt{n/6}$. A test
that decodes both messages with error at most $\varepsilon$ requires
total variation at least $1-2\varepsilon$. Every code at rate
$R>\log_2\Theta(G)$ has a pair of this kind, allowing identical words
as a special case, since $\alpha(G^{\boxtimes n})\le\Theta(G)^n$.
The required blocklength therefore obeys
$$ n\ge\frac{6(1-2\varepsilon)^2}{t^2}. $$

For the upper bound, choose $R<R'<\log_2\beta$ and choose
$\gamma,\delta\in(0,1/2)$ such that
$$ F(u)=(1-u)\log_2\beta-h_2(u)>R'\qquad(u=\gamma,\delta). $$
Take any $0\le\rho<\gamma$. Draw $M=\lceil2^{nR'}\rceil$ independent
codewords from $P^n$. Given any output label word, a draw has at most
$\lfloor\gamma n\rfloor$ positions incompatible with the labels with
probability at most $2^{-nF(\gamma)}$. For a set of $j$ possible
exceptions, the other $n-j$ symbols must lie in sets of probability
at most $1/\beta$. Sum over exception sets and use
$\sum_{j\le un}\binom{n}{j}\le2^{nh_2(u)}$. The same argument with
singleton sets gives probability at most $2^{-nF(\delta)}$ that a draw
lies within Hamming distance $\lfloor\delta n\rfloor$ of any fixed word.

Choose an integer $L$ with
$(L+1)(F(\gamma)-R')>\log_2|\mathcal L|$. A union bound over label
words and $L+1$ distinct codeword indices shows that the probability
of any label word listing more than $L$ codewords tends to zero.
The expected number of indices with a neighbor within Hamming
distance $\lfloor\delta n\rfloor$ is at most
$M(M-1)2^{-nF(\delta)}=o(M)$. With probability tending to one, at most
half the indices are of this kind. Delete all of them. Thus for every
sufficiently large $n$ there is a code with at least $2^{nR}$ words,
minimum distance at least $\delta n$, and all lists of size at most
$L$. Restricting the code can only shrink the lists.

The deterministic decoder lists words with at most $\lfloor\gamma
n\rfloor$ incompatible labels and then maximizes binary likelihood
on the list, with any fixed tie rule and a default on an empty list.
For any sent word and deterministic state sequence, the transmitted
word misses the list with probability at most
$\exp[-2n(\gamma-\rho)^2]$ by Hoeffding on the independent contamination
indicators. The actual number of incompatibilities is at most the
number of contaminations. Conditional on the labels, the true bit
law is unaltered. For any listed competitor, the probability its bit
likelihood equals or exceeds the true likelihood is bounded by the
product of the per-coordinate affinities $A(p,p')=
\sqrt{pp'}+\sqrt{(1-p)(1-p')}$ by Markov's inequality on the square
root of the likelihood ratio. Cauchy–Schwarz gives
$|p-p'|\le\sqrt{1-A(p,p')^2}$, hence
$A(p,p')\le 1-(p-p')^2/2$. At distinct symbols
$|p-p'|\ge t/(4q)$. The resulting uniform maximal error bound is
$$
\exp[-2n(\gamma-\rho)^2]+(L-1)\exp[-n\delta t^2/(32q^2)].
$$
A sufficiently large constant times $t^{-2}$ suffices for the fixed
error target. For each fixed $t>0$ both terms also vanish for all
sufficiently large blocklengths. This construction uses neither
shared randomness nor sender observations beyond its chosen input.

### 4. What the discontinuity rules out

Take the complete three-vertex graph and choose $\rho>0$ rational
sufficiently small that $U(W^G_\rho)>1/4$. This can also be obtained
with the explicit parameters below. The capacity of the base
with the independent bit is zero. At every positive rational $t$
the capacity is at least $1/4$. For the query with threshold
$1/8$ and gap $1/16$, a procedure on approximation oracles must
give opposite answers at $0$ and at each $t>0$. On the base channel
let the oracle return the exact rational entries at every query.
A terminating procedure sees finitely many queried precisions on
this transcript. Take rational $t>0$ small enough that all those
answers are also valid approximations at the new channel, and
extend the finite transcript to a valid oracle for that channel.
The procedure gives the same answer, a contradiction.

The argument concerns the representation by precision requests.
It supplies neither a reduction from an undecidable discrete problem to
the exact weight queries nor an upper certificate for those queries.

## Verification

The proofs use [4] for the disjoint-hull coding theorem and otherwise
finite-dimensional convexity, Shannon's graph packing argument,
and product probability estimates. In particular, Claim 3 does not
depend on a quantitative version of [4]. The following exact
arithmetic check gives one set of positive-noise parameters for the
bounds in Claims 3–4. Here $q=3$, $\rho=1/64$, $\gamma=\delta=1/32$,
$R=1/4$, $R'=1/3$, and $L=96$. The identity for $b$ is
$b=2^{32F(1/32)}$, so all strict comparisons are between rationals.
The loop also checks normalization, full support and the common
label laws for the finite graph construction. It is a regression
check of these instances and constants.

```python
from fractions import Fraction as Q
from itertools import combinations

q, rho, list_limit = 3, Q(1, 64), 96
labels = [(x,) for x in range(q)] + list(combinations(range(q), 2))
gamma = Q(1, 32)
b = (Q(3, 2) * (1 - gamma)) ** 31 * gamma
assert rho < gamma and b ** 3 > 2 ** 32
comparison = 2 ** (32 * (list_limit + 1)) * len(labels) ** 96
assert b ** (3 * (list_limit + 1)) > comparison

def contaminated_row(selected):
    return tuple(
        (1 - rho if label == selected else 0) + rho / len(labels)
        for label in labels
    )

for exponent in range(9):
    label_marginals = {}
    t = Q(0) if exponent == 0 else Q(1, 2 ** exponent)
    for x in range(q):
        bit = Q(1, 2) + t * Q(x, 4 * q)
        for selected in labels:
            if x not in selected:
                continue
            row = tuple(
                probability * weight
                for probability in contaminated_row(selected)
                for weight in (1 - bit, bit)
            )
            assert sum(row) == 1 and min(row) > 0
            assert sum(row[1::2]) == bit
            label_marginals[x, selected] = tuple(
                left + right for left, right in zip(row[::2], row[1::2])
            )
    for x, y in combinations(range(q), 2):
        p = Q(1, 2) + t * Q(x, 4 * q)
        p_other = Q(1, 2) + t * Q(y, 4 * q)
        edge = (x, y)
        assert label_marginals[x, edge] == label_marginals[y, edge]
        assert (p - p_other) ** 2 <= t ** 2 / 16
        assert (p - p_other) ** 2 / (p_other * (1 - p_other)) <= t ** 2 / 3
print("Exact list, contamination, and likelihood-bound checks passed.")
```

## Dead ends and prior art

The exact-weight problem would be settled by a matching semidecision
procedure for strict upper capacity queries, in combination with [1].
Using continuity and a finite precision bound on the entries cannot
give such a procedure via a uniform modulus. The positive perturbations
and the base already differ by fixed capacity at arbitrarily close
transition entries. Also, the two-graph bounds in [1] give the value
at the unperturbed deterministic graph channel, but their upper bound
for $t>0$ is just $\log_2 q$. The least-favorable coupling in [2] is a
different sufficient condition for an exact capacity formula.

I checked the published [4, §§1 and 3], the deterministic graph
reduction [3], the discontinuity example and computability argument
of [5, Corollary 6 of the expanded version], and the distinction
between graph and approximate-channel input in [6, §§3 and 6]. I also
searched for “upper semicontinuous envelope arbitrarily varying
channel maximal error,” “maximal-error capacity discontinuity
Ahlswede,” and “row-convex capacity continuity maximum error AVC.”
The equality $C=U$ for disjoint hulls and the occurrence of
discontinuities are known. In particular, [5] gives a discontinuity
via a weak auxiliary channel and correlation-assisted coding. In
these sources I did not find the pointwise envelope with one
receiver bit on the original input alphabet, the sharp graph
linear program or zero-capacity extremum, or the matching
inverse-square blocklength statement for the deterministic model.

## References

- [1] `2026-12-02-codex-cat-finite.md`, finite-code lower certificates and the support/hull graph sandwich.
- [2] `2026-12-02-codex-open-entropy.md`, least-favorable channel under likelihood-ratio monotone couplings.
- [3] R. Ahlswede, “A note on the existence of the weak capacity for channels with arbitrarily varying channel probability functions and its relation to Shannon’s zero error capacity,” *Ann. Math. Statist.*, vol. 41, pp. 1027–1033, 1970. [Author archive](https://noah.nrw/ubbihs/download/pdf/5110944).
- [4] I. Csiszár and J. Körner, “On the capacity of the arbitrarily varying channel for maximum probability of error,” *Z. Wahrscheinlichkeitstheorie verw. Gebiete*, vol. 57, pp. 87–101, 1981. [Published article](https://doi.org/10.1007/BF00533715).
- [5] H. Boche, M. Cai, and N. Cai, “Message transmission over classical quantum channels with a jammer with side information, correlation as resource and common randomness generating,” *Proc. IEEE ISIT*, pp. 1722–1726, 2019. [Proceedings](https://doi.org/10.1109/ISIT.2019.8849329), [expanded author version with Corollary 6](https://arxiv.org/abs/1902.01764v2).
- [6] H. Boche and C. Deppe, “Computability of the zero-error capacity of noisy channels,” *Information*, vol. 16, no. 7, art. 571, 2025. [Published article](https://doi.org/10.3390/info16070571).
