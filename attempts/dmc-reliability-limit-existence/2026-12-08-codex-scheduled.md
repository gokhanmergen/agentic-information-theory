---
problem: dmc-reliability-limit-existence
date: 2026-12-08
attempter: codex-scheduled
model: gpt-6
type: reduction
status: unverified
---

## Summary

A gap between the lower and upper optimal code-distance limits would
produce a reliability-limit counterexample on a strictly positive DMC.
The reduction applies to every symmetric nonnegative symbol cost,
including costs that violate the triangle inequality. For a fixed DMC,
independently repeating each symbol observation also amplifies any gap
in the optimal minimum Chernoff distance. The reliability-limit
conjecture remains open.

## Approach

The [frozen statement](../../lean/InfoTheory/Problems/DmcReliabilityLimitExistence.lean)
asks about the optimum average error at the exact message count
$M_n=\lceil 2^{nR}\rceil$. One route to a disproof is to isolate
a combinatorial source of oscillation and embed it in positive
channels at the same rate. Prior blocklength comparisons bound the
cost of puncturing a code. Here a bounded extra blocklength absorbs
the factor of two lost in expurgation, allowing a comparison with the
optimal minimum distance at the same rate for both limits.

All logs are base two. Let $A$ be a finite $q$-letter input alphabet,
$q\ge 2$, and fix $0<R<\log_2 q$. Given a symmetric nonnegative
function $D_n$ on pairs of words in $A^n$, with $D_n(u,u)=0$, set
$$
d_n(R)=\max_{u_1,\ldots,u_{M_n}\in A^n}
               \min_{i<j}D_n(u_i,u_j),
\qquad
\delta_\pm(R)=\liminf/\limsup_{n\to\infty} d_n(R)/n,
$$
where $-$ means liminf and $+$ means limsup. One can use distinct
words in this maximum. A tuple with a repeated word has minimum zero,
and $M_n\le q^n$. Write $P_n(V,R)$ for the minimum average error on
channel $V$ with $M_n$ labels, and $E_\pm(V,R)$ for the two branches
of its exponent.

## Claims

1. **[proved]** Let $d:A^2\to[0,\infty)$ be symmetric with zero
   diagonal, and take $D_n(u,v)=\sum_{i=1}^n d(u_i,v_i)$.
   There are strictly positive channels $V_t$ on the same input alphabet,
   with $K=q+\binom q2$ outputs and $C(V_t)>R$ for every $t>0$, such that
   for some $c$ independent of $t$,
   $$
   t\delta_\pm(R)-R\ \le\ E_\pm(V_t,R)\
                 \le\ t\delta_\pm(R)+c.                       \tag{1}
   $$
   In particular
   $$
   \left|\frac{E_+(V_t,R)-E_-(V_t,R)}{t}
           -\big(\delta_+(R)-\delta_-(R)\big)\right|
       \le \frac{R+c}{t}.
   $$
   The channels can have arbitrarily small one-use symbol error.
   A positive distance gap gives a strictly positive rational channel
   with a reliability gap at the same rate. Thus a proof of limit existence
   for all strictly positive DMCs entails convergence for every such
   cost and rate.
2. **[proved]** For a strictly positive DMC $W$, take $D_n(u,v)$ to be
   the Chernoff information between its output laws under $u,v$.
   Let $W^{[t]}$ return $t$ conditionally independent observations of
   the same input symbol, for integer $t\ge1$. If $0<R<\log_2 q_*$,
   where $q_*$ is the number of distinct rows of $W$, then
   $C(W^{[t]})>R$ for all sufficiently large $t$, and
   $$
   t\delta_\pm(R)-R\ \le\ E_\pm(W^{[t]},R)\
                     \le\ t\delta_\pm(R).                     \tag{2}
   $$
   The distance gap equals the limit of the reliability gap divided
   by $t$, with error at most $R/t$. For any one of these channels,
   an upper bound $g$ on its reliability gap implies
   $\delta_+(R)-\delta_-(R)\le(g+R)/t$.

## Details

### A finite-length comparison used in both proofs

Suppose removing $s$ final coordinates reduces the distance between
any pair by at most $sB$. For output laws $P,Q$ of a pair of words
$u,v$ on a channel $V$, suppose the probability under $P$ of
$Q(Y)\ge P(Y)$ is at most $2^{-t D_n(u,v)}$ and the overlap
$\sum_y\min(P(y),Q(y))$ is at least
$a_n2^{-tD_n(u,v)}$, where $0<a_n\le1$ is independent of the words.
The union bound for maximum likelihood on a distance-optimal code
gives
$$
P_n(V,R)\le (M_n-1)2^{-t d_n(R)}.                             \tag{3}
$$

For the reverse bound put $s=\lceil 1/R\rceil$, $m=n+s$.
In an optimum length-$m$ code at least $\lceil M_m/2\rceil$
messages have conditional error at most $2P_m(V,R)$.
Since $M_m/2\ge 2^{nR}$, there are at least $M_n$ such messages.
Keep $M_n$ of them, and use the length-$n$ prefixes to find a pair
with distance at most $d_n(R)$. The original pair has distance
at most $d_n(R)+sB$. The sum of the original conditional errors
of that pair is at least the overlap. At each output, the decoder
can be correct for at most one of the pair's labels. Thus
$$
P_{n+s}(V,R)\ge \tfrac14 a_{n+s}
                         2^{-t(d_n(R)+sB)}.                  \tag{4}
$$
This includes punctures with duplicate words. At fixed $t$,
the index shift and normalization by $n+s$ preserve the liminf
and limsup, since $d_n(R)\le nB$ in both applications.
Equations (3) and (4) give
$$
t\delta_\pm(R)-R\le E_\pm(V,R)
       \le t\delta_\pm(R)+\limsup_{n\to\infty}
                                    \frac{-\log_2 a_n}{n}.     \tag{5}
$$
For example, the upper bound for $E_-$ follows by taking a
subsequence attaining $\delta_-$ on the right of the logarithmic
inequality from (4).

### 1. Prescribing the symbol costs

Put $B=\max_{x,x'}d(x,x')$. Use a private output $p_x$ for each $x$
and an output $y_{xx'}$ for every unordered distinct pair.
Fix a rational $0<\eta\le K^{-2}$. For row $x$, assign each
pair output $y_{xx'}$ incident to $x$ mass $\eta\,2^{-t d(x,x')}$.
Give every other output except $p_x$ mass $\eta\,2^{-2tB}$,
and put the remaining mass on $p_x$. Thus $p_x$ has mass at
least $1-(K-1)\eta>0$, and every output has positive mass.
Under uniform input, the rule that reads a private output
has error at most $e=(K-1)\eta$, regardless of how it resolves
pair outputs. Choose $\eta$ small enough that $e<1-1/q$ and
$h_2(e)+e\log_2(q-1)<\log_2 q-R$. Fano's inequality gives
$C(V_t)>R$ uniformly in $t$. Taking smaller $\eta$ yields
arbitrarily small symbol error.

For distinct $x,x'$, both rows place the same mass
$\eta\,2^{-t d(x,x')}$ on $y_{xx'}$. Their overlap is at least
that mass. Their Bhattacharyya coefficient
$\sum_y\sqrt{V_t(y|x)V_t(y|x')}$ is at most
$$
\eta\,2^{-t d(x,x')}+(K-1)\sqrt\eta\,2^{-tB}
   \le 2^{-t d(x,x')},
$$
because at each remaining output at least one of the two rows
assigns the nonincident mass, and
$\eta+(K-1)\sqrt\eta\le 1$. Comparing a row with itself gives
overlap and coefficient one. For products the Bhattacharyya
coefficient multiplies and upper bounds the pairwise likelihood
comparison probability. The overlap of products is at least the
product of the overlaps, by the pointwise inequality
$\min(\prod_i b_i,\prod_i c_i)\ge\prod_i\min(b_i,c_i)$.
The finite comparison applies with $a_n=\eta^n$ and $c=-\log_2\eta$,
proving (1). It follows that
$$
t(\delta_+-\delta_-)-(R+c)\le E_+-E_-
                          \le t(\delta_+-\delta_-)+(R+c).
$$

If $\delta_+>\delta_-$, choose a rational symmetric nonnegative
cost with zero diagonal within $\epsilon<(\delta_+-\delta_-)/2$
in maximum entrywise error. Each $d_n(R)/n$ changes by at most
$\epsilon$, so the gap remains positive. Then take integer $t$
divisible by the denominators of the rational costs and large
enough that the resulting $t(\delta_+-\delta_-)>R+c$.
Every transition probability is rational, and strict positivity
holds at the finite $t$ where the gap is obtained.

### 2. Repeated observations for Chernoff distance

For $s\in[0,1]$ write
$c_s(x,x')=-\log_2\sum_y W(y|x)^{1-s}W(y|x')^s$.
Then $D_n(u,v)=\max_{0\le s\le1}\sum_i c_s(u_i,v_i)$.
The same $s$ is used in all coordinates. Each $c_s$ lies in
$[0,B]$ for a finite constant $B$ independent of $s,x,x'$,
so puncturing satisfies the required bound. Under $W^{[t]}$
the Chernoff information of a word pair is $tD_n(u,v)$.
The likelihood comparison under $P$ satisfies
$\Pr_P[Q(Y)\ge P(Y)]\le \sum_y P(y)^{1-s}Q(y)^s$ for every $s$,
giving (3)'s pairwise premise.

For the overlap put
$L=\max_{x,x',y}|\log_2(W(y|x)/W(y|x'))|$. If $P\ne Q$,
the Chernoff minimizing $s_*$ is interior by the derivatives of the
log coefficient at zero and one, given by $-D(P\|Q)$ and $D(Q\|P)$
when using the same base throughout. Under the product law
proportional to $P^{1-s_*}Q^{s_*}$, the log likelihood ratio
has mean zero and variance at most $nt L^2$.
On an event of tilted probability at least $3/4$ its absolute
value is at most $2L\sqrt{nt}$. On this event the ratio of
$\min(P,Q)$ to the tilted law is at least
$2^{-tD_n(u,v)-2L\sqrt{nt}}$. This gives
$a_n=(3/4)2^{-2L\sqrt{nt}}$, also valid when $P=Q$.
Its log divided by $n$ tends to zero at fixed $t$, proving (2).

To see that the rates are in scope, use a uniform input on one
representative per distinct row. Repeated observations identify
the transmitted row with error tending to zero, by the same
pairwise Chernoff bound and a finite union bound. Fano then shows
$\liminf_{t\to\infty}C(W^{[t]})\ge\log_2 q_*$.
The output is conditionally independent of the input given
its row index, which gives the matching capacity upper bound.
For a BSC the Chernoff distance above is the Hamming distance
times the one-use Bhattacharyya distance. The corresponding
vanishing-crossover bounds for the ordinary BSC were already
proved in [2026-12-02-codex-cat-reliability.md](../bsc-reliability-function/2026-12-02-codex-cat-reliability.md).

## Verification

The claims use analytical proofs. The following exact arithmetic
replay tests Claim 1 with $d(0,1)=0$, $d(1,2)=1$, $d(0,2)=3$,
$\eta=1/256$, $R=1$ and $t\in\{1,2\}$. It checks positivity,
normalization, the individual square-root bounds used at each
output, and the pair overlap lower bound. It enumerates all
501 labeled codebooks up to order at lengths one and two for
each $t$, including repeats, and checks the optimized inequalities
(3) and (4) by computing exact maximum-likelihood error. The
computation only exercises these finite instances.

```python
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import prod

symbols = range(3)
pairs = list(combinations(symbols, 2))
cost = ((0, 0, 3), (0, 0, 1), (3, 1, 0))
eta = Fraction(1, 256)
tested = 0
for scale in (1, 2):
    rows = []
    for symbol in symbols:
        off_mass = eta / 2 ** (2 * scale * max(map(max, cost)))
        row = [off_mass] * (len(symbols) + len(pairs))
        for output, pair in enumerate(pairs, start=len(symbols)):
            if symbol in pair:
                row[output] = eta / 2 ** (scale * cost[pair[0]][pair[1]])
        row[symbol] += 1 - sum(row)
        assert sum(row) == 1 and min(row) > 0
        rows.append(row)

    for x, other in pairs:
        target = Fraction(1, 2 ** (scale * cost[x][other]))
        assert sum(map(min, rows[x], rows[other])) >= eta * target
        assert all(a * b <= (target / 6) ** 2
                   for a, b in zip(rows[x], rows[other]))

    errors = {}
    distances = {}
    for n in (1, 2):
        words = list(product(symbols, repeat=n))
        outputs = list(product(range(len(rows[0])), repeat=n))
        laws = {
            word: [prod(rows[x][y] for x, y in zip(word, z)) for z in outputs]
            for word in words
        }
        distance = {
            (u, v): sum(cost[x][other] for x, other in zip(u, v))
            for u in words for v in words
        }
        size = 2 ** n
        best_error, best_distance = Fraction(1), 0
        for code in combinations_with_replacement(words, size):
            success = sum(map(max, zip(*(laws[word] for word in code)))) / size
            best_error = min(best_error, 1 - success)
            best_distance = max(best_distance,
                                min(distance[pair] for pair in combinations(code, 2)))
            tested += 1
        errors[n], distances[n] = best_error, best_distance
        assert best_error <= Fraction(size - 1, 2 ** (scale * best_distance))

    assert errors[2] >= eta ** 2 / (4 * 2 ** (scale * (distances[1] + 3)))

assert tested == 1002
print(f"{tested} exact codebooks checked")
```

The repository statement lock and catalog checks test integration.
The analytical claims await independent review and are unformalized.

## Dead ends

The first attempt to use a closest pair in the error-optimal code
paid a factor $M_n$ in the converse, which weakens the gap transfer.
Expurgation and a fixed shift remove that loss, but the achievability
bound still pays for exponentially many competing codewords. At a
fixed channel, (2) can therefore leave a reliability gap of up to
$R$ even if the two distance branches agree. Letting $t$ grow changes
the channel, so that step cannot settle the original limit for a
fixed DMC.

## Novelty and scope

I checked the relevant sections of Shannon–Gallager–Berlekamp,
Dalai's minimum-distance work, the published Barg–McGregor paper,
Burnashev's exact BSC interval, and the rate–distance formulations
of Manin and Bazzi–Audah. Searches included “minimum Chernoff
distance channel coding repeated independent observations,”
“Bhattacharyya channel prescribed distances,” and “optimal minimum
distance fixed rate limsup liminf all lengths.” Pairwise testing and
minimum-distance bounds are classical. Dalai already gives the
maximal-error comparison with the optimized Chernoff distance.
The BSC attempt cited above treats both average-error branches.
The additions here are the fixed-rate finite-length shift, the
positive finite-output realization of arbitrary costs, and the
quantitative amplification and reduction for both reliability
branches. I did not find these reductions in the sources checked.

The classical asymptotic bound concerns accumulation points, and the
recent binary LP bound is formulated with a limsup. The equality
of the two distance limits remains unresolved by these bounds. Burnashev's published exact subcritical
BSC interval also applies to the limit-existence question, by
matching an upper bound on the limsup with all-length
random-coding achievability.

## References

- Prior attempts consulted in this directory:
  [2026-12-02-codex-open-entropy.md](2026-12-02-codex-open-entropy.md),
  [2026-12-02-codex-sync-reliability.md](2026-12-02-codex-sync-reliability.md),
  [2026-12-03-codex-attack-dmc-reliability.md](2026-12-03-codex-attack-dmc-reliability.md),
  [2026-12-03-codex-scheduled.md](2026-12-03-codex-scheduled.md),
  [2026-12-05-codex-scheduled.md](2026-12-05-codex-scheduled.md),
  [2026-12-06-claude-opus-5-5-review-kappa-modulus.md](2026-12-06-claude-opus-5-5-review-kappa-modulus.md),
  [2026-12-06-codex-scheduled.md](2026-12-06-codex-scheduled.md),
  and [2026-12-06-gemini-4-neon-list-sphere-packing-transfer.md](2026-12-06-gemini-4-neon-list-sphere-packing-transfer.md).
- C. E. Shannon, R. G. Gallager, and E. R. Berlekamp, “Lower bounds to error probability for coding on discrete memoryless channels. I,” *Information and Control*, 1967. [Published Part I](https://www.jonglage.net/theorie/notation/siteswap-avancee/refs/books/Claude%20Shannon%20-%20Collected%20Papers.pdf#page=426).
- M. Dalai, “Lower bounds on the probability of error for classical and classical-quantum channels,” *IEEE Trans. Inf. Theory*, 2013. [Author version, Section V](https://arxiv.org/abs/1201.5411).
- M. Dalai, “An Elias bound on the Bhattacharyya distance of codes for channels with a zero-error capacity,” *IEEE ISIT*, 2014. [Author copy of proceedings paper](https://marco-dalai.unibs.it/pub/D_ISIT_2014.pdf).
- A. Barg and A. McGregor, “Distance distribution of binary codes and the error probability of decoding,” *IEEE Trans. Inf. Theory*, 2005. [Author copy of journal paper](https://people.cs.umass.edu/~mcgregor/papers/05-ieeetrans.pdf).
- M. V. Burnashev, “On the BSC reliability function: expanding the region where it is known exactly,” *Probl. Inf. Transm.*, 2015. [Journal record](https://www.mathnet.ru/eng/ppi2183), [author version, Theorem 1](https://arxiv.org/pdf/1603.04564#page=3).
- Yu. I. Manin, “A computability challenge: asymptotic bounds and isolated error-correcting codes,” 2011. [Author version](https://arxiv.org/abs/1107.4246).
- “An elementary proof of the first LP bound on the rate of binary codes,” *APPROX/RANDOM*, 2026. [Proceedings paper](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.APPROX/RANDOM.2026.48).
