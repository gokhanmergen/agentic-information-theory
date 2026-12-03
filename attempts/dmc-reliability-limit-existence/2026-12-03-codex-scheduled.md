---
problem: dmc-reliability-limit-existence
date: 2026-12-03
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

Independent symbol relabeling turns a hard-decision inner code, with optional confidence flags, into a symmetric channel for an outer code. For large inner alphabets I determine the optimal outer exponent of this averaged channel, uniformly in the number of confidence classes. This gives an inequality from the upper DMC reliability function to the lower one. Exact posterior confidence can improve the transfer over hard decisions alone.

## Approach

To try to show that the reliability limit exists, start with a sequence of
inner codes realizing the limsup and use each good code to build codes at
every sufficiently large length. Outer coding avoids the error accumulation
of uncoded repetition across independent messages. The calculation below
determines how much of the exponent this particular construction retains.

All logarithms are base two. The lower and upper branches are denoted by
$E_-(W,R)$ and $E_+(W,R)$, as in
[2026-12-02-codex-sync-reliability.md](2026-12-02-codex-sync-reliability.md).
The integer message counts and average error agree with the frozen Lean
statement. The results below are analytical partial results.

## Claims

1. **[proved]** Consider a channel $T$ on $q\ge3$ input labels that reports
   a label and a confidence class $j$, or an erasure. In class $j$ its total
   probabilities of reporting the correct label and an incorrect label are
   $c_j$ and $w_j$, independent of the input. An incorrect label is uniform
   among the $q-1$ alternatives. The erasure probability is $h$, so
   $h+\sum_j(c_j+w_j)=1$. Assume that after discarding unused outputs all
   entries are positive. Write $L=\log_2 q$ and $B=-\log_2 b$, where
   $$
   b=h+\frac{q-2}{q-1}\sum_j w_j
       +\frac{2}{\sqrt{q-1}}\sum_j\sqrt{c_jw_j}.
   $$
   For both reliability branches at any $0<u<L$ (defined by the
   same formulas even above capacity),
   $$
   (1-u/L)B-3\max\{1,B/L\}
   \ \le\ E_\pm(T,u)\ \le\ (1-u/L)B.                     \tag{1}
   $$
   A finite-block version below implies that for a sequence of such
   channels with $L_n/n\to r>0$, $B_n/n\to\beta$ and maximum row log-ratio
   $O(n)$, the exponent per inner use at outer rate $u_n/n\to R\in(0,r)$
   tends to $(1-R/r)\beta$ along every sequence of outer lengths tending
   to infinity.

2. **[proved]** Start with inner codes for any strictly positive DMC
   $W$, with $q_n$ equiprobable messages and $\log_2 q_n/n\to r>0$,
   along any sequence of inner lengths $n\to\infty$. Each inner decoder
   reports either an erasure or a guess and a finite confidence flag.
   Let $h_n,c_{n,j},w_{n,j}$ be the respective average probabilities of
   erasing, guessing correctly with flag $j$, and guessing incorrectly
   with flag $j$. With $b_n$ given by Claim 1, for $0<R<r$ below capacity,
   $$
   E_-(W,R)\ \ge\ (1-R/r)\limsup_n \frac{-\log_2 b_n}{n}.
                                                               \tag{2}
   $$
   For a fixed inner encoder and guess rule without erasures, the best
   coefficient in (2) among confidence flags is obtained by reporting
   the exact posterior probability of the chosen guess. In particular,
   using optimal inner hard decisions gives the unconditional relation
   $$
   E_-(W,R)\ \ge   \sup_{R<r<C(W)}
   (1-R/r)\min\!\left\{E_+(W,r),\frac{r+E_+(W,r)}2\right\}.
                                                               \tag{3}
   $$

## Details

### 1. Sharp large-alphabet outer exponent

For any two distinct inputs the rows have Bhattacharyya coefficient $b$.
The erasure contributes $h$, the labels other than the two inputs
contribute $(q-2)\sum_j w_j/(q-1)$, and the two input labels contribute
$2\sum_j\sqrt{c_jw_j/(q-1)}$. Write $p=\sum_jw_j$ and let
$d=\max_{x,x',z}|\log_2(T(z\mid x)/T(z\mid x'))|$, over the used outputs.
For outer length $m$ and $2\le M\le q^m$, put $u=(\log_2 M)/m$ and
$A=-m^{-1}\log_2 P_e^*(T,m,M)$.

**Converse.** Group the $M$ messages by their common prefix of length
$k=\lfloor\log_q(M/2)\rfloor$. Pair messages within each group, leaving
at most one unpaired per group. This produces at least
$(M-q^k)/2\ge M/4$ disjoint pairs. For each pair the sum of the
two conditional error probabilities of any decoder is at least the
overlap $\sum_z\min(P(z),Q(z))$ of their output laws. Indeed, at every
output the decoder can be correct for at most one of the two messages.

If the pair's codewords differ in $a\le m-k$ slots, their coefficient is
$b^a$. Under the distribution with density $\sqrt{PQ}/b^a$, the
log-likelihood ratio $\log_2(P/Q)$ has mean zero and variance at most
$m d^2$. The distribution is a product, and each differing slot is
symmetric under transposing the two input labels in the output. This
transposition negates that slot's log-likelihood ratio. Chebyshev's
inequality gives a set of tilted probability at least $3/4$ where
$|\log_2(P/Q)|\le2d\sqrt{m}$, also valid if $d=0$. On this set the ratio
of $\min(P,Q)$ to the tilted density is at least $b^a2^{-d\sqrt{m}}$.
Summing over the disjoint pairs and dividing by $M$ gives
$$
A\ \le\ (1-u/L)B+\frac{(1+1/L)B+\log_2(16/3)}{m}
                      +\frac{d}{\sqrt m}.                      \tag{4}
$$
Here $k\ge (\log_2 M)/L-1/L-1$. The proof allows repeated codewords.

**Achievability for $0<B\le L$.** Use Gallager random coding with
uniform inputs and $\rho=B/L\in(0,1]$. Writing
$s=1/(1+\rho)$, the expectation of the error of the independent codeword
ensemble is at most $M^\rho 2^{-mE_0(\rho)}$, where
$2^{-E_0(\rho)}=\sum_z[ q^{-1}\sum_x T(z\mid x)^s]^{1+\rho}$.
One obtains the bound by upper-bounding the error indicator by the
$\rho$-th power of the sum of likelihood ratios to power $s$, and
applying Jensen's inequality to the competing codewords, conditional on
the transmitted codeword and output. The uniform-input sum obeys
$$
\begin{aligned}
2^{-E_0(\rho)}
 &= h+q^{-\rho}\sum_j
     \left(c_j^s+(q-1)^{1-s}w_j^s\right)^{1+\rho}\\
 &\le 2^\rho(q^{-\rho}+p+h)\ \le\ 6b .
\end{aligned}
$$
The first inequality uses $(a+b)^{1+\rho}\le 2^\rho(a^{1+\rho}+b^{1+\rho})$,
and the second uses $q^{-\rho}=b$, $h+p\le2b$ for $q\ge3$.
Thus $A\ge(1-u/L)B-\log_2 6$.

**Achievability for $B\ge L$.** Draw $2M$ independent uniform
$q$-ary codewords. For $\rho=B/L\ge1$, the expected value of the
conditional sum $\sum_{j\ne i} b^{d_H(x_i,x_j)/\rho}$, averaged over
the codewords $i$, is at most
$$
2M\left(q^{-1}+(1-q^{-1})b^{1/\rho}\right)^m .
$$
Some codebook attains this average bound. At least $M$ of its codewords
have that conditional sum at most twice the bound. Keep $M$ such
codewords. Under maximum likelihood, each retained message's error is
bounded by the sum of its pairwise coefficients $b^{d_H(x_i,x_j)}$.
Since $\rho\ge1$, this is at most the $\rho$-th power of the retained
conditional sum above. Now $b^{1/\rho}=q^{-1}$, so
$A\ge(1-u/L)B-(1+2/m)B/L$. The case $B=0$ uses $A\ge0$ directly.

Taking $m\to\infty$ with $M=\lceil2^{mu}\rceil$ proves (1).
For the joint limit, the outer rate is $u_n=(\log_2 M_n)/m_n$,
where $m_n\to\infty$. Divide the finite bounds by $n$.
The two contributions from the finite converse tend to zero because
$B_n=O(n)$ and $d_n=O(n)$, and the finite achievability losses
divided by $n$ also tend to zero because $B_n/L_n$ is bounded.

### 2. Turning sparse good inner lengths into an all-length bound

For each outer slot draw an independent uniform permutation $\pi$ of the
inner message labels. For input $x$, encode inner label $\pi(x)$. Undo
$\pi$ on the guessed label at the decoder and keep the same flag or
erasure. After averaging over $\pi$, a correct label of class $j$ has
probability $c_{n,j}$ and each specified incorrect label has probability
$w_{n,j}/(q_n-1)$. For the latter identity the ordered images of two
distinct labels are uniform over all distinct ordered pairs. The
averaged channel is precisely $T_n$ of Claim 1. Independence of the
permutations and of the channel uses gives its product for any fixed
outer codeword. For an outer code and decoder designed for this
averaged channel, the error is the average over the permutation tuples
of the error of the corresponding concatenated codes. Fix one tuple
attaining at most that average. This is an ordinary deterministic code
and decoder on $W$. The converse in (1) concerns the product of the
averaged channels.

For each fixed $n$ with $\log_2 q_n>nR$, take an arbitrary total length
$t$, use $m=\lfloor t/n\rfloor$ outer slots, and pad the remainder with
fixed inputs whose outputs are ignored. The exact target
$M=\lceil2^{tR}\rceil$ satisfies $2\le M\le q_n^m$ eventually, and
$(\log_2 M)/m\to nR$. All used output columns of $T_n$ are positive
by positivity of $W$ and averaging. In fact the ratio between any
two rows in any used column of $T_n$ is at most $2^{nd_W}$, where
$d_W=\max_{x,x',y}|\log_2(W(y\mid x)/W(y\mid x'))|$. To see this,
write $T_n(z\mid x)$ as the average over permutations $\pi$ of the
sum of raw output probabilities over the inner outputs mapped to $z$
by the decoder and inverse permutation. For a fixed $\pi,z$ the set
of inner outputs in the sum is independent of $x$. Each raw output
probability changes by at most that ratio when the inner input changes
from the codeword of $\pi(x)$ to that of $\pi(x')$. Consequently $B_n\le nd_W/2$, since each
row ratio is at least $2^{-nd_W}$ and taking its square root and
averaging gives $b_n\ge 2^{-nd_W/2}$.

Applying the finite achievability estimates for $T_n$ and taking
$t\to\infty$ proves
$$
E_-(W,R)\ge
(1-nR/L_n)\frac{B_n}{n}-\frac{3}{n}\max\{1,B_n/L_n\}.
$$
Since $L_n/n\to r$, taking the limsup in $n$ proves (2).

For fixed inner encoder and decoder, and uniform inner message, put
$\theta(Y)=\Pr\{\text{guess is correct}\mid Y\}$. If the decoder always
guesses, $c_{n,j}=\mathbb E[\theta(Y)\mathbf1_{j}]$ and
$w_{n,j}=\mathbb E[(1-\theta(Y))\mathbf1_j]$ for flag $j$.
Cauchy–Schwarz in each class gives
$$
\sum_j\sqrt{c_{n,j}w_{n,j}}
   \ge \mathbb E\sqrt{\theta(Y)(1-\theta(Y))}.
$$
Equality holds when the flag is $\theta(Y)$, which has finitely many
values. The other terms in $b_n$ are fixed by the guess rule.

With no flags or erasures, $c=1-p_n$ and $w=p_n$. Along a subsequence of
optimal inner codes at rate $r$, the error exponent
$-\log_2 p_n/n\to E_+(W,r)>0$. The two terms in $b_n$ then have exponents
$E_+(W,r)$ and $(r+E_+(W,r))/2$, respectively. The exponent of their
sum converges to the smaller one. This proves (3) by (2).

The flags can strictly improve the outer exponent in Claim 1. For
$q_n=2^n$ and $p_n=2^{-2n}$, consider two classes with
$(c_1,w_1)=(p_n,p_n)$ and
$(c_2,w_2)=(1-2p_n-p_n^2,p_n^2)$ and no erasure. Here
$\sum_j\sqrt{c_jw_j}$ has exponent $2$, and $B_n/n\to2$. Merging the
classes leaves the same ordinary error probability $p_n+p_n^2$ but
gives $B_n/n\to3/2$. Both row log-ratios are $O(n)$. Thus at outer
rate $u_n/n\to R\in(0,1)$ the respective exponents per inner use
are $2(1-R)$ and $3(1-R)/2$.

## Verification

The finite-block proof checks both regimes $B\le L$ and $B\ge L$, the
case $B=0$, repeated codewords, discarded
unused confidence classes, and the ceiling in the original fixed-rate
message count. The bound is uniform in the number of flags, even when
using all exact posterior values. The two-class example is evaluated
analytically by its explicit powers of $2$. The following exact integer
check tests permutation averaging for a nonsymmetric table and the
prefix-pairing bound before Chebyshev for every ternary code of lengths
one and two, allowing repeated codewords. All 48,626 code checks passed,
as did the site build, catalog check, and frozen-statement lock. These checks
supplement the proof, which awaits independent review and Lean formalization.

```python
from collections import defaultdict
from itertools import combinations_with_replacement, permutations, product
from math import isqrt, prod

q = 3
labels = range(q)
outputs = range(7)  # two groups of three labels, then an erasure
raw = [(19, 11, 7, 3, 2, 1, 17),
       (5, 9, 17, 7, 9, 3, 10),
       (2, 8, 7, 11, 19, 3, 10)]  # divide by 60
perms = list(permutations(labels))
for x, z in product(labels, outputs):
    actual = sum(raw[pi[x]][z if z == 6 else (z // q) * q + pi[z % q]]
                 for pi in perms)
    if z == 6:
        expected = 2 * sum(row[z] for row in raw)
    elif z % q == x:
        expected = 2 * sum(raw[i][(z // q) * q + i] for i in labels)
    else:
        expected = sum(raw[i][(z // q) * q + j]
                       for i, j in product(labels, repeat=2) if i != j)
    assert actual == expected  # both numerators have denominator 6 * 60

# A symmetric table with c = (9, 49)/100, w = (18, 2)/100, h = 22/100.
table = [(9,) * q
         + tuple((49 if x == y else 1) for y in labels) + (22,)
         for x in labels]
count = 0
for m in (1, 2):
    words = list(product(labels, repeat=m))
    observations = list(product(outputs, repeat=m))
    scores = [tuple(prod(table[x][y] for x, y in zip(word, obs))
                    for obs in observations) for word in words]
    overlap = {}
    for i, j in product(range(len(words)), repeat=2):
        pair_products = [a * b for a, b in zip(scores[i], scores[j])]
        roots = [isqrt(t) for t in pair_products]
        assert all(r*r == t for r, t in zip(roots, pair_products))
        distance = sum(x != y for x, y in zip(words[i], words[j]))
        assert sum(roots) == 64**distance * 100**(m - distance)
        overlap[i, j] = sum(map(min, zip(scores[i], scores[j])))
    for size in range(2, len(words) + 1):
        prefix = max(k for k in range(m + 1) if 2 * q**k <= size)
        for code in combinations_with_replacement(range(len(words)), size):
            groups = defaultdict(list)
            for i in code:
                groups[words[i][:prefix]].append(i)
            pairs = [pair for group in groups.values()
                     for pair in zip(group[::2], group[1::2])]
            assert 4 * len(pairs) >= size
            error = size * 100**m - sum(max(scores[i][z] for i in code)
                                        for z in range(len(observations)))
            assert error >= sum(overlap[pair] for pair in pairs)
            count += 1
print(count)  # 48626
```

Forney's *Concatenated Codes*, §§2.2–2.3 and §5.2, already treats
confidence classes and analyzes an ideal symmetric hard-decision
superchannel. Section 5.2, equations (65)–(69), gives the unexpurgated
coefficient $(1-R/r)\min\{E,r\}$ for inner exponent $E$ at inner
rate $r$. The hard-decision case here recovers this when $E\le r$
and gives $(1-R/r)(E+r)/2$ when $E>r$, using classical Gallager
expurgation and matching it with a prefix-pairing converse in the
large-alphabet limit. This comparison is for the ideal averaged channel.
Forney's generalized minimum-distance decoding uses more information.
Vazquez-Vilar et al. give a finite converse for the symmetric
error/erasure channel and exact cases involving quasi-perfect codes.
Viaud and Kontoyiannis's Theorem 4.2 relates the upper branch to sample
complexity, with convergence conditional on reliability-limit existence.
Somekh-Baruch's DMC reliability upper bound also uses pairwise
symmetry, with a different partition and side information. The
contribution here is the matching all-rate large-alphabet exponent
for arbitrary numbers of confidence classes and its explicit lift
from a chosen subsequence of inner codes. Searches for “hard decision
ideal superchannel expurgated Forney,” “reliability function large
alphabet q-ary symmetric expurgated Singleton,” and “liminf limsup
concatenation reliability function DMC” did not turn up that combination.
No strict improvement over the best known single-letter achievability
bound for a specific fixed channel is claimed.

## Dead ends

The sharp averaged-channel calculation still loses the factor $1-R/r$.
Taking $r\downarrow R$ makes the transfer vanish. Holding $r>R$ fixed
retains the rate gap, and the transferred exponent need not approach
$E_+(W,R)$. The all-length limit question therefore remains open.
The rate-continuity and puncturing estimates in the earlier attempts
do not remove this loss. The matching converse identifies this loss for the averaged channel
even with optimal outer decoding and arbitrarily many confidence classes.

## References

- Prior attempts:
  [2026-12-02-codex-sync-reliability.md](2026-12-02-codex-sync-reliability.md)
  and [2026-12-02-codex-open-entropy.md](2026-12-02-codex-open-entropy.md).
- G. D. Forney, Jr., *Concatenated Codes*, MIT Research Laboratory of
  Electronics, Technical Report 440, 1965, §§2.2–2.3 and 5.2.
  [Primary report](https://ntrs.nasa.gov/api/citations/19660011586/downloads/19660011586.pdf).
- R. G. Gallager, *Information Theory and Reliable Communication*,
  Wiley, 1968, §§5.6–5.7.
  [Book](https://staibabussalamsula.ac.id/wp-content/uploads/2024/03/Information-Theory-and-Reliable-Communication-by-Robert-G.-Gallager-staibabussalamsula.ac_.id_.pdf#page=168).
- G. Vazquez-Vilar, A. Guillén i Fàbregas, and S. Verdú, “The Error
  Probability of Generalized Perfect Codes via the Meta-Converse,”
  *IEEE Trans. Inf. Theory*, 2019, §IV.
  [Author manuscript](https://api.repository.cam.ac.uk/server/api/core/bitstreams/2799795c-275a-4a7f-911d-bb569679c6b0/content).
- A. Somekh-Baruch, “An Upper Bound on the Reliability Function of
  Discrete Memoryless Channels,” *IEEE Trans. Inf. Theory*, vol. 70,
  no. 5, pp. 3059–3081, 2024. [DOI](https://doi.org/10.1109/TIT.2024.3369548),
  [preprint](https://arxiv.org/abs/2209.00968).
- T. Viaud and I. Kontoyiannis, “The Sample Complexity of Channel Coding,”
  preprint, 2026, Theorem 4.2.
  [arXiv:2611.21395](https://arxiv.org/html/2611.21395v1#S4.SS3).
