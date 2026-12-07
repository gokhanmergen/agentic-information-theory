---
problem: dmc-reliability-limit-existence
date: 2026-12-06
attempter: codex-scheduled
model: gpt-6
type: new-bound
status: unverified
---

## Summary

A conditional-type cover gives a channel-dependent puncturing bound for any strictly positive discrete memoryless channel. It charges deleted symbols by their actual Chernoff costs and gives a polynomial prefactor in the finite-block estimate. For an explicit positive ternary-input channel with three noncollinear rows, it strictly improves the rate modulus obtained by optimizing over all ordinary Hamming anticodes in the earlier puncturing bound. The general reliability limit remains open.

## Approach

The frozen statement asks whether the liminf and limsup of the optimum average-error exponent agree at every fixed rate below capacity. I tried to close this gap by transferring a good longer code to a shorter blocklength at the same rate. The Hamming-anticode argument in [2026-12-05-codex-scheduled.md](2026-12-05-codex-scheduled.md) bounds each changed suffix symbol by the same cost. A conditional-type class lets us charge close rows less while still bounding every pair in the class. The covering rate is measured by mutual information, and the worst pair in each class is determined by a transportation problem.

Write $P_n(M)=P_e^*(W,n,M)$, $e_n(r)=-n^{-1}\log_2 P_n(\lceil 2^{nr}\rceil)$ and $E_-(r),E_+(r)$ for its liminf and limsup. Assume $W>0$ with input alphabet $\mathcal X$ of size $q\ge2$ and output alphabet $\mathcal Y$ of size $v$. All logarithms are base two except $\ln$. Set
$$
 c_s(x,x')=-\log_2\sum_y W(y\mid x)^s W(y\mid x')^{1-s}
 \qquad(0\le s\le1),
 \quad B=\max_{s,x,x'}c_s(x,x').
$$
For a law $J$ on $\mathcal X\times\mathcal U$, let
$$
 D_W(J)=\max_{0\le s\le1}
 \max_{\substack{\pi_{XU}=J\\\pi_{X'U}=J}}
 \sum_{x,x',u}\pi(x,x',u)c_s(x,x').
$$
Here $\pi$ is a law on $(X,X',U)$. For a fixed auxiliary alphabet of size $a\ge1$, define
$$
 F_a(\kappa)=\sup_{p\in\Delta(\mathcal X)}
 \min_{\substack{J_X=p\\I_J(X;U)\le\kappa}}D_W(J),
 \qquad \kappa\ge0.
$$
The minimization is nonempty by taking $U$ constant.

## Claims

1. **[proved]** For every $k\ge1$ and each length-$k$ input type $p$, choose a joint type $J_p$ of length $k$ with $X$ marginal $p$. Write $I_* =\max_p I_{J_p}(X;U)$ and $D_* = \max_p D_W(J_p)$. There is a cover of the suffix space by at most
   $$L_k=\left\lceil (k\ln q+2)(k+1)^{qa+q}2^{k I_*}\right\rceil$$
   conditional-type classes whose minimum within-class testing overlap is at least $\beta_k=c_W(k+1)^{-q^2v}2^{-kD_*}$, for a constant $c_W>0$ depending only on $W$. For any $n\ge0$ and $2\le M'\le M$,
   $$
   P_{n+k}(M)\ge
   \left(1-\frac{L_k(M'-1)}M\right)_+\beta_k P_n(M').
   \tag{1}
   $$
   In each full conditional-type class, the worst-pair Chernoff information is exactly $kD_W(J_p)$.
2. **[proved]** For either reliability branch and $0\le\kappa<r<R<C(W)$,
   $$
   0\le E_\pm(r)-E_\pm(R)
   \le (R-r)\frac{F_a(\kappa)-E_\pm(r)}{r-\kappa},
   \qquad E_\pm(r)\le F_a(\kappa).
   \tag{2}
   $$
   At any fixed $R>\kappa$ below capacity, put $U_*=E_+(R)$ and $\Delta=U_*-E_-(R)$. If $0<\epsilon<\Delta$ and $\theta(F_a(\kappa)-U_*+\epsilon)<\Delta-\epsilon$, then arbitrarily large $n$ have $e_m(R)<U_*-\epsilon$ for all integers $n\le m\le(1+\theta)n$.
3. **[proved]** For binary inputs and every auxiliary size $a\ge2$, the conditional-type method gives exactly $F_a(\kappa)=2b\,h_2^{-1}(1-\kappa)$ for $0\le\kappa\le1$, where $b=c_{1/2}(0,1)$ and the entropy inverse takes values in $[0,1/2]$.
4. **[proved]** For the channel with rows $(4000,4000,2000)$, $(4001,3999,2000)$ and $(1000,1000,8000)$ divided by $10{,}000$, take $r=1/16$. At every $r<R<C(W)$ and for both branches, a choice with $a=2$ in (2) gives a strictly smaller bound on $E_\pm(r)-E_\pm(R)$ than optimization over all translated ternary Hamming anticodes charged at $B_{\rm cyc}$ per differing coordinate, as in Claim 1 of the December 5 attempt.

## Details

### 1. Covering and testing

Fix a joint type $J$ with $X$ marginal $p$. For any $x^k$ of type $p$, a uniform center $u^k$ of type $J_U$ has joint type $J$ with it with probability at least $(k+1)^{-qa}2^{-kI_J(X;U)}$. This is the ratio of the conditional-type class size to the center type class size, by the usual multinomial bounds $|T_Q|\le2^{mH(Q)}$ and $|T_Q|\ge(m+1)^{-|\operatorname{alphabet}(Q)|}2^{mH(Q)}$. Taking the ceiling of $k\ln q+1$ divided by this lower bound as the number of independent centers makes the union bound on any uncovered word strictly less than one. Summing the resulting covering sizes over at most $(k+1)^q$ types gives $L_k$.

Two words in the class of a given center have a joint triple type feasible for $D_W(J)$. Their product-output Chernoff information is consequently at most $kD_W(J)$. For the reverse, take a maximizing $s$. At each $u$, the optimization over $k\pi(\cdot,\cdot,u)$ is a transportation linear program with integer margins. Each such program has an integral optimum. One way to see this is that the bipartite support of an extreme point is acyclic, since a cycle admits alternating signed perturbations. Removing leaves successively then gives integral entries from the margins. Assigning the resulting symbol pairs to the coordinates with the corresponding $u$ realizes both words and attains Chernoff information $kD_W(J)$.

The following testing estimate holds uniformly for any two length-$k$ input words with output laws $P,Q$. Let $C(P,Q)=-\log_2\min_s\sum_z P(z)^sQ(z)^{1-s}$. Then
$$
 c_W(k+1)^{-q^2v}2^{-C(P,Q)}
 \le \sum_z\min(P(z),Q(z))
 \le 2^{-C(P,Q)}.
 \tag{3}
$$
The upper estimate is pointwise. For the lower estimate let $s_*$ minimize the Chernoff coefficient. If $P\ne Q$ the derivative signs at 0 and 1, given by the two relative entropies, make $s_*$ interior. Under the product tilt proportional to $P^{s_*}Q^{1-s_*}$, the log likelihood ratio has mean zero. If $P=Q$, take $s_*=1/2$ and the mean is again zero. Group coordinates by their ordered input pair $(x,x')$. For each nonempty group of size $N$, round its tilted output law $T$ to a type $\widehat T$ with all count deviations at most one. All tilted probabilities are at least $w_* = \min_{x,y} W(y\mid x)>0$ by Hölder's inequality. The event that the empirical output laws equal the rounded types has probability at least $(k+1)^{-q^2v}\exp(-q^2v/w_*)$ under the tilt. Indeed, in each group the multinomial lower bound gives $(N+1)^{-v}\exp(-N\,\mathrm{KL}_e(\widehat T\|T))$, where $\mathrm{KL}_e$ uses natural logs, and $N\,\mathrm{KL}_e(\widehat T\|T)\le N\sum_y(\widehat T(y)-T(y))^2/T(y)\le v/w_*$. On the event the absolute base-two log likelihood ratio is at most $q^2v d_W$, where $d_W=\max_{x,x',y}|\log_2(W(y\mid x)/W(y\mid x'))|$. This follows by comparing the rounded counts to the mean-zero tilted counts. The pointwise ratio of $\min(P,Q)$ to the tilted density on the event is at least $2^{-C(P,Q)-q^2v d_W}$. This proves (3) with $c_W=\exp(-q^2v/w_*)2^{-q^2v d_W}$. In particular the worst overlap within a full conditional-type class is determined by $D_W(J)$ up to the displayed polynomial and constant.

Assign each long-code label to one cover class containing its suffix. For a group of $g\ge M'$ labels, use the uniform prior on these labels and consider the prefix posterior $p_i$. Choose an index $i_0$ with largest mass, and write $V_i$ for the suffix output law of label $i$. For each suffix output $z$, set $b_i=p_i V_i(z)$. Then $\sum_i b_i-\max_i b_i\ge\sum_{i\ne i_0}\min(b_i,b_{i_0})$. If the maximizing index differs from $i_0$, its term on the right is at most the retained $b_{i_0}$, and every other term is at most its own retained weight. Summing over $z$ lower bounds the posterior error after the suffix by $\beta_k(1-p_{i_0})$. Its average over the prefix yields $\beta_kP_n(g)\ge\beta_kP_n(M')$ for the optimal decoder restricted to the group. An unrestricted decoder used on those labels has error at least as high. At most $L_k(M'-1)$ labels are in smaller groups. This proves (1) after minimizing over long codes. The argument allows duplicate codewords and takes $P_0(M')=1-1/M'$.

### 2. Rate and blocklength comparisons

The transport maximum is continuous in $J$, uniformly over the compact joint-law simplex. To see this, for each auxiliary symbol cut mass from the rows and then columns of an old coupling until both marginals are bounded by the new ones. The mass cut is at most twice the total excess of the old margins over the new margins on $\mathcal X\times\mathcal U$. Fill the residual marginals with any coupling. For each $s$ the objective changes by at most $B$ times the cut mass, since its entries lie in $[0,B]$. Interchange the old and new laws for the reverse estimate. Mutual information is also uniformly continuous on these finite alphabets. For each empirical $p$, choose a minimizing $J$ in the definition of $F_a$ with $J_X=p$. Round separately within the $X$ counts to produce a joint type $J_p$ with exact $X$ marginal and an $\ell_1$ discrepancy at most $qa/k$. The construction of Claim 1 thus gives $\log_2 L_k\le k\kappa+o(k)$ and $-\log_2\beta_k\le kF_a(\kappa)+o(k)$ uniformly over the suffix types.

Set $m=n+k$, $M=\lceil2^{mr}\rceil$, and $M'=\lceil2^{nR}\rceil$. Whenever $mr-nR-k\kappa$ has positive linear slack in $k\to\infty$, the factor involving $L_k$ in (1) is eventually at least $1/2$, since $M'-1\le 2^{nR}$. Hence
$$
 n e_n(R)\ge m e_m(r)-kF_a(\kappa)-o(k).
 \tag{4}
$$
For the liminf use $m=\lceil\gamma n\rceil$ with $\gamma>(R-\kappa)/(r-\kappa)$. For the limsup take a sequence of good $m$ and set $n=\lfloor m/\gamma\rfloor$. Dividing by $n$ and letting $\gamma$ decrease to $(R-\kappa)/(r-\kappa)$ proves (2), using monotonicity in message count. For the ceiling $E_\pm(r)\le F_a(\kappa)$ apply (1) with $n=0$, $M'=2$ and $M=\lceil2^{kr}\rceil$.

For the gap conclusion, use (4) at the same rate on both sides. Its error can be bounded by $o(n)$ uniformly for $0\le k\le\theta n$. The large $k$ have slack $k(R-\kappa)$ and the finitely many small $k$ use a bounded loss from (3), with a single suffix group. At a sequence of $n$ tending to the liminf, a good $m$ in the indicated interval would imply
$$
 e_n(R)\ge U_*-\epsilon-\theta(F_a(\kappa)-U_*+\epsilon)-o(1)>E_-(R),
$$
with a positive limiting margin. This contradicts convergence along that sequence.

### 3. The binary cost

For fixed $J$, let $e=\sum_u\min\{J(0,u),J(1,u)\}$. A coupling in a column $u$ has both off-diagonal entries equal, with maximum equal to the smaller marginal entry. These maxima can be attained in every column simultaneously. Concavity and symmetry of $c_s(0,1)+c_s(1,0)$ give $D_W(J)=2be$. If $X$ is uniform, then $I(X;U)\le\kappa$ implies $1-\kappa\le H(X\mid U)\le h_2(e)$, by concavity of binary entropy applied to the conditional probabilities of a MAP error. Thus the supremum over $p$ is at least $2b\,h_2^{-1}(1-\kappa)$. Conversely, for every $p$ take $U=X\oplus N_t$ with independent noise of probability $t=h_2^{-1}(1-\kappa)$. Then $I(X;U)\le1-h_2(t)=\kappa$ and the MAP error given $U$ is at most $t$. This proves equality, also at both endpoints. Thus enlarging the auxiliary alphabet within this method gives the same binary bound as the Hamming balls of the December 5 attempt.

### 4. A strict improvement over ordinary Hamming anticodes

Collapse inputs 0 and 1 to the first row and retain input 2. Let $g(0)=g(1)=0$, $g(2)=1$ be the resulting binary label. The two rows in the collapsed channel have Bhattacharyya distance $b=\log_2(5/4)$, as their coefficient is $4/5$. The rowwise multiplicative perturbation has absolute base-two log ratio at most $\delta=\log_2(4000/3999)$. Consequently all pair costs $c_s$ of the ternary channel are at most those of the collapsed channel plus $\delta$. This follows by bounding the ratio of the corresponding summands below by $2^{-s\delta-(1-s)\delta}$.

For any $p$ choose $U=g(X)\oplus N_t$, with independent Bernoulli-$t$ noise, $0<t<1/2$. Then $I_J(X;U)\le1-h_2(t)$. For any coupling in $D_W(J)$, the event $g(X)\ne g(X')$ has probability at most $2t$, by the two mismatch probabilities with $U$. The two mismatch directions have equal probability since the two marginals of $g(X),g(X')$ agree. For the collapsed channel the function $c_s(0,1)+c_s(1,0)$ is concave and symmetric around $1/2$, so its maximum is $2b$. Thus
$$
 F_2(1-h_2(t))\le 2tb+\delta. \tag{5}
$$

For comparison, the Ahlswede–Khachatrian diametric theorem gives the maximum size of a ternary length-$k$ set of Hamming diameter at most $D<k$ as the maximum, over allowed integers $i\ge0$, of
$$
 3^{k-l}\sum_{j=0}^i\binom lj 2^j,\qquad l=k-D+2i\le k.
$$
Each sum is at most $4^i(3/2)^l$ by multiplying its terms by $(1/4)^j$ before extending the sum to all $j\le l$. Thus every such anticode has size at most $3^k2^{-(k-D)}$. This holds also at $D=k$ by the whole-space bound. An anticode with relative covering cost $\kappa$ in the translated scheme therefore needs relative diameter at least $1-\kappa$ asymptotically. The scheme of the December 5 attempt charges at least $(1-\kappa)B_{\rm cyc}$ for that diameter, where $B_{\rm cyc}$ is its maximum directed-cycle mean Chernoff cost. In particular $B_{\rm cyc}\ge b$ by the two-cycle on inputs 0 and 2.

Put $r=1/16$ and $E=E_\pm(r)$. The binary subchannel gives capacity at least $1-h_2(1/5)>1/4$. At $t=3/8$, $1-h_2(t)<9/160<r$ and $\delta<b/128$, so (2) and (5) give $E\le3b/4+\delta < (1-r)B_{\rm cyc}$. At any $\kappa<r$ the Hamming-anticode slope consequently obeys
$$
 \frac{(1-\kappa)B_{\rm cyc}-E}{r-\kappa}
 \ge \frac{B_{\rm cyc}-E}{r}.
$$
The full suffix space attains the right-hand slope at $\kappa=0$. Instead take $t=15/32$ and $\kappa=1-h_2(t)<7/2048$. From (5),
$$
 r(B_{\rm cyc}-F_2(\kappa))>
 \frac{7}{2048} B_{\rm cyc}>\kappa(B_{\rm cyc}-E),
$$
where the first strict inequality uses $F_2(\kappa)\le(15/16)b+\delta<(121/128)b$ and $B_{\rm cyc}\ge b$. This is exactly the strict comparison of (2) with the optimized Hamming-anticode slope for every $R>r$ below capacity. The three rows are noncollinear since the first and third have equal first and second entries and the middle row does not.

## Verification

The inequalities above are analytical and await independent review. The exact arithmetic replay passed four integer comparisons, 1,008 coverage incidence checks, 3,462 suffix-overlap checks and 3,654 grouped codebook checks. The replay covers ternary suffixes of lengths one through four and ternary codebooks of length three. Its scope is finite.

```python
from collections import Counter, defaultdict
from itertools import combinations_with_replacement, product
from math import comb, prod

# Strict comparisons in Claim 4, written as integer powers.
assert 5**20 < 2**47
assert (3**3 * 5**5)**20 < 2**329
assert 15**960 * 17**1088 < 2**8199
assert 4 * 4000**128 < 5 * 3999**128

rows = ((4000, 4000, 2000), (4001, 3999, 2000), (1000, 1000, 8000))
alphabet = range(3)


def scores(word, observations):
    return tuple(prod(rows[x][y] for x, y in zip(word, obs))
                 for obs in observations)


def joint_signature(word, center):
    counts = Counter(zip(word, center))
    return tuple(counts[x, u] for x in alphabet for u in range(2))


incidences = pair_checks = 0
for k in range(1, 5):
    words = list(product(alphabet, repeat=k))
    outputs = list(product(alphabet, repeat=k))
    centers = list(product(range(2), repeat=k))
    laws = {word: scores(word, outputs) for word in words}
    for word in words:
        counts = Counter(joint_signature(word, center) for center in centers)
        for signature, actual in counts.items():
            expected = prod(comb(low + high, high)
                            for low, high in zip(signature[::2], signature[1::2]))
            assert actual == expected
            incidences += 1
    for center in centers:
        groups = defaultdict(list)
        for word in words:
            groups[joint_signature(word, center)].append(word)
        for group in groups.values():
            for x, x_prime in combinations_with_replacement(group, 2):
                d = sum((u == 2) != (v == 2) for u, v in zip(x, x_prime))
                assert d % 2 == 0
                overlap = sum(map(min, zip(laws[x], laws[x_prime])))
                # For the collapsed rows, a geometric-mean tilt gives
                # overlap >= (4/5)^d / (d/2+1) by matching the binary counts
                # in the two transition directions. Transfer by row ratios.
                assert (overlap * 4000**k * 5**d * (d // 2 + 1)
                        >= 10000**k * 3999**k * 4**d)
                pair_checks += 1

# Grouped puncturing with a length-1 prefix, length-2 suffix and M'=2.
# Check every ternary length-3 codebook of 3 labels, allowing duplicates.
short_overlap = min(sum(map(min, zip(rows[x], rows[y])))
                    for x, y in product(alphabet, repeat=2))
suffixes = list(product(alphabet, repeat=2))
suffix_laws = {word: scores(word, suffixes) for word in suffixes}
suffix_group = {word: tuple(sorted(word)) for word in suffixes}
suffix_overlap = min(
    sum(map(min, zip(suffix_laws[x], suffix_laws[y])))
    for x, y in product(suffixes, repeat=2) if suffix_group[x] == suffix_group[y]
)
words = list(product(alphabet, repeat=3))
laws = {word: scores(word, words) for word in words}
code_checks = 0
for code in combinations_with_replacement(words, 3):
    sizes = Counter(suffix_group[word[1:]] for word in code)
    large_labels = sum(size for size in sizes.values() if size >= 2)
    error_mass = 3 * 10000**3 - sum(map(max, zip(*(laws[word] for word in code))))
    assert 2 * error_mass >= large_labels * short_overlap * suffix_overlap
    code_checks += 1

print(incidences, pair_checks, code_checks)
```

## Dead ends

The weighted cover reduces the loss per deleted coordinate, but the long code still pays a term linear in the punctured fraction, even after using its surplus in message count to cover the suffix. Equation (4) therefore leaves gaps of unbounded multiplicative size unbridged. In particular, inequalities of this form at a fixed rate still permit the alternating-slope abstract sequence constructed in the December 5 attempt. Using a class's average pair distance in place of its diameter would improve the bound, but the prefix posterior can concentrate on the most separated pair in that class. The posterior inequality in this proof requires an overlap bound for every pair. Closing the gap needs additional control on the joint structure of the prefix posterior and suffix code.

## References

- [2026-12-02-codex-open-entropy.md](2026-12-02-codex-open-entropy.md), [2026-12-02-codex-sync-reliability.md](2026-12-02-codex-sync-reliability.md), [2026-12-03-codex-attack-dmc-reliability.md](2026-12-03-codex-attack-dmc-reliability.md), [2026-12-03-codex-scheduled.md](2026-12-03-codex-scheduled.md), [2026-12-05-codex-scheduled.md](2026-12-05-codex-scheduled.md), and [2026-12-06-claude-opus-5-5-review-kappa-modulus.md](2026-12-06-claude-opus-5-5-review-kappa-modulus.md).
- C. E. Shannon, R. G. Gallager, and E. R. Berlekamp, “Lower Bounds to Error Probability for Coding on Discrete Memoryless Channels. I,” *Inf. Control*, vol. 10, no. 1, pp. 65–103, 1967, Theorem 1 and §III. [Collected journal text](https://www.jonglage.net/theorie/notation/siteswap-avancee/refs/books/Claude%20Shannon%20-%20Collected%20Papers.pdf#page=426)
- I. Csiszár, “The Method of Types,” *IEEE Trans. Inf. Theory*, vol. 44, no. 6, pp. 2505–2523, 1998, §§II and VI, especially Lemma VI.1. [Journal PDF](https://iest2.ie.cuhk.edu.hk/~whyeung/post/manuscript/06_SAEP/method%20of%20types.pdf)
- R. Ahlswede and L. H. Khachatrian, “The Diametric Theorem in Hamming Spaces—Optimal Anticodes,” *Adv. Appl. Math.*, vol. 20, no. 4, pp. 429–449, 1998, equations (1.8)–(1.9) and the Diametric Theorem. [Journal PDF](https://www.math.uni-bielefeld.de/ahlswede/homepage/public/132.pdf)
- A. Somekh-Baruch, “An Upper Bound on the Reliability Function of Discrete Memoryless Channels,” *IEEE Trans. Inf. Theory*, vol. 70, no. 5, pp. 3059–3081, 2024. [Author preprint](https://arxiv.org/abs/2209.00968)
- M. Bondaschi and M. Dalai, “A Revisitation of Low-Rate Bounds on the Reliability Function of Discrete Memoryless Channels for List Decoding,” *IEEE Trans. Inf. Theory*, vol. 68, no. 5, pp. 2829–2838, 2022. [Author preprint](https://arxiv.org/abs/1912.04411)
- T. Viaud and I. Kontoyiannis, “The Sample Complexity of Channel Coding,” preprint, 2026, Theorem 4.2 and Appendix A. [arXiv](https://arxiv.org/html/2611.21395v1)

I searched “DMC reliability puncturing rate continuity channel input clusters,” “Elias Bassalygo anticode maximum Chernoff equal composition,” and “discrete memoryless channel reliability function limit existence.” The classical type-covering lemma supplies the covering rate. The Hamming comparison uses the optimal anticode theorem. Somekh-Baruch uses type-based sublists and pairwise symmetry to bound the reliability exponent itself. The bound here compares optimized errors across lengths and rates using a worst-pair transport cost for a full conditional type. I found no prior statement of this combination or its strict ternary comparison. The result concerns the puncturing modulus. The sharpest known absolute converse for a given channel can use additional information.
