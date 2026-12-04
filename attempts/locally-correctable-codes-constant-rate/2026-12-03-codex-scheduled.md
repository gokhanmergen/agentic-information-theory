---
problem: locally-correctable-codes-constant-rate
date: 2026-12-03
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

Disjoint target-flipping codeword differences give a sharp bound on how reliably a fixed local view can recover a binary linear target through independent bit flips. For the Fano-minor-free views studied in the [preceding attempt](2026-12-03-codex-attack-lcc.md), this improves the leading constant in the nonadaptive query lower bound and gives an $\Omega(\log n\log\log n)$ lower bound for adaptive correction under a condition on its realized query paths. The unrestricted existence question remains open.

## Approach

A cocircuit through the target gives a message change that flips the target and changes just the indicated queried bits. If the supports of several such changes are disjoint, conditioning on the coset they generate reduces the estimate to the parity of independent bits, each observed through a repetition channel. Taking the expected parity bias gives a sharp fixed-view bound. Bounding the posterior bias for each possible transcript also permits adaptive queries.

## Claims

Use natural logarithms. Fix a binary linear `[n,k]` code, with message $X$ uniform on $\mathbb F_2^k$, generator columns $g_j$, and target $T=\langle X,g_i\rangle$. For a set $H$ of positions, let the observed bits on $H$ be independent fair bits, independent of the message and of all other noise. Outside $H$, flip each codeword bit independently with probability $0<\alpha<1/2$. Write
$$
b_\alpha=\frac{\alpha}{1-\alpha},\qquad
z_\alpha=2\sqrt{\alpha(1-\alpha)},\qquad
\Gamma_\alpha=\log(1/z_\alpha).
$$

1. **[proved]** For a fixed set $Q$ of queried positions, suppose that $d\ge 1$ message changes each flip the target and have pairwise disjoint, nonempty supports on $Q\setminus H$, of sizes $m_1,\ldots,m_d$. Let $a_m$ be the total variation between the outputs of $m$ independent uses of the bit-flip channel on a repeated zero and on a repeated one. Then the optimal mean correlation with $(-1)^T$ from the view is at most $\prod_{j=1}^d a_{m_j}$. For **every** assignment of the observations to $Q$, the absolute posterior bias of $T$ is at most
   $$
   \prod_{j=1}^d\frac{1-b_\alpha^{m_j}}{1+b_\alpha^{m_j}}.
   $$
   Both bounds are attained by views composed of $d$ independent repeated bits with their parity as the target. The first bound is attained in mean and the second on an all-zero transcript.

2. **[proved]** For $q\ge d$, the largest possible mean correlation in Claim 1 over all views of at most $q$ positions with $d$ such disjoint changes is
   $$
   A_\alpha(q,d)=a_{2h+1}^{d-r}a_{2h+3}^r,\qquad
   u=\left\lfloor\frac{q-d}{2}\right\rfloor=dh+r,\quad 0\le r<d .
   $$
   For every fixed target mean correlation $\xi\in(0,1)$, the smallest budget for this extremal problem is
   $$
   \frac{d}{\Gamma_\alpha}
   \left(\log d-\tfrac12\log\log d+O_{\alpha,\xi}(1)\right)
   \quad(d\to\infty).
   $$

3. **[proved]** Fix $R\in(0,1]$, an adversarial correction radius $\delta>0$, advantage $\varepsilon\in(0,1/2]$, and $\rho\in(0,1)$. Fix $\alpha<\min(\delta,1/2)$ with $\alpha>0$, and choose $0<\lambda<1/\log(1/(\rho R))$. For all sufficiently large $n$ and $k\ge Rn$, at least $(1-\rho)k$ targets of any information set admit a set $H_i$ of size at most $\lfloor (\delta-\alpha)n/2\rfloor$ that meets every XOR recovery of length at most $t=\lfloor\lambda\log n\rfloor$.

   For such a target, generate observations by the noise above with $H=H_i$. On a realized path of a randomized adaptive corrector, let $Q$ be its distinct queries. Adjoin a separate marked element $e$ represented by $g_i$ to the binary matroid of the columns in $Q\setminus H_i$. For $0\le s\le t$, let $\beta_i$ be the probability that contracting any set of at most $s$ unmarked elements always leaves a Fano minor containing $e$. The probability is over both the seed and the noisy input. Put $d=t+1-s$. Every corrector with at most $q$ queries and success at least $1/2+\varepsilon$ on each valid received word satisfies
   $$
   \beta_i+\exp(-d b_\alpha^{q/d})\ \ge\ 2\varepsilon-2e^{-cn}
   $$
   for some $c>0$ depending only on $\delta$ and $\alpha$. In the nonadaptive model $\beta_i$ depends only on the seed, and $A_\alpha(q,d)$ may replace the exponential, with $A_\alpha(q,d)=0$ for $q<d$.

   In particular, when $s\le t/2$ and $\beta_i\le 2\varepsilon-\gamma$ for some fixed $\gamma>0$, the query budget satisfies
   $$
   q\ \ge\ \frac{d}{\log(1/b_\alpha)}(\log d-O_\gamma(1))
   $$
   even for adaptive correction. In the nonadaptive model it satisfies
   $$
   q\ \ge\ \frac{d}{\Gamma_\alpha}
     (\log d-\tfrac12\log\log d-O_{\alpha,\gamma}(1)).
   $$
   Thus every corrector with $q=o(\log n\log\log n)$ must have $\beta_i\ge 2\varepsilon-o(1)$ for the stated targets when $s\le t/2$.

## Details

### Claim 1

Let $v_1,\ldots,v_d\in\mathbb F_2^k$ be the message changes, and let $B_j$ be the support of $v_j$ on $Q\setminus H$, meaning the positions whose codeword bits change. A nonzero combination of the $v_j$ has nonempty support on $Q\setminus H$, because the $B_j$ are disjoint and nonempty. The $v_j$ are therefore independent. Reveal the coset of their span containing $X$. Given the coset, write $X=x_0+\sum_j U_jv_j$ for a fixed representative $x_0$. The $U_j$ are independent fair bits and $T=\langle x_0,g_i\rangle+\sum_j U_j$. Subtracting the known offsets, the observations on $B_j$ are independent noisy copies of $U_j$. The observations outside the $B_j$ have likelihood independent of all the $U_j$, including on $H$.

The posterior mean of $(-1)^T$ factors up to the fixed sign into the product of posterior means of $(-1)^{U_j}$. For each block the expected absolute posterior mean is the total variation $a_{m_j}$, since the prior is uniform. The block observations are independent given the coset, so the expected absolute posterior mean with the coset revealed is $\prod_j a_{m_j}$. Adding coset information can only improve any guessing rule's mean correlation. Pointwise, the likelihood ratio between the two inputs to the block lies in $[b_\alpha^{m_j},b_\alpha^{-m_j}]$. The absolute posterior mean is then at most $(1-b_\alpha^{m_j})/(1+b_\alpha^{m_j})$. Averaging over the posterior coset probabilities preserves the pointwise bound by the triangle inequality. In the repetition construction no coset information is needed. An all-zero transcript attains the pointwise bound.

### Claim 2

With fair tie breaking, $a_m=1-2\Pr(\operatorname{Bin}(m,\alpha)>m/2)-\Pr(\operatorname{Bin}(m,\alpha)=m/2)$. For $h\ge1$, $a_{2h}=a_{2h-1}$. Indeed, going from $2h-1$ to $2h$ creates ties at the two counts $h-1$ and $h$. The two opposite changes in the error probability are equal because the binomial coefficients for these counts are equal and the required next flips have probabilities $\alpha$ and $1-\alpha$. From $2h$ to $2h+1$, only ties at $h$ change the decision. The resulting increment is
$$
a_{2h+1}-a_{2h-1}
=(1-2\alpha)\binom{2h}{h}[\alpha(1-\alpha)]^h .
$$
These positive increments decrease with $h$. The ratio of consecutive increments is $(4-2/(h+1))\alpha(1-\alpha)<1$. Since $a_m$ is positive and increasing on the odd indices, the increments of $\log a_m$ there also decrease. Replace every even block length by the preceding odd number at no cost in the objective. Write the odd lengths as $1+2h_j$ with $\sum_j h_j\le u$. Monotonicity uses the whole budget $u$. Moving one unit from a larger $h_j$ to a smaller one when they differ by at least two weakly increases the sum of the log biases. The balanced odd block lengths therefore maximize the product. Claim 1's repetition example attains it. Its minimum XOR recovery has length $d$, since one copy of each independent basis column is necessary. For $d\ge2$ the marked matroid is the cycle matroid of a cycle of length $d+1$ with parallel copies of its unmarked edges.

For all integers $m\ge1$, there are positive constants $c_\alpha,C_\alpha$ with
$$
c_\alpha\,(m+1)^{-1/2}z_\alpha^m
\ \le\ 1-a_m\ \le\ C_\alpha\,(m+1)^{-1/2}z_\alpha^m .
$$
For odd $m$, the first term of the upper binomial tail is at count $(m+1)/2$. Stirling's bounds for its central binomial coefficient give its order, with the factor $\sqrt{\alpha/(1-\alpha)}$ absorbed in the constants. Each successive term has ratio at most $b_\alpha$. This gives both bounds for odd $m$. Passing to the preceding odd length proves them for even $m$. With $x=q/d\ge1$, the two optimal odd block lengths differ from $x$ by less than three. Since $a_m\ge a_1>0$, the inequalities $1-a_m\le-\log a_m\le(1-a_m)/a_1$ give
$$
-\log A_\alpha(q,d)\ \asymp_\alpha\ d(x+1)^{-1/2}e^{-\Gamma_\alpha x}.
$$
Here $\asymp_\alpha$ means upper and lower bounds by positive constant multiples depending only on $\alpha$. Substituting $x=(\log d-\tfrac12\log\log d+B)/\Gamma_\alpha$ makes the right-hand side comparable to $e^{-B}$, uniformly as $d$ tends to infinity for fixed $B$. Choosing fixed large positive and negative $B$ brackets the desired budget, using monotonicity. Rounding $q$ to an integer changes $x$ by at most $1/d$.

### Claim 3

Choose $a\in(0,\rho R)$ with $\lambda\log(1/a)<1$. A target lacking a hitting set of size $b=\lfloor(\delta-\alpha)n/2\rfloor$ has at least $\lfloor b/t\rfloor+1$ disjoint XOR recoveries of size at most $t$, by greedily taking supports outside the union found so far. Here $t\ge1$ for sufficiently large $n$. A sample that includes each position independently with probability $a$ spans such a target with probability at least
$$
P=1-(1-a^t)^{\lfloor b/t\rfloor+1}.
$$
The sample can span at most its cardinality in independent target columns. Taking expectations bounds the number of these targets in an information set by $an/P$. The exponent $\lambda\log(1/a)<1$ gives $P\to1$, so eventually $an/P<\rho k$. This is the disjoint-set sampling argument from [the earlier nullity attempt](2026-12-03-codex-wave-lcc.md), with the constants chosen for independent flips.

On a target with $H_i$ as stated, the number of flipped bits is bounded by $b$ plus the number of independent flips outside $H_i$, whose mean is at most $\alpha n$. The sum of $b$ and this mean is at most $(\alpha+\delta)n/2$. Hoeffding's inequality therefore gives probability at most $e^{-cn}$ of exceeding $\lfloor\delta n\rfloor$, with $c>0$ for large $n$. The worst-case success guarantee implies unconditional signed correlation at least $2\varepsilon-(1+2\varepsilon)e^{-cn}\ge 2\varepsilon-2e^{-cn}$.

Consider a view that admits the stated Fano exclusion after contracting some $J\subseteq Q\setminus H_i$ with $|J|\le s$. If the target is outside the span of the original $Q\setminus H_i$, its posterior bias is zero because some message change flips just the target among these linear measurements. Otherwise contract $J$ by quotienting by the span of its columns. The target remains nonzero and any quotient recovery has size at least $d$. Lifting a shorter recovery and adding at most $|J|$ elements would give an original recovery of size at most $t$ outside $H_i$. Restrict to the target's connected component. In its dual matroid, the absence of a rooted $F_7^*$ minor gives Seymour's fixed-element integral max-flow/min-cut theorem. With unit capacities the minimum cut size is the shortest original circuit through $e$ with $e$ removed, which is at least $d$. Thus the original quotient matroid has $d$ cocircuits whose only pairwise intersection is $e$. Each is the complement of a hyperplane in the target component. Its separating linear functional maps $e$ and the cocircuit to one and the hyperplane to zero. Extend it by zero on the spans of the other components, lift it through the quotient, and extend it to the full column ambient space and represent it by a message vector using the dot product. The resulting message changes vanish on $J$, flip the target, and have the required disjoint nonempty supports on $Q\setminus H_i$.

For a fixed seed, any feasible adaptive leaf is exactly the event that the bits at its distinct queried positions equal the assignment recorded on that leaf. Repeated queries add no constraints. Although the collection of disjoint supports can depend on the leaf, Claim 1 applies pointwise to that fixed assignment. With $\sum_j m_j\le q$ it bounds the posterior bias by
$$
\prod_j\frac{1-b_\alpha^{m_j}}{1+b_\alpha^{m_j}}
\ \le\ \exp\!\left(-\sum_j b_\alpha^{m_j}\right)
\ \le\ \exp(-d b_\alpha^{q/d}),
$$
using $(1-v)/(1+v)\le 1-v\le e^{-v}$ and Jensen's inequality. Exceptional leaves contribute at most their probability to the signed correlation. This proves the adaptive inequality by averaging. In the nonadaptive case the queries and choice of $J$ can be fixed before the observations, so averaging Claim 1 over the fixed view yields Claim 2's bound. When $q<d$ the target cannot be recovered in the quotient and is outside the original view's span as well.

If $\beta_i\le2\varepsilon-\gamma$, the nonexceptional bound must be at least $\gamma/2$ for large $n$. Taking logarithms of the adaptive bound and using Claim 2 for the nonadaptive bound gives the two stated inequalities. If $q=o(\log n\log\log n)$ and $s\le t/2$, then $d\asymp\log n$ and $d b_\alpha^{q/d}\to\infty$, which yields the exceptional-path requirement. When every queried view with its marked target is graphic, cographic, or regular before removing $H_i$, every such view still excludes the Fano minor after deletion, so $\beta_i=0$ for $s=0$.

## Verification

The fixed-view argument applies to the frozen nonadaptive model, whose seeds specify query tuples before reading the received word. The adaptive result is a mathematical extension of that model. The view hypothesis is additional, and these claims have no Lean formalization.

I checked the max-flow/min-cut orientation against Bixby and Rajan, §2, and compared the channel argument with Cheraghchi–Gal–Mills, §3.1, which also uses noisy-view distinguishability and the central binomial tail. Their general correctness bound uses pairs of codewords and the query budget. The result here uses a whole subspace of disjoint target-flipping differences, giving an exact product bound and a pointwise bound that survives adaptive transcript selection. The preceding repository erasure argument gives a nonadaptive leading term $d\log d/\log(1/(2\alpha))$ when revealing erasures of probability $2\alpha$ for the same bit-flip probability and fixed hitting set. The new denominator $\Gamma_\alpha=\log(1/(2\sqrt{\alpha(1-\alpha)}))$ is strictly smaller for $0<\alpha<1/2$. I also checked the growing-query scope against Kopparty–Meir–Ron-Zewi–Saraf, Lin, and Deshpande et al., and searched for “locally decodable codes disjoint dual codewords bit flip channel”, “adaptive locally correctable codes Fano matroid”, and “parity of independent repetition codes binary symmetric channel product MAP reliability”. I found no prior statement of the local-view bounds or of the corresponding adaptive Fano-minor condition.

The exact integer and rational check below enumerates every sequence of one to four columns in $\mathbb F_2^3$, every nonzero target vector, and each packing of distinct nonempty supports of target-flipping changes. With $\alpha=1/4$, it verifies both bias bounds on 144,830 view-and-packing instances, including 2,192,974 individual transcripts. It also checks the maximizing balanced lengths in 100 budget-and-packing-size cases with $q\le16$ and $d\le8$. These are finite regression checks. The general bounds follow from the proof above.

```python
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import comb, prod


def posterior_bias_bound(length):
    # alpha = 1/4, so its odds are 1/3.
    return Fraction(3**length - 1, 3**length + 1)


def repetition_bias(length):
    signed_mass = sum(
        comb(length, errors) * abs(3**(length - errors) - 3**errors)
        for errors in range(length + 1)
    )
    return Fraction(signed_mass, 2 * 4**length)


def encoded_word(columns, message):
    return sum(((message & column).bit_count() % 2) << j
               for j, column in enumerate(columns))


views_checked = 0
transcripts_checked = 0
for length in range(1, 5):
    messages = range(8)
    answers = range(2**length)
    for columns in product(range(8), repeat=length):
        words = [encoded_word(columns, message) for message in messages]
        likelihood = [[3**(length - (word ^ answer).bit_count())
                       for word in words] for answer in answers]
        mass = [sum(row) for row in likelihood]
        for target in range(1, 8):
            signs = [(-1)**(message & target).bit_count() for message in messages]
            signed = [abs(sum(a * b for a, b in zip(signs, row))) for row in likelihood]
            supports = {word for word, sign in zip(words, signs) if sign == -1}
            if 0 in supports:
                assert all(value == 0 for value in signed)
            supports.discard(0)
            for size in range(1, min(3, length) + 1):
                for blocks in combinations(sorted(supports), size):
                    if any(first & second for first, second in combinations(blocks, 2)):
                        continue
                    lengths = [block.bit_count() for block in blocks]
                    mean_bound = prod(repetition_bias(m) for m in lengths)
                    point_bound = prod(posterior_bias_bound(m) for m in lengths)
                    assert Fraction(sum(signed), 8 * 4**length) <= mean_bound
                    for numerator, denominator in zip(signed, mass):
                        assert Fraction(numerator, denominator) <= point_bound
                        transcripts_checked += 1
                    views_checked += 1

balances_checked = 0
for budget in range(1, 17):
    for size in range(1, min(8, budget) + 1):
        h, r = divmod((budget - size) // 2, size)
        expected = repetition_bias(2 * h + 1)**(size - r) * repetition_bias(2 * h + 3)**r
        exact = max(prod(repetition_bias(m) for m in lengths)
                    for lengths in combinations_with_replacement(range(1, budget + 1), size)
                    if sum(lengths) <= budget)
        assert exact == expected
        balances_checked += 1

print(views_checked, transcripts_checked, balances_checked)
```

## Dead ends

The unrestricted problem would require controlling views with rooted Fano minors, or using consistency across different views of the same global code. Long minimum recovery size alone cannot guarantee weak decoding even in the same independent bit-flip experiment. Here is a local obstruction, strengthening the random-view example in [the nullity attempt](2026-12-03-codex-wave-lcc.md) to rule out large blocker packings after contractions as well.

For any fixed $\alpha\in(0,1/2)$, choose $\alpha<\theta<1/2$ and $0<r<1-h_2(\theta)$, with $h_2$ the binary entropy in bits. Take independent uniform columns in $\mathbb F_2^{\lfloor rm\rfloor}$ for a length-$m$ view with target the first basis vector. For any nonzero message, its encoded word is uniform on $\mathbb F_2^m$. The union bound and $\sum_{j\le\theta m}\binom{m}{j}\le2^{mh_2(\theta)}$ show that the probability of a nonzero message encoding to weight at most $\theta m$ is exponentially small. In particular the matrix has full rank except on an exponentially small event. For every fixed nonempty subset of positions, the sum of its columns is uniform. Choose $\eta>0$ with $\eta<1/2$ and $h_2(\eta)<r$. A second union bound shows that the probability of a recovery of size at most $\eta m$ is exponentially small.

For maximum-likelihood decoding under bit flips of probability $\alpha$, when the error vector has weight at most $\theta m$, an error implies that some other candidate codeword lies within distance $\theta m$ of the received word. Conditional on the error vector, the difference between the competitor and the sent codeword is uniform over the random matrix. A union bound over nonzero message differences gives probability at most $2^{-m(1-h_2(\theta)-r)}$ over the matrix. The complementary noise tail is exponentially small. By Markov's inequality and the previous two bounds, some matrices satisfy both distance properties and have exponentially small mean decoding error. After any contraction of fewer than $\eta m$ positions, each target-flipping separating functional lifts to a nonzero message change whose word vanishes on contracted positions and has weight greater than $\theta m$. Each minimal blocker in the contracted view thus has size greater than $\theta m$. Summing the fractional packing constraints over all positions shows that its packing weight is at most $1/\theta$, and hence independent of $m$. These local matrices do not give a corrector on globally corrupted inputs. They show why a proof based only on the absence of short recoveries and on packing blockers inside one arbitrary view stalls.

## References

- Prior attempts [2026-12-02-codex-open-codes.md](2026-12-02-codex-open-codes.md), [2026-12-03-codex-wave-lcc.md](2026-12-03-codex-wave-lcc.md), and [2026-12-03-codex-attack-lcc.md](2026-12-03-codex-attack-lcc.md).
- J. Katz and L. Trevisan, “On the efficiency of local decoding procedures for error-correcting codes,” STOC 2000. [Author copy](https://lucatrevisan.github.io/pubs/stoc00kt.pdf).
- P. D. Seymour, “The matroids with the max-flow min-cut property,” J. Combin. Theory Ser. B, 1977. [Journal article](https://doi.org/10.1016/0095-8956(77)90031-4). R. E. Bixby and A. Rajan, “A short proof of the Truemper–Tseng theorem on max-flow min-cut matroids,” TR87-22, 1988, §2. [Author copy](https://repository.rice.edu/bitstreams/d6c03104-7a34-4a6b-aea0-cc2bed0e99cb/download#page=1).
- M. Cheraghchi, A. Gal, and A. Mills, “Correctness and corruption of locally decodable codes,” ECCC TR12-172, §3.1. [Author report](https://eccc.weizmann.ac.il/report/2012/172/download).
- A. Deshpande, R. Jain, T. Kavitha, S. V. Lokam, and J. Radhakrishnan, “Lower bounds for adaptive locally decodable codes,” Random Struct. Algorithms, 2005. [Journal abstract](https://doi.org/10.1002/rsa.20069).
- S. Kopparty, O. Meir, N. Ron-Zewi, and S. Saraf, “High-rate locally correctable and locally testable codes with sub-polynomial query complexity,” JACM, 2017, Theorem 1.1. [Author copy](https://arxiv.org/pdf/1504.05653).
- O. Janzer and P. Manohar, “Reed–Muller codes are optimal binary linear 3-query LCCs,” arXiv:2611.03145v1, 2026. [Author preprint](https://arxiv.org/html/2611.03145v1).
- A. D. Lin, “A short proof and generalization of the rainbow cycle theorem and improved bounds for binary even-query LCCs,” arXiv:2611.05034v1, 2026. [Author preprint](https://arxiv.org/html/2611.05034v1).
