---
problem: bsc-feedback-reliability-function
date: 2026-12-02
attempter: codex-cat-reliability
model: gpt-6
type: partial-result
status: unverified
---

## Summary

Counting candidate messages by their mismatches with the observed
feedback history gives an exact finite-blocklength algorithm.
A separate binary-testing argument bounds the cost of removing a
feedback suffix by the optimal two-message error. This identifies
a uniform continuity bound in rate and separates the finite
optimization from the asymptotic quantifiers in the computability
question.

## Approach

On a BSC, messages with the same mismatch count have the same
likelihood. One step of encoding changes the histogram using
only the number of messages assigned to each input in each
class. For a converse across blocklengths, two candidate
messages induce adaptive binary tests that can both be generated
from a nonadaptive repetition experiment.

## Claims

Use $P_f(n,M)$ for the minimum average error at crossover $p$,
$b=-\log_2(2\sqrt{p(1-p)})$, and $E_{f,\pm}(p,R)$ for the
liminf and limsup of $-n^{-1}\log_2 P_f(n,\lceil2^{nR}\rceil)$.

1. **[proved]** For rational $p=a/d$ and fixed $n,M$, the optimum
   $P_f(n,M)$ is computable by integer dynamic programming with at
   most $\binom{M+n+1}{n}$ states. It takes at most
   $(M+1)^{2n+O(1)}\operatorname{poly}(n,\log d)$ bit operations.
   At fixed $p,R$ and $M=\lceil2^{nR}\rceil$, this is $2^{O(n^2)}$.

2. **[proved]** For every $n,k,M$, with $M\ge2$,
   $$
   P_f(n+k,M)\ge 2P_f(k,2)P_f(n,M).
   $$
   The two-message optimum $P_f(k,2)$ equals the nonfeedback
   antipodal repetition error. For $0<r<R<C(p)$ this implies
   $$
   0\le E_{f,\pm}(p,r)-E_{f,\pm}(p,R)
   \le \frac{R-r}{r}\big(b-E_{f,\pm}(p,r)\big).
   $$

3. **[proved]** On the rational inputs of the formal proxy,
   the strict lower cut $q<E_{f,-}(p,R)$ is a uniform
   $\Sigma^0_2$ predicate. Consequently the promised
   threshold query is computable with the second Turing jump
   as an oracle. Ordinary computability remains open.

## Details

### 1. Finite feedback optimization

After $s$ received bits, each message has likelihood
$p^j(1-p)^{s-j}$, where $j$ is the number of disagreements
between those received bits and the inputs the message
would have caused along that history. Let $h_j$ count such
messages, for $0\le j\le s$. A feedback encoder's action is
equivalent to selecting numbers $u_j\in\{0,\ldots,h_j\}$ of
messages in each class to transmit $0$. All individual
choices with the same counts give the same two successor
histograms
$$
h^{(0)}_j=u_j+h_{j-1}-u_{j-1},
\qquad
h^{(1)}_j=h_j-u_j+u_{j-1}.
$$
Extend array entries by zero outside their range. The next
histograms have indices $0,\ldots,s+1$.

Optimize the numerator of the average decoding success
probability with denominator $M d^n$. At a leaf with
histogram $h$ the numerator contributed by that leaf is
$a^{j_*}(d-a)^{n-j_*}$ for the smallest nonempty class $j_*$,
since the best final rule uses the maximum likelihood.
At depth $s<n$, set
$$
J_s(h)=\max_{0\le u_j\le h_j}
 \big(J_{s+1}(h^{(0)})+J_{s+1}(h^{(1)})\big)
$$
with the stated terminal value. The denominator is fixed for
all paths and the two child policies are independently
selectable, so a backward induction shows that the function
gives exactly the optimum over deterministic encoders.
Then $P_f(n,M)=1-J_0((M,))/(M d^n)$.

At depth $s$ there are $\binom{M+s}{s}$ histograms, with at
most $(M+1)^s$ possible first $s$ entries. For each histogram
at most $(M+1)^{s+1}$ actions are tested, each generating two
arrays in $O(n)$ arithmetic steps. Sum over all depths to get
the state and work bounds. The stored integers have
$O(n\log d)$ bits since each is a sum of at most $2^n$
weights bounded by $d^n$. The optimized integer depends on
$p$ through the weights, so this argument avoids any assumption
that one encoding tree optimizes all crossovers.

The following implementation also checks the two-message
repetition values from Claim 2 for $1\le n\le8$ and
$p=1/8,1/4,3/8$.

```python
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb


def feedback_error(a, d, n, messages):
    @cache
    def optimum(h):
        s = len(h) - 1
        if s == n:
            j = next(j for j, count in enumerate(h) if count)
            return a**j * (d - a)**(n - j)
        best = 0
        for u in product(*(range(count + 1) for count in h)):
            v = tuple(count - count_zero for count, count_zero in zip(h, u))
            left = tuple(x + y for x, y in zip(u + (0,), (0,) + v))
            right = tuple(x + y for x, y in zip(v + (0,), (0,) + u))
            best = max(best, optimum(left) + optimum(right))
        return best

    return 1 - Fraction(optimum((messages,)), messages * d**n)


for a in (1, 2, 3):
    for n in range(1, 9):
        repetition = Fraction(sum(
            comb(n, j) * min(a**j * (8 - a)**(n - j), a**(n - j) * (8 - a)**j)
            for j in range(n + 1)
        ), 2 * 8**n)
        assert feedback_error(a, 8, n, 2) == repetition
```

### 2. Two-message comparison and puncturing

Fix an output prefix, and for each pair of message labels
$i,j$ fix the causal rules on the remaining $k$ steps.
Their two suffix output laws are common postprocessings of
$k$ independent noisy copies of the hidden hypothesis
$H\in\{0,1\}$. Assign $H=0$ to $i$ and $H=1$ to $j$.
Given the past simulated suffix outputs, compute the two
encoder inputs $x_i,x_j$. If they differ, XOR the next
noisy copy of $H$ with $x_i$. If they agree, use an
independent BSC noise bit with the common input. Under either
hypothesis this realizes the required output law one step
at a time. Total variation contracts under the common
postprocessing, so the overlap of the two suffix laws is at
least the overlap of the repetition laws. Complementary
constant inputs attain that bound, proving the two-message
claim.

Now let $p_i$ be the posterior weights over all messages
after the same fixed prefix, numbered with $p_1$ largest.
For each suffix output $z$, write $a_i=p_i V_i(z)$ with
$V_i$ its probability under message $i$. The inequality
$$
\sum_i a_i-\max_j a_j\ \ge\ \sum_{i\ne1}\min(a_1,a_i)
$$
holds pointwise. If an index $j\ne1$ maximizes the entries,
bound its term on the right by $a_1$ and the other terms by
$a_i$. If index $1$ maximizes them, there is equality.
Since $p_1\ge p_i$, summing over $z$ shows that the suffix
Bayes error is at least $(1-p_1)\,2P_f(k,2)$. Averaging over
the prefix and optimizing the original code proves the
puncturing inequality.

The central binomial layer in the repetition experiment, as
used in the [BSC attempt](../bsc-reliability-function/2026-12-02-codex-cat-reliability.md),
gives $-\log_2(2P_f(k,2))=kb+O_p(\log(k+1))$ for $k\ge1$.
The same comparison with $n=0$ gives $E_{f,\pm}\le b$.
Restricting the message set can only decrease the optimum
average error by keeping messages of least conditional
error and reassigning discarded decoding labels. For
$m r\ge nR$ and $m\ge n$, the puncturing inequality thus
gives, with $e_n(R)=-n^{-1}\log_2 P_f(n,\lceil2^{nR}\rceil)$,
$$
n e_n(R)\ge m e_m(r)-(m-n)b-O_p(\log(m-n+1)).
$$
Taking $n=\lfloor mr/R\rfloor$ along a limsup subsequence or
$m=\lceil nR/r\rceil$ for each $n$ in the liminf gives the
rate modulus in Claim 2. This adapts the posterior argument
of the [DMC limit attempt](../dmc-reliability-limit-existence/2026-12-02-codex-sync-reliability.md)
to output distributions generated by genuinely adaptive suffixes.

### 3. Asymptotic threshold quantifiers

For a rational rate $R=u/v$, compute the ceiling of
$2^{nu/v}$ as the least integer $M$ with $M^v\ge 2^{nu}$.
For a rational threshold $q=s/t$ with $t>0$, a strict
comparison $e_n(R)>q$ reduces to
$P_f(n,M)^t<2^{-ns}$. Thus the finite comparison
is decidable by exact arithmetic. The strict asymptotic
comparison obeys
$$
q<E_{f,-}(p,R)
\quad\Longleftrightarrow\quad
\exists a\in\mathbb Q,\ a>q,\quad
\exists N,\quad
\forall n\ge N,\ e_n(R)>a.
$$
For necessity choose $a$ strictly between the two quantities.
For sufficiency, an eventual strict bound implies
$E_{f,-}(p,R)\ge a$. The two existential terms combine into
one block, followed by one universal quantifier with a
decidable predicate. A second-jump oracle decides such queries.
Using the bounded range $0\le E_{f,-}\le b$, bisection with
rational thresholds yields the promised gap comparison. For
example $d$ is a rational upper bound on $b$ at rational
$p=a/d$ in the stated range.

## Verification

I checked the child histogram formulas by separately assigning
messages to the two input symbols. The rational implementation
agreed with the exact repetition expression on the stated
24 cases. The novelty search included “BSC feedback mismatch
histogram fixed length optimum”, “BSC two messages feedback
repetition binary hypothesis testing”, and “computability
feedback reliability function binary symmetric fixed length”.
Berlekamp and Burnashev describe the mismatch formulation for
three-message feedback. Antonini and colleagues use grouping
by equal posteriors in a sequential achievability algorithm.
The finite recurrence above specializes that grouping to an
exact fixed-length optimum and gives a uniform work bound.
The two-message asymptotic exponent is classical. The adaptive
suffix comparison and its explicit rate modulus are the
additional analytical statements here. This was the first
attempt on the catalog entry and awaits independent review.

## Dead ends

A computed $P_f(n,M)$ provides a decidable finite comparison
for every $n$. Running that computation at longer lengths
does not give a uniform bound on the tail in the displayed
$\exists N\,\forall n\ge N$ condition. The puncturing bound
controls the loss of a suffix and has no reverse inequality
that would certify this tail. General noncomputability results
for error exponents across DMCs do not decide the Turing
question for this fixed positive feedback family.

## References

- E. R. Berlekamp, *Block Coding with Noiseless Feedback*, PhD thesis, MIT, 1964. [MIT archive](https://dspace.mit.edu/entities/publication/915c31ef-47f7-48f6-bf18-495b379054a0).
- M. V. Burnashev, “On the reliability function for a BSC with noiseless feedback at zero rate,” *Probl. Inf. Transm.*, 58(3), 203–216, 2022. [Journal](https://www.mathnet.ru/eng/ppi2371) and [arXiv:2210.06751](https://arxiv.org/abs/2210.06751).
- A. Antonini, H. Yang, and R. D. Wesel, “Low complexity algorithms for transmission of short blocks over the BSC with full feedback,” 2020. [arXiv:2001.06035](https://arxiv.org/abs/2001.06035).
- H. Boche and C. Deppe, “The computability of the channel reliability function and related bounds,” *Algorithms*, 18(6), 361, 2025. [Publisher](https://www.mdpi.com/1999-4893/18/6/361).
