---
problem: bsc-reliability-function
date: 2026-12-03
attempter: codex-scheduled
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

For Bhattacharyya coefficient at least $4/5$, the optimal subcritical reliability of every finite binary-input symmetric-output channel is governed by the same Hamming energy. The known BSC random-coding interval transfers to these channels, starting at the BSC threshold and ending at each channel's own critical rate. Below the transfer threshold the common energy remains undetermined.

## Approach

The [same-branch distance reduction](2026-12-03-codex-attack-bsc.md) makes a direct proof of the full BSC conjecture equivalent to tightness of the binary Gilbert–Varshamov distance bound with the corresponding limit convention. I tried to determine the remaining low-rate energy by propagating Burnashev's exact BSC value through rate changes. Random subcodes propagate that value to higher rates. A sampled pair-overlap converse and a prefix list converse then turn it into an operational result for other channels at the same Bhattacharyya coefficient.

## Claims

All logarithms are base two unless written as $\ln$. Let $W$ be a finite-output binary-input channel with rows exchanged by an involution of its output alphabet. Write
$$
 z=\sum_y\sqrt{W(y\mid0)W(y\mid1)}\in(0,1),\qquad
 b=-\log_2 z,\qquad a_z=1-\log_2(1+z).
$$
Let $B=\mathsf{BSC}(p)$ where $p=(1-\sqrt{1-z^2})/2$, and let $s=R_2(p)$ be Burnashev's threshold [1, Theorem 1 and Eq. (13)]. Let $t_W=E_0'(1,W)$ be the critical rate, using uniform input in Gallager's $E_0$. Define
$$
 \kappa_W=2+\frac{3}{2b}\log_2\sum_y W(y\mid0)^{2/3} W(y\mid1)^{1/3}.
$$
At $M_n=\lceil2^{nR}\rceil$, $E_-(W,R)$ and $E_+(W,R)$ are the liminf and limsup of the optimal average-error exponent. Define $F_\pm(z,R)$ by the same conventions for the exponent of the minimum of
$$
 S_z(C)=\frac1{M_n}\sum_{i<j}z^{d_H(x_i,x_j)}
$$
over length-$n$ indexed binary codebooks. Repeated words are allowed, as in the operational optimization in the frozen statement.

1. **[proved]** For every $0<z<1$, $F_-(z,R)=F_+(z,R)=a_z-R$ for $s\le R<1$.
2. **[proved]** If $s\le(1-\kappa_W)a_z$, then $E_\pm(W,R)=F_\pm(z,R)$ for $0<R\le t_W$, with matching signs. In particular $E_-(W,R)=E_+(W,R)=a_z-R$ for $s\le R\le t_W$. The same sequence of energy-minimizing encoders attains the respective exponents for all channels satisfying the condition, with each channel using its own ML decoder and with $R\le t_W$.
3. **[proved]** If $4/5\le z<1$, the condition in Claim 2 holds for every such $W$. All these channels have the same two operational exponent branches throughout $0<R\le t_B$. At these coefficients the Gallager tightness question below $s$ is equivalent, branch by branch, for all the matched channels. For $W=\mathsf{BEC}(z)$, the condition in Claim 2 already holds for $1/2\le z<1$, and the exact line runs to $t_W=(1-z)/(1+z)$. In particular at $z=1/2$ both erasure-channel branches equal $1-\log_2(3/2)-R$ for
   $$
     h_2\!\left(\frac{(1-1/\sqrt{2})^2}{3}\right)\le R\le\frac13.
   $$

## Details

### 1. The BSC anchor

Write $F_n(z,R)=-n^{-1}\log_2\min_C S_z(C)$. Independent uniform codewords give
$$
 \mathbb E S_z(C)=\tfrac12(M_n-1)2^{-na_z}.
$$
It follows that $F_\pm(z,R)+R\ge a_z$. For fixed $0<r<R<1$, choose a uniformly random $M_n(r)$-subset of the indices of an energy-minimizing code at $R$. The expected energy is multiplied by $(M_n(r)-1)/(M_n(R)-1)$, since each unordered pair survives with probability $M_n(r)(M_n(r)-1)/[M_n(R)(M_n(R)-1)]$. Some subset realizes at most this energy. Thus $F_\pm(z,r)+r\ge F_\pm(z,R)+R$, taking each limit convention separately.

For any channel with coefficient $z$, an ML decoder has error at most $S_z(C)$. At each output the sum of all likelihoods except the largest is at most the sum of their pairwise minima, each of which is bounded by the geometric mean. A pair at Hamming distance $d$ has total geometric mean $z^d$. This shows $F_\pm(z,R)\le E_\pm(W,R)$. For the BSC, Burnashev's theorem gives $E_+(B,s)=a_z-s$. Its convention of distinct words yields the same single-output optimum at a message count at most $2^n$. If a word is repeated, replacing one copy by an unused word can only increase the pointwise maximum likelihood. The lower bound $F_-(z,s)+s\ge a_z$ and rate monotonicity now give Claim 1.

### 2. Transferring the line to the channel's critical rate

The [sampled pair-sum converse, Claim 2](../dmc-zero-rate-error-exponent/2026-12-03-codex-scheduled.md) gives
$$
 F_\pm(z,R)\le E_\pm(W,R)\le
 \max\{F_\pm(z,R),\kappa_W(F_\pm(z,R)+R)\}.
 \tag{1}
$$
The two single-letter affinities at orders $1/3$ and $2/3$ coincide by symmetry. If $R\le s\le(1-\kappa_W)a_z$, the lower bound $F_\pm\ge a_z-R$ ensures that the first entry of the maximum dominates. This proves equality up to $s$, including the anchor $E_\pm(W,s)=a_z-s$. Alsan [2, Theorem 1, Eq. (48) with both parameters equal to 1] gives $t_W\ge t_B>s$.

Here is the straight-line argument from $s$ to $t_W$. Put $g(y)=(\sqrt{W(y\mid0)}+\sqrt{W(y\mid1)})/2$ and $Z=\sum_y g(y)^2=(1+z)/2$. On outputs of positive $g$, define
$$
 Q(y)=g(y)^2/Z,\qquad V(y\mid x)=\sqrt{W(y\mid x)}g(y)/Z .
$$
Both $V$ rows sum to one, since $\sum_y W(y\mid x)=1$ and the cross term is $z$. Its two rows have common divergence $t=D(V(\cdot\mid x)\|Q)$ by symmetry. Differentiating
$$
 E_0(\rho,W)=-\log_2\sum_y
  \left(\frac{W(y\mid0)^{1/(1+\rho)}+W(y\mid1)^{1/(1+\rho)}}{2}\right)^{1+\rho}
$$
at $1$ gives $E_0'(1,W)=\frac12\sum_x\sum_y V(y\mid x)\log_2(V(y\mid x)/Q(y))=t$. Zero-probability terms are omitted. The identity $V(y\mid x)^2=W(y\mid x)Q(y)/Z$ gives the other common divergence $d=D(V(\cdot\mid x)\|W(\cdot\mid x))=a_z-t_W$.

Consider an arbitrary length-$h$ prefix code with $M$ equiprobable messages and list size $L$. Suppose its effective rate $\log_2(M/L)/h$ tends to $u>t_W$. Under $V$, a word transmitted on the prefix has $\log_2(V^h/Q^h)\le h(t_W+\eta)$ with probability $1-o(1)$, uniformly over words, for any fixed $\eta>0$. This follows from Chebyshev's inequality applied to independent terms with common mean and bounded variance. On that event, list success under $V$ is at most $2^{h(t_W+\eta)}L/M$, since the sum of the $Q^h$ probabilities of the messages' list regions is at most $L$. Taking $\eta<u-t_W$ shows the list misses with probability $1-o(1)$ under $V$. The same concentration argument gives $\log_2(V^h/W^h)\le h(d+\eta)$ with probability $1-o(1)$. Changing measure on the intersection yields prefix list error at least $(1-o(1))2^{-h(d+\eta)}$ under $W$. The log ratios use the support of $V^h$, which includes the erasure-channel case.

Let $P_W^*(n,M,L)$ be optimum average list error. For $n=h+m$ and $1\le L<M$, the Shannon–Gallager–Berlekamp partition argument [3] gives
$$
 P_W^*(n,M,1)\ \ge\ P_W^*(h,M,L)\,P_W^*(m,L+1,1).
 \tag{2}
$$
Condition on the prefix. The posterior, sorted in decreasing order as $\pi_i$, is a mixture of uniforms over the top $k$ messages with masses $k(\pi_k-\pi_{k+1})$, using $\pi_{M+1}=0$. For $k>L$, the optimal conditional suffix error for a uniform prior on those $k$ messages is at least $P_W^*(m,L+1,1)$. The optimum is nondecreasing in message count by restriction to the messages with the smallest conditional errors. The total mixture weight over $k>L$ is at least the posterior probability missed by the top-$L$ list. Any fixed suffix decoder has error at least the mixture of the optimal suffix errors. Averaging over prefix outputs and optimizing the full code gives (2).

Fix $s<R\le t_W$ and $u>t_W$, and set $\lambda=(u-R)/(u-s)$, $m=\lfloor\lambda n\rfloor$, $h=n-m$, $L=\lceil 2^{ms}\rceil-1$, and $M=\lceil2^{nR}\rceil$. Then $\log_2(M/L)/h\to u$. The prefix bound and (2) give
$$
 E_+(W,R)\le\lambda(a_z-s)+(1-\lambda)(a_z-t_W)
$$
after taking $\eta\downarrow0$. Taking $u\downarrow t_W$ gives $E_+(W,R)\le a_z-R$, including $R=t_W$ where $\lambda\to0$ after the blocklength limit. The lower bound is Claim 1 and $F_\pm\le E_\pm$. For the common encoders, the error at every blocklength lies between the optimal channel error and $S_z(C)$, so taking the matching liminf or limsup gives the stated performance.

### 3. A uniform sufficient condition

A symmetric-output channel decomposes into a mixture of BSCs by revealing the orbit of the output involution. The orbit masses $\lambda_i$ are independent of the input. A fixed point is equivalent to a fair BSC with its output discarded. If component $i$ has Bhattacharyya coefficient $z_i$, then $z=\sum_i\lambda_i z_i$ and the affinity in $\kappa_W$ is $\sum_i\lambda_i f(z_i)$, where
$$
 f(\operatorname{sech}v)=\frac{\cosh(v/3)}{\cosh v},
 \quad v\in[0,\infty),\qquad f(0)=0 .
$$
More generally let $f_r(\operatorname{sech}v)=\cosh(rv)/\cosh v$ for $0<r<1$. Its derivative with respect to $z_i$ is $\cosh(rv)-r\coth(v)\sinh(rv)$. The derivative of this expression with respect to $v$ is
$$
 r\coth(v)\cosh(rv)\,[\coth(v)\tanh(rv)-r]\ge0
$$
by concavity of $\tanh$ on the positive half-line. Since $z_i=\operatorname{sech}v$ decreases in $v$, $f_r$ is concave, with continuous endpoint extensions. Jensen gives $\kappa_W\le\kappa_B$.

Now suppose $z\ge4/5$, let $v=\operatorname{arcosh}(1/z)\le\ln 2<1$, and put $x=1-z\in(0,1/5]$. The bounds $\tanh v\le v$ and $(\tanh v)'=1-\tanh^2 v$ give
$$
 \ln\cosh(v/3)\le v^2/18,\qquad
 \ln\cosh v\ge v^2/2-v^4/12\ge5v^2/12.
$$
It follows that
$$
 \kappa_B=\tfrac12+\tfrac32\,\frac{\ln\cosh(v/3)}{\ln\cosh v}
 \le\tfrac7{10}.
$$
Burnashev [1, Eqs. (11)–(14)] gives $s\le R_1(p)=h_2(\tau)$, where
$$
 \tau=\frac{(1-\sqrt z)^2}{2(1+z)}
     =\frac{x^2}{2(1+z)(1+\sqrt z)^2}\le \frac{x^2}{12}.
$$
The last inequality uses $\sqrt{4/5}>8/9$, which yields the lower bound $(18/5)(17/9)^2>12$ for the denominator. Using $h_2(q)\le q(1-\ln q)/\ln 2$,
$$
 s\le\frac{x^2(1+\ln(12/x^2))}{12\ln 2}
   <\frac{x}{8\ln2}\le \frac{a_z}{4}.
$$
Indeed $x(1+\ln(12/x^2))$ increases on $(0,1/5]$, with endpoint value $(1+\ln300)/5<3/2$, using $\ln300<6$. Also $a_z=-\log_2(1-x/2)\ge x/(2\ln 2)$. Together these give $s<(1-\kappa_W)a_z$.

For $R\le t_W$, concavity of $E_0$ makes the random-coding exponent equal to $a_z-R$. Uniform input maximizes $E_0$ here because the sum before the logarithm is convex in the prior and invariant under exchanging its masses. At fixed $\rho\ge1$ the expurgated formula optimizes a quadratic in the prior and depends only on $z$, also with uniform input optimal. Its value is at least $a_z-R$ by using $\rho=1$. Thus below $s$ the conjectured exponent and both optimal branches are common to all matched $W$. At and above $s$ up to the critical rate, the line is the operational value and therefore equals the Gallager lower bound.

For the BEC, the affinity in $\kappa_W$ is $z$, hence $\kappa_W=1/2$. We can take $z\ge1/2$, so $0<x\le1/2$. The denominator in the formula for $\tau$ is at least $3(1+7/10)^2>17/2$. Put $A=17/2$. Then
$$
 s\ln 2\le \frac{x^2}{A}(1+\ln(A/x^2))
          < \frac{x}{4}+\frac{x^2}{16}
          \le \frac{a_z\ln 2}{2}.
$$
For the strict inequality, the function $x(1+\ln(A/x^2))-A(1/4+x/16)$ increases on $(0,1/2]$ because its derivative is at least $\ln 34-1-A/16>0$. Its endpoint value is negative by $\ln34<15/4$, since $19/8<153/64$. The two log bounds $3<\ln34<15/4$ follow from $e<3$ and $e^{15/4}>(8/3)^3(1+3/4+(3/4)^2/2)>34$. The last inequality uses the first two terms of $-\ln(1-x/2)$. The tilted erasure channel has non-erasure probability $(1-z)/(1+z)$, and $D(V(\cdot\mid x)\|Q)$ equals that probability, giving the stated endpoint and example.

For every $z\ge4/5$ and every matched $W$,
$$
 t_W\ge t_B>\frac{a_z}{2}.
$$
In fact $t_B=1-h_2((1-u)/2)$ with $u^2=x/(2-x)$, and this entropy divergence has second derivative $1/((1-u^2)\ln 2)$ as a function of $u$. Integration gives $t_B>u^2/(2\ln 2)\ge a_z/2$. The last inequality follows from $-\ln(1-x/2)\le x/(2-x)$. This quantifies the extension over (1). The earlier sufficient rate from (1) is at most $a_z/2$ on the linear branch, since $1/2\le\kappa_W$ and $F=a_z-R$ there.

## Verification

I checked the rate-rounding directions, the sign of the subset scaling, and support and normalization in the change of measure. The partition bound and the tilt identities were also checked with exact rational arithmetic on the BSC, BEC, and their output-tagged equal mixture at $z=4/5$, and on the BEC at $z=1/2$. The code below checks (2) over all multisets of two or three input words at blocklengths two and three and all admissible list sizes and splits. It also tests $V_x^2=W_xQ/Z$ for all symbols, including zeros. These finite checks supplement the proof of the transfer and do not evaluate the low-rate asymptotic exponent.

```python
from fractions import Fraction as F
from functools import cache
from itertools import combinations_with_replacement, product
from math import prod


def concatenate_rows(left, right):
    return tuple(
        tuple(prob / 2 for prob in row_left + row_right)
        for row_left, row_right in zip(left, right)
    )


bsc = ((F(4, 5), F(1, 5)), (F(1, 5), F(4, 5)))
bec = ((F(1, 5), F(0), F(4, 5)), (F(0), F(1, 5), F(4, 5)))
bsc_tilt = ((F(2, 3), F(1, 3)), (F(1, 3), F(2, 3)))
bec_tilt = ((F(1, 9), F(0), F(8, 9)), (F(0), F(1, 9), F(8, 9)))
half_bec = ((F(1, 2), F(0), F(1, 2)), (F(0), F(1, 2), F(1, 2)))
half_tilt = ((F(1, 3), F(0), F(2, 3)), (F(0), F(1, 3), F(2, 3)))


@cache
def likelihoods(rows, word):
    return tuple(
        prod(rows[bit][symbol] for bit, symbol in zip(word, output))
        for output in product(range(len(rows[0])), repeat=len(word))
    )


def list_error(rows, book, limit):
    total = sum(
        sum(sorted(column, reverse=True)[:limit])
        for column in zip(*(likelihoods(rows, word) for word in book))
    )
    return 1 - total / len(book)


@cache
def optimal_error(rows, length, messages, limit):
    words = product(range(2), repeat=length)
    return min(
        list_error(rows, book, limit)
        for book in combinations_with_replacement(words, messages)
    )


checks = 0
for rows, tilt, z in (
    (bsc, bsc_tilt, F(4, 5)),
    (bec, bec_tilt, F(4, 5)),
    (concatenate_rows(bsc, bec), concatenate_rows(bsc_tilt, bec_tilt), F(4, 5)),
    (half_bec, half_tilt, F(1, 2)),
):
    Z = (1 + z) / 2
    output_law = tuple((left + right) / 2 for left, right in zip(*tilt))
    assert sum(output_law) == 1
    for row, tilt_row in zip(rows, tilt):
        assert sum(tilt_row) == 1
        assert all(
            v * v == w * q / Z
            for w, v, q in zip(row, tilt_row, output_law)
        )
    for length in (2, 3):
        words = tuple(product(range(2), repeat=length))
        for messages in (2, 3):
            for book in combinations_with_replacement(words, messages):
                error = list_error(rows, book, 1)
                for prefix in range(1, length):
                    for limit in range(1, messages):
                        prefix_error = optimal_error(rows, prefix, messages, limit)
                        suffix_error = optimal_error(
                            rows, length - prefix, limit + 1, 1
                        )
                        assert error >= prefix_error * suffix_error
                        checks += 1
assert checks == 2408
print(f"{checks} exact finite partition checks passed")
```

The prior-art search used “same Bhattacharyya parameter BSC BEC exact reliability function,” “binary erasure channel reliability function below critical rate,” and “optimal undetected error exponent exact range Litsyn.” Barg–McGregor [4] and Burnashev [1] give BSC results. For a distinct-word code, $2(1-q)^nS_z(C)$ is the undetected-error probability on $\mathsf{BSC}(q)$ with $q=z/(1+z)$. Litsyn [5, Theorem 1 and the first-LP case in the author version] already proves the exact undetected-error exponent $1-R$ in a region that includes $R\ge R_1(p)$ at this $q$. The first-LP distance threshold at $R_1(p)$ equals $q$, since $\sqrt{\tau(1-\tau)}=(1-z)/(2(1+z))$ with the $\tau$ in Claim 3. The energy formula in Claim 1 therefore gives a short derivation of a related known result. Alsan compares the Gallager functions at equal cutoff rate. The recent erasure-channel treatment in [6, Proposition 8.7] establishes above-critical exactness and supplies below-critical bounds in its quantum no-feedback model. I found no operational comparison in these sources that transfers the BSC anchor to the matched classical channels and then to their respective critical rates. The new result is this transfer and the extended common-code interval. It leaves Burnashev's BSC threshold unchanged. This was checked analytically and has no independent referee review or Lean proof.

## Dead ends

- **Using the exact anchor to bound the energy at smaller rates.** The subset argument gives $F_\pm(z,R)+R\ge a_z$ for $R<s$. The converse needs an upper bound on this same quantity. The positive-semidefinite Hamming kernel with self-pairs yields only $2S_z(C)+1\ge M_n2^{-na_z}$, which gives zero information on the positive off-diagonal sum at rates below $a_z$. The [Delsarte-energy obstruction](2026-12-02-codex-solve-wave3.md) shows that even all pair-distance linear constraints can miss the expurgated value on the curved branch. The BSC conjecture in the frozen liminf convention and the mathematical limsup question remain open.
- **Using the matched-channel comparison alone up to the critical rate.** After energy saturation the upper bound in (1) becomes $\max(a_z-R,\kappa_W a_z)$. It leaves room above the line when $R>(1-\kappa_W)a_z$. The tilted prefix list argument supplies the needed bound in this interval.

## References

- [1] M. V. Burnashev, “On the BSC reliability function: Expanding the region where it is known exactly,” *Probl. Inf. Transm.*, 51(4), 307–325, 2015. [Journal record](https://www.mathnet.ru/eng/ppi/v51/i4/p3) · [Author version, Theorem 1](https://arxiv.org/pdf/1603.04564#page=3).
- [2] M. Alsan, “Extremality for Gallager's reliability function $E_0$,” *IEEE Trans. Inf. Theory*, 2015. [Journal DOI](https://doi.org/10.1109/TIT.2015.2424953) · [Author version, Eq. (48)](https://arxiv.org/pdf/1312.4468#page=12).
- [3] C. E. Shannon, R. G. Gallager, and E. R. Berlekamp, “Lower bounds to error probability for coding on discrete memoryless channels. II,” *Inform. Control*, 10(5), 522–552, 1967. [Published text](https://mast.queensu.ca/~math474/shannon-gallager-berlekamp67-II.pdf).
- [4] A. Barg and A. McGregor, “Distance distribution of binary codes and the error probability of decoding,” *IEEE Trans. Inf. Theory*, 51(12), 4237–4246, 2005. [Published text](https://people.cs.umass.edu/~mcgregor/papers/05-ieeetrans.pdf).
- [5] S. Litsyn, “New upper bounds on error exponents,” *IEEE Trans. Inf. Theory*, 45(2), 385–398, 1999. [Author-uploaded published text](https://www.researchgate.net/publication/3079721_New_upper_bounds_on_error_exponents) · [Author version with explicit first-LP formula](https://www.academia.edu/2595601/New_upper_bounds_on_error_exponents).
- [6] M. M. Wilde, “Finite-blocklength classical communication over the quantum erasure channel with and without classical feedback,” 2026. [arXiv:2610.00440, Proposition 8.7](https://arxiv.org/pdf/2610.00440#page=40).
- Earlier BSC attempts read [small-crossover distance comparison](2026-12-02-codex-cat-reliability.md), [very-noisy straight-line bound](2026-12-02-codex-open-entropy.md), [Delsarte-energy obstruction](2026-12-02-codex-solve-wave3.md), and [same-branch distance reduction](2026-12-03-codex-attack-bsc.md). The cross-channel input is the [sampled pair-sum converse](../dmc-zero-rate-error-exponent/2026-12-03-codex-scheduled.md).
