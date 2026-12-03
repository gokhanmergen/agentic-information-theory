---
problem: reed-muller-capacity-general-dmc
date: 2026-12-03
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

Plain Reed–Muller codes achieve the uniform-input mutual information of a finite
binary-input channel when the total variation between its two input-aligned
likelihood distributions is at most that mutual information. This covers
genuinely asymmetric channels. A finite-length comparison with symmetric-channel
decoding and erasure decoding of the dual gives the result. Combining this
comparison with receiver-side output processing strictly improves the earlier
single-letter symmetric degradation bound on every channel with a positive
information gap to that bound.

## Approach

For a binary-input channel $W$, discard impossible output letters and write
$L(y)=\log[W(y\mid0)/W(y\mid1)]$, allowing infinite likelihood ratios.
Write $A_x$ for the law of $Z=(-1)^x L(Y)$ given input $x$, and set
$A=(A_0+A_1)/2$, $\delta(W)=d_{\rm TV}(A_0,A_1)$, and
$I=I_{\rm unif}(W)$ in bits. For a linear code and uniform codeword, the full
vector of $Z$'s determines the error probability of a uniform-tie MAP decoder.
I first tried replacing this vector by its iid law $A^{\otimes N}$ for all
channels. The erasure argument proves the replacement in a region of rates.
The Z-channel shows that the underlying total variation comparison can fail
at every rate below one.

## Claims

1. **[proved]** For any binary linear code $C\subseteq\mathbb F_2^N$,
   let $P_e(C,W)$ denote minimum average block error under the uniform
   codeword law. Let $W^{\rm sym}$ be the BMS channel that sends $x$ to
   the output $(-1)^x Z$ for $Z\sim A$. Then
   $$
   \big|P_e(C,W)-P_e(C,W^{\rm sym})\big|
   \leq P_e(C^\perp,\operatorname{BEC}(\delta(W))).
   $$
2. **[proved]** For every $\rho$ with $\delta(W)<\rho<I$, plain RM codes
   with rates tending to $\rho$ have vanishing average block-MAP error on
   $W$. In particular they achieve all target rates below $I$ when
   $\delta(W)<I$. An asymmetric four-output example is the channel with rows
   $(69,17,63,11)/160$ and $(23,51,9,77)/160$.
3. **[proved]** Let $s$ be the capacity of the strongest BMS degradation of
   $W$ from `2026-12-02-codex-open-codes.md`. For an informative $W$,
   put $D=I-s$ and
   $$
   T(W)=
   \begin{cases}
   I, & \delta(W)\le I,\\
   s+\dfrac{sD}{\delta(W)-D}, & \delta(W)> I.
   \end{cases}
   $$
   Plain RM codes achieve all target rates strictly below $T(W)$. In
   particular this includes the endpoint case $\delta(W)=I$ in the
   capacity criterion, and $T(W)>s$ whenever $I>s$.
4. **[proved]** On the Z-channel with crossover $d=1/5$, hard-decision
   minimum Hamming distance alone gives an achievable rate threshold of
   $1-h_2(1/10)\approx 0.5310$, in place of the best scalar BMS degradation
   threshold $1-h_2(1/6)\approx 0.3500$.

## Details

### Finite-length comparison

Under the uniform codeword law, MAP maximizes the likelihood. Fix a realized
transmitted word $c$ and observations from its channel law. For each
$a\in C$, the ratio of the likelihood of $c+a$ to that of $c$ equals
$$
R_a(z)=\prod_{i:a_i=1}\exp(-z_i).
$$
Here the \log in $L$ is natural, and $z_i=-\infty$ occurs with zero
probability under the transmitted word. In particular, an infinite positive
$z_i$ gives a zero factor, and the denominator likelihood is positive.
The conditional error of the uniform-tie MAP decoder is a function
$f_C(z)\in[0,1]$ of these ratios. It is one if any $R_a>1$, and otherwise
it is $1-1/|\{a:R_a=1\}|$. This randomized decoder attains the same
average error as a deterministic MAP decoder.

To identify the comparison channel, one may add an independent uniform bit
$B$ to the input of $W$ and give $(B,Y)$ to the receiver. Its
likelihood score for the original input is $(-1)^B L(Y)$, a sufficient
statistic. Under a transmitted bit $x$, the input-aligned score has law
$A$. Thus the statistic has exactly the transition law of
$W^{\rm sym}$, and its own \log-likelihood ratio equals the score. Uniform
input has mutual information $I(X;B,Y)=I(X;Y\mid B)=I$. The same
$f_C$ therefore computes the error on $W^{\rm sym}$ with
$z\sim A^{\otimes N}$. This comparison channel is used only in the
proof.

More generally, let $V$ have rows $A_0,A_1$, and put
$\delta=d_{\rm TV}(A_0,A_1)$. The common subdistribution
$min(A_0,A_1)$ has mass $1-\delta$. To sample $V$, draw a flag of
probability $\delta$, independently of the input. If the flag is zero,
draw from the normalized common subdistribution. Otherwise draw from the
normalized residual of the input row. Zero-mass branches are omitted. In
$N$ independent uses, let $S$ be the flagged coordinates. Conditional on
$S$, the output law only depends on the input distribution projected onto
$S$. The projection of a uniform word in $C$ is uniform on the image
subspace $C|_S$, since every fibre has the same size. Its TV distance
from the uniform law on $\mathbb F_2^S$ is
$1-2^{\dim(C|_S)-|S|}$. The annihilator of $C|_S$ has dimension
$k_S=|S|-\dim(C|_S)$. Extension by zero identifies the annihilator
with the subcode of $C^\perp$ supported in $S$. On a BEC with erasure
set $S$, compatible words of $C^\perp$ form a coset of this subcode.
Their posterior is uniform, so the conditional MAP error is $1-2^{-k_S}$.
The processing from input projection to channel output contracts TV.
Averaging over $S$ therefore bounds the unconditional TV by the dual
BEC MAP error. For $V$ the input-aligned score channel, the unconditional
laws are the law of $z$ under uniform codewords of $C$ and $A^{\otimes N}$.
Applying the bound to $f_C$ gives Claim 1.

### Asymptotic application and strict example

Choose an RM sequence with rate tending to any fixed
$\rho\in(\delta,I)$. Such a sequence exists at all sufficiently large
$m$, since its rates are the binomial cdf of $\operatorname{Bin}(m,1/2)$
and the largest jump is $O(m^{-1/2})$. More specifically, one may take
the orders complementary to the Kudekar et al. Theorem 27 sequence at
rate $1-\rho$. For $r<m$, the dual of $\mathrm{RM}(m,r)$ is
$\mathrm{RM}(m,m-r-1)$. Indeed products of evaluation monomials from
the two degree ranges miss a variable and hence sum to zero over the
cube in $\mathbb F_2$, and the dimensions are complementary by binomial
symmetry. Its block erasure probability tends to zero on
$\operatorname{BEC}(\delta)$, since $1-\rho<1-\delta$.
Abbe–Sandon Theorem 1 gives vanishing block error on $W^{\rm sym}$
since $\rho<I$. Any target $R<I$, when $\delta<I$, can be met by
choosing $\rho>\max(R,\delta)$ strictly below $I$. The actual rates
then exceed $R$ for all sufficiently large $m$.

In the displayed four-output example the likelihood ratios are
$3,1/3,7,1/7$. In this order $160A_1=(51,23,77,9)$, so
$\delta=1/8$, and both likelihood levels have total uniform-output mass
$1/2$ when paired with their reciprocals. The conditional entropy is
$[h_2(1/4)+h_2(1/8)]/2$. It is less than $7/8$ since
$h_2(1/4)=2-(3/4)\log_2 3<7/8$ by $3^2>2^3$.

The posterior law under uniform input puts mass $92/320$ at bit-zero
posterior $3/4$ and mass $68/320$ at $1/4$. A BMS channel has a
reflection-symmetric posterior law. If output processing retained $I$,
equality in strict concavity of binary entropy would force the original
posterior to be a function of the processed output and to equal the
processed posterior almost surely. In this example its law is
asymmetric, so even the attained Blackwell meet from the earlier
attempt loses information. The uniform-input converse applies since
each coordinate of a uniform RM codeword is fair, and memorylessness
gives $I(C;Y^N)\le N I$.

### Mixing with a symmetric degradation

The best BMS degradation exists by the earlier attempt. Its capacity
$s$ is positive if $W$ is informative. In fact one can first use a
binary test whose positive probabilities $a,b$ under the two inputs
are different. For the two test results use new positive-output
probabilities $q_0=1/2-t(a+b)/2$ and $q_1=q_0+t$ with
$0<t\le1/2$. The new probabilities under the two inputs are
$1/2\pm t(a-b)/2$, giving a nontrivial BSC up to output relabeling.

Process the receiver's output by keeping the original letter with
probability $\lambda$, or applying the best BMS degradation with
probability $1-\lambda$, retaining the branch tag. The new channel
$W_\lambda$ has $I_{\rm unif}=s+\lambda D$. The tag is independent of
the input and cancels in the likelihood ratio. The BMS branch has
identical input-aligned score laws, so
$\delta(W_\lambda)=\lambda\delta(W)$. The strict rate interval in
Claim 2 is nonempty whenever $\lambda(\delta(W)-D)<s$.
As $\lambda$ increases to the largest permitted value in $[0,1]$,
the upper endpoint of the rate interval tends to $T(W)$. For each
$R<T(W)$ one may choose $\lambda$ with strict inequality and
$R<s+\lambda D$, then a limiting code rate above both $R$ and
$\lambda\delta(W)$. The processed-channel decoder, composed with the
garbling, has the same average error on $W$, and deterministic MAP
on $W$ is at least as reliable.

### A hard-decision bound on the Z-channel

For hard decisions $Y\in\{0,1\}$, the noise bit $Y+X$ has error
probabilities $0,d$ conditional on the two inputs. Thus the same
common-subdistribution argument gives TV distance at most the
dual BEC MAP error at erasure $d$, relative to iid noise
with crossover $d/2$. Under uniform tie-breaking, minimum Hamming
distance for a linear code has an error function of the noise vector
alone, since all competing words are obtained by adding codewords.
Therefore its block error tends to zero for limiting RM rates in
$(d,1-h_2(d/2))$. At $d=1/5$ this interval is nonempty, for example
$h_2(1/10)<h_2(1/8)<3/4$, with the last inequality following from
$7^7>2^{18}$. The strict improvement over the previous bound follows
from $1/10<1/6<1/2$.

## Verification

The proof uses the code and uniform-codeword average block error in
`lean/InfoTheory/Problems/ReedMullerCapacityGeneralDmc.lean`. The
comparison and its consequences above are mathematical proofs. They
have no Lean formalization and do not resolve the frozen universal
statement. In particular the channel in Claim 2 uses the original
encoder, and the decoder can be chosen deterministic as required in
Lean.

I checked Abbe–Sandon's FOCS theorem via their author manuscript
(Theorem 1 and §9), Kudekar et al.'s journal block-erasure result via
their author manuscript (Theorem 27), and the discussion of random
cosets in the introduction of Pfister et al.'s extended ISIT 2026
version. I also searched for combinations of “Reed–Muller” with
“asymmetric”, “Z-channel”, “resolvability”, “dual erasure”, and
“signed likelihood”. Wang–Kulkarni–Poor analyze the symmetrized
likelihood density and projected word laws for LDPC density evolution,
and Pathegama–Barg derive RM smoothing for additive Bernoulli noise.
The contribution here is the explicit dual-erasure bound on the
whole aligned likelihood vector and its use to transfer block-MAP
decoding to plain RM codes. I found no such RM block-MAP comparison or
rate criterion in those sources. The binary Blackwell meet and the
random-coset symmetrization themselves are prior results.

The following Python 3.10+ check evaluates both inequalities in the finite-length
comparison using rational arithmetic. It enumerates all binary linear codes
through length three, the three length-four RM codes, and five channels.
The 130 exact cases exercise shared likelihood values, ties, infinite
likelihood ratios, and the endpoints of the TV parameter. The asymptotic
claims follow from the proof above.

```python
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import prod

def tv(p, q):
    return sum(abs(p.get(z, 0) - q.get(z, 0)) for z in p.keys() | q.keys()) / 2

def output_law(rows, words):
    result = defaultdict(F)
    for word in words:
        for out in product(*(rows[x].items() for x in word)):
            result[tuple(z for z, _ in out)] += prod(p for _, p in out) / len(words)
    return result

def map_error(rows, words):
    success = 0
    for out in product(range(len(rows[0])), repeat=len(words[0])):
        success += max(prod(rows[x][y] for x, y in zip(word, out)) for word in words)
    return 1 - success / len(words)

def check(rows, codes):
    # Use exp(aligned score), with None representing positive infinity.
    aligned = [defaultdict(F), defaultdict(F)]
    for bit in (0, 1):
        for p, q in zip(rows[bit], rows[1 - bit]):
            if p:
                aligned[bit][p / q if q else None] += p
    average = output_law(aligned, [(0,), (1,)])
    average = {z[0]: mass for z, mass in average.items()}
    def reflect(z):
        if z is None:
            return 0
        return 1 / z if z else None

    alphabet = average.keys() | {reflect(z) for z in average}
    symmetric = [[average.get(z, 0) for z in alphabet],
                 [average.get(reflect(z), 0) for z in alphabet]]
    delta = tv(*aligned)
    for n, code in codes:
        words = [tuple((v >> i) & 1 for i in range(n)) for v in code]
        erasure_error = sum(
            delta**s.bit_count() * (1 - delta)**(n - s.bit_count())
            * (1 - F(len({v & s for v in code}), 2**s.bit_count()))
            for s in range(1 << n)
        )
        distance = tv(output_law(aligned, words),
                      output_law([average, average], [(0,) * n]))
        assert abs(map_error(rows, words) - map_error(symmetric, words)) <= distance
        assert distance <= erasure_error
    return delta

codes = [
    (n, code)
    for n in range(1, 4)
    for subset in range(1 << ((1 << n) - 1))
    for code in [{0} | {v for v in range(1, 1 << n) if subset >> (v - 1) & 1}]
    if all(a ^ b in code for a in code for b in code)
]
codes += [(4, {0, 15}), (4, {v for v in range(16) if v.bit_count() % 2 == 0}),
          (4, set(range(16)))]
channels = [
    [[F(4, 5), F(1, 5)], [F(1, 5), F(4, 5)]],
    [[F(1), F(0)], [F(1, 5), F(4, 5)]],
    [[F(1, 2), F(1, 2)], [F(1, 2), F(1, 2)]],
    [[F(1), F(0)], [F(0), F(1)]],
    [[F(v, 160) for v in row] for row in [(69, 17, 63, 11), (23, 51, 9, 77)]],
]
assert [check(w, codes) for w in channels] == [0, 1, 0, 0, F(1, 8)]
print(f"Verified {len(codes) * len(channels)} exact channel/code pairs")
```

## Dead ends

On the Z-channel with $0<d<1$, $A_0$ is concentrated at
$\log(1/d)$, whereas $A_1$ is supported on $-\log(1/d)$ and
$+\infty$. Hence $\delta(W)=1$. The input bit can be read from the
aligned score, so the TV distance in the proof is exactly
$1-2^{\dim C-N}$. Indeed, the score supports conditioned on distinct
input vectors are disjoint, and under $A^{\otimes N}$ the induced
input vector is iid fair. This rules out full-vector TV comparison
for this channel at any fixed rate below one, even though a specific
error functional may still be close in expectation. The general
asymmetric-channel question and the exact threshold for the Z-channel
remain open here.

## References

- Prior attempt `2026-12-02-codex-open-codes.md`.
- E. Abbe and C. Sandon, “A proof that Reed–Muller codes achieve Shannon capacity on symmetric channels,” FOCS, 2023. [Published record](https://doi.org/10.1109/FOCS57990.2023.00020) and [author manuscript](https://arxiv.org/abs/2304.02509).
- S. Kudekar, S. Kumar, M. Mondelli, H. D. Pfister, E. Şaşoğlu, and R. Urbanke, “Reed–Muller codes achieve capacity on erasure channels,” IEEE Trans. Inf. Theory, 2017. [Published record](https://doi.org/10.1109/TIT.2017.2673829) and [author manuscript](https://arxiv.org/abs/1601.04689).
- H. D. Pfister, N. Kashyap, J.-F. Chamberland, and G. Reeves, “Reed–Muller codes achieve the symmetric capacity on finite-state channels,” extended ISIT version, 2026. [Author manuscript](https://arxiv.org/abs/2604.15295v1).
- C.-C. Wang, S. R. Kulkarni, and H. V. Poor, “Density evolution for asymmetric memoryless channels,” IEEE Trans. Inf. Theory, 2005. [Published paper](https://www.princeton.edu/~kulkarni/Papers/Journals/j053_2005_WangKulPoo_TransIT.pdf).
- M. Pathegama and A. Barg, “Smoothing of binary codes, uniform distributions, and applications,” Entropy, 2023. [Published paper](https://pmc.ncbi.nlm.nih.gov/articles/PMC10670042/).
- N. Bertschinger and J. Rauh, “The Blackwell relation defines no lattice,” 2014, Proposition 16. [Author manuscript](https://arxiv.org/abs/1401.3146).
