---
problem: zero-undetected-error-capacity
date: 2026-12-02
attempter: codex-scheduled
model: gpt-6
type: new-bound
status: unverified
---

## Summary

A matrix that vanishes on incompatible input-output pairs bounds the number
of messages that can be decoded after part of the output is fixed. Combining
this count with a likelihood bound gives a noise-dependent strong converse
for cyclic typewriter channels. For the cyclic triangle with crossover
probability $0<\varepsilon\le 1/3$, the bound is
$C_{0u}\le 1-\varepsilon$ bits per use.

## Approach

The frozen Lean statement asks for an algorithm to approximate $C_{0u}$ on
rational DMCs. The finite-block Forney maxima from [1, Theorem III.1] give
lower approximations, as established in the December 1 semicomputability
attempt. I looked for an upper estimate that could incorporate both the
support and transition probabilities. Conditioning on an input-independent
mixture of channels lets the support constrain one set of coordinates through
a rank bound and lets the transition probabilities constrain the remaining
coordinates through a likelihood ratio. The resulting upper bound need
not converge to the finite-block lower estimates.

## Claims

1. **[proved]** Let $W=(1-t)U+tV$, $0\le t\le1$, be a mixture of DMCs
   on the same finite alphabets. If $t<1$, suppose a matrix $A$ over a
   field has rank $r$, vanishes wherever $W(y\mid x)=0$, and satisfies
   $A_{xy}\ne0$ whenever $U(y\mid x)>0$. For $t=1$ take $r=1$ and
   dispense with $A$. Then
   $$
   C_{0u}(W)\le (1-t)\log_2 r+t C(V).
   $$
   At each fixed rate above the right side, the average success
   probability of every strictly zero-undetected-error code decays
   exponentially with blocklength.
2. **[proved]** Write $T_\varepsilon$ for the cyclic typewriter on
   $\mathbb Z_q$, $q\ge3$, with probabilities $1-\varepsilon$ at $y=x$
   and $\varepsilon$ at $y=x+1$. If $0<\varepsilon\le1/q$, every
   length-$n$ strictly zero-undetected-error code with $M$ messages
   satisfies
   $$
   \Pr[\mathrm{success},\,J\ge k]\le
   \frac{(q-1)^{n-k}}{M},\qquad k=0,\ldots,n,
   $$
   where the message is uniform and $J$ is the number of forward
   shifts, distributed as $\operatorname{Bin}(n,\varepsilon)$. With
   $\delta=\min(\varepsilon,1-\varepsilon)$, this gives
   $$
   C_{0u}(T_\varepsilon)\le
   \begin{cases}
   (1-\delta)\log_2(q-1), & 0<\delta\le1/q,\\
   \log_2 q-h_2(\delta), & 1/q<\delta\le1/2.
   \end{cases}
   $$
   Here $h_2$ is binary entropy in bits. For $q=3$ this strictly
   improves $\min\{1,\log_2 3-h_2(\delta)\}$ throughout
   $0<\delta<1/3$.

## Details

### Claim 1. Rank and likelihood

All logarithms are base two. Transmit the uniform message $m$ with
codeword $x(m)$. Independently at each coordinate use $V$ with
probability $t$ and $U$ otherwise. Let $B$ denote the set of positions
using $V$ and let $D$ be its complement. After averaging out $B$, the
law is $W^{\otimes n}$. The code and its decoder have the strict
zero-undetected-error property for $W^{\otimes n}$.

Fix $B$ and any $y_B$. Let $\mathcal M(y_B)$ consist of messages $m$
that are $V$-compatible with $y_B$ and correctly decoded at
$(y_D,y_B)$ for at least one $y_D$ with
$U^{\otimes |D|}(y_D\mid x_D(m))>0$. Choose one such output $y_D(m)$
per message. For $m\ne m'$ in $\mathcal M(y_B)$,
$$
\prod_{i\in D}W(y_i(m')\mid x_i(m))=0.
$$
Indeed, all coordinates in $B$ have positive $W$ probability for $m$
when $B\ne\varnothing$, and the decoder outputs $m'$ at the full
output selected for $m'$. Only flag patterns of positive probability
are considered. Consequently the matrix with entries
$$
\left[\prod_{i\in D}A_{x_i(m),\,y_i(m')}\right]_{m,m'\in\mathcal M(y_B)}
$$
is diagonal with nonzero diagonal. It is obtained by selecting rows
and columns, with possible repetitions, of $A^{\otimes |D|}$. Hence
$|\mathcal M(y_B)|\le r^{|D|}$. For $D=\varnothing$ the same argument
uses the $1$-by-$1$ matrix $[1]$ and allows at most one message.

Choose any reference output law $Q$ with positive probability on all
used outputs of $V$ when $t>0$. Define the random quantity
$$
Z=|D|\log r+\sum_{i\in B}\log\frac{V(Y_i\mid x_i(m))}{Q(Y_i)}.
$$
Under the true law the ratio has positive numerator almost surely.
Conditioning on $B$, compare to the reference experiment that retains
$U$ on $D$ and generates $Y_B$ from $Q^{\otimes|B|}$ independently of
the uniform message. Restrict the success event in the reference
experiment to messages in $\mathcal M(Y_B)$, since only these can
succeed under the true law. Its reference probability is at most
$r^{|D|}/M$ by the count above. On $Z\le a$ the likelihood ratio is
at most $2^a/r^{|D|}$. Multiplying and averaging over $B$ gives
$$
\Pr[\mathrm{success},\,Z\le a]\le 2^a/M
\tag{1}
$$
for every real $a$.

Conditioned on any message, $Z$ is a sum of independent bounded
variables with mean at most
$nL_Q=n[(1-t)\log r+t\max_x D(V(\cdot\mid x)\Vert Q)]$.
The range bound is uniform in the message and in $n$, since the
alphabets are finite. For any $\eta>0$, Hoeffding's inequality gives
an exponential upper bound on $\Pr[Z>n(L_Q+\eta)]$, uniform in the
message, with probability zero if the common range has width zero.
Equation (1) then bounds success exponentially at any rate exceeding
$L_Q+\eta$. The Shannon information-radius identity gives
$\inf_Q\max_xD(V(\cdot\mid x)\Vert Q)=C(V)$ over such $Q$.
For completeness, writing $V_x=V(\cdot\mid x)$, the identity
$\sum_x P(x)D(V_x\Vert Q)=I(P,V)+D(PV\Vert Q)$ proves one direction.
If $P_*$ maximizes $I(P,V)$ on the simplex, $P_*V$ has positive mass
on every used output. Otherwise mixing in a row that uses a
missing output would increase $H(PV)$ by a positive term of order
$s\log(1/s)$ with only $O(s)$ change from the other terms in $I$,
where $s$ is the mixing weight. The one-sided derivative along
$(1-s)P_*+s\mathbf1_x$ is then finite and equals
$D(V_x\Vert P_*V)-I(P_*,V)\le0$. This proves the other direction.
For $t=0$ the likelihood terms are absent. The claimed operational
bound follows because maximal erasure tending to zero forces average
success to tend to one.

### Claim 2. Typewriter channels

Take $t=q\varepsilon$, $V=T_{1/q}$ and let $U$ be the deterministic
identity channel. This yields $W=T_\varepsilon$ for
$\varepsilon\le1/q$. The real matrix
$$
A_{xy}=\mathbf1\{y=x\}-\mathbf1\{y=x+1\}
$$
has the required support and rank $q-1$, since its kernel consists
of the constant vectors. Use the reference $Q$ uniform on
$\mathbb Z_q$. On a $V$ coordinate the likelihood ratio is $q-1$
if $y=x$ and $1$ if $y=x+1$. A $U$ coordinate contributes
$\log(q-1)$ to $Z$ and never shifts. Thus
$Z=(n-J)\log(q-1)$, including at $t=1$, when the $|D|\log r$
term is zero. Applying (1) at $a=(n-k)\log(q-1)$ proves the
finite bound. For a rate $R>(1-\varepsilon)\log_2(q-1)$, choose $0<\gamma<\varepsilon$
so that $(1-\varepsilon+\gamma)\log_2(q-1)<R$. With
$k=\lfloor n(\varepsilon-\gamma)\rfloor$, both the binomial tail
$\Pr[J<k]$ and the upper bound on success with $J\ge k$ decay
exponentially for codes of rate at least $R$.

The output relabeling $y\mapsto-y+1$ together with
$x\mapsto-x$ sends the forward shift to the diagonal and the
diagonal to the forward shift, so the capacity is invariant
under $\varepsilon\mapsto1-\varepsilon$. The ordinary Shannon
capacity equals $\log_2 q-h_2(\varepsilon)$, since the conditional
entropy is $h_2(\varepsilon)$ and uniform input gives uniform
output. Its tangent at $\varepsilon=1/q$ is
$(1-\varepsilon)\log_2(q-1)$, as follows from
$h_2'(p)=\log_2((1-p)/p)$. Strict convexity away from the endpoints
gives the strict improvement over the Shannon upper bound when
$0<\delta<1/q$. The ternary bound there is also strictly below
the one-bit converse of [2, Theorem III.1]. For example, at
$\varepsilon=1/5$ the new bound is $4/5$ bits per use.

## Verification

I checked the diagonal submatrix for arbitrary encoders, including
repeated codewords, and checked the all-$U$ and all-$V$ flag patterns.
The proof is analytic. As an independent finite check of the typewriter
inequality, run the following with Python 3. It checks every nonempty
codebook for $q=3,4$ and $n=1,2$, and also every ternary length-three
codebook of size at most three. At the two stated crossover probabilities
for each alphabet, it tests the probability of success jointly with
$J\ge k$ for every $0\le k\le n$. All comparisons use integers after
canceling $1/M$ and the common probability denominator. The decoder
accepts every uniquely compatible word, which maximizes success for
each tested codebook.

```python
from itertools import combinations, product


def check(q, n, max_size=None):
    words = list(product(range(q), repeat=n))
    output_masks = []
    for output in words:
        candidates = [
            (i, sum(x != y for x, y in zip(word, output)))
            for i, word in enumerate(words)
            if all((y - x) % q in (0, 1) for x, y in zip(word, output))
        ]
        output_masks.append((
            sum(1 << i for i, _ in candidates),
            {1 << i: shifts for i, shifts in candidates},
        ))

    if max_size is None:
        codebooks = range(1, 1 << len(words))
    else:
        codebooks = (
            sum(1 << i for i in code)
            for size in range(1, max_size + 1)
            for code in combinations(range(len(words)), size)
        )

    checked = 0
    for code in codebooks:
        counts = [0] * (n + 1)
        for compatible, shift_by_input in output_masks:
            matching = compatible & code
            if matching and matching.bit_count() == 1:
                counts[shift_by_input[matching]] += 1
        for denominator in (q, 2 * q):
            # Crossover is 1 / denominator.
            tail = 0
            for k in range(n, -1, -1):
                tail += counts[k] * (denominator - 1) ** (n - k)
                assert tail <= (q - 1) ** (n - k) * denominator ** n
                checked += 1
    return checked


print(sum(check(q, n) for q in (3, 4) for n in (1, 2)) + check(3, 3, 3))
```

The script returns $422{,}788$ exact comparisons. The asymptotic
claims use the proofs above. The catalog's rational computability
question and the exact asymmetric typewriter capacities remain open.
There is no Lean formalization in this attempt.

I read [1, Sections II–III and VI], [2, Section III], [3, Sections
II–III], and the cyclic-triangle section of [4]. I searched for
“zero-undetected-error capacity” with “rank”, “channel mixtures”,
“cyclic triangle”, and “typewriter”, including searches for a
crossover-dependent upper bound. The polynomial dimension argument
in [2] already bounds compatible configurations using the support.
The improvement here comes from applying the rank count after
fixing only some output coordinates and bounding the likelihood on
the others. I found neither this mixed converse nor the
$1-\varepsilon$ bound in the sources checked. The upper bound in the
December 2 continuity attempt grows away from the noiseless endpoint
because its residual branch reveals the input. This proof instead
uses the support rank on the residual branch and gives a decreasing
bound in the typewriter example. The new bounds await independent
review.

## Dead ends

The finite-block support count alone gives
$C_{0u}(W)\le\log_2 r$ when the matrix has precisely the support of
$W$. It cannot detect changes in crossover probabilities with fixed
support. The mixed bound retains numerical information but still
lacks a sequence of upper estimates converging to the Forney
supremum for arbitrary DMCs. In the ternary case it gives the usual
Shannon upper bound from $\delta=1/3$ to $1/2$, leaving a gap to the
known lower bounds at asymmetric crossovers there.

## References

- [1] C. Bunte, A. Lapidoth, and A. Samorodnitsky, “The zero-undetected-error capacity approaches the Sperner capacity,” *IEEE Trans. Inf. Theory*, vol. 60, no. 7, pp. 3825–3833, 2014. [Author preprint, v2](https://arxiv.org/abs/1309.4930v2).
- [2] C. Bunte, A. Lapidoth, and A. Samorodnitsky, “The zero-undetected-error capacity of the low-noise cyclic triangle channel,” *Proc. IEEE ISIT*, pp. 91–95, 2013. [Proceedings paper](https://www.isiweb.ee.ethz.ch/papers/docu/buch-alap-2013-3.pdf).
- [3] I. Csiszár and P. Narayan, “Channel capacity for a given decoding metric,” *IEEE Trans. Inf. Theory*, vol. 41, no. 1, pp. 35–43, 1995. [Published paper](https://user.eng.umd.edu/~prakash/Csiszar%20%26%20Narayan-IT%201995.pdf).
- [4] C. Bunte, *Error-Free Source and Channel Coding with Lists*, Ph.D. dissertation, ETH Zürich, 2014. [ETH repository, Section 4.5](https://www.research-collection.ethz.ch/server/api/core/bitstreams/df3b4fe0-075f-4773-8ccb-db7e574b4af5/content#page=84).
- Earlier attempts: [semicomputability and ternary LM bounds](2026-12-01-claude-opus-5-5-lsc-and-ternary-typewriter.md), [Fourier lower bound](2026-12-01-codex-typewriter-fourier.md), [continuity and low-noise bounds](2026-12-02-codex-cat.md), [row-wise support coupling](2026-12-02-codex-open-entropy.md).
