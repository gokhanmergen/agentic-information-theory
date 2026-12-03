---
problem: dmc-zero-rate-error-exponent
date: 2026-12-03
attempter: codex-scheduled
model: gpt-6
type: new-bound
status: unverified
---

## Summary

Independent sampling of messages gives a finite-block converse in terms of the Hamming energy of an arbitrary equal-weight binary code. At fixed Bhattacharyya coefficient this gives a rate-dependent comparison between optimal reliability exponents, strictly improves the previous width-$R$ comparison, and enlarges the interval of exact equality. The conjectured expurgated value of the common exponent remains open.

## Approach

The frozen statement uses the liminf reliability exponent for strictly positive channels. I tried to bound it by the optimized Gallager exponents by continuing the Hamming-energy reduction of [2026-12-02-codex-solve-wave2.md](2026-12-02-codex-solve-wave2.md). The positive-semidefinite Hamming kernel controls the energy with self-pairs included, and the unrestricted off-diagonal optimum is the bottleneck below the cutoff rate. The finite-block argument below replaces the earlier minimum-distance control of triple overlaps with a bound in terms of the entire pair sum. Sampling messages independently then lets the pair and triple contributions scale with different powers of the sampling probability.

## Claims

All logs are base two. Let $W$ have finite output alphabet of size $k$ and distinct rows $P_0,P_1$ with overlapping supports. Put
$$
\begin{gathered}
z=\sum_y\sqrt{P_0(y)P_1(y)},\qquad b=-\log_2 z,\qquad
A_s=\sum_y P_0(y)^{1-s}P_1(y)^s,\\
a=\frac{-\log_2\max(A_{1/3},A_{2/3})}{2b},\qquad
\kappa_W=2-3a,\qquad a_z=-\log_2\frac{1+z}{2}.
\end{gathered}
$$
Here $0<z<1$ and $1/3\le a\le1/2$, with $a>1/3$ for positive $W$. For an indexed codebook $C=(x_i)_{i=1}^M$ of length $n$ with $M\ge2$, let $S_z(C)=M^{-1}\sum_{i<j} z^{d_H(x_i,x_j)}$. Write $F_\pm(z,R)$ for the liminf and limsup of $-n^{-1}\log_2\min_C S_z(C)$ at $M=\lceil 2^{nR}\rceil$. Write $E_\pm(W,R)$ for the corresponding branches of the optimal average error exponent. Finally put
$$
e_z(R)=\sup_{\rho\ge1}
 \left\{-\rho\log_2\frac{1+z^{1/\rho}}{2}-\rho R\right\},
$$
the optimized Gallager expurgated exponent.

1. **[proved]** If all words of $C$ have the same weight, its average ML decoding error $P_e(W,C)$ obeys
   $$
   \frac{1}{2(1+\lfloor n/2\rfloor)^{2(k-1)}}
      \min\left\{S_z(C),\,\big(S_z(C)/M\big)^{\kappa_W}\right\}
   \le P_e(W,C)\le S_z(C).
   $$
   The upper bound holds for every indexed codebook.
2. **[proved]** For $0<R<1$, for both matching limit conventions,
   $$
   F_\pm(z,R)\le E_\pm(W,R)\le
        \max\{F_\pm(z,R),\ \kappa_W(F_\pm(z,R)+R)\},
   \qquad F_\pm(z,R)\ge e_z(R).
   $$
   At $a_z\le R<1$ the energy exponent is exactly $a_z-R$ in both conventions.
3. **[proved]** If $W,V$ have the same coefficient $z$, put $\kappa_*=\max(\kappa_W,\kappa_V)$. At every common rate $0<R<1$,
   $$
   |E_\pm(W,R)-E_\pm(V,R)|
     \le [\kappa_* R-(1-\kappa_*)e_z(R)]_+,\qquad [u]_+=\max\{u,0\}.
   $$
   For $\kappa_*<1$ this is strictly smaller than $R$. It gives equality, including the endpoint, wherever
   $R\le (1-\kappa_*)e_z(R)/\kappa_*$.
   The same sequence of energy-minimizing encoders attains the corresponding optimal exponents with channel-specific ML decoders throughout that interval. The previous sufficient condition was $R<(1-\kappa_*)e_z(R)$. At $R=9/100$ the new condition proves equality for $\mathsf{BSC}(1/10)$, $\mathsf{BEC}(3/5)$, and a further strictly positive channel with the same $z=3/5$ constructed below. The previous condition fails for both comparisons involving the BSC. The conjectured value is the same for all three channels at that rate.

## Details

### 1. Finite-block converse

Write $L_i(y)=W^n(y\mid x_i)$. For $j=2,3$, let $T_j$ sum $\min_{i\in I} L_i(y)$ over all outputs $y$ and all index subsets $I$ of size $j$. Write $B=T_3/M$ and $c=(1+\lfloor n/2\rfloor)^{-(k-1)}$.

For any subset of indices $J$, define its unnormalized error mass $D(J)=\sum_y(\sum_{i\in J}L_i(y)-\max_{i\in J}L_i(y))$, with $D(\varnothing)=0$. Order the likelihoods at each output in decreasing order. The likelihood at rank $h\ge2$ has coefficient $1$ in $D(J)$, coefficient $h-1$ in $T_2(J)$, and coefficient $\binom{h-1}{2}$ in $T_3(J)$. Since $h-1-\binom{h-1}{2}\le1\le h-1$, this proves $T_2(J)-T_3(J)\le D(J)\le T_2(J)$, including ties. For two words the product geometric mean sums to $z^{d_H}$, so $T_2/M\le S_z(C)$.

For the lower bound on $T_2$, take a pair of equal-weight words. If their distance is $2m$, there are $m$ coordinates in each orientation of disagreement. Under the product probability proportional to $\sqrt{L_i L_j}$, both groups of $m$ differing coordinates have the same i.i.d. output law proportional to $\sqrt{P_0P_1}$ on the common support. The two histograms are independent. The number of histograms is at most $(m+1)^{k-1}$, since the first $k-1$ counts determine the last. By Cauchy–Schwarz their collision probability is at least $(m+1)^{-(k-1)}$. On this event the orientations cancel in the likelihood ratio, so the minimum equals the geometric mean. This proves $T_2/M\ge c S_z(C)$, including repeated words ($m=0$).

For a triple, $\min(L_i,L_j,L_\ell)\le (L_i L_j L_\ell)^{1/3}$. A coordinate with unequal bits contributes one of $A_{1/3},A_{2/3}$ to the sum of the geometric mean, and exactly two to $d_{ij}+d_{j\ell}+d_{\ell i}$. The triple overlap is therefore at most $z^{a(d_{ij}+d_{j\ell}+d_{\ell i})}$. Hölder gives each $A_s$ at $s=1/3,2/3$ at most $z^{2/3}$, with strict inequality for distinct positive rows. For instance, write the summands of $A_{1/3}$ as $P_0^{1/3}(\sqrt{P_0P_1})^{2/3}$. Cauchy–Schwarz gives $z\le\sqrt{A_{1/3}A_{2/3}}$. These inequalities give the stated range of $a$.

Let $K$ be the symmetric matrix with zero diagonal and $K_{ij}=z^{a d_{ij}}$ for $i\ne j$. The triple bound gives $T_3\le\operatorname{tr}(K^3)/6$. The sum of the cubes of the real eigenvalues is at most the $3/2$ power of the sum of their squares. Concavity of $u^{2a}$ gives
$$
\begin{aligned}
B
 &\le \frac{1}{6M}\Big(\sum_{i\ne j}(z^{d_{ij}})^{2a}\Big)^{3/2}\\
 &\le\frac{[M(M-1)]^{3/2-3a}(2M S_z(C))^{3a}}{6M}\\
 &\le \tfrac12 M^{\kappa_W}S_z(C)^{2-\kappa_W}.
\end{aligned}
$$
The last inequality uses $M(M-1)\le M^2$ and $2^{3a}\le 2^{3/2}<3$.

Choose a random $J$ by retaining each message with probability $q\in(0,1]$ independently. Restricting a full-code decoder to $J$ can preserve every correct decision it made for a retained message. Thus $D(J)$ is at most the sum of the original conditional error probabilities of the messages in $J$. Taking expectations and dividing by $qM$ gives
$$
P_e(W,C)\ \ge\ q\, T_2/M-q^2 B
             \ \ge\ q\,c S_z(C)-q^2 B .
$$
Put $A=cS_z(C)$. If $B>0$ use $q=\min(1,A/(2B))$, which gives $\min(A/2,A^2/(4B))$ as a lower bound. For $B=0$, $q=1$ gives at least $A/2$. Substituting the bound on $B$ and using $c\le1$ proves Claim 1.

### 2. Optimization and limiting exponents

Let $F_n(z,R)=-n^{-1}\log_2\min_C S_z(C)$ at size $\lceil2^{nR}\rceil$. At each $n$ the upper bound of Claim 1 gives $-n^{-1}\log_2 P_e^*(W,n,\lceil2^{nR}\rceil)\ge F_n(z,R)$.

For the converse, start with an optimal ML code with average error $\epsilon_n$ at rate $R$. At least half its messages have conditional error at most $2\epsilon_n$, and a largest weight class of these has size $M'\ge \lceil2^{nR}\rceil/[2(n+1)]$. Its error under ML is at most $2\epsilon_n$, by decoder restriction. For fixed $0<r<R$ and sufficiently large $n$, select exactly $\lceil2^{nr}\rceil$ of these messages and call the resulting code $C'$. Its ML error is still at most $2\epsilon_n$. By construction it has equal weight, $S_z(C')\ge 2^{-nF_n(z,r)}$, and $M_n(r)=\lceil2^{nr}\rceil$. Claim 1 and the monotonicity of its two terms in $S_z(C')$ give
$$
 -n^{-1}\log_2\epsilon_n
 \le\max\left\{F_n(z,r),\ \kappa_W\left(F_n(z,r)+n^{-1}\log_2 M_n(r)\right)\right\}
       +O_k(\log(n+1)/n).
$$
The maximum on the right is a continuous nondecreasing function of $F_n$, so taking each limit convention produces the corresponding inequality in terms of $F_\pm(z,r)$.

To check continuity, a uniform subset of $L$ indices from $M\ge L\ge2$ scales the expected normalized energy by $(L-1)/(M-1)$, so $F_n$ is nonincreasing in rate. For $0<r<R<1$ and $mr\ge nR$ with $m\ge n$, start with an optimal code at $(m,r)$, choose a subset of the required size with no increase in energy, and puncture $m-n$ coordinates. The energy increases by at most $z^{-(m-n)}$ in puncturing, even if codewords collide. This gives
$$
F_n(z,R)\ge (m/n)F_m(z,r)-b(m/n-1).
$$
For the liminf use $m=\lceil nR/r\rceil$ for every $n$. For the limsup use $n=\lfloor mr/R\rfloor$ along a subsequence attaining $F_+(z,r)$. The two arguments give $F_\pm(z,R)\ge (R/r)F_\pm(z,r)-b(R/r-1)$. The functions are finite because $(M-1)z^n/2\le S_z(C)\le(M-1)/2$. The inequality and monotonicity give both one-sided continuities. In particular $r\uparrow R$ gives the claimed upper bound on $E_\pm$.

For $F_\pm\ge e_z$, draw $2M$ independent uniform binary words. For fixed $\rho\ge1$, the expected average row sum of the off-diagonal entries $z^{d_{ij}/\rho}$ is $(2M-1)((1+z^{1/\rho})/2)^n$. In a realization with average no larger, keep $M$ rows with sums at most twice that upper bound. For each retained row the sum of the powers $(z^{d_{ij}/\rho})^\rho$ over retained competitors is bounded by the $\rho$-th power of the row sum. This gives $F_-(z,R)\ge -\rho\log_2((1+z^{1/\rho})/2)-\rho R$. Take the supremum. The equality of the displayed $e_z$ with Gallager's optimized expurgated exponent follows because the single-letter quadratic in the input mass is minimized by the uniform input. [2026-12-02-codex-cat-reliability.md](2026-12-02-codex-cat-reliability.md)

The i.i.d. uniform mean of $S_z(C)$ is $(M-1)2^{-na_z}/2$. In the other direction, the positive-semidefinite matrix $G(x,x')=z^{d_H(x,x')}$ is the $n$-fold tensor power of the two-by-two matrix with diagonal $1$ and off-diagonal $z$. Its constant eigenvector yields $v^{\mathsf T}Gv\ge 2^{-na_z}$ for every probability vector $v$, by subtracting the uniform vector and using positivity on the orthogonal complement. For the empirical distribution of the indexed codebook this gives $1+2S_z(C)\ge M2^{-na_z}$. Above $a_z$ the two estimates have the same exponential rate. Continuity gives the result at $a_z$.

### 3. Matched channels

With $F=F_\pm(z,R)$, Claim 2 puts $E_\pm(W,R)$ in $[F,F+[\kappa_W R-(1-\kappa_W)F]_+]$. The term inside the positive part is nondecreasing in $\kappa_W$ because $F\ge a_z-R$, by $\rho=1$ in $e_z$. The common interval for $W,V$ and $F\ge e_z(R)$ give Claim 3. In particular, its width is at most $[R-(1-\kappa_*)a_z]_+$, strictly less than $R$ when $\kappa_*<1$. The common exponent in the equality interval equals $F$. For each $n$, an $S_z$-minimizing codebook has error at most its energy for every matched channel under that channel's ML decoder. Its error is bounded below by the channel's optimum. Taking each matching limit convention proves the claim about the common encoder sequence. When $e_z(R)\ge a_z$, the standard random-coding exponent of every matched channel is at most $e_z(R)$, because $E_0(\rho,P)$ is nondecreasing in $\rho$, and the maximized $E_0(1,P)$ is $a_z$. This monotonicity follows from the monotonicity of weighted power means. On that common subinterval the original conjecture asks whether $F_-(z,R)=e_z(R)$.

There is a second criterion for symmetric matched channels. Suppose exchanging the inputs can be implemented by a permutation of the outputs. The uniform input maximizes $E_0(\rho,P)$ for $\rho\in[0,1]$, because the sum inside its negative logarithm is convex and invariant under exchanging the input masses. For the uniform input, Alsan's Theorem 1, Eq. (48), at $\rho_1=\rho_2=1$ gives $E_0'(1,W)\ge E_0'(1,\mathsf{BSC}(p))$ for the BSC of the same $z$, since $E_0(1)=a_z$ for both. For $R\le E_0'(1,\mathsf{BSC}(p))$, concavity of $E_0$ makes $\rho=1$ optimal in the random-coding exponent, so $E_r(W,R)=a_z-R\le e_z(R)$. Thus the conjectured right side is common to symmetric channels in the new equality interval whenever $R\le E_0'(1,\mathsf{BSC}(p))$. [Alsan, Theorem 1](https://arxiv.org/pdf/1312.4468#page=12)

For the example, $\kappa_{\mathsf{BEC}}=1/2$. For $\mathsf{BSC}(1/10)$, $z=3/5$ and
$$
A_{1/3}=A_{2/3}=(9/1000)^{1/3}+(81/1000)^{1/3}.
$$
Take a third channel that with probability $\lambda$ outputs an erasure flag, and otherwise transmits through $\mathsf{BSC}(p_0)$, with $p_0=(9/41)^2$. Its two rows on the three outputs are strictly positive. The BSC in its nonerasure branch has affinity $z_0=2\cdot9\cdot40/41^2$, so setting $\lambda=(3/5-z_0)/(1-z_0)$ gives affinity $3/5$. Its two $A_s$ values at $s=1/3,2/3$ are both $\lambda+(1-\lambda)((p_0(1-p_0)^2)^{1/3}+(p_0^2(1-p_0))^{1/3})$.

The rational checks below certify $13/30<a<11/25$ for $\mathsf{BSC}(1/10)$ and $a>13/30$ for the third channel. Thus $17/25<\kappa_*<7/10$ for the maximum across all three channels and for each comparison involving $\mathsf{BSC}(1/10)$. Also $a_z>8/25$ and $b/2<37/100$. At $R=9/100$, the choice $\rho=1$ gives $e_z(R)>23/100$. The arithmetic-geometric mean inequality gives $e_z(R)\le b/2-R<28/100$ since $\rho\ge1$. In the new condition the coefficient $(1-\kappa_*)/\kappa_*$ exceeds $3/7$, giving a right side greater than $69/700>9/100$. The old coefficient $1-\kappa_*$ is less than $8/25$, so its right side is less than $224/2500<9/100$. The rate lies below capacity for all three channels, by the positive error exponent from Claim 2 at an intermediate larger rate below $a_z$ and the weak converse. All three channels have the output symmetry just used. At $p=1/10$ the BSC derivative is $E_0'(1)=1-h_2(1/4)=(3/4)\log_2 3-1>9/100$, as certified below, so the common conjectured value is $e_z(R)$.

## Verification

The proof uses indexed codebooks throughout, including repetitions and arbitrary tie breaking. The sampling comparison is on unnormalized conditional error sums and includes samples of sizes zero and one. The polynomial factor for pair overlap uses the equality of the two histograms on the common support. Both limiting conventions account for the rate loss from the weight restriction. The following exact checks certify the rate example and test Claim 1 on 584 small codebooks. The asymptotic conclusions follow from the proof above.

```python
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import prod

def cube_root_bounds(value):
    lo, hi = Q(0), Q(1)
    for _ in range(24):
        mid = (lo + hi) / 2
        if mid**3 <= value:
            lo = mid
        else:
            hi = mid
    return lo, hi

def affinity_bounds(first, second):
    bounds = [cube_root_bounds(x*x*y) for x, y in zip(first, second)]
    return sum(lo for lo, _ in bounds), sum(hi for _, hi in bounds)

bsc = ((Q(9, 10), Q(1, 10)), (Q(1, 10), Q(9, 10)))
bec = ((Q(2, 5), Q(0), Q(3, 5)), (Q(0), Q(2, 5), Q(3, 5)))
asymmetric = ((Q(9, 25), Q(16, 25)), (Q(25, 169), Q(144, 169)))
z_bsc = Q(3, 5)
lo, hi = affinity_bounds(*bsc)
assert hi**15 < z_bsc**13 and lo**25 > z_bsc**22
assert Q(5, 4)**25 > 2**8 and Q(5, 3)**50 < 2**37
assert 3**75 > 2**109
p0 = Q(9, 41)**2
z0 = Q(2*9*40, 41**2)
flag = (z_bsc - z0) / (1 - z0)
flagged = (
    ((1 - flag)*(1 - p0), (1 - flag)*p0, flag),
    ((1 - flag)*p0, (1 - flag)*(1 - p0), flag),
)
assert affinity_bounds(*flagged)[1]**15 < z_bsc**13
z_asymmetric = Q(63, 65)
for rows in (asymmetric, asymmetric[::-1]):
    assert affinity_bounds(*rows)[1]**5 < z_asymmetric**4

# The rational kappa values are upper bounds on the analytic ones.
checks = 0
for rows, z, kappa in (
    (bsc, z_bsc, Q(7, 10)),
    (bec, z_bsc, Q(1, 2)),
    (flagged, z_bsc, Q(7, 10)),
    (asymmetric, z_asymmetric, Q(4, 5)),
):
    output_size = len(rows[0])
    for n in range(1, 4):
        inputs = tuple(product(range(2), repeat=n))
        outputs = tuple(product(range(output_size), repeat=n))
        laws = {
            word: [prod(rows[xi][yi] for xi, yi in zip(word, y)) for y in outputs]
            for word in inputs
        }
        c = Q(1, (1 + n//2)**(output_size - 1))
        for weight in range(n + 1):
            words = [word for word in inputs if sum(word) == weight]
            for size in range(2, 6):
                for code in combinations_with_replacement(words, size):
                    likelihoods = zip(*(laws[word] for word in code))
                    error = sum(sum(column) - max(column) for column in likelihoods) / size
                    energy = sum(
                        z**sum(xi != yi for xi, yi in zip(x, y))
                        for x, y in combinations(code, 2)
                    ) / size
                    scaled = error * 2 / c**2
                    assert error <= energy
                    assert scaled >= energy or (
                        scaled**kappa.denominator >= (energy/size)**kappa.numerator
                    )
                    checks += 1
print(f"{checks} exact codebook checks")
```

I looked for a prior counterpart using “matched Bhattacharyya binary input reliability exponent,” “reverse union bound random subset code three-way overlap,” and “binary erasure reliability distance distribution.” Barg and McGregor's published Proposition 5 and Theorem 6 control the reverse union bound for the BSC, including a small-rate regime and a geometric refinement. Somekh-Baruch obtains a DMC converse using an auxiliary output and lists with a pairwise-symmetry property. Guillén i Fàbregas, Land, and Martinez compare Gallager bounds at fixed capacity for symmetric channels, and Alsan compares the uniform-input Gallager functions at a fixed value of $E_0(1)$. Moeini, Dalai, and Guillén i Fàbregas study universality across decoders and channel families. The comparison here concerns the optimal channel-specific exponents at fixed affinity and follows from an explicit finite-block power bound. I found no such power bound or wider matched-channel interval in those sources. This attempt has no independent referee review or Lean verification.

## Dead ends

- **Direct evaluation of the off-diagonal energy.** The positive-semidefinite estimate in Claim 2 becomes vacuous below $a_z$, where $M2^{-na_z}$ tends to zero and the diagonal term $1$ remains. Optimizing all pair-distance linear constraints is also insufficient in part of the low-rate range, by the feasible pseudodistributions in [2026-12-02-codex-solve-wave3.md](../bsc-reliability-function/2026-12-02-codex-solve-wave3.md).
- **Using the full unsampled code in the Bonferroni estimate.** The triangle bound is of order $M^{\kappa_W}S_z^{2-\kappa_W}$. When this term exceeds $c S_z$, subtracting it at $q=1$ loses the converse. Optimizing over $q$ keeps a nonzero bound and yields the explicit $\kappa_W(F+R)$ branch, which leaves a gap outside the equality interval.

## References

- Prior attempts for this problem. [2026-12-02-codex-cat-reliability.md](2026-12-02-codex-cat-reliability.md), [2026-12-02-codex-open-entropy.md](2026-12-02-codex-open-entropy.md), [2026-12-02-codex-solve-wave2.md](2026-12-02-codex-solve-wave2.md)
- A. Barg and A. McGregor, “Distance distribution of binary codes and the error probability of decoding,” *IEEE Trans. Inf. Theory*, vol. 51, no. 12, pp. 4237–4246, 2005. Published text. [Author copy](https://people.cs.umass.edu/~mcgregor/papers/05-ieeetrans.pdf)
- A. Somekh-Baruch, “An upper bound on the reliability function of discrete memoryless channels,” *IEEE Trans. Inf. Theory*, vol. 70, no. 5, pp. 3059–3081, 2024. Author manuscript. [arXiv:2209.00968](https://arxiv.org/abs/2209.00968)
- M. Dalai and Y. Polyanskiy, “Bounds on the reliability of typewriter channels,” *IEEE Trans. Inf. Theory*, vol. 64, no. 9, pp. 6208–6222, 2018. Author manuscript, Remark 1. [arXiv:1702.07703](https://arxiv.org/abs/1702.07703)
- A. Guillén i Fàbregas, I. Land, and A. Martinez, “Extremes of error exponents,” *IEEE Trans. Inf. Theory*, vol. 59, no. 4, pp. 2201–2207, 2013. Accepted manuscript. [arXiv:1212.1098](https://arxiv.org/abs/1212.1098)
- M. Alsan, “Extremality for Gallager's reliability function $E_0$,” *IEEE Trans. Inf. Theory*, vol. 61, no. 8, pp. 4277–4292, 2015. Author manuscript, Theorem 1. [arXiv:1312.4468](https://arxiv.org/abs/1312.4468)
- S. A. Moeini, M. Dalai, and A. Guillén i Fàbregas, “The expurgated error exponent is not universally achievable,” Nov. 2026, version 3. [arXiv:2603.01736v3](https://arxiv.org/abs/2603.01736v3)
