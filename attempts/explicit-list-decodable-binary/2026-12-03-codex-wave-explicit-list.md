---
problem: explicit-list-decodable-binary
date: 2026-12-03
attempter: codex-wave-explicit-list
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For any fixed binary linear inner code, I determine the exact combinatorial list-decoding capacity of concatenation with an arbitrary outer code, in terms of the inner code's ordinary weight enumerator. Optimizing over inner codes at rate $r$ gives a sharp two-piece tradeoff with a uniform $O(\log m/m)$ loss at inner length $m$. The tradeoff proves that the inner-rate condition in Guruswami–Rudra's capacity-achieving concatenation regime is necessary and rules out directly flattening a high-outer-rate AEL construction as a route to binary capacity. The uniform polynomial-time decoding question remains open.

## Approach

The recent AEL constructions first concatenate and then permute inner coordinates before treating the permuted blocks as symbols of an enlarged alphabet. I examined the same construction in binary Hamming distance. For a fixed inner code, the full set of possible concatenated words is a Cartesian power. Its largest binary ball intersection governs both a converse via group translation and the probability of a bad list in a random outer subcode. A nonnegative Walsh expansion of the exponential Hamming kernel reduces the ball exponent to a weight enumerator.

## Claims

1. **[proved]** Let $A\le\mathbb F_2^m$ be a fixed inner code of dimension $a>0$. Write $r=a/m$, choose a binary-linear identification of its symbols with $\mathbb F_{2^a}$, and put
   $$
   Z_A(t)=2^{-a}\sum_{x\in A}2^{-t\,\mathrm{wt}(x)},\qquad
   C_A(p)=\sup_{t\ge0}\left[-tp-\frac1m\log_2 Z_A(t)\right]\qquad (0<p<1/2).
   $$
   The supremal asymptotic rate at binary radius $p$ among codes in $A^N$, with subexponential worst-case list size as $N\to\infty$, equals $C_A(p)$. Every positive rate below $C_A(p)$ is achievable with a constant worst-case list size and an $\mathbb F_{2^a}$-linear outer code.

2. **[proved]** Let $0<r<1$, put $p_r=1-2^{r-1}$ and $t_r=\log_2((1-p_r)/p_r)$, and define
   $$
   \Phi_r(p)=
   \begin{cases}
   r-p t_r,&0<p<p_r,\\
   1-h_2(p),&p_r\le p<1/2 .
   \end{cases}
   $$
   At $r=1$ use $\Phi_1(p)=1-h_2(p)$. For integers $1\le a\le m$, every dimension-$a$ binary linear inner code obeys $C_A(p)\le\Phi_{a/m}(p)$. There exists one such code $A$ satisfying, simultaneously for every $0<p<1/2$,
   $$
   C_A(p)\ge\Phi_{a/m}(p)-\frac{\log_2(m+2)}{m}.
   $$

3. **[proved]** The upper bound $\Phi_r(p)$ also applies to arbitrary concatenation families with $N\to\infty$, equal-length inner blocks, and inner rate tending to $r>0$. The inner encodings may vary by block and need not be linear, and the inner length may grow. A rate exceeding $\Phi_r(p)$ by a fixed amount forces an exponentially large worst-case list. In particular, approaching binary capacity at radius $p$ requires inner rate at least $1+\log_2(1-p)$ in the limit. AEL flattenings with binary inner codes and outer rates tending to one cannot approach binary capacity at any fixed $0<p<1/2$.

4. **[proved]** For each fixed $p\in(0,1/2)$ there are constants $c_p>0$ and $0<b_p<1$ such that every proper binary linear inner code of length $m$ and positive dimension, with dual distance $d^\perp$, satisfies
   $$
   (1-h_2(p))-C_A(p)\ge c_p\,\frac{b_p^{d^\perp}}{m}.
   $$
   Thus any such architecture achieving gap at most $\varepsilon$ must have $m=\Omega_p(\log(1/\varepsilon))$ as $\varepsilon\downarrow0$.

## Details

### 1. The capacity of a fixed inner code

For a center $y=(y_1,\ldots,y_N)\in(\mathbb F_2^m)^N$, let its ambient ball fraction be the probability that a uniform element of $A^N$ is within Hamming distance $\lfloor p mN\rfloor$. Denote its maximum over $y$ by $Q_N$.

For $s=2^{-t}\in(0,1]$, the Walsh expansion of $f_s(z)=s^{\mathrm{wt}(z)}$ has coefficients
$$
 \widehat f_s(w)=
 \left(\frac{1+s}{2}\right)^{m-\mathrm{wt}(w)}
 \left(\frac{1-s}{2}\right)^{\mathrm{wt}(w)}\ge0.
$$
This follows by expanding the product of the one-coordinate functions. Averaging $f_s(x+y_j)$ over $x\in A$ retains just the coefficients with $w\in A^\perp$. Each has sign $(-1)^{w\cdot y_j}$, so the average is at most its value for $y_j=0$, namely $Z_A(t)$. Independence across blocks and the exponential Markov bound give
$$
 Q_N\le\inf_{t\ge0} 2^{tmpN}Z_A(t)^N=2^{-mNC_A(p)}.
$$

For the opposite exponent, use the all-zero center. If $W=\mathrm{wt}(X)$ for uniform $X\in A$, its ball fraction is $\Pr(\sum_{j=1}^NW_j\le p mN)$ for independent copies $W_j$. The finite-alphabet method of types gives the negative base-two log probability divided by $N$ in the limit as
$$
 \min_{\pi\ \colon\ \sum_x\pi(x)\mathrm{wt}(x)\le pm}D(\pi\|\mathrm{Unif}_A).
$$
Indeed, the probability of a type $\pi$ is $2^{-N D(\pi\|\mathrm{Unif}_A)+O(|A|\log(N+1))}$ and there are at most $(N+1)^{|A|}$ types. A constrained minimizer can be mixed with a small mass at the zero word to obtain strict slack if necessary. Approximating this mixture by types and taking the slack to zero proves the lower probability bound including integer rounding of the radius.

For any $t\ge0$, the distribution on $A$ proportional to $2^{-t\mathrm{wt}(x)}$ gives the divergence inequality $D(\pi\|\mathrm{Unif}_A)\ge -t\sum_x\pi(x)\mathrm{wt}(x)-\log_2 Z_A(t)$. If $pm$ is at least the uniform mean, both extrema equal zero. Otherwise there exists $t>0$ for which the tilted distribution has mean $pm$. Its mean varies continuously from the uniform mean down to zero, since $0\in A$. This choice attains equality. Thus $-\log_2 Q_N/(mN)\to C_A(p)$.

For any subcode $C\subseteq A^N$, fix a maximizing center $y$ and translate it by a uniform element $v\in A^N$. Every $c\in C$ has probability exactly $Q_N$ of lying within the radius of $y+v$, since $c+v$ is uniform in $A^N$. Some translate consequently contains at least $|C|Q_N$ codewords. This gives the converse for every subexponential list budget.

For achievability, write $q=2^a$ and take a uniform $K$-dimensional $\mathbb F_q$-linear outer code in $\mathbb F_q^N$ with $aK/(mN)\to R<C_A(p)$. Under the identification with $A^N$, any list of size greater than $q^{d-1}$ contains $d$ outer vectors that are independent over $\mathbb F_q$. A fixed independent tuple lies in the random outer code with probability at most $q^{-d(N-K)}$, as follows by counting ordered independent tuples in the two vector spaces. Every binary ball contains at most $q^N Q_N$ ambient points. Hence the probability any ball contains such a tuple is at most
$$
 2^{mN}(q^N Q_N)^d q^{-d(N-K)}
 \le 2^{mN(1-d(C_A(p)-aK/(mN)))} .
$$
Taking $d>1/(C_A(p)-R)$ gives success with arbitrarily high probability for large $N$ and list size at most $q^{d-1}$ independent of $N$. For rational $R$ below capacity, one can use multiples of a fixed $N_0$ to make $aK/(mN)=R$ exact. For zero capacity, a singleton attains rate zero. For example, with $A=\{00,11\}$ one has $Z_A(t)=(1+2^{-2t})/2$, giving $C_A(p)=(1-h_2(p))/2$.

### 2. Optimizing the inner code

At the zero center, the Walsh expansion gives $Z_A(t)\ge ((1+2^{-t})/2)^m$ from the zero coefficient, and the zero codeword gives $Z_A(t)\ge2^{-a}$. Therefore
$$
 C_A(p)\le\sup_{t\ge0}\left[-tp+\min\{r,\ 1-\log_2(1+2^{-t})\}\right].
 \tag{1}
$$
For $0<r<1$, the two entries in the minimum cross at $t_r$, and the derivative of the second entry is $2^{-t}/(1+2^{-t})$. If $p<p_r$, the objective increases up to $t_r$ and decreases afterward. If $p\ge p_r$, it is maximized at $t=\log_2((1-p)/p)\le t_r$, where its value is $1-h_2(p)$. At $r=1$ the second entry always governs. This gives the stated $\Phi_r$.

To bound the loss for a finite inner length, take a uniform dimension-$a$ binary subspace. For each nonzero $x$ the probability of membership is $(2^a-1)/(2^m-1)\le 2^{a-m}$. If $A_w$ counts codewords of weight $w\ge1$, Markov and a union bound over $w=1,\ldots,m$ give positive probability that $A_w\le(m+1)2^{a-m}\binom mw$ for every $w$. Such a single subspace satisfies for every $t\ge0$
$$
 Z_A(t)\le 2^{-a}+(m+1)\left(\frac{1+2^{-t}}2\right)^m
 \le (m+2)\max\!\left\{2^{-a},\left(\frac{1+2^{-t}}2\right)^m\right\}.
$$
Substituting in Claim 1 proves the lower bound by (1), uniformly in $p$. The inner code can be fixed by finite search for each $m,a$. Outer-code selection in Claim 1 remains probabilistic.

### 3. The bound for general concatenation and for AEL flattening

Consider $M$ words of length $mN$ produced by inner encoders from an alphabet of size $q$, where $r=\log_2 q/m$ may depend on $N$. Fix a set of $j$ blocks to leave free and group the codewords by their common outer symbols outside that set. There are at most $q^{N-j}$ groups. One group has size at least $M q^{-(N-j)}$, agrees on the fixed binary positions, and gives that many distinct words on the remaining $mj$ bits. Averaging over all centers on those bits and attaching the common fixed positions gives the finite bound
$$
 L_{\max}\ge Mq^{-(N-j)}\,2^{-mj}
     \sum_{u=0}^{\min\{mj,\lfloor p mN\rfloor\}}\binom{mj}{u}.
 \tag{2}
$$
If $j/N\to\beta\ge2p$, then the ball term has binary log divided by $mN$ tending to $\beta h_2(p/\beta)$ by the usual binomial entropy estimate. For $0<r<1$ and $p<p_r$, choose $\beta=p/p_r\in(2p,1)$. Equation (2) enforces
$$
 \limsup\frac{\log_2 M}{mN}
 \le r+\beta(1-r-h_2(p_r))=r-p t_r
$$
if lists are subexponential and the inner rates tend to $r$. The identity follows from $1-r=-\log_2(1-p_r)$ and $h_2(x)+\log_2(1-x)=x\log_2((1-x)/x)$. If $p\ge p_r$, or $r=1$, use $\beta=1$. The same finite bound gives exponential lists whenever the rate exceeds the stated limit by a fixed amount.

For binary Hamming capacity $1-h_2(p)$, the strict rate gap in the first branch of (1) shows that the limiting inner rate must satisfy $r\ge1+\log_2(1-p)$. This threshold is larger than capacity, since their difference is $p\log_2((1-p)/p)>0$. It is equivalent to $1-h_2(p)\le \alpha_2(r)$ in Guruswami–Rudra's notation $\alpha_2(r)=1-h_2(1-2^{r-1})$. The argument gives necessity for arbitrary concatenations where their achievability theorem imposed the condition on an ensemble. Claim 2 also realizes the remaining, linear part of the tradeoff combinatorially with a fixed shared inner code.

By §3.2, Definitions 3.1–3.3 of Jeronimo–Shagrithaya, flattening the AEL code over its binary inner alphabet yields the ordinary concatenated code up to the permutation of edge coordinates. This permutation preserves every binary Hamming ball and list size. With outer rate tending to one and total binary rate tending to capacity, the inner rate would tend to capacity as well. This contradicts (2). The same obstruction applies to a final high-rate outer subcode if the total binary rate and inner rate have these limits.

### 4. A positive gap for every fixed redundant linear inner code

For $F(t)=1-\log_2(1+2^{-t})-pt$ and $\xi(t)=(1-2^{-t})/(1+2^{-t})$, the Walsh formula at zero gives the exact identity
$$
 C_A(p)=\sup_{t\ge0}\left[F(t)-\frac1m\log_2\sum_{w\in A^\perp}\xi(t)^{\mathrm{wt}(w)}\right].
$$
The maximum of $F$ is $1-h_2(p)$ at $t_p=\log_2((1-p)/p)>0$. For $t\le t_p/2$, the expression is at most $F(t_p/2)$ because $F$ is increasing up to $t_p$. Set $\Delta_p=1-h_2(p)-F(t_p/2)>0$. For $t\ge t_p/2$, the penalty from the dual sum is at least $\log_2(1+b_p^{d^\perp})/m$, with $b_p=\xi(t_p/2)\in(0,1)$. Use $\log_2(1+x)\ge x/(2\ln 2)$ on $0\le x\le1$ and take $c_p=\min(\Delta_p,1/(2\ln2))$. Since $d^\perp\le m$, a gap of at most $\varepsilon$ implies $\ln(c_p/\varepsilon)\le m\ln(1/b_p)+\ln m$, proving the length lower bound.

## Verification

I checked the frozen statement's rational rates, arithmetic progression, deterministic uniform machine model, and requirement that every close message appear in a single constant-size output list. The results above concern the combinatorial conditions that such a machine would have to satisfy. The random outer-code existence proof does not give that machine. No Lean resolution is claimed.

I also checked the exact Walsh evaluation and maximality of the zero-center exponential moment for all linear inner codes at $m\le4$, every center, and five rational values of $s$. All 6,120 cases passed. The proof supplies the estimate for arbitrary $m$ and $s$.

```python
checked = 0
for m in range(1, 5):
    words = range(1 << m)
    spaces = {frozenset((0,))}
    for word in words:
        spaces |= {space | {x ^ word for x in space} for space in spaces}
    for space in spaces:
        dual = [w for w in words if all((w & x).bit_count() % 2 == 0 for x in space)]
        for u, v in ((0, 1), (1, 3), (1, 2), (2, 3), (1, 1)):
            moments = [
                sum(u ** (x ^ y).bit_count() * v ** (m - (x ^ y).bit_count())
                    for x in space)
                for y in words
            ]
            for y, moment in enumerate(moments):
                walsh = sum(
                    (-1) ** (y & w).bit_count()
                    * (v + u) ** (m - w.bit_count()) * (v - u) ** w.bit_count()
                    for w in dual
                )
                assert moment * (1 << m) == len(space) * walsh
                assert moment <= moments[0]
                checked += 1
print(checked)
```

For prior art I checked the revised and published accounts of Guruswami–Rudra's concatenation theorem, including its defining $\alpha_q$ condition, and the recent AEL and weighted/list-recovery results below. Brakensiek–Chen–Putterman–Zhang give an obstruction for list recovery in the enlarged alphabet under assumptions about the expander and insensitivity to the inner encoder. Claim 3 concerns binary list decoding after flattening and applies to every coordinate permutation and choice of encoders. I searched for “binary concatenated list-decoding converse inner rate,” “list-decoding capacity fixed inner weight enumerator,” and “AEL flattening binary Hamming metric list decoding.” The exponential Hamming kernel, finite-alphabet type calculation, and random-subcode count are standard. I found no statement of the exact fixed-inner capacity or the matching general necessity and sufficiency curve in the sources checked.

## Dead ends

- Directly flattening the AEL output keeps the high-outer-rate concatenation that the binary converse excludes. The enlarged-alphabet decoder controls errors in right blocks of edge coordinates. Those right-block errors and binary edge errors are different distortions.
- Setting the inner rate above the threshold removes this combinatorial obstruction. I tried to use the outer list-recovery algorithms on lists obtained by hard radius thresholds within each inner block. Markov's bound on the number of blocks meeting a threshold $\tau>p$ guarantees only a fraction $1-p/\tau$ of matching blocks, while the inner list size grows with $\tau$. The usual high-alphabet list-recovery and multilevel guarantees do not implement a polynomial-time search over the exact total-cost ball used in Claim 1. The random outer proof certifies the size of that search result.

## References

- [2026-12-02-codex-open-codes.md](2026-12-02-codex-open-codes.md), reducing the list size of a given parent code by subcoding.
- V. Guruswami and A. Rudra, “The existence of concatenated codes list-decodable up to the Hamming bound,” *IEEE Trans. Inf. Theory*, 56(10), 2010, Eq. (1) and Theorem 2. [Author copy](https://www.cs.cmu.edu/~venkatg/pubs/papers/concat-capacity.pdf).
- V. Guruswami and A. Rudra, “Better binary list-decodable codes via multilevel concatenation,” *IEEE Trans. Inf. Theory*, 55(1), 2009. [Author copy](https://www.cs.cmu.edu/afs/cs/Web/People/venkatg/pubs/papers/BZ-ld.pdf).
- F. G. Jeronimo and N. Shagrithaya, “Probabilistic guarantees to explicit constructions: Local properties of linear codes,” §3.2. [Author version](https://arxiv.org/abs/2510.06185).
- F. G. Jeronimo, T. Mittal, S. Srivastava, and M. Tulsiani, “Explicit codes approaching generalized Singleton bound using expanders,” STOC 2025. [Author version](https://arxiv.org/abs/2502.07308).
- J. Brakensiek, Y. Chen, A. Putterman, and Z. Zhang, “Bounds and limitations on codes achieving list recovery capacity,” §4. [Author version](https://arxiv.org/abs/2607.19576).
- R. Li and N. Shagrithaya, “Near-optimal list-recovery of linear code families,” APPROX/RANDOM 2025. [Published version](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.APPROX-RANDOM.2025.53).
- Y. Maeda and R. Kondo, “Concatenated codes with one inner code: Low-rate Gilbert–Varshamov asymptotics from algebraic-geometric codes.” [Author version](https://arxiv.org/abs/2611.16179).
