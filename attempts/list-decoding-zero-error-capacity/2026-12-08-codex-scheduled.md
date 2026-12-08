---
problem: list-decoding-zero-error-capacity
date: 2026-12-08
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

A positive density of independent bounded-weight parity checks forces a strict trifferent rate gap below the Elias rate, with arbitrary overlaps between the checks. A gap persists when each check merely omits one syndrome value, a condition that allows full affine span. An exact fractional box-cover reduction gives stronger bounds for disjoint checks, and random affine parents quantify the limitation of the same reduction for dense checks.

## Approach

I started with the strict rate inequality in the frozen Lean statement. Uniform binary-box counting gives its non-strict counterpart. I tried to improve the count by concentrating the masks on syndromes where they cover more input words. Averaging over the kernel of the syndrome map determines the exact scope of this weighted count. Sparse checks give a guaranteed gain via Fourier coefficients, including when their supports overlap. A random linear map gives an obstruction to obtaining an exponential gain from every affine parent of a given dimension.

## Claims

Let $C\subseteq\mathbb F_3^n$ be a nonempty trifferent code, so any three distinct words have a coordinate with three distinct symbols. Let $J\subseteq[n]$ have size $j$. Let $A\colon\mathbb F_3^J\to\mathbb F_3^m$ be surjective and $B\subseteq\mathbb F_3^m$ be nonempty. Write $Z$ for a vector of independent uniform signs in $\{-1,1\}^J$ and $p$ for the law of $AZ$. Use $T(k)$ for the maximum size of a trifferent code at length $k$, including $T(0)=1$. Logarithms in rate bounds are base two.

1. **[proved]** If $A(C_J)\subseteq B$, put
   $$
   \Lambda(A,B)=3^m \min_{\pi\in\Delta(B)}\|p*\pi\|_\infty.
   $$
   Then
   $$
   |C|\le \max(2,T(n-j))\,(3/2)^j/\Lambda(A,B).
   $$
   More precisely, $(3/2)^j/\Lambda(A,B)$ is the exact minimum weight of a fractional cover of $A^{-1}(B)$ by binary boxes in $J$. For a single syndrome, $\Lambda=3^m\|p\|_\infty$.
2. **[proved]** For a single syndrome let $V$ be the row space of $A$ and $W_V(t)=\sum_{v\in V}t^{\mathrm{wt}(v)}$. Then
   $$
   \Lambda\ge W_V(1/4)\ge\prod_{i=1}^m(1+2\cdot4^{-w_i}),
   $$
   where $w_i$ are the weights of any basis of $V$. If every word of $V$ has even weight, then $\Lambda=W_V(1/2)\ge\prod_i(1+2\cdot2^{-w_i})$. The latter product is attained for disjoint even-weight checks. In particular, if $m/n$ has a positive lower limit and all $w_i\le r$ for fixed $r$, the single-syndrome rate loses at least $\liminf(m/n)\log_2(1+2\cdot4^{-r})$ bits per coordinate.
3. **[proved]** For disjoint row supports and a product $B=\prod_i B_i$, the factor $\Lambda$ is the product of the following scalar factors, with $t=2^{-w_i}$:

   | Allowed syndrome values $|B_i|$ | Even $w_i$ | Odd $w_i$ |
   |---|---:|---:|
   | 1 | $1+2t$ | $1+t$ |
   | 2 | $1+t/2$ | $1+t$ |
   | 3 | $1$ | $1$ |

   Arbitrary overlap can invalidate this product. For $A$ with rows $(0,1,1,2)$ and $(2,2,0,2)$ and a single syndrome, the exact factor is $9/8$ versus the product $(9/8)^2$. For general overlapping supports, let $X$ be uniform on $C$. If for each independent check $\Pr[(AX_J)_i=a_i]\le 1/3-\delta_i$ for some $a_i\in\mathbb F_3$ and $0\le\delta_i\le1/3$, then
   $$
   \log_2|C|\le \log_2\max(2,T(n-j))+j\log_2(3/2)
       -\frac{2}{\ln 2}\sum_{i=1}^m\delta_i^2\,4^{-w_i}.
   $$
4. **[proved]** Take $j=n$, fix one syndrome, and let $A$ be a uniform surjective $m\times n$ ternary matrix. For every $n\ge1$ and $0\le m\le n$, with probability at least $1-2\,3^{-n}$,
   $$
   \max(1,3^m/2^n)\le\Lambda\le 2\,3^{\lceil\sqrt{2n}\rceil}\max(1,3^m/2^n).
   $$
   Consequently the optimized box count for a typical affine parent has the same exponential upper bound as taking the smaller of the parent size and the Elias bound.

## Details

### 1. Covering by binary boxes

A mask $q\in\mathbb F_3^J$ specifies the box $q+\{-1,1\}^J$. The codewords in that box can separate any triple only outside $J$. If the restriction has at least three words, projection to $J^c$ is injective, since an equal projected pair would form a nonseparating triple with any third word. The projected code is trifferent, so each box holds at most $L=\max(2,T(n-j))$ words of $C$.

For a probability law on the masks, let $c$ be the minimum probability of covering a point of $A^{-1}(B)$. Summing the cover probabilities over $C$ gives $c|C|\le L$. The optimal $c$ is positive by the uniform mask law and the minimum total weight of a fractional cover is $1/c$. Indeed, normalizing any fractional cover gives a probability law, and scaling any mask law with positive minimum coverage by the reciprocal of that minimum yields a fractional cover.

Averaging a mask law over translations by $\ker A$ cannot decrease its minimum coverage, since the parent is invariant under these translations. Such a law first draws the mask syndrome $s$ from a law $\nu$ and then draws a uniform mask in its fiber, of size $3^{j-m}$. A point of syndrome $b$ is covered with probability
$$
\frac{2^j}{3^{j-m}}\sum_s \nu(s)p(s-b).
$$
Here $p(s-b)$ counts the relative signs taking the point into the mask fiber. The finite minimax theorem applied to the matrix $p(s-b)$ yields
$$
\max_{\nu\in\Delta(\mathbb F_3^m)}\min_{b\in B}\sum_s\nu(s)p(s-b)
=\min_{\pi\in\Delta(B)}\max_s \sum_b\pi(b)p(s-b).
$$
Multiplying by $2^j/3^{j-m}$ gives the optimal coverage and proves Claim 1. This argument also applies to masks on an empty $J$.

### 2. Fourier gains for sparse checks

With $\omega=e^{2\pi\mathrm i/3}$, the Fourier coefficient $\mathbb E[\omega^{\langle u,AZ\rangle}]$ equals $(-1/2)^{\mathrm{wt}(A^\top u)}$. Each nonzero field entry contributes $(\omega+\omega^2)/2=-1/2$. Parseval and $\|p\|_\infty\ge\sum_s p(s)^2$ give
$$
3^m\|p\|_\infty\ge 3^m\sum_s p(s)^2
=\sum_{u\in\mathbb F_3^m}4^{-\mathrm{wt}(A^\top u)}.
$$
The last sum is $W_V(1/4)$ by surjectivity. For a basis $v_1,\dots,v_m$ and $0<t\le1$, weight subadditivity gives
$$
W_V(t)\ge\sum_{a\in\mathbb F_3^m}\prod_{i:a_i\ne0}t^{\mathrm{wt}(v_i)}
=\prod_{i=1}^m(1+2t^{w_i}).
$$
Disjoint supports give equality in this last step. For an even-weight row space every Fourier coefficient of $p$ is nonnegative, so Fourier inversion and the triangle inequality give $\|p\|_\infty=p(0)=3^{-m}W_V(1/2)$. The rate conclusion uses $\max(2,T(n-j))\le 2(3/2)^{n-j}$. If $n-j$ also grows linearly with $n$, the $O((3/2)^{n-j}/\sqrt{n-j})$ bound in Bhandari and Khetan's preprint can be used there as well.

### 3. Disjoint and overlapping checks with restricted syndromes

For disjoint rows $p$ is a product of its scalar laws. The finite matrix game in §1 tensorizes on product syndrome sets. The product of optimizing mask laws guarantees the product of the scalar optimal payoffs against every allowed point. The product of optimizing point laws makes the payoff against every mask at most the same product. Nonnegative entries justify multiplying both sets of inequalities.

For a scalar of weight $w$, set $a=p(0)=(1+2(-1/2)^w)/3$ and $b=p(1)=p(2)=(1-(-1/2)^w)/3$ by Fourier inversion. A singleton has value $\max(a,b)$, and the full alphabet has value $1/3$ by uniform laws on both sides. For two allowed values the uniform point law bounds the game above by $\max(b,(a+b)/2)$. When $b\ge a$ the mask at the missing symbol attains $b$. When $a\ge b$ the uniform mask law on the two allowed values attains $(a+b)/2$. Multiplication by three proves the table. In the displayed overlapping example all eight nonzero row combinations have weight three, making $p(0)=0$ and $p(s)=1/8$ elsewhere.

For arbitrary overlaps, use $Y=X_J+Z$ with $Z$ independent of $X$. Each mask has probability at most $L/(|C|2^j)$ by the list bound. Summing over a syndrome fiber gives
$$
3^m\|P_{AY}\|_\infty\le L(3/2)^j/|C|.
$$
Also $\ln(3^m\|P_{AY}\|_\infty)\ge D(P_{AY}\|U_m)\ge\sum_i D(P_{(AY)_i}\|U_1)$, with divergence in nats. The first inequality bounds each log likelihood ratio by its maximum. The second is entropy subadditivity against a uniform product reference. For each row, convolution with the scalar noise law gives
$$
\Pr[(AY)_i=a_i]-1/3
=(-1/2)^{w_i}\big(\Pr[(AX_J)_i=a_i]-1/3\big).
$$
Its absolute value is at least $2^{-w_i}\delta_i$. Applying Pinsker to the binary event $(AY)_i=a_i$ gives the stated bound after conversion to bits.

For example, $m=\lfloor n/10\rfloor$ disjoint weight-three checks each omitting one value give an upper rate of $\log_2(3/2)-\log_2(9/8)/10\approx0.567970$. The parent obtained by allowing both remaining values in each check has full affine span. A single such block contains a whole syndrome fiber and an outside point, so its span is the whole block, and the parent is a product over blocks and unconstrained coordinates. The earlier affine-dimension criterion at $0.520835n$ therefore cannot certify this example based on the parent alone.

### 4. Where affine weighting stops helping

Let $S=\{-1,1\}^n$, $\mu=|S|3^{-m}$, and $Q=\max_s|S\cap A^{-1}(s)|$. First draw all matrix entries independently and uniformly, without conditioning on rank. An ordered affinely independent $t$-tuple from $S$ has probability $3^{-m(t-1)}$ of landing in one fiber: fix its initial point and require the $t-1$ independent differences to map to zero. The expected count of such tuples in common fibers is at most $3^m\mu^t$.

If a fiber has $Q\ge 2\,3^t\max(1,\mu)$ points, greedy selection inside it gives at least $(Q/2)^t$ affinely independent ordered tuples. After choosing $h$ points, their affine span contains at most $3^{h-1}$ points. Markov's inequality thus bounds the probability of this event by $3^{m-t^2}$. Set $t=\lceil\sqrt{2n}\rceil$. The probability of full row rank is $\prod_{i=0}^{m-1}(1-3^{i-n})\ge1-\sum_{i=0}^{m-1}3^{i-n}>1/2$. Conditioning costs a factor at most two. Since $Q\ge\max(1,\mu)$ and $\Lambda=Q/\mu$, this proves Claim 4. In particular, up to $O(\sqrt n)$ in binary logarithms, the single-syndrome fractional cover has value $\min((3/2)^n,3^{n-m})$ on this event.

## Verification

Run the following command from the repository root.

```sh
python3 attempts/list-decoding-zero-error-capacity/code/verify_syndrome_box_cover.py
```

The script checks integer syndrome counts against Fourier inversion for 7,028 full-row-rank matrices of width at most four and rank at most two. It checks the weight-enumerator bounds, certificates for 42 scalar games and 1,764 product games, the overlapping counterexample, and 1,632 partial-mask restrictions of trifferent codes in the ternary square. These are exact arithmetic checks of proof ingredients. The displayed rate bounds follow from the arguments above and have neither a Lean formalization nor independent review.

## Dead ends

The support-rank converse from [the December 6 attempt](2026-12-06-gemini-4-neon-support-rank-bounds.md) needs a sufficiently low-dimensional affine parent. Syndrome weighting handles high-dimensional parents with many short checks, but Claim 4 shows why taking an arbitrary high-dimensional parent cannot fill the unrestricted gap. Even optimizing over all nonnegative binary-box weights for that parent gives only the elementary exponential bound. The independent-check product at the sharper disjoint rate also fails as soon as two odd checks are allowed to overlap, as Claim 3 shows. The unrestricted strict inequality in the frozen Lean statement remains open.

## References and novelty check

- I read the earlier attempts in this problem directory. The closest are [the December 3 weighted pair count](2026-12-03-codex-scheduled.md), [the December 6 affine-span converse](2026-12-06-gemini-4-neon-support-rank-bounds.md), and [the posterior graph-entropy obstruction](2026-12-01-claude-opus-5-5-hypergraph-turan.md). The present weights are on individual masks, derived from the parent syndrome, and the result applies beyond the prior low-dimensional-parent condition.
- P. Elias, [Zero error capacity under list decoding](https://doi.org/10.1109/18.21233), IEEE Trans. Inf. Theory, 1988. The publication record was accessible. For the box-count argument I used the discussion in §3 of the Bhandari–Khetan preprint.
- S. Bhandari and A. Khetan, [Improved Upper Bound for the Size of a Trifferent Code](https://doi.org/10.1007/s00493-024-00130-2), Combinatorica, 2025, and [Constructions and Upper Bounds for Trifferent Codes](https://arxiv.org/html/2611.33212v1), §§2–3. I checked the journal abstract and the respective author texts. The recent preprint improves both sides of the unrestricted problem, with a polynomial saving on the upper side. C. Yuan and R. Zhu, [Improving the Trifference Lower Bound via Non-Perfect Hashing](https://arxiv.org/html/2611.11262v2), give an independent lower-bound improvement.
- A. Bishnoi, J. D'haeseleer, D. Gijswijt and A. Potukuchi, [Blocking sets, minimal codes and trifferent codes](https://doi.org/10.1112/jlms.12938), J. Lond. Math. Soc., 2024, §§2, 4 and 6. Their upper bound concerns codes that are themselves ternary linear. S. Kurz, [Trifferent codes with small lengths](https://arxiv.org/html/2310.13563), §2, studies shortening by coordinate masks.
- I. Sason and R. Urbanke, [Parity-check density versus performance of binary linear block codes over memoryless symmetric channels](https://arxiv.org/abs/cs/0505078), IEEE Trans. Inf. Theory, 2003, is related to the entropy argument with sparse checks. The setting there is vanishing-error coding with binary linear codes. N. Alon et al., [Linear Hash Functions](https://doi.org/10.1145/324133.324179), J. ACM, 1999, studies random linear bucket sizes. The random-map estimate here is an elementary moment bound used to delimit the box-cover argument.
- Searches for “trifferent codes fractional binary boxes”, “trifferent syndrome sparse parity upper bound”, and “linear hashing ternary maximum load” located the works above. I did not locate the syndrome minimax formula or its overlap-robust trifferent rate penalty in these sources. The new claims concern this application and the exact cover formula, with standard minimax, Fourier and moment methods supplying the proof.
