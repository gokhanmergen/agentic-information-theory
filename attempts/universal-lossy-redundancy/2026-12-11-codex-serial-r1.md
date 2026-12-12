---
problem: universal-lossy-redundancy
date: 2026-12-11
attempter: codex-serial-r1
model: gpt-6.3-astra
type: full-solution-claim
status: unverified
---

## Summary

I recover the mathematical limit $(m+1)/2$ and prove a stronger comparison for each source simultaneously. Up to a bounded number of bits, the cost of ignorance above the best known-source semifaithful length is exactly the cost of ignorance in lossless coding. This gives a mutual information formula for every prior, including priors varying with blocklength.

## Approach

I replace the fixed-composition lattice construction in [the earlier proof](2026-12-02-codex-solve-first.md) with independent reproduction symbols and one binomial local estimate. In the converse, each decoder word distributes its Kraft weight among nearby source parameters. A change of measure gives the spatial decay needed to sum those weights. This retains the performance of an individual code across sources, which the worst-case bound in [the weighted-grid attempt](2026-12-04-codex-scheduled.md) alone does not give.

## Claims

Fix $m,D,\delta$ as in the question and $K=\mathcal P_\delta(m,D)$. Use bits, the sup norm, uniform law $u$, and write
$$
w(P)=1+\sqrt n\|P-u\|,\qquad
g(P)=\log(\sqrt n\,w(P)),\qquad
F(P)=nR(P,D)+g(P).
$$
Write $L_C(P)$ for expected **total** length and $L_*(P)=\inf_C L_C(P)$ in the frozen model. All bounded errors below depend only on $m,D,\delta$.

1. **[proved]** For every admissible code $C$ there is a word distribution $Q$ such that simultaneously on $K$,
   $$
   L_C(P)\ge F(P)+D_{\rm KL}(P^n\Vert Q)-O(1).
   $$
   Conversely for every word distribution $Q$ there is one admissible code $C$ with
   $$
   L_C(P)\le F(P)+D_{\rm KL}(P^n\Vert Q)+O(1)
   $$
   simultaneously on $K$. In particular $L_*(P)=F(P)+O(1)$ uniformly.
2. **[proved]** For every Borel prior on $P\in K$ and $X^n\mid P\sim P^n$,
   $$
   \inf_C\mathbb E[L_C(P)-L_*(P)]=I(P;X^n)+O(1).
   $$
   On every nonempty subset of $K$ the minimax excess over $L_*$ equals the ordinary lossless information radius $\inf_Q\sup_P D_{\rm KL}(P^n\Vert Q)$ on that subset up to $O(1)$. In the question's benchmark, $nR_n(m,D,\delta)=\frac{m+1}{2}\log n+O(1)$.

## Details

Put $d=m-1$, $b=D/d$, $a=1-mb>0$, $B=h_2(D)+D\log d$, and $W(x\mid y)=b+a\mathbf1_{x=y}$. On $G=\{p:p_i\ge b+\delta/2\}$, $R(p,D)=H(p)-B$ by [the backward-channel identity](2026-12-02-codex-wave7-hamming.md). The rate is uniformly positive by compactness and strict entropy concavity, since $p$ mixes the distinct columns with positive weights $(p_i-b)/a$. Write $V$ for empirical law. Let $j(v)$ be the coordinatewise floor of $\sqrt n$ times its first $d$ entries. A cell has diameter at most $d/\sqrt n$.

### 1. Converse for a single code

For any center $y$ write $\mu(y)=b\mathbf1+aV(y)$, $\Delta=\|P-\mu(y)\|$, $S(x)=-\log P^n(x)$ and $T=d_H(x,y)$. I first show that for all real $h$,
$$
 P^n\{T\le nD,\ S\ge h+n\|V-P\|^2\}
 \le C\,2^{nB-h-g(P)}e^{-c n\Delta^2}. \tag{1}
$$

Under $W^n(\cdot\mid y)$ write $\mu=\mu(y)$, choose a coordinate $i$ attaining $\Delta$, and tilt the law by $\exp(\lambda n V_i)$ with $\lambda=(P_i-\mu_i)/2$. The tilted symbols are independent, identical on each center letter, and all probabilities are uniformly bounded below. On $n\|V-P\|^2\le k+1$ the original density relative to the tilt is at most
$$
 \exp\big(n\lambda^2/8-n\Delta^2/2+\Delta\sqrt{n(k+1)}/2\big)
 \le \exp\big(-7n\Delta^2/32+(k+1)/4\big).
$$
Indeed the log moment generating function of a centered indicator has second derivative at most $1/4$ under any tilt, yielding the first term. The second inequality uses $2rs\le r^2+s^2$.

If every center letter occurs at least $n\delta/(2a)$ times, under the tilt the probability of $T=t$ and $S$ in any unit interval is at most $C2^{-g(P)}$. To see this, choose distinct letters $A,B'$ attaining the maximum and minimum of $P$, allowing ties. On the two corresponding center blocks retain sites whose input belongs to $\{A,B'\}$. Reveal the retained locations and all other values. Except with probability $O(1/n)$ both retained counts are linear by Chebyshev. The two remaining flip counts are conditionally independent binomials with parameters bounded away from zero and one. Their sum is fixed by $t$. Each atom costs at most $C/\sqrt n$ by Stirling at the mode. Holding the sum fixed, increasing the first count by one changes $S$ by magnitude $2\log(P_A/P_{B'})\ge c\|P-u\|$. Thus the joint probability is at most $C(1+1/\|P-u\|)/n$ for $P\ne u$. The sum constraint alone gives $C/\sqrt n$ even at $u$, proving the bound. If a center letter is too rare then $\Delta\ge\delta/2$. Use probability one instead and absorb $2^{g(P)}=O(n)$ into the exponential decay by reducing $c$.

Partition the event of (1) into $h+k\le S<h+k+1$ for integers $k\ge0$. Each part has $n\|V-P\|^2\le k+1$. Each word at distance $t$ has backward probability $(1-D)^{n-t}b^t$. The sum of the reciprocals of these per-word probabilities over integer $0\le t\le nD$ is at most $C2^{nB}$ by geometric summation. Thus converting the tilted bounds to counts and multiplying by the per-word bound $2^{-h-k}$ proves (1), since $\sum_{k\ge0}2^{-k}e^{(k+1)/4}<\infty$.

For each cell $j$ meeting $K$ choose $P_j\in K$ in it. For decoder centers $y_c$ and lengths $\ell_c$ define
$$
 \lambda_j=\sum_c 2^{-\ell_c}\exp(-c_0 n\|P_j-\mu(y_c)\|^2),
$$
with $0<c_0\le c/2$ for the constant in (1). The sum over $j$ is bounded by a constant by Kraft. Indeed for each center, labels at integer sup distance $r$ from $j(\mu)$ number at most $(2r+1)^d$ and have scaled distance at least $(r-1)_+$. For $j=j(P)$ the exponential in (1) is bounded by a constant times the corresponding kernel in $\lambda_j$ by the cell diameter bound.

Apply (1) to each message with $h=\ell_c+nB-g(P)+\log\lambda_j+z$ and sum. For every $z\ge0$,
$$
 \Pr_P\{S-n\|V-P\|^2-nB+g(P)-\log\lambda_j-\ell_C(X^n)\ge z\}
 \le C2^{-z}.
$$
Integration and $n\mathbb E_P\|V-P\|^2\le1$ give $L_C(P)\ge F(P)-\log\lambda_j-O(1)$. Normalize the $\lambda_j$ and mix the $P_j^n$ with these probabilities to obtain $Q$. Keeping just term $j(P)$ shows
$$
 D_{\rm KL}(P^n\Vert Q)\le-\log\lambda_j+O(1)+nD_{\rm KL}(P\Vert P_j)
 \le-\log\lambda_j+O(1),
$$
using $D_{\rm KL}(P\Vert P_j)\le\sum_i (P_i-P_{j,i})^2/(P_{j,i}\ln2)$. This proves the first direction.

### 1. Achievability from any word distribution

Let $J=j(V)$ and use the distribution of $J$ under $Q$, mixed equally with the uniform law on all possible empirical labels, for a Shannon header. Under $P^n$ its expected length is at most
$$
 H_P(J)+D_{\rm KL}(P^n\Vert Q)+2
 \le D_{\rm KL}(P^n\Vert Q)+O(1)
$$
by data processing. Indeed $\mathbb E_P\|J-j(P)\|\le2$ by the variance bound. Comparing the shifted label law to masses proportional to $2^{-\|z\|}$ on $\mathbb Z^d$ bounds its entropy.

For each cell containing input types in $G$, select one such type $v_0$ and use i.i.d. centers with letter law $q=(v_0-b\mathbf1)/a$. For any input $x$ of type $v\in G$ in that cell, a draw covers it with probability at least
$$
 c n^{-1/2}2^{-n(H(v)-B)}. \tag{2}
$$
Indeed generate $Y\sim q^n$ then $X$ by $W$. Given $X=x$, the mismatches are independent Bernoullis with parameters bounded away from zero and one and constant within each input letter. Their mean sum is $nD+O(\sqrt n)$, since averaging with frequencies $v_0$ gives exactly $nD$ and $\|v-v_0\|\le d/\sqrt n$. Leave a most frequent letter block unrevealed. With probability at least $1/2$ the other mismatch sum is within $2\sqrt n$ of its mean by Chebyshev. The remaining binomial on at least $n/m$ trials hits the required count for $T=\lfloor nD\rfloor$ with probability at least $c/\sqrt n$ by Stirling, since the deviation is $O(\sqrt n)$ and parameters stay interior. Bayes' rule multiplies this posterior atom by $v_0^n(x)/[(1-D)^{n-T}b^T]$ to obtain the prior shell probability. Here $v_0^n(x)=2^{-nH(v)-O(1)}$ by the same quadratic divergence bound, proving (2).

Within each label group types by $l=\lceil n(H(v)-B)+\frac12\log n\rceil$. The number of distinct $l$ is $O(w(v))$ for any constituent $v$, because the tangential entropy gradient vanishes at $u$ and is Lipschitz on $G$. The diameter bound gives this by integrating along segments. Hence a fixed-width conditional header costs $\log w(v)+O(1)$, with $\mathbb E_P\log w(V)\le\log w(P)+O(1)$ by Jensen.

Use $\lceil A\ln n\rceil$ buckets per group with $2^l$ independent centers each. For every constituent type the expected uncovered fraction after $k$ buckets is at most $e^{-c k}$ by (2). Each center covers a fraction at most $C n^{d/2}2^{-n(H(v)-B)}$ of that type, by Stirling for the type size and the ball bound $2^{nB}$ from the backward probabilities. The variance of the uncovered fraction is at most $k2^l$ times the square of this last bound. Indeed the martingale revealing one center at a time has orthogonal increments each bounded by the maximum change upon replacing one draw. This variance is exponentially small uniformly by positivity of the minimum rate on $G$. Chebyshev at tolerance $n^{-3}$ and a union bound over polynomially many types and bucket counts give deterministic books with uncovered fractions at most $e^{-ck}+n^{-3}$ for all of them.

Send a flag, the two headers, the first successful bucket number in unary, and its $l$-bit index. On failure or outside $G$ use the other flag and a fixed-length lossless index. These finite integer lengths satisfy Kraft by multiplication of conditional Kraft sums, and distortion holds on every input. Conditional on type, inputs are uniform. Summing the uncovered fractions bounds the expected successful unary cost by a constant. For large fixed $A$ the final failure fraction is $O(n^{-3})$, and $\Pr_P(V\notin G)=O(1/n)$ by Chebyshev. Thus the fallback costs $O(1)$ in expectation and deleting those inputs from the average of $n(H(V)-B)$ changes it by $O(1)$. Entropy concavity now proves the upper bound. Boundedly many small $n$ are absorbed using lossless coding for the upper direction and uniform $Q$ for the lower direction. Taking $Q=P^n$ for a single source gives the stated formula for $L_*$.

### 2. Consequences

Integrating Claim 1 gives the Bayes formula because for $M=\mathbb E P^n$ the mean divergence to $Q$ equals $I(P;X^n)+D_{\rm KL}(M\Vert Q)$ by expansion. The function $L_*$ is measurable as an infimum over countably many finite codes. Taking worst cases and infima in the two directions gives the information radius comparison.

For the frozen class, the uniform mixture of all cell representatives has divergence at most $(d/2)\log n+O(1)$ everywhere by the cell diameter estimate, and $g(P)\le\log n+O(1)$. Conversely a fixed coordinate box in $K$ away from $u$ meets $\Omega(n^{d/2})$ cells with $g(P)=\log n+O(1)$. Every code has $\lambda_j\le Cn^{-d/2}$ on at least one such cell by summability. The converse there gives the matching lower bound. Feasible lossless codes and the elementary lower bound $-\log m$ on per-symbol redundancy make the real infimum finite. Dividing by $\log n$ gives the requested limit.

## Verification

I checked the tilt sign, rare center letters, the uniform singleton, binary flip parity, nonintegral $nD$, zero probabilities under $Q$, and the order of the code and source quantifiers against [the Lean statement](../../lean/InfoTheory/Problems/UniversalLossyRedundancy.lean). This is an analytic proof attempt. The frozen limit and the comparison theorem remain unverified in Lean.

## Dead ends

An unlocalized slab bound charges the entire Kraft sum to every source and loses the parameter cost. Dropping the quadratic term from (1) allows distant typical types of the backward channel into the same self-information interval. The term costs at most one bit on average and makes exponential localization possible.

## References

### Novelty check

I reviewed [the original sketches](2026-11-26-gemini-4-neon.md), [the first general converse](2026-12-02-codex-open-quantum.md), [the fixed-interior proof](2026-12-02-codex-solve-first.md), [the Lean identity](2026-12-02-codex-wave7-hamming.md), [shrinking balls](2026-12-03-codex-attack-lossy-redundancy.md), [arbitrary classes](2026-12-04-codex-scheduled.md), [the boundary](2026-12-05-codex-scheduled.md), [the referee check](2026-12-06-claude-opus-5-5-referee.md), and [moving distortion](2026-12-08-codex-scheduled.md).

I searched for “lossy redundancy capacity Bayesian universal coding”, “lossless lossy redundancy equivalence semifaithful” and “exact minimax semifaithful 2026”. [Silva and Piantanida, equations (16)–(22) and Theorem 2](https://arxiv.org/pdf/2107.05082) separate quantizer performance from information radius after projection onto its cells. Claim 1 compares directly to divergence on the full input space with a bounded total-bit error, in the narrower regular Hamming setting. [Mahmood and Wagner, Corollary 5](https://arxiv.org/pdf/2202.04481) address the slower unrestricted minimax scale. [Fan, Corollary 1](https://arxiv.org/html/2611.19729) addresses fixed known sources. I found no simultaneous two-way comparison for every code and every word law in these sources. The fixed-class coefficient itself is already in the earlier attempts.
