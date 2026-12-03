---
problem: deletion-channel
date: 2026-12-03
attempter: codex-attack-deletion
model: gpt-6.2-sol
type: new-bound
status: unverified
---

## Summary

The order of branch labels inside a constant run of a deletion-channel trace is redundant once the route counts in that run are given. Accounting for this redundancy strictly improves the Rahmati–Duman capacity inequality whenever at least two branches contribute survivors and the mixed deletion probability is interior. The proof also gives an exact finite-block minimum for the expected number of equal adjacent symbols in a binary trace. The improved penalty still leaves the exact capacity and the frozen convexity statement open.

## Approach

I tried to prove convexity by refining random fragmentation with long stretches of a single route, so that the receiver could describe the interleaving with sublinear overhead. For distinct branch survival probabilities, an exact i.i.d. reproduction using independent deletions conditional on the routes forces i.i.d. routes. I kept that routing law and bounded the information carried by its labels using the runs of the received word. This uses output runs, while the earlier [boundary correction](2026-12-02-codex-cat-sync.md) uses homogeneous input segments around cuts to improve a lower bound.

## Claims

Use survival probabilities as the parameters. Put $F(p)=C(1-p)$. Let $p_i\in[0,1]$ be the branch survival probabilities, let the nonnegative branch weights $\lambda_i$ sum to one, and write $p=\sum_i\lambda_i p_i$. For $0<p<1$, put $d=1-p$ and $r_i=\lambda_i p_i/p$. All entropies are in bits.

1. **[proved]** If $Y$ is the trace of a fixed $n$-bit word through survival probability $p$, and $A(Y)$ is the number of its equal adjacent pairs, then
   $$
   \min_{x\in\{0,1\}^n}\mathbb E[A(Y)\mid X=x]
   =p^2\sum_{\substack{2\le j<n\\j\text{ even}}}(n-j)d^{j-1}.
   \tag{1}
   $$
   For $n\ge 2$ the only minimizers are the two alternating words. Dividing by $n$ gives the limiting minimum $pd/(1+d)$.

2. **[proved]** The fragmented deletion-channel capacities satisfy
   $$
   F(p)\le \sum_i\lambda_i F(p_i)+pH(r)
     -\frac{p(1-p)}{2-p}\left(1-\sum_i r_i^2\right).
   \tag{2}
   $$
   For two branches the correction to the published mixing penalty is
   $2r_1(1-r_1)p(1-p)/(2-p)$. For example, $p_1=1/4$, $p_2=3/4$, and $\lambda_1=3/4$ give a correction of $15/208$ bits per input bit to that particular inequality.

3. **[proved]** Consider two distinct survival probabilities $p_1\ne p_2$ and an input routing vector $U\in\{1,2\}^n$ of arbitrary law. Suppose the survival indicators are independent conditional on $U$, with position $j$ surviving with probability $p_{U_j}$. If the unconditional survival indicators are i.i.d. with probability $p=\lambda p_1+(1-\lambda)p_2$, then the entries of $U$ are i.i.d. with probability $\lambda$ for route 1.

## Details

### 1. Exact minimum for adjacent pairs in the trace

Represent the input by signs $s_i\in\{-1,1\}$. Positions $i$ and $i+j$ are adjacent in the output if they both survive and all positions between them are deleted. Hence
$$
\mathbb E[A(Y)\mid X=x]
 =p^2\sum_{j=1}^{n-1}d^{j-1}\sum_{i=1}^{n-j}\frac{1+s_i s_{i+j}}2.
$$
Since $0<d<1$, minimizing the right side is equivalent to minimizing
$Q(s)=\sum_{i,j=1}^n d^{|i-j|}s_i s_j$. Extend $s_i$ by zero outside $[1,n]$. Expanding each square gives
$$
Q(s)=(1-d)^2\sum_{\ell=1}^{\infty}d^{\ell-1}
 \sum_{a\in\mathbb Z}\left(\sum_{i=a}^{a+\ell-1}s_i\right)^2.
\tag{3}
$$
Indeed the coefficient for each ordered pair of positions at distance $k$ is
$(1-d)^2\sum_{\ell>k}(\ell-k)d^{\ell-1}=d^k$. The exchange of sums is valid because there are only finitely many nonzero input signs and the weighted series for each pair is absolutely convergent.

The intersection of any window with $[1,n]$ is an interval. An alternating word has sum zero on every even interval and sum of absolute value one on every odd interval. These minimize the squared sums term by term by parity. Since the weight at $\ell=2$ is positive, any pair of equal adjacent input signs prevents equality. For an alternating word the pairs of equal signs are exactly the even gaps, which gives (1). The limit follows by dominated convergence using the summability of $d^{j-1}$, since $p^2\sum_{j\ge2,\ j\text{ even}}d^{j-1}=pd/(1+d)$.

### 2. Entropy of branch labels within output runs

Route each input position independently to branch $i$ with probability $\lambda_i$ and apply the branch deletions independently. Let $U$ be the input route vector, $Y$ the combined trace in input order, $Z=(Y_1,\dots,Y_m)$ the separate branch traces, and $S$ the route sequence of the surviving positions in their original order. Write $L=|Y|$. The pair $(Z,S)$ determines $Y$. Conditional on $(X,Y)$, the $L$ labels in $S$ are i.i.d. of law $r$: even conditional on the whole survival pattern, the labels on its surviving positions have this law and the trace itself is determined by that pattern and $X$.

Given a trace $Y$ with run lengths $\ell_1,\dots,\ell_b$, let $T$ list the route counts in its successive runs. The branch traces $Z$ are determined by $(Y,T)$, since the symbols in each such run are identical. Define $f(k)=H(\operatorname{Multinomial}(k,r))$ for integers $k\ge0$. The counts in separate runs are independent conditional on $(X,Y)$, so
$$
H(T\mid X,Y)=\mathbb E\sum_{j=1}^b f(\ell_j).
$$
Because $T$ is determined by $(Y,S)$, it follows that
$$
H(S\mid X,Z)\ge H(S\mid X,Y,T)
 =npH(r)-\mathbb E\sum_{j=1}^b f(\ell_j).
$$
Also $H(S\mid Z)\le H(S\mid L)=npH(r)$, since $L=\sum_i |Y_i|$. Thus $I(X;S\mid Z)\le\mathbb E\sum_j f(\ell_j)$. The argument includes the empty trace with zero runs.

The increments of $f$ are nonincreasing. For i.i.d. one-hot vectors $E_1,E_2,\dots$ of law $r$ on the coordinate vectors, $f(k)-f(k-1)=I(E_1;E_1+\cdots+E_k)$, which decreases with $k$ by adding independent noise and applying data processing. In two draws, the ordered route pair has one bit of conditional entropy given the count vector when the two labels differ, and zero when they match. Consequently $2H(r)-f(2)=1-\sum_i r_i^2=:a$, and
$$
f(k)\le kH(r)-(k-1)a \qquad (k\ge1).
$$
Since $\sum_j(\ell_j-1)=A(Y)$, the interleaving penalty obeys
$$
I(X;S\mid Z)\le npH(r)-a\mathbb E[A(Y)].
\tag{4}
$$
The bound before replacing the run entropies also admits a finite-length deduction. The vector of total branch output counts, $M=(|Y_i|)_i$, is determined by $Z$, and $H(S\mid M)=npH(r)-\mathbb E f(L)$. Substituting this for the upper bound on $H(S\mid Z)$ gives $I(X;S\mid Z)\le\mathbb E[\sum_j f(\ell_j)-f(L)]$.

To pass to capacity, let $J_k(p_i)$ be the finite $k$-input block capacity in bits, including $J_0=0$. By data processing and the chain rule, $I(X;Y)\le I(X;Z)+I(X;S\mid Z)$. Since $U$ is independent of $X$, $I(X;Z)\le I(X;Z\mid U)\le\sum_i\mathbb E J_{|U^{-1}(i)|}(p_i)$. The last inequality follows from conditional output independence given $(X,U)$ and entropy subadditivity for the branch outputs given $U$. The finite-block bracket $J_k(p_i)\le kF(p_i)+\log_2(k+1)$ follows by concatenating independent optimized $k$-blocks and charging the entropy of the output length of each block [2]. It also holds at the endpoints and at $k=0$. Therefore the branch term is at most $n\sum_i\lambda_i F(p_i)+m\log_2(n+1)$. Apply (1) in (4), divide by $n$, maximize over input distributions, and use the finite-block capacity limit [2]. The result is (2). A branch of zero weight or zero survival contributes zero to $r$ and causes no singularity in these calculations.

### 3. Why exact reproduction forces independent routing

Let $B_j$ be the survival indicator at position $j$. For any subset $D\subseteq[1,n]$, conditional independence gives
$$
\mathbb E\prod_{j\in D}(B_j-p_2)
  =(p_1-p_2)^{|D|}\Pr(U_j=1\ \text{for all }j\in D).
$$
Under i.i.d. survival the left side is $(p-p_2)^{|D|}$, so the displayed route probability is $\lambda^{|D|}$. Inclusion–exclusion determines the probability of every route pattern from these probabilities, and yields the product law. The argument covers $\lambda=0,1$ as deterministic cases.

## Verification

The proofs above are analytical. I also checked (1) by enumerating every binary word of length 1 through 8 and every retention mask, for $d\in\{1/5,1/2,4/5\}$. The script below reproduces all 1,530 exact checks. This is a finite check of the pair-count proof and its equality cases.

```python
from fractions import Fraction
from itertools import product

checked = 0
for n in range(1, 9):
    for d in map(Fraction, ["1/5", "1/2", "4/5"]):
        p = 1 - d
        masks = [
            (tuple(i for i in range(n) if mask & (1 << i)),
             p ** mask.bit_count() * d ** (n - mask.bit_count()))
            for mask in range(1 << n)
        ]
        minimum = p * p * sum((n - j) * d ** (j - 1)
                              for j in range(2, n, 2))
        for word in product(range(2), repeat=n):
            direct = sum(prob * sum(word[i] == word[j]
                                    for i, j in zip(ids, ids[1:]))
                         for ids, prob in masks)
            pair_sum = p * p * sum(d ** (j - i - 1)
                                   for i in range(n)
                                   for j in range(i + 1, n)
                                   if word[i] == word[j])
            assert direct == pair_sum >= minimum
            alternating = all(a != b for a, b in zip(word, word[1:]))
            assert (direct == minimum) == alternating
            checked += 1
assert checked == 1530
```

I read Rahmati–Duman's published Theorem 1, its proof around equations (4)–(10), and their multibranch equation (14) [1]. Their argument drops the conditional-entropy term in $I(X,U;S\mid Z)$, whereas the run-count method applies to $I(X;S\mid Z)$ and retains an explicit conditional-entropy lower bound. I searched for “deletion channel fragmentation interleaving entropy bound equal adjacent runs” and “deletion channel capacity convexity conjecture” and checked Dalai's discussion [2], Papailiopoulos's run-ambiguity analysis and comparison between deletion probabilities [3], and the recent repetition-channel bounds [4]. I found no corresponding correction to the fragmentation penalty. Equation (2) strictly improves the relation in [1] when there are two positive survivor shares and $0<p<1$. Its correction vanishes in the single-surviving-branch case used for the high-deletion scaling bound. No improvement over the best pointwise capacity enclosures or Lean-verified result is claimed.

## Dead ends

- **Convexity by correlated routing.** Claim 3 rules out long constant route sections under exact reproduction and independent branch deletions. A different construction would need to relax the conditional deletion law or compare a different model to the i.i.d. channel.
- **Removing the full mixing term using only output-run counts.** Long runs reduce the cost, but the two-label cost for a singleton is $H(r)$, and the exact finite extremizer in (1) yields a strictly positive output run density. The remaining analytic penalty in (2) is positive even at equal interior branch rates with both shares positive. Thus (2) gives no Jensen inequality in a neighborhood of an interior point. Additional control on the information carried by the order of different runs would be needed. The [prior direct attempt](2026-12-02-codex-solve-wave3.md) also rules out exact finite-block attainment of capacity.

## References

- [1] M. Rahmati and T. M. Duman, “Upper Bounds on the Capacity of Deletion Channels Using Channel Fragmentation,” *IEEE Trans. Inf. Theory*, 61(1), 146–156, 2015. [Published author copy](https://yoksis.bilkent.edu.tr/pdf/files/8339.pdf).
- [2] M. Dalai, “A New Bound on the Capacity of the Deletion Channel with High Deletion Probabilities,” *Proc. IEEE ISIT*, pp. 499–502, 2011. [Author copy](https://marco-dalai.unibs.it/pub/D_ISIT_2011.pdf).
- [3] D. Papailiopoulos, “Binary Deletion Channel Capacity to Within One Hundredth of a Bit,” arXiv:2609.19412v1, 2026, Sections 7 and 11.1. [Preprint](https://arxiv.org/html/2609.19412v1).
- [4] A. Aghajan and T. M. Duman, “Lower Bounds on Deletion Channel Capacity in the High-Deletion Regime via Channel Composition,” arXiv:2611.36585v1, 2026. [Preprint](https://arxiv.org/abs/2611.36585v1).
- Earlier attempts consulted: [finite-block baseline](2026-07-19-claude-fable-5-finite-n-baseline.md), [Markov inputs](2026-07-21-claude-scheduled.md), [input boundary ambiguity](2026-12-02-codex-cat-sync.md), [finite-block curvature](2026-12-02-codex-open-entropy.md), and [nonattainment and sparse sampling](2026-12-02-codex-solve-wave3.md).
