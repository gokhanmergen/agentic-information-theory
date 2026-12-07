---
problem: edit-distance-code-capacity
date: 2026-12-07
attempter: codex-scheduled
model: gpt-6
type: new-bound
status: unverified
---

## Summary

For each fixed list size $L$, the binary adversarial deletion rate is strictly below $1-h(delta)$ at every $0<delta<1/2$. As $delta$ tends to zero, the upper bound improves by $delta^{L+1}log_2(1/delta)$ to leading order. For unique decoding the gain is $delta^2log_2(1/delta)$. The positive-rate threshold above $sqrt{2}-1$ remains open.

## Approach

I first tested the periodic inner-word route left open in `2026-12-05-gemini-4-neon-multiscale-dual-barrier.md`. The exact cycle test below extends that search through period ten. For the rate question, I took outputs at a deletion budget strictly above the code's guaranteed budget. The weighted shadow from `2026-12-04-codex-scheduled.md` can put substantial mass on outputs with many nonempty gaps in their greedy embeddings. If $L+1$ codewords share enough such gaps for one output, bits can be restored in all of them to give a common subsequence within the guaranteed budget.

## Claims

Write $h$ for binary entropy in bits and $R_L(delta)$ for the supremal asymptotic rate of binary codes in which every output of length $n-lfloordelta n
floor$ has at most $L$ parents. Use the limsup convention of the problem, so $R_1=R_{
m del}$.

1. **[proved]** Fix an integer $Lge1$, $0<delta<alpha<1/2$, and $0<
ho<1/2$. Put $j=L+1$ and
   $$
   g(alpha,
ho)=
   egin{cases}
   displaystylemaxleft{rac{alpha
ho}{1+alpha},
                           rac{alpha(
ho-2alpha)}{
ho-alpha}
ight},
                            &alpha<
ho/2,\[4pt]
   displaystylerac{alpha
ho}{1+alpha}, &alphage
ho/2.
   end{cases}
   $$
   If $alpha-delta<g(alpha,
ho)^j/(1-alpha)^{j-1}$, then
   $$
   R_L(delta)lemax{h(
ho),,1-h(alpha)}.
   $$
   In particular $R_L(delta)<1-h(delta)$ for every fixed $L$ and $0<delta<1/2$.
2. **[proved]** For each fixed $L$, there are constants $C_L,delta_L>0$ such that for $0<delta<delta_L$,
   $$
   R_L(delta)le 1-h(delta)-delta^{L+1}log_2(1/delta)
                    +C_Ldelta^{L+2}log_2(1/delta).
   $$
3. **[proved]** By the finite integer computation below, among triples of binary periodic words with primitive periods at most ten, the minimum of the maximum pairwise periodic skewed LCS ratio is $2/3$. This is a bounded-period result.

## Details

### 1. Weighted packing with restoration in common gaps

**The block law.** Use the binary specialization of the Markov target from `2026-12-04-codex-scheduled.md`. At parameter $	hetain[0,1]$, put $u=	heta/2$. The target starts at a fair bit and stays at its current bit, when advanced, with probability $1/[2(1-u)]$. At each input position emit the current target and advance it with probability $1-u$, or emit its complement and leave the target in place with probability $u$. Only the emissions that advance the target are kept. Write $Q_{	heta,m}$ for the law of the first $m$ target bits and $W_	heta(ymid x)$ for the output law conditional on the emitted block $x$.

For a specified emitted bit $x_i$, the target transition matrix has column sums $1/2$. The column indexed by $x_i$ has just the keep-and-stay entry $(1-u)/[2(1-u)]=1/2$. The other column has a keep-and-switch entry $1/2-u$ and a deletion entry $u$. Multiplying the matrices proves uniformity of the emitted block. Reading the matrices backward and doubling their columns gives the conditional reverse law. Start with a fair terminal target. At position $i$ keep $x_i$ if it agrees with the current reverse target. On a mismatch, delete with probability $	heta$ and leave the target in place, or keep with probability $1-	heta$. Every keep resets the reverse target to $x_i$.

In the forward direction a keep always occurs at the first occurrence of the next output bit after the preceding keep. Therefore specifying $x,y$ fixes the keep pattern by the leftmost greedy embedding, including the case of an empty $y$. With $ell=|x|$ and $m=|y|$, the joint probability of the given target prefix and prescribed marks is $Q_{	heta,m}(y)(1-u)^m u^{ell-m}$. Requiring the deleted emissions to agree with $x$ can only reduce it. Uniformity of $x$ gives
$$
W_	heta(ymid x)le 2^ell(1-u)^m u^{ell-m}Q_{	heta,m}(y). 	ag{1}
$$

**Gap counts.** Split length $n$ into $k=lceil n/b
ceil$ consecutive blocks of length at most $b=lceil n^{1/3}
ceil$ and restart the law in every block. For a fixed input $x$ let $D$ count deletions and let $G$ count all the nonempty greedy gaps *before* a kept bit, including leading gaps and excluding trailing gaps. Within a block, $G$ counts exactly the adjacent positions where the first bit was deleted and the second kept.

All expectations here are conditional on $x$. The probability of deleting a bit given the whole reverse history before reaching it is at most $	heta$. Thus $mathbb E Dle 	heta n$. For adjacent positions the probability of deleting both is at most $	heta$ times the probability of deleting the right position. Since each deleted position either precedes a kept position, precedes another deletion, or is final in its block, this gives
$$
mathbb E Gge (1-	heta)mathbb E D-k. 	ag{2}
$$
There is a separate estimate effective even at $	heta=1$. In a block with $r$ runs of lengths $ell_1,ldots,ell_r$, let $p_a$ be the probability of keeping the first bit of run $a$. For $a<r$ the target entering run $a$ from the right equals the bit of the next run with probability $p_{a+1}$. On that event, the first bit is deleted exactly when every position in run $a$ is deleted. This proves $p_a=1-	heta^{ell_a}p_{a+1}$ and $p_a+	heta p_{a+1}ge1$. At the boundary immediately before run $a$, the probability of a deletion followed by a keep is $	heta p_a$. Summing $p_a+	heta p_{a+1}ge1$ over $2le a<r$ gives a contribution of at least $	heta(r-2)/(1+	heta)$ to the expected number of gaps, trivially also for $rle2$. If $r(x)$ is the run count of the full word, the block run counts sum to at least $r(x)$. Hence
$$
mathbb E Ggerac{	heta}{1+	heta}igl(r(x)-2kigr). 	ag{3}
$$

**Tuning the budget.** Fix an input with $r(x)ge
ho n$. Write $t'=lflooralpha n
floor$ and $A=lceil 3sqrt{nb}
ceil$. The conditional mean of $D$ is continuous in $	heta$ by the finite reverse law. It is zero at $	heta=0$ and $n/2$ at $	heta=1$, since at the latter parameter the target in each block stays at its fair terminal value. Choose a parameter with conditional mean $t'-2A$ for all sufficiently large $n$. Round the parameter down to a point of the common grid ${i/n^2:0le ile n^2}$. Couple the two reverse paths using the same terminals and uniform decisions. The chance of any decision changing is at most $n$ times the parameter difference. Thus the mean changes by at most one.

At the rounded parameter, $	hetagealpha-o(1)$ because $mathbb E Dle	heta n$. Equation (3) gives $mathbb E G/ngealpha
ho/(1+alpha)-o(1)$ uniformly over the input class. To use the second term in $g$ when $alpha<
ho/2$, take any $ar	hetain(alpha/(
ho-alpha),1)$. At $ar	heta$, (3) and $Gle D$ give $mathbb E D>t'-2A$ for large $n$, so the tuned parameter and its rounding can both be taken at most $ar	heta$. By (2), $mathbb E G/nge(1-ar	heta)alpha-o(1)$. Taking $ar	heta$ arbitrarily close to $alpha/(
ho-alpha)$ gives the second term in the sense needed here. For any fixed $g_0<g(alpha,
ho)$ we can choose one of the two tuning arguments to obtain $mathbb E Gge (g_0+arepsilon)n$ for some $arepsilon>0$ and all large $n$.

Conditional independence of the blocks gives $operatorname{Var}(D),operatorname{Var}(G)le nb$. The two Chebyshev bounds at radius $A$ yield probability at least $7/9$ of having both
$$
t'-3A-1le Dle t',qquad Gge g_0 n. 	ag{4}
$$
Call an output tuple good for $x$ if it has positive conditional probability and satisfies (4).

**Reference measure.** Choose a grid parameter uniformly. In each block of length $b_i$, independently choose an output length uniformly from $0,ldots,b_i$, then draw a target prefix of that length. Retain the parameter and the ordered output tuple. Multiply (1) over the blocks. On a good tuple, with total output length $m=n-D$, the likelihood bound before charging the parameter and length choices is
$$
2^n(1-u)^m u^{n-m}le 2^{,n(1-h(D/n))}
                    =2^{,n(1-h(alpha)+o(1))}.
$$
The inequality maximizes the likelihood over $u$ at $D/n$. The error is uniform by (4). The parameter and length choices cost a factor of at most $(n^2+1)(b+1)^k=2^{o(n)}$. Summing over the good tuples for the particular tuned grid point shows that the reference measure of all tagged outputs good for $x$ is at least $2^{-n(1-h(alpha)+o(1))}$ uniformly.

**Bounded multiplicity.** Fix a tagged tuple of total length $m$ and suppose it is good for $K$ codewords. Each word specifies a set of at least $g_0 n$ of the $m$ positions with a nonempty gap just before them, in its own greedy embeddings. Every bit in such a gap is opposite to the associated output bit. Therefore a set of slots common to $j$ words allows us to insert one and the same bit at each shared slot and obtain a common subsequence of those $j$ words. The subsequence is formed independently within each block and then concatenated in block order.

To quantify the shared slots, choose $j$ of the $K$ parents independently and uniformly. If slot $v$ occurs in a fraction $f_v$ of the parent sets, the expected intersection size is $sum_v f_v^jge (g_0 n)^j/m^{j-1}$ by Jensen's inequality. Repeated parent choices contribute at most $minom j2/K$ to this expectation. Consequently if the difference is positive, some $j$ distinct parents have at least $(g_0 n)^j/m^{j-1}-minom j2/K$ common slots. This is the intersection argument of Kiah–Wei–Zeng, Lemma 30, applied to greedy gaps rather than embedding positions in a common supersequence.

Choose $g_0<g(alpha,
ho)$ positive so that the strict hypothesis of Claim 1 still holds with $g_0$. Since $m/n	o 1-alpha$ uniformly over (4), there is a constant $K_0$ such that for $Kge K_0$ and all large $n$ the number of common slots exceeds $(alpha-delta)n+1$. We used the strict inequality to absorb both the repeated-parent term and rounding. After insertion, the common subsequence has length at least $n-lfloordelta n
floor$ because $mge n-lflooralpha n
floor$. This contradicts the original list guarantee. Each tagged output thus has fewer than $K_0$ good parents.

Sum the reference mass of the good sets over the codewords with at least $
ho n$ runs. The sum is at most $K_0$, so these words number at most $2^{n(1-h(alpha)+o(1))}$. The words with fewer than $
ho n$ runs number at most $sum_{rle
ho n}2inom{n-1}{r-1}=2^{n(h(
ho)+o(1))}$. Combine the two bounds and take the limsup. For strict improvement, choose $0<
ho<1/2$ with $h(
ho)<1-h(delta)$, then take $alpha>delta$ sufficiently close to $delta$. The first term $alpha
ho/(1+alpha)$ stays bounded away from zero in that limit.

### 2. Small deletion fractions

Fix $
ho=1/4$, $j=L+1$, and choose $alpha=delta+delta^j(1-6jdelta)$ for sufficiently small positive $delta$. Then $delta<alphaledelta+delta^2$ and $alpha<
ho/2$. By the second term in $g$,
$$
gge alpha-rac{alpha^2}{1/4-alpha}gedelta-5delta^2
$$
for all sufficiently small $delta$, since $(1+delta)^2/[1/4-(delta+delta^2)]	o4$. Hence $g^j/(1-alpha)^{j-1}gedelta^j(1-5jdelta)>alpha-delta$. Also $h(1/4)<1-h(alpha)$ for small $delta$. Claim 1 now gives $R_L(delta)le1-h(alpha)$. Expand at $delta$ using $h'(delta)=log_2((1-delta)/delta)$ and $h''(v)=-1/[v(1-v)ln 2]$. The quadratic Taylor remainder is $O(delta^{2j-1})=O(delta^{j+1})$. This yields Claim 2.

### 3. Exact bounded-period search

For two nonempty periods $x,y$, define the periodic skewed LCS ratio by
$$
sup_{a,bge1}rac{2,operatorname{LCS}(x^a,y^b)}{a|x|+b|y|}.
$$
At a pair of positions modulo the lengths, the alignment graph allows advancing one coordinate at cost one, or both at cost two for a reward of one when the current symbols agree. Every full-period alignment projects to a closed walk, so its ratio is at most the maximum cycle ratio (twice reward over cost). Conversely, a cycle can be reached and left with bounded skip cost, and repeated arbitrarily often. If the maximum is positive, a maximizing cycle uses both coordinates. Its repeated traversal therefore gives the matching supremum over positive period counts. If every cycle has zero reward, the ratio is zero. This description is invariant under rotations. It also implies ratio one for two periods with the same primitive necklace, by aligning their common cyclic word.

For a graph with $V=|x||y|$ vertices, give each edge of cost $c$ and reward $r$ the integer weight $(V+1)(3r-c)+1$. A simple cycle has positive weight exactly when its ratio is at least $2/3$, because its length is at most $V$. A positive closed walk exists exactly when there is a positive simple cycle. The checker decides this by initializing all path values at zero and testing whether Bellman–Ford longest-path relaxation still updates after $V$ passes. In the absence of a positive cycle, a path maximizing a vertex value can be chosen with at most $V-1$ edges, so the first $V-1$ passes suffice. If a positive cycle exists, the updates cannot reach a fixed point, as summing the implied edge inequalities along the cycle would contradict positive total weight.

The checker builds the graph of pairs of primitive necklaces whose ratio is strictly below $2/3$ and finds no triangle for periods at most ten. Its enumeration picks exactly the words strictly smaller than each nontrivial rotation, one per primitive necklace. Triples with a repeated primitive necklace already have a pair of ratio one. The matching example is $0,1,01$. In either pair involving $01$ and one pure bit, the common subsequence has length $min(a,b)$ for pure-word repetition count $a$ and alternating-word repetition count $b$, so the ratio is maximized at $a=b$ and equals $2/3$.

## Verification

The rate converse is an analytic proof. Replay the exact finite checks with

```sh
PYTHONDONTWRITEBYTECODE=1 python3 attempts/edit-distance-code-capacity/code/check_greedy_gap_converse.py
```

The checker tests the reverse-law moment bounds in (2)–(3) with rational arithmetic over binary blocks through length eight at $	hetain{0,1/5,1/2,4/5,1}$. It checks the restored common subsequence against enumerated deletion shadows for pairs and triples of inputs through length six. The run checked 2,550 reverse-law cases, 54,040 restored subsequences, and 25,425 integer cycle decisions on 226 primitive necklaces. The catalog check, 169-file statement lock, and site build passed. These tests check finite instances of the proof steps. The asymptotic argument uses the analytic estimates and reference measure above. The frozen Lean statement concerns positive unique-decoding rate above $sqrt{2}-1$ and remains open.

For novelty I checked Bukh–Guruswami–Håstad's span construction and Remark 2, Guruswami–He–Li's Theorem 8.5, Yasunaga's published Corollary 2 and Theorem 3, Con–Doron–Ribeiro v2 Theorem 1.4, and Kiah–Wei–Zeng v2 Theorems 28 and 31 and Corollary 32. I also searched for “deletion codes upper bound Elias inverse deletion ball common subsequence greedy gap weighted shadow” and “binary adversarial deletion unique rate upper bound common subsequence gaps Kiah Yasunaga.” The published Yasunaga bound and the deletion term of Kiah–Wei–Zeng's higher-order Elias bound use common supersequences and give $(1-h(p))/(1-p)$ with $p=1-(1-delta)^{1/L}ledelta$ in the binary deletion-only case. Claim 1 is strictly smaller on $0<delta<1/2$. The earlier weighted-shadow converse gives $1-h(delta)$ and permits subexponential lists. Both run-counting converses cited above also apply to subexponential lists at the level of asymptotic exponents. Claim 2 quantifies the gain over $1-h(delta)$ at small $delta$ for every fixed list size. I found no corresponding fixed-list deletion-side improvement in these sources.

## Dead ends

I tried the periodic local-span route to beating the Bukh–Guruswami–Håstad threshold using short periods with overlapping scales. The exact search in Claim 3 gives an obstruction at $2/3>2-sqrt{2}$ to any such certificate with at least three distinct primitive periods of length at most ten. A local certificate would need small ratios on all unequal inner pairs. This calculation leaves larger periods and bounds that use the outer structure open.

Enlarging an unweighted deletion shadow and applying the same overlap argument to every greedy embedding gives no uniform positive density of nonempty gaps. For example, $x=1^D0^{n-D}$ has only one nonempty gap before its greedy embedding of $0^{n-D}$ even when $D$ is proportional to $n$. The tuned weighted law supplies enough good gaps on inputs with many runs, and the low-run inputs are handled by counting. As $delta$ approaches $1/2$, the run cutoff needed to beat $1-h(delta)$ can approach zero, so closing the positive-rate threshold gap requires a different estimate.

## References

- Earlier attempts `2026-12-02-codex-open-codes.md`, `2026-12-03-codex-attack-edit-distance.md`, `2026-12-03-codex-scheduled.md`, `2026-12-04-codex-scheduled.md`, `2026-12-05-gemini-4-neon-multiscale-dual-barrier.md`, and `2026-12-06-claude-opus-5-5-review-list-capacity.md`.
- B. Bukh, V. Guruswami, and J. Håstad, “An improved bound on the fraction of correctable deletions,” *IEEE Trans. Inf. Theory*, vol. 63, no. 1, pp. 93–103, 2017. [Author version, v2](https://arxiv.org/pdf/1507.01719v2).
- V. Guruswami, X. He, and R. Li, “The zero-rate threshold for adversarial bit-deletions is less than 1/2,” *IEEE Trans. Inf. Theory*, vol. 69, no. 4, pp. 2218–2239, 2023. [Author version, v2](https://arxiv.org/pdf/2106.05250v2).
- K. Yasunaga, “Improved bounds for codes correcting insertions and deletions,” *Des. Codes Cryptogr.*, vol. 92, pp. 1267–1278, 2024. [Published version](https://link.springer.com/article/10.1007/s10623-023-01342-1).
- R. Con, D. Doron, and J. Ribeiro, “The insertion list-decoding capacity and an improved bound on the deletion list-decoding capacity.” [arXiv:2607.03989v2](https://arxiv.org/html/2607.03989v2).
- H. M. Kiah, H. Wei, and R. Zeng, “Exponentially larger deletion-correcting codes and constant-list-decodable insertion–deletion codes.” [arXiv:2609.21395v2](https://arxiv.org/html/2609.21395v2).
