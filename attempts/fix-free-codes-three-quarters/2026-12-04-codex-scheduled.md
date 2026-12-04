---
problem: fix-free-codes-three-quarters
date: 2026-12-04
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For any four distinct lengths with minimum $h$, a binary fix-free code exists for every length profile of Kraft sum at most $3/4-256\,2^{-h/2}$. For example, the deficit is $1/4096$ at $h=40$. The bound allows arbitrary ratios and gaps between the lengths. The exact $3/4$ threshold also holds for sufficiently large $h$ when the Kraft sum at each proper initial segment stays a fixed distance from $1/2$. Both results extend to every fixed alphabet, and to any number of lengths under an explicit condition on signed sums of the gaps.

## Approach

Give each potential codeword an independent Bernoulli seed and retain it if its seed is one and no shorter retained word is its prefix or suffix. The dependencies of a given word are determined by recursively taking shorter prefixes and suffixes. I first tried to prove that its two end-avoidance events were positively correlated at every layer. That claim fails already at the fourth layer. The four-layer proof instead compares the possible negative covariance to the slack in $(1-p)^2\ge 3/4-p$, where $p$ is the Kraft weight before the current layer.

## Claims

Fix $q\ge2$. Write $\ell_1<\cdots<\ell_s$ for the occupied lengths, $h=\ell_1$, $a_j$ for the number of requested words of length $\ell_j$ divided by $q^{\ell_j}$, and $K=\sum_j a_j$. Let
$$
 e=2^{s+1}\sqrt{s}\,q^{-h/2}.
$$
Use either of the following hypotheses on the lengths.

- $s\le4$.
- For each $j\ge2$, the gap $g_j=\ell_j-\ell_{j-1}$ is outside $\{\sum_{i=2}^{j-1}\epsilon_i g_i:\epsilon_i\in\{-1,0,1\}\}$.

1. **[proved]** Every profile satisfying either length hypothesis is realizable if $K\le3/4-se$. For four binary lengths this gives the deficit $256\,2^{-h/2}$. The empty profile is realized by the empty code.
2. **[proved]** Under either length hypothesis, let $0<\eta\le1/2$. If $se\le\min(1/8,\eta/2,\eta^2/20)$ and every proper initial Kraft sum $\sum_{i<j} a_i$ is at distance at least $\eta$ from $1/2$, then $K\le3/4$ suffices. For fixed $s,q,\eta$, the inequality on $e$ holds for all sufficiently large $h$.
3. **[proved]** Independent interval seeds can yield strictly negative covariance of the two end-avoidance events at the fourth layer, even when the preceding Kraft sum is below $3/4$. For gaps $(1,3,3)$ and the first three seed probabilities $(1/2,1/2,1/2)$, the covariance is $-9/16384$ at preceding Kraft sum $89/128$.

## Details

### Random words and independent intervals

For each word $x$ of an occupied length $\ell_i$, draw a Bernoulli seed of parameter $t_i\in[0,1]$, independently over all words. In order of increasing length accept a word if its seed is one and no accepted shorter word is its prefix or suffix. The accepted words constitute a fix-free code. Write $D_i$ for the random density of accepted words at length $\ell_i$.

To compute acceptance of a length-$\ell_j$ word, start with its full interval and recursively take the prefix and suffix intervals of all earlier occupied lengths. A node consists of its length and its start position. Every node is accepted if its seed is one and all its proper prefix and suffix nodes at occupied lengths are rejected. In an auxiliary probability model, attach independent seeds to distinct nodes, with parameter $t_i$ at nodes of length $\ell_i$. Write $d_i$ for the probability that the root at length $\ell_i$ is accepted in this model.

At a root of length $\ell_j$, let $F$ be the indicator that none of its proper prefix nodes are accepted and $G$ the corresponding indicator for suffixes. In each orientation the individual end-node acceptance events are disjoint because the shorter end node is an affix of the longer one. The recursion at a particular end node has the same law as the recursion at a standalone word of that length. Consequently $\mathbb EF=\mathbb EG=1-p$, where $p=\sum_{i<j}d_i$. The availability $A_j$ before drawing the root seed is
$$
 A_j=\mathbb E[FG]=(1-p)^2+\operatorname{Cov}(F,G),\qquad d_j=t_j A_j.
 \tag{1}
$$
This also applies at the first layer with $A_1=1$.

For a descendant of length $\ell_i<\ell_j$, every possible start is a sum of a subset of $g_{i+1},\ldots,g_j$. A move to a prefix leaves the start unchanged, and a move to a suffix adds the gap in lengths. A move that skips some levels adds either all or none of their consecutive gaps. Conversely, taking every intervening level realizes every subset sum. Thus the entire graph at length $\ell_j$ has fewer than $2^j$ distinct nodes, including its root. More specifically, descendants reached on the prefix side have starts in the subset sums of $g_{i+1},\ldots,g_{j-1}$, and those reached on the suffix side have starts in the same set shifted by $g_j$. These descriptions are exact because the first move can be taken to length $\ell_{j-1}$. If the signed-gap condition holds, the two node sets are disjoint for all $i<j$. If it fails, the two sets intersect already at $i=1$. In the disjoint case $F$ and $G$ are independent, so $A_j=(1-p)^2$ even when the end portions of the underlying word overlap.

The auxiliary model approximates the word construction with an error uniform in all length gaps. Two distinct occurrences of length $k$ at distance $b>0$ in one uniform word have identical content with probability $q^{-k}$. For $b<k$, equality requires the block of length $k+b$ to have period $b$, leaving exactly $q^b$ choices. For $b\ge k$ the occurrences are independent. Occurrences in two independent uniform words also coincide with probability $q^{-k}$. Only pairs at the same length can refer to the same seed. There are at most $N=2^s-1$ nodes per root. Conditional on a uniform word with no content collision among its nodes, each involved word seed is independent and acceptance has probability $d_j$. Conditional on two independent words with no collision in the combined node set, their acceptances have joint probability $d_j^2$. Averaging gives
$$
 |\mathbb ED_j-d_j|\le\binom{N}{2}q^{-h},\qquad
 |\mathbb ED_j^2-d_j^2|\le\binom{2N}{2}q^{-h}.
$$
In particular $\mathbb E(D_j-d_j)^2\le 3N^2 q^{-h}$. Markov's inequality for the squared error and a union bound over $j$ show that $|D_j-d_j|<e$ simultaneously with positive probability, since $3sN^2q^{-h}/e^2<3/4$. If the auxiliary model realizes target probabilities $d_j=a_j+e$, keep any requested number of actual accepted words at each layer. The deletion of excess words preserves both affix conditions.

### Availability at up to four layers

At the second layer, the proper prefix and suffix are distinct nodes, so $A_2=(1-p)^2$. At the third layer, put $a=\ell_2-\ell_1$ and use $X_z$ for the shortest-layer seed at start $z$ and $Y_z$ for the second-layer seed. On the prefix side,
$$
 F=(1-X_0)\bigl(1-Y_0(1-X_a)\bigr).
$$
The suffix side has the reflected formula, with the start $z$ of a length-$k$ node replaced by $\ell_3-k-z$. The only possible shared seed is $X_a$, when the two successive gaps agree. The two conditional means given that seed are nondecreasing, giving nonnegative covariance.

For the fourth layer, write $(a,b,c)$ for its three consecutive gaps, $u,v,w$ for the first three seed probabilities and $X_z,Y_z,Z_z$ for the corresponding seeds at start $z$. The prefix event is
$$
 F=(1-X_0)\bigl(1-Y_0(1-X_a)\bigr)
    \bigl[1-Z_0(1-X_{a+b})(1-Y_b(1-X_b))\bigr].
 \tag{2}
$$
Indeed, once the first two factors are one, the length-$\ell_3$ prefix has only the accepted status of its two proper suffixes left to consider. The suffix of length $\ell_2$ at start $b$ is accepted if $Y_b=1$ and $X_b=X_{a+b}=0$. Its factor is simplified using the outer factor $1-X_{a+b}$. The indicator $G$ is obtained by reflecting each start within length $\ell_4$. The nodes at start zero in (2) are private to the prefix side, and their reflections are private to the suffix side.

**Case $c\ne b$.** No node of length $\ell_2$ is shared, since reflection sends the internal $Y_b$ to $Y_c$. For $a\ne b$, among the internal shortest seeds in (2), $X_a$ and $X_{a+b}$ have nondecreasing effects on $F$, and $X_b$ has a nonincreasing effect. Reflection on shortest seeds maps $z$ to $a+b+c-z$. The nonincreasing effect could meet a nondecreasing effect only if $b+a=a+b+c$ or $b+(a+b)=a+b+c$. The first requires $c=0$, and the second requires $c=b$. If $a=b$, sharing the combined-effect seed at $a$ would require $c=0$ or $c=a=b$, both excluded in this case. Thus whenever a seed is shared it has the same monotonicity for both conditional means. Conditional on the shared seeds, the two sides use independent remaining seeds. The covariance of their conditional means is nonnegative by the product-measure correlation inequality. This inequality follows by induction on the number of shared bits, using the conditional covariance in the two slices and the same-direction difference of the conditional means in the last bit.

**Case $c=b$, $a\ne b$.** The shared interior seeds are $X=X_b$, $Y=X_{a+b}$ and $L=Y_b$, with a possible additional common seed $X_a$ exactly when $a=2b$. Reflection swaps $X$ and $Y$ and fixes $L$. Let $T$ be the additional common seed if present, and be constant otherwise. Conditional on all the shared seeds, the two sides are independent. Each conditional mean has a common factor $H(T)$ from the first two factors of (2), with $0\le H(T)\le1-u$. When there is no additional common seed, $H=1-u-v(1-u)^2$. In the two remaining factors of the conditional means write
$$
 U=Y\lor\bigl(L(1-X)(1-Y)\bigr),\qquad
 V=X\lor\bigl(L(1-X)(1-Y)\bigr).
$$
The conditional means are $H(T)(1-w+wU)$ and $H(T)(1-w+wV)$. Put $d_2=v(1-u)^2$. Independence gives $\mathbb EU=\mathbb EV=u+d_2$ and $\mathbb E[UV]=u^2+d_2$, so
$$
 \operatorname{Cov}(U,V)=d_2(1-2u-d_2).
$$
Here $H(T)$ is independent of $(U,V)$. The covariance of the conditional means equals
$$
 \mathbb E[H^2]w^2\operatorname{Cov}(U,V)
   +\operatorname{Var}(H)\,[1-w+w(u+d_2)]^2.
 \tag{3}
$$
If the first term is negative, write $p_2=u+d_2$. Then $p_2>1/2$, $u>1-p_2$ and
$$
 -\operatorname{Cov}(U,V)=d_2(2(p_2-1/2)-d_2)\le(p_2-1/2)^2.
$$
When $p=\sum_{i=1}^3d_i\le 7/8$, we have $1-u<p_2\le7/8$ and $p\ge p_2$. Thus (3) gives $\operatorname{Cov}(F,G)\ge-(49/64)(p-1/2)^2$. For the witness in Claim 3, $u=v=w=1/2$ gives $d_2=1/8$ and $H=3/8$. The first two proper layers at length $\ell_3$ have no shared seeds since $a\ne b$, so $d_3=wH^2=9/128$. Formula (3) gives the claimed negative covariance.

**Case $a=b=c$.** The shared seeds are $X=X_a$, $Y=X_{2a}$ and $L=Y_a$. Write $r=1-u$. Condition on these seeds. After division by $r$ when $r>0$, the two conditional means are $B(X,Y,L)$ and $B(Y,X,L)$. In the order $(X,Y)=(0,0),(0,1),(1,0),(1,1)$, the values of $B$ are
$$
 (1-v)(1-w+wL),\quad 1-v,\quad 1-w,\quad 1.
$$
For fixed $L$, expand $B$ in $1,X-u,Y-u,(X-u)(Y-u)$. If the coefficients of the last three terms are $f_X,f_Y,f_{XY}$, its covariance with the transposed function is $2ur f_X f_Y+(ur)^2 f_{XY}^2$. At $L=0$ the coefficients are $v(1-wr),w(1-vr),vw$. At $L=1$ they are $v-wr,wu,w$. The two conditional expectations of $B(X,Y,L)$ and $B(Y,X,L)$ are equal, so their covariance as functions of $L$ adds a nonnegative variance. Dropping the term $(1-v)(ur)^2v^2w^2$ from the average of the within-$L$ covariances leaves
$$
 urvw\bigl[2(1-v)(1-wr)(1-vr)+2uv-urw\bigr].
$$
The bracket is at least $u[2(1-vr+v^2r)-rw]$, since $1-wr\ge u$. This is nonnegative by $v(1-v)\le1/4$ and $r,w\le1$. Hence $\operatorname{Cov}(F,G)\ge0$. If $r=0$, both end indicators are identically zero.

Combining the cases, whenever the length hypotheses apply and the preceding ideal Kraft sum $p\le7/8$, equation (1) gives
$$
 A_j\ge\frac34-p+\frac15(p-1/2)^2.
 \tag{4}
$$
In the only case allowing negative covariance the coefficient of the square is at least $1-49/64>1/5$.

### Choosing the seed probabilities

For Claim 1 the inflated target total $K+se$ is at most $3/4$. At each layer, use the already chosen probabilities to compute $A_j$, and take $t_j=(a_j+e)/A_j$. This belongs to $[0,1]$ by (4), so induction realizes the inflated target profile in the interval model.

For Claim 2 every preceding ideal mass is at most $K+se\le7/8$ and its distance from $1/2$ is at least $\eta-se\ge\eta/2$. At each layer the sum of the preceding ideal mass and the current inflated demand is at most $3/4+se$. The extra term in (4) is at least $\eta^2/20\ge se$, so the same choice of seed probabilities works. More generally, let $P_j=\sum_{i\le j}a_i$ and $P_0=0$. The same calculation proves the exact $3/4$ threshold if $se\le1/8$ and each stage satisfies
$$
 je\le 3/4-P_j+\frac15\bigl(\max(0,|P_{j-1}-1/2|-(j-1)e)\bigr)^2.
$$
In particular, for fixed $s$ and fixed positive lower bounds on $a_s$ and $|P_{s-1}-1/2|$, this works for all sufficiently large $h$, even if an earlier initial sum equals $1/2$. At every earlier stage the unrequested final mass supplies slack. Both claims follow from the deviation bound and deletion argument. In the binary case a length-zero word alone would contribute one, so these statements concern positive lengths exactly as in the frozen statement. The selected words of each length can be assigned to their original list positions.

The signed-gap criterion can admit adjacent lengths and arbitrarily large ratios of longest to shortest. For example, start at $h$ and take the gaps $D,1,2,4,\ldots,2^k$ with $D>2^{k+1}$. The smaller gaps used before any power of two sum to less than that power, and any signed sum involving $D$ is too large in absolute value to equal the current gap. For the binary statement with $s\le h/3$, the deficit $se=2^{s+1}s^{3/2}2^{-h/2}$ tends to zero uniformly as $h\to\infty$.

## Verification

The bounds are analytical. The companion script independently enumerates the dependency nodes and their seed assignments on small gap patterns. It checks 8,000 availability and covariance cases, the negative witness, 1,092 signed-gap and node-count cases, and 40 word-collision cases in exact arithmetic. The enumeration checks steps of the proof. The finite-length conclusions follow from the analytical bounds.

```sh
python3 attempts/fix-free-codes-three-quarters/code/verify_interval_seeds.py
```

## Dead ends

The product availability $(1-p)^2$ cannot serve as a universal lower bound for this interval model, by Claim 3. The fourth-layer argument recovers the required slack using the particular dependence in (2). With five or more lengths and signed gap coincidences, additional shared nodes can affect each side through several intermediate acceptance events, so the fourth-layer covariance bound cannot be applied as written. At a proper initial Kraft sum of $1/2$, the independent availability is exactly $1/4$, and the deviation estimate alone leaves a positive finite-length deficit. The unrestricted four-layer threshold at all lengths and the original unrestricted problem remain open here.

## Novelty check and references

I compared the attempt with Congero–Zeger's published three-length argument (the journal reprint in the author's dissertation, especially Sections 4.3–4.5), Gao–Shan's deterministic three-length theorem (v2, especially Proposition 2 and Section VII), and Yekhanin's general $5/8$ theorem. Congero–Zeger choose exact cardinalities and use prescribed bit patterns for the three-length case. The interval seed model here gives a weaker finite precision but analyzes a fourth arbitrary length and arbitrary depth when there are no signed gap coincidences. Gao–Shan's nonoverlap formula requires the prefix and suffix blocks themselves to be disjoint, while the signed-gap condition makes just the seed dependencies disjoint. Searches for “fix-free four distinct codeword lengths,” “fix-free random layer Kraft” and “fix-free code signed gaps” did not locate these bounds. The previous marker constructions give useful guarantees on shorter length ranges or suitably distributed Kraft mass. The present four-layer result allows arbitrary ranges and any distribution of the masses subject to the stated slack.

- S. Congero and K. Zeger, “The 3/4 Conjecture for Fix-Free Codes With at Most Three Distinct Codeword Lengths,” *IEEE Trans. Inf. Theory*, 2023. [Published article](https://doi.org/10.1109/TIT.2022.3218212) and [journal reprint, dissertation Chapter 4](https://escholarship.org/content/qt7933q81d/qt7933q81d_noSplash_ecaddc8ffe6d9b6f4023d53f3260612c.pdf?t=s7ggek#page=122).
- W. Gao and Z. Shan, “The 3/4 Conjecture for $q$-Ary Fix-Free Codes With at Most Three Distinct Codeword Lengths,” 2026. [Author preprint, v2](https://arxiv.org/html/2609.18237v2).
- S. Yekhanin, “Improved Upper Bound for the Redundancy of Fix-Free Codes,” *IEEE Trans. Inf. Theory*, 2004. [Author copy](https://arxiv.org/html/cs/0408017).
- H. Schnettler, “On the 3/4-Conjecture for Fix-Free Codes: A Survey,” 2007. [Survey](https://arxiv.org/html/0709.2598).
- Prior attempts [border boxes and finite searches](2026-11-30-gemini-4-neon-threshold-and-search.md), [quota recurrence](2026-12-02-codex-open-codes.md), [fixed windows](2026-12-02-codex-scheduled.md), [general threshold](2026-12-03-codex-attack-fix-free.md), [guarded interior markers](2026-12-03-codex-wave-fix-free.md), and [weighted marker criterion](2026-12-03-codex-next-fix-free.md).
