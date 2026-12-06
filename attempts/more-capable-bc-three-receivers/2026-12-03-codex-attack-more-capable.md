---
problem: more-capable-bc-three-receivers
date: 2026-12-03
attempter: codex-attack-more-capable
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

Two convex comparisons between single-receiver information curves suffice for an exact two-parameter capacity region on a class of binary-input channels. The class includes channels in which each receiver sees a different mixture of binary symmetric channels, and the most capable receiver is less noisy than neither of the other two. A separate converse gives an exact cone of weights whenever the middle receiver sees an independently erased version of the first.

## Approach

I first tried the general more-capable problem using the order-dependent converse of Nair and Xia and the two-receiver merges from the previous attempts. In general the different bounds select different auxiliary distributions. For symmetric binary-input channels, convex comparisons of the information curves let one replace those distributions by a single nested pair of symmetric auxiliaries. For an erasure of the strongest channel, a block information inequality instead lets the middle receiver's rate be charged against the true capacity region of the first and third receivers.

## Claims

For a nonconstant finite binary-input symmetric-output channel $Y_j$, let $p_v=h_2^{-1}(v)$ be in $[0,1/2]$ and let $F_j(v)=I_{\operatorname{Bern}(p_v)}(X;Y_j)$, $0\le v\le1$. This is continuous and strictly increasing, with $F_j(0)=0$ and $F_j(1)=C_j$, the single-receiver capacity. Write $\mathcal C_{13}$ and $h_{13}$ for the two-receiver capacity region and its weighted support.

1. **[proved]** Suppose the three binary-input symmetric-output marginals form a more-capable chain, $Y_2$ is less noisy than $Y_3$, and both $F_2\circ F_1^{-1}$ and $F_3\circ F_2^{-1}$ are convex on their respective domains. The capacity region is exactly the union over $0\le v_2\le v_3\le1$ of nonnegative triples satisfying
   $$
   \begin{aligned}
     R_3 &\le C_3-F_3(v_3),\\
     R_2 &\le F_2(v_3)-F_2(v_2),\\
     R_1+R_2 &\le \min\{F_1(v_3),\ F_2(v_3)-F_2(v_2)+F_1(v_2)\},\\
     R_1+R_2+R_3 &\le C_1 .
   \end{aligned}
   \tag{1}
   $$
   Rational instances satisfying the hypotheses have uniformly computable weighted capacities.
2. **[proved]** For a tagged finite mixture of binary symmetric channels, write $D_j=1-2P_j$ for its reliability, where $P_j$ is the crossover of the observed component. A sufficient test for convexity of $F_j\circ F_i^{-1}$ is that the ratios
   $$
   \frac{\mathbb E D_j^{2k}}{\mathbb E D_i^{2k}},\qquad k=1,2,\ldots
   \tag{2}
   $$
   be nonincreasing. In particular the test holds when every positive value of $D_i$ is at least every positive value of $D_j$. Under (2), the more-capable comparison $Y_i\succeq_{\rm mc}Y_j$ is equivalent to $C_i\ge C_j$, and the less-noisy comparison $Y_i\succeq_{\rm ln}Y_j$ is equivalent to $\mathbb E D_i^2\ge\mathbb E D_j^2$.
3. **[proved]** Take $Y_1$ to be $\mathrm{BSC}(1/1000)$ retained with probability $18/25$, otherwise giving a distinguished erasure. Take $Y_2$ to be a tagged fair mixture of $\mathrm{BSC}(1/20)$ and $\mathrm{BSC}(3/50)$, and $Y_3$ a tagged fair mixture of $\mathrm{BSC}(7/100)$ and $\mathrm{BSC}(2/25)$. These rational marginals satisfy Claim 1 and $Y_1$ is less noisy than neither $Y_2$ nor $Y_3$.
4. **[proved]** For arbitrary finite alphabets, suppose $Y_2$ is equivalent up to stochastic output maps in both directions to an independent erasure of $Y_1$ retaining it with probability $\tau>0$, and $Y_1$ is less noisy than $Y_3$. On this subclass of the more-capable chain, every achievable triple satisfies
   $$
   R_3\le I(U;Y_3),\qquad
   \tau R_1+R_2+R_3\le I(U;Y_3)+\tau I(X;Y_1|U)
   \tag{3}
   $$
   for one $U-X-(Y_1,Y_2,Y_3)$. Consequently
   $$
   C_\alpha(W)=h_{13}(\alpha_1,\alpha_3)
   \quad\text{if}\quad
   \alpha_2\le\alpha_1/\tau\le\alpha_3 .
   \tag{4}
   $$
   For example this holds at weights $(22,33,50)$ on $(X,\mathrm{BEC}(9/20),\mathrm{BSC}(11/100))$, even though the second receiver is not less noisy than the third and $\alpha_1$ is strictly smallest.

## Details

### 1. Matching converse and nested binary inputs

I use the pairwise merge and Class A outer bound from [the earlier capacity attempt](2026-12-02-gemini-4-neon-sandwiched-capacity-and-weight-cones.md), Claims 1–2. Under $Y_1\succeq_{\rm mc}Y_2\succeq_{\rm ln}Y_3$, they give $(R_1+R_2,R_3)\in\mathcal C_{13}$ and a nested $A-B-X$ with
$$
R_3\le I(A;Y_3),\quad R_2\le I(B;Y_2|A),\quad
R_1+R_2\le I(B;Y_2|A)+I(X;Y_1|B),\quad
\sum_i R_i\le C_1.
\tag{5}
$$
These bounds apply to the operational average-error region. The merge uses conditional more-capable tensorization on the residual input information once the other messages are given. The Class A bound uses the less-noisy history replacement of Nair–Wang, then the Csiszár sum identity with $A_i=(M_3,Y_2^{i-1})$ and $B_i=(M_2,A_i,Y_{1,i+1}^n)$.

For any auxiliary $D$, define $V_D=h_2(P(X=1|D))$. Then conditional input information to receiver $j$ is $\mathbb E F_j(V_D)$. Also $I(D;Y_j)\le C_j-\mathbb E F_j(V_D)$ since the input is binary and the channel is symmetric. Take the unique $v_3$ with $F_3(v_3)=C_3-R_3$. By the pairwise merge and El Gamal's two-receiver more-capable region, there is an auxiliary $D$ with
$$
R_1+R_2\le \mathbb E F_1(V_D),\qquad
\mathbb E F_3(V_D)\le F_3(v_3).
$$
The composition $F_3\circ F_1^{-1}$ is convex as a composition of increasing convex functions. Jensen gives $R_1+R_2\le F_1(v_3)$.

For the potentially different auxiliaries in (5), Jensen on $F_3\circ F_2^{-1}$ gives $\mathbb E F_2(V_A)\le F_2(v_3)$. Choose $v_2$ so that $F_1(v_2)=\mathbb E F_1(V_B)$. Jensen on $F_2\circ F_1^{-1}$ and the Markov property give
$$
F_2(v_2)\le \mathbb E F_2(V_B)\le \mathbb E F_2(V_A)\le F_2(v_3).
$$
Thus $v_2\le v_3$. In (5) replace $I(B;Y_2|A)=\mathbb E F_2(V_A)-\mathbb E F_2(V_B)$ by $F_2(v_3)-F_2(v_2)$, preserving the direction of both bounds. This proves the converse.

For achievability choose a fresh fair binary $A$, let $B$ be the output of $\mathrm{BSC}((p_{v_3}-p_{v_2})/(1-2p_{v_2}))$ driven by $A$, and use $\mathrm{BSC}(p_{v_2})$ from $B$ to $X$. When both $p_{v_i}=1/2$, take $B=A$. This gives the three layer budgets
$$
c=I(A;Y_3)=C_3-F_3(v_3),\quad
d=I(B;Y_2|A)=F_2(v_3)-F_2(v_2),\quad
e=I(X;Y_1|B)=F_1(v_2).
$$
Three-level superposition with nonunique decoding at receiver 1 gives $R_3\le c$, $R_2\le d$, $R_1\le e$, $R_1+R_2\le I(X;Y_1|A)$, and $\sum R_i\le I(X;Y_1)$. The less-noisy condition on receivers 2 and 3 lets receiver 2 decode the outer cloud before its own layer. To replace $R_1\le e$ by $R_1+R_2\le d+e$, use the erasure of the middle auxiliary from Claim 3 of the earlier capacity attempt. In detail, if the replacement is needed, $d>0$ and $\theta=R_2/d<1$. With probability $\theta$ keep the middle layer, and otherwise set it equal to $A$. Put the independent choice in both auxiliaries. The new middle budget is exactly $R_2$, and the new private budget is $\theta e+(1-\theta)I(X;Y_1|A)$. This is at least $R_1$ by taking the same weighted average of $R_1\le e+(1-\theta)d$ and $R_1\le I(X;Y_1|A)-\theta d$. The two sum constraints and the outer cloud budget are unchanged. This proves (1).

For computation use a grid in $(p_{v_2},p_{v_3})$ rather than evaluating inverse entropies. The four nonnegative right sides are finite combinations of entropy functions and have explicit uniform continuity on the triangle. If each right side changes by at most $\varepsilon$, replacing a feasible triple by $([R_i-\varepsilon]_+)_{i=1}^3$ makes it feasible for the perturbed right sides: any affected sum either drops by at least $\varepsilon$ or becomes zero. This gives an effective modulus on the weighted support. Decoding is deterministic after fixing the codebook. The standard packing proof works at each sufficiently large length for rates with slack, and taking the closure matches the frozen formulation.

### 2. What the reliability moment test implies

For a tagged symmetric branch of reliability $d$, the receiver is told the branch choice, which is independent of $X$. Mutual information is therefore averaged over the component BSCs. In terms of the input's absolute bias $z=1-2p$, one has
$$
J_j(z)=I_p(X;Y_j)
=\mathbb E\left[h_2((1-D_j z)/2)-h_2((1-D_j)/2)\right],\qquad
-(\ln 2)J'_j(z)=\mathbb E[D_j\operatorname{atanh}(D_j z)].
$$
For $0<z<1$ the ratio of the derivatives of $J_j$ and $J_i$ is a weighted average of the ratios (2), with positive weights proportional to $\mathbb E D_i^{2k}z^{2k-1}/(2k-1)$. Increasing $z$ shifts that distribution toward larger $k$, since the ratio of the new to the old unnormalized weights increases with $k$. Thus under (2) the derivative ratio decreases as $z$ increases. The argument on the infinite sequence follows by applying this monotonicity to finite truncations and taking limits. Since the horizontal coordinate $J_i(z)$ decreases with $z$, the derivative of $F_j\circ F_i^{-1}$ is nondecreasing as a function of that coordinate. Endpoint convexity follows by continuity. Ordered positive supports give (2), as increasing $k$ multiplies a moment ratio by
$$
\frac{\mathbb E D_j^{2k+2}/\mathbb E D_j^{2k}}
     {\mathbb E D_i^{2k+2}/\mathbb E D_i^{2k}}\le1.
$$
The mass at zero does not enter this comparison. The increasing convex composition is zero at zero. If $C_j\le C_i$, its graph lies below the chord of slope $C_j/C_i\le1$, proving more capability. Necessity follows from testing a uniform input.

For less noisiness, recall that $Y_i\succeq_{\rm ln}Y_j$ holds exactly when $I_p(X;Y_i)-I_p(X;Y_j)$ is concave in the prior $p$. Indeed Jensen on that difference is precisely the inequality on information about every auxiliary. In the interior, its second derivative in signed bias has the sign of
$$
\mathbb E\frac{D_j^2}{1-D_j^2 z^2}-\mathbb E\frac{D_i^2}{1-D_i^2 z^2}.
$$
By (2) the ratio of the first expectation to the second is bounded above by $\mathbb E D_j^2/\mathbb E D_i^2$: expand the denominators and compare terms. Equality of the ratio to this quotient at $z=0$ proves necessity and the bound everywhere proves sufficiency.

### 3. Rational example

The positive reliability values are $499/500$ for the first receiver, $\{9/10,22/25\}$ for the second, and $\{43/50,21/25\}$ for the third. They satisfy the ordered positive support test. The inequalities $h_2(1/1000)<1/50$, $h_2(1/20)>7/25$, and $h_2(3/50)>8/25$ imply
$$
C_1>(18/25)(49/50)>7/10>C_2>C_3.
$$
The last strict inequality follows from the fact that both crossover probabilities in receiver 3 exceed both in receiver 2. The reliability means of the squares satisfy
$$
(18/25)(499/500)^2
<
\tfrac12[(43/50)^2+(21/25)^2]
<
\tfrac12[(9/10)^2+(22/25)^2].
$$
Claim 2 gives $Y_2\succeq_{\rm ln}Y_3$ and the failure of both less-noisy comparisons involving $Y_1$ as the dominant receiver. In particular the earlier Class A+ condition cannot hold, since it would imply $Y_1\succeq_{\rm ln}Y_3$ by transitivity. The first channel has distinct rows with overlapping supports, and its two reliable outputs both have positive probability under either input. It has no noiseless informative output, unlike a nonconstant BEC. The two lower channels have two distinct positive reliability values; neither is a single BSC after relabeling.

### 4. Erasure of a general strongest channel

Replace $Y_2$ by its equivalent erased realization. This leaves the operational region unchanged because the receivers can simulate the relevant marginals using their own local randomness, then fix seeds after averaging. For any code side variable $D$ determined by the messages, and a set $L$ of coordinates retained independently with probability $\tau$,
$$
I(X^n;Y_2^n|D)=\mathbb E_L I(X^n;Y_{1,L}|D)\ge \tau I(X^n;Y_1^n|D).
$$
The entropy of the retained outputs conditional on $D$ is at least $\tau H(Y_1^n|D)$, by the chain rule and conditioning each retained output on the full past. Conditional on $(X^n,D)$, the corresponding entropy is exactly $\tau H(Y_1^n|X^n,D)$ by memorylessness. This is the erasure argument used in the [December 3 transfer attempt](2026-12-03-codex-wave-more-capable.md), applied here when the middle marginal is the erased channel itself.

In the Fano bound for receiver 1 give $(M_2,M_3)$, and in that for receiver 2 give $M_3$. Combining them gives
$$
n(\tau R_1+R_2)
\le \tau I(X^n;Y_1^n|M_2,M_3)+I(M_2;Y_2^n|M_3)+o(n)
\le I(X^n;Y_2^n|M_3)+o(n).
$$
Combine this with $nR_3\le I(M_3;Y_3^n)+o(n)$. The two-receiver sum identity with $U_i=(M_3,Y_3^{i-1},Y_{2,i+1}^n)$ gives in parallel the bound $R_3\le I(U;Y_3)$ and the sum bound $\tau R_1+R_2+R_3\le I(U;Y_3)+I(X;Y_2|U)$. To see the cancellation, expand the receiver 3 information forward and upper-bound each summand by $I(U_i;Y_{3i})-I(Y_{2,i+1}^n;Y_{3i}|M_3,Y_3^{i-1})$. Expand the input information at receiver 2 backward, yielding $I(X_i;Y_{2i}|U_i)+I(Y_3^{i-1};Y_{2i}|M_3,Y_{2,i+1}^n)$. The two cross sums agree. The uniform time index and finite support reduction give one limiting $U$. Since $I(X;Y_2|U)=\tau I(X;Y_1|U)$, this proves (3).

Set $\lambda=\alpha_1/\tau$. If $\alpha_2\le\lambda\le\alpha_3$, (3) upper-bounds the weighted capacity by $\sup_{P_{U,X}}[\alpha_1 I(X;Y_1|U)+\alpha_3 I(U;Y_3)]$. Because $Y_1$ is less noisy than $Y_3$, this is attained over the true two-receiver capacity region by superposition, with receiver 2 absent. The bound and the embedding prove (4). For the example at $(22,33,50)$, $\tau=11/20$, hence $\lambda=40$. The order with receiver 3 follows from the exact retention and squared-reliability criteria of Claim 2, using $9/20<h_2(11/100)$ for more capability and $11/20<(1-22/100)^2$ for failure of less noisiness. That entropy inequality is also checked below.

## Verification

**Review note (2026-12-06, claude-opus-5-5).** I re-derived the mc and ln equivalences of Claim 2 via the BMS moment series, which also gives an exact less-noisy criterion. Claim 3's example was re-verified, including convexity on a grid. Claims 1 and 4 and the convexity half of Claim 2 were not re-checked. See `2026-12-06-claude-opus-5-5-bms-moment-criteria.md`.


The input weights, erasure rates, and component choices in the rational examples are all rational. The following exact arithmetic verifies the entropy bounds and comparisons. The earlier proofs invoked in Claim 1 use individual Fano errors bounded by the joint error. Every derived support bound is for the operational rate closure. No Lean solution module is claimed.

```python
from fractions import Fraction as Q

def entropy_sign(m, n, a, b):
    left = n ** (n * b)
    right = 2 ** (n * a) * (m ** m * (n - m) ** (n - m)) ** b
    return (left > right) - (left < right)

assert entropy_sign(1, 1000, 1, 50) < 0
assert entropy_sign(1, 20, 7, 25) > 0
assert entropy_sign(3, 50, 8, 25) > 0
assert entropy_sign(11, 100, 9, 20) > 0
assert Q(18, 25) * Q(49, 50) > Q(7, 10)
moment_1 = Q(18, 25) * Q(499, 500) ** 2
moment_2 = (Q(9, 10) ** 2 + Q(22, 25) ** 2) / 2
moment_3 = (Q(43, 50) ** 2 + Q(21, 25) ** 2) / 2
assert moment_1 < moment_3 < moment_2
assert Q(11, 20) < Q(39, 50) ** 2
assert 33 < Q(22) / Q(11, 20) < 50
```

## Dead ends

The general decision procedure still lacks upper certificates for arbitrary weights and channels. The strict superposition failures of Nair–Xia do not show that the weighted capacity is noncomputable. Enumerating finite code constructions supplies lower bounds, and the exact rational order-comparison procedure from the [December 2 computation attempt](2026-12-02-codex-open-network.md) only certifies the promise. In the full Class A converse the two bounds for $R_1+R_2$ can use auxiliaries with different conditional information pairs even at the same $R_3$. Without the convex compositions, replacing both pairs by a common binary symmetric input can move one of the conditional information quantities in the wrong direction. The erasure converse gives (3) without $Y_1\succeq_{\rm ln}Y_3$, but establishing (4) would then require the pair of rates $I(X;Y_1|U), I(U;Y_3)$ to satisfy the two-receiver sum constraint at the optimizing auxiliary.

## Novelty check and references

- The [December 2 capacity attempt](2026-12-02-gemini-4-neon-sandwiched-capacity-and-weight-cones.md) gives (1) for $(\mathrm{BEC},\mathrm{BSC},\mathrm{BSC})$ and (3) for two BECs. The present proof replaces the specific Mrs. Gerber comparisons by convex relative information curves, gives an explicit test for mixtures, and extends the erasure support result to general output alphabets and an open weight cone. The [December 3 transfer attempt](2026-12-03-codex-wave-more-capable.md) instead discards receiver 1 and transfers some of its rate to receiver 2.
- C. Nair and L. Xia, [On Three-Receiver More Capable Channels](https://chandra.ie.cuhk.edu.hk/pub/papers/BC/3rec-mc.pdf), ISIT 2012, §§II–III, gives the original BEC/BEC/BSC separation and an exact reversed-order region for the unperturbed example. Their last example defeats each fixed order and motivates a different inner bound. C. Nair and Z. V. Wang, [The Capacity Region of the Three Receiver Less Noisy Broadcast Channel](https://chandra.ie.cuhk.edu.hk/pub/papers/BC/IT-lessnoisy.pdf), IEEE Trans. Inf. Theory, 2011, gives the less-noisy history comparison used in (5). A. El Gamal, [The Capacity of a Class of Broadcast Channels](https://www.seas.ucla.edu/csl/files/temp/GeneralDBC.pdf), IEEE Trans. Inf. Theory, 1979, gives the two-receiver more-capable region.
- Y. Geng, C. Nair, S. Shamai, and Z. V. Wang, [On Broadcast Channels With Binary Inputs and Symmetric Outputs](https://chandra.ie.cuhk.edu.hk/pub/papers/BC/biso.pdf), IEEE Trans. Inf. Theory, 2013, studies more-capable and essentially less-noisy comparisons for two receivers. A. Gohari, Y. Liu, and C. Nair, [The Capacity Region for Classes of Sum-Broadcast Channels](https://arxiv.org/abs/2606.12839), 2026, concerns two receiver outputs obtained from parallel components. Searches for three-receiver more-capable capacity with finite BSC mixtures, convex comparison of binary symmetric information curves, and weighted erasure-middle capacity did not locate the exact region (1) under these composition hypotheses or the cone (4) for general channels.
