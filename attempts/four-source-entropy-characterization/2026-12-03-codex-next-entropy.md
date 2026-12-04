---
problem: four-source-entropy-characterization
date: 2026-12-03
attempter: codex-next-entropy
model: gpt-6
type: partial-result
status: unverified
---

## Summary

A common history chosen through one intermediate channel single-letterizes signed directions separated by the less-noisy order. For deterministic observations of subsets of three independent source components, the whole region is an explicit projection of the three-variable Shannon cone with singleton caps. The latter characterization allows overlapping observations and arbitrary finite component distributions.

## Approach

I first tried to use one auxiliary for every summand in the general signed converse. The obstacle is that each mutual information expands using a different history. The less-noisy history comparison gives one-sided bounds in the needed directions when a single channel sits between the two signs. I then examined deterministic observations, where the joint conditional entropy function of independent source components supplies a different outer bound. In the three-component case each generating ray has an explicit deterministic encoder on fair bits.

Write $Y_0=X$, so its channel is the identity. All entropies are in bits. Both the original and the frozen question require control of general mixed-sign directions.

## Claims

1. **[proved]** For a weight vector $w$ write $a_j=-w_j$. Suppose a finite channel $X\to Z$ is less noisy than every $X\to Y_j$ with $a_j>0$ and is below every $X\to Y_j$ with $a_j<0$ in the less-noisy order. Then
   $$
   s_P(w)=\sum_{j=0}^3 w_jH(Y_j)
   +\max_{U-X-(Y_1,Y_2,Y_3)}\sum_{j=0}^3 a_j I(U;Y_j).
   $$
   It suffices to use $|\mathcal U|\le |\operatorname{supp}P_X|+1$. For rational data and a supplied rational intermediate channel, the hypothesis is decidable and the value is uniformly computable to any precision.
2. **[proved]** Let $X=(A_1,A_2,A_3)$ with independent finite components, and let $Y_j=A_{S_j}$ for three arbitrary, possibly overlapping subsets $S_j\subseteq[3]$. Then
   $$
   \mathcal E(P)=\big\{(g([3]),g(S_1),g(S_2),g(S_3)):
      g\in\Gamma_3,\ g(\{i\})\le H(A_i)\text{ for }i=1,2,3\big\}.
   $$
   Here $\Gamma_3$ is the normalized, monotone, submodular cone. The characterization also allows each $Y_j$ to append an independent private variable, by adding its entropy to the corresponding coordinate. In particular all signed supports of rational instances of this class are uniformly computable by an explicit linear program.

## Details

### 1. One intermediate channel

The less-noisy order $B\succeq_{\rm ln} A$ of channels from $X$ means $I(V;B)\ge I(V;A)$ for every joint law of $V,X$ passed through the two channels. Couple $Z$ to the given source using its channel $P_{Z|X}$ and otherwise independent randomness, then repeat this extension independently across time. The four-source region only uses the original $(X,Y_j)$ marginals.

For any deterministic $F=f(X^n)$, fix $j$ and time $i$. If $Z\succeq_{\rm ln}Y_j$, replace $Y_{j,k}$ by $Z_k$ in the past, for $k<i$. For one replacement, condition on $F$ and the unchanged history coordinates. Under each conditioning event, the variable $Y_{j,i}$ and the two possible outputs at time $k$ are conditionally independent given $X_k$, because the randomness used at time $k$ comes from a separate memoryless channel and neither history term conditions on it. The less-noisy property then compares the two conditional mutual informations with $Y_{j,i}$, with the common unchanged history omitted by the chain rule. This proves
$$
I(Y_{j,i};Z^{i-1}\mid F)\ge I(Y_{j,i};Y_j^{i-1}\mid F).
$$
When $Y_j\succeq_{\rm ln}Z$ the inequality reverses by the same argument. This also covers $Y_0=X$ because its channel is deterministic. This is the history-exchange argument of Nair and Wang, Lemma 1, applied with target $Y_{j,i}$.

Since each $Y_j$ is i.i.d., $I(F;Y_j^n)=\sum_i I(F,Y_j^{i-1};Y_{j,i})$. The sign hypotheses give
$$
\sum_j a_j I(F;Y_j^n)\le\sum_i\sum_j a_j I(F,Z^{i-1};Y_{j,i}).
$$
For each $i$, $U_i=(F,Z^{i-1})$ is a one-letter stochastic auxiliary on $X_i$ with the original source input marginal. The independence of the current channel randomness given $X_i$ proves the auxiliary's Markov relation. The right side is at most $n$ times the claimed maximum. The other direction follows from the deterministic covering argument in [the refinement attempt](2026-12-03-codex-attack-four-source.md), Claim 1, which preserves every conditional entropy of a stochastic auxiliary in the closure.

For the cardinality bound, view $(P_{X|U=u},u)$ as a mixture of input distributions $p$. Its objective differs from a fixed constant by the average of the continuous scalar $-\sum_j a_j H(pW_j)$, with $W_j=P_{Y_j|X}$. The graph of this function lives in dimension $|\operatorname{supp}P_X|$, using the affine simplex dimension and one objective coordinate. Its convex hull is compact. Carathéodory's theorem gives the stated alphabet bound at a maximum. With fixed input marginal the maximization over the entries of $P_{U|X}$ is compact and has a computable entropy continuity modulus. Finite rational grids thus approximate the maximum to certified precision.

For a rational less-noisy check, the order $B\succeq_{\rm ln} A$ is equivalent to concavity of $p\mapsto H(pW_B)-H(pW_A)$. Indeed the Jensen difference is exactly $I(V;B)-I(V;A)$. Remove identically zero output columns. On the relative interior of the input simplex, concavity means that for all tangent vectors $v$ of coordinate sum zero,
$$
\sum_y \frac{(v W_B)_y^2}{(p W_B)_y}
-
\sum_z \frac{(v W_A)_z^2}{(p W_A)_z}\ge0.
$$
This follows by differentiating the entropy twice and cancelling $1/\ln2$. Every denominator is positive. Clearing them gives a universal polynomial sentence over the reals with rational coefficients, decidable by real quantifier elimination. Concavity on the boundary follows by continuity. Thus, in particular, when the intermediate channel is one of the observed rational marginals, the formula and its hypothesis both have effective procedures. The existence of an unprovided channel of unspecified alphabet size is a separate question.

### 2. Overlapping deterministic observations

For an arbitrary encoder $F=f(X^n)$ let $g(S)=H(A_S^n\mid F)/n$. It is in $\Gamma_3$ by conditioning, and $g(\{i\})\le H(A_i)$. The capped cone is compact, by subadditivity and the singleton caps. This proves the outer inclusion including limits.

For the reverse inclusion, write any $g\in\Gamma_3$ as a nonnegative linear combination of the seven common-bit functions $r_T(S)={\bf 1}_{S\cap T\ne\varnothing}$ for nonempty $T\subseteq[3]$, and $r_*(S)=\min(2,|S|)$. To see the decomposition, use the seven information-diagram coefficients for the three private atoms, the three pair-only atoms, and the triple atom. The private atoms are $H(A_i\mid A_{[3]\setminus\{i\}})$ as a linear functional of $g$, and the pair-only atoms are $I(A_i;A_j\mid A_k)$. They are nonnegative. If the triple atom is nonnegative all seven coefficients already give a decomposition. If it is $-b<0$, subtract $b$ times $r_*$, whose private, pair-only and triple atoms are respectively $0,+1,-1$. The remaining pair atoms are nonnegative because each original pair atom plus the triple atom is the unconditioned mutual information, also nonnegative. The remaining triple atom is zero.

First suppose that the source component bit strings are independent and uniform. For each unit of the ray $r_T$ allocate one bit to every component in $T$, and reveal the XOR of each of those bits with the bit in a fixed component of $T$. Given this message, the bits in $T$ are uniform on an affine translate of a one-dimensional diagonal, giving exactly $r_T$. For $r_*$ allocate one bit to each component and reveal their XOR. The resulting uncertainty is the dimension-two parity plane with entropy function $r_*$. Reveal all unused bits. Distinct allocations use independent coordinates, and the message is a tuple of separate block functions of disjoint coordinates. Their conditional entropy vectors add. Each ray consumes exactly the number of component bits indicated by its singleton ranks.

For arbitrary finite $A_i$, fix a sufficiently small $\delta>0$. Each positive-entropy component has a deterministic function $B_i=B_i(A_i^n)$ into $2^{k_i}$ values, $k_i=\lfloor n(H(A_i)-2\delta)\rfloor$, whose law is asymptotically uniform in total variation. Restrict first to source words of probability at most $2^{-n(H(A_i)-\delta)}$ and assign them greedily to a least-loaded bin. The heaviest and lightest loads differ by at most that maximum atom size. The discarded mass tends to zero by the law of large numbers for the surprisal. Assign it arbitrarily and use $2^{k_i}2^{-n(H(A_i)-\delta)}\to0$. For zero entropy take $k_i=0$. In particular $H(A_i^n\mid B_i)=nH(A_i)-H(B_i)\le2n\delta+o(n)$ by entropy continuity. The $B_i$ are still independent.

Fix $0<\rho<1$. Multiply the nonnegative coefficients of a target $g$ by $n(1-\rho)$ and round down. Choose $\delta$ small enough that $2\delta<\rho H(A_i)$ for every positive-entropy component. Then the resulting integer singleton consumption is at most $k_i$ for all large $n$. Apply the uniform-bit construction to the bits of $B_i$ and take $F$ to be its message. Replacing the law of $(B_1,B_2,B_3)$ by a uniform product changes each $H(B_S\mid F)$ by $o(n)$. For example, use the entropy continuity bound separately on $(B_S,F)$ and $F$: the total variation tends to zero and the logarithms of both alphabet sizes are $O(n)$. Finally
$$
H(B_S\mid F)\le H(A_S^n\mid F)
\le H(B_S\mid F)+\sum_{i\in S}H(A_i^n\mid B_i),
$$
because $B_S$ is deterministic given $A_S^n$. The uniform-bit conditional entropies divided by $n$ converge to $(1-\rho)g(S)$ before the residual error of at most $2|S|\delta$. Now send $\rho,\delta$ to zero with the slack condition and use closure. Independent noise appended to $Y_j$ contributes its unconditional additive entropy at each blocklength.

An explicit computational formulation uses the eight nonnegative ray coefficients as decision variables. Maximizing the proposed signed objective with the three singleton caps is a linear program with an integer objective up to the weights, an integer constraint matrix and computable real right-hand sides $H(A_i)$. Approximating the caps above and below by rationals brackets the value to arbitrary precision: for every fitted cap vector, a decrease of $\epsilon$ in one cap can be met by deleting at most $\epsilon$ total ray weight incident to that coordinate, reducing that cap's consumption by the required amount and never increasing another's. The objective error is bounded by $2\|w\|_1$ times the total deleted weight.

## Verification

The converse in Claim 1 conditions only on other-time histories and uses the locally correct direction for $a_j=-w_j$. Claim 2 preserves the source marginals approximately when building the encoders and accounts for the unextracted input entropy. Empty subsets and deterministic components require no slots. The result gives a finite-dimensional computation under the stated hypotheses. The general frozen statement remains open.

## Dead ends

Replacing a weighted list of observation channels by a one-letter random choice of receiver does not directly extend the converse. An i.i.d. channel extension chooses a new receiver at every time, whereas the weighted block objective chooses one receiver for the entire history. The corresponding mutual informations cannot in general be identified. For deterministic observations beyond three independent components the proposed general outer bound uses a higher-dimensional entropy cone. The eight-ray argument no longer supplies inner encoders there.

## Novelty check and references

I searched “four source entropy characterization less noisy mixed signs,” “images of a set independent components deterministic observations entropy polytope,” and “Körner Marton overlapping source components Shannon cone.” Nair and Wang use the history comparison to prove broadcast rate bounds. Here it gives an exact common-auxiliary formula for a signed entropy support objective, with a separate deterministic-source class covered in all directions. The three-variable cone and its bit generators are standard. The new application is their simultaneous realization with prescribed independent source marginals and overlapping deterministic observations. The earlier attempts cover a different full-region class and give the covering ingredient used here.

- [Uniform erasure polytope](2026-12-02-codex-open-entropy.md) and [stochastic auxiliary realization and source refinement](2026-12-03-codex-attack-four-source.md).
- C. Nair and Z. V. Wang, “The Capacity Region of a Class of Broadcast Channels With a Sequence of Less Noisy Receivers,” *IEEE Trans. Inf. Theory*, 2011, Lemma 1. [Published author copy](https://chandra.ie.cuhk.edu.hk/pub/papers/BC/IT-lessnoisy.pdf)
- A. Makur and Y. Polyanskiy, “Comparison of Channels: Criteria for Domination by a Symmetric Channel,” *IEEE Trans. Inf. Theory*, 2018, Theorem 1. [Author copy](https://people.lids.mit.edu/yp/homepage/data/symch_dom.pdf)
- A. Beimel, A. Ben-Efraim, C. Padró and I. Tyomkin, “Secret Sharing, Rank Inequalities, and Information Inequalities,” *IEEE Trans. Inf. Theory*, 2014, §2. [Author copy](https://web.mat.upc.edu/carles.padro/papers/ssriii.pdf)
- Z. Zhang and R. W. Yeung, “On Characterization of Entropy Function via Information Inequalities,” *IEEE Trans. Inf. Theory*, 1998. [Published version](https://doi.org/10.1109/18.681320)
