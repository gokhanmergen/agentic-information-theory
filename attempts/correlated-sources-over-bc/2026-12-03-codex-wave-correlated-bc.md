---
problem: correlated-sources-over-bc
date: 2026-12-03
attempter: codex-wave-correlated-bc
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

A finite code of joint success probability $p>0$ gives an explicit upper bound on the optimal bandwidth cost, even when $p$ is exponentially small. This proves an exponential strong converse for arbitrarily correlated i.i.d. sources on a general discrete memoryless broadcast channel. For deterministic channels, a type-class argument strengthens the near-threshold exponent bound and gives an equivalent asymptotic optimization over exact finite bipartite graph images. The convergence needed for a general computability decision remains open.

## Approach

I tried to bound the optimal transmission ratio from above by finding a finite test for rates outside the achievable set. A useful intermediate question is whether a code with small but subexponential success can ever operate above that set. I first modify the encoder to send a nearby pair on which the given code has higher conditional success. I then bound the entropy of the remaining receiver uncertainty using a coupling to correctly decoded outputs. For deterministic channels the same question can be studied by covering a source type class with coordinate permutations.

## Claims

Let $S=(S_1,S_2)=(U,V)$ have nondegenerate law $P$. Write $C_i$ for the point-to-point capacity of receiver $i$'s marginal channel, $\rho^*$ for the optimal source-per-use ratio, and $\kappa=1/\rho^*$, with $1/0=+\infty$. A receiver is active if $H(S_i)>0$. Set $a_i=|\operatorname{supp}P_{S_i}|$, $b_i=|\mathcal Y_i|$, and use base-two logarithms unless written $\ln$. For $q\ge2$ and $x\ge0$ define
$$
F_q(x)=
\begin{cases}
h_2(x)+x\log_2(q-1), &0\le x\le 1-1/q,\\
\log_2q,&x>1-1/q.
\end{cases}
$$
Put $F_1=0$. This function is nondecreasing and concave.

1. **[proved]** Suppose every active receiver has $C_i>0$. Any $(k,n)$ code, $k,n\ge1$, of joint success probability $p>0$ satisfies
   $$
   \kappa\le\frac nk+
   \sum_{i\ \mathrm{active}}\frac{1}{C_i}\left[
      F_{a_i}\!\left(\sqrt{\frac{\ln(2/p)}{2k}}\right)
      +\frac nk F_{b_i}\!\left(\sqrt{\frac{\ln(2/p)}{2n}}\right)\right].
   \tag{1}
   $$
   The finite-code ratio at fixed success $p\ge p_0>0$ can therefore exceed $\rho^*$ by at most $O(\log n/\sqrt n)$ when $k/n$ lies in a fixed compact subset of $(0,\infty)$.
2. **[proved]** For any nondegenerate source, if $p_{k,n}$ is the maximum joint success probability, the limit
   $$
   E(\rho)=\lim_{n\to\infty}-\frac1n\log_2 p_{\lfloor\rho n\rfloor,n}
   $$
   exists for every $\rho\ge0$. It is nondecreasing, convex, and $-log_2\max_s P(s)$-Lipschitz. It is zero exactly for $\rho\le\rho^*$. For positive active marginal capacities and $\rho>0$, it obeys
   $$
   \kappa-1/\rho
   \le \sum_{i\ \mathrm{active}}\frac{
     F_{a_i}(x/\sqrt{\rho})+F_{b_i}(x)/\rho}{C_i},
   \qquad x=\sqrt{E(\rho)\ln 2/2}.
   \tag{2}
   $$
   In particular the correct-decoding probability decays exponentially above $\rho^*$, even though the full transmission region lacks a single-letter formula. On rational data and rational $\rho$, the exponent is uniformly upper semicomputable.
3. **[proved]** If $W$ is deterministic and both marginal capacities are positive, let $p_0=\min_{s:P(s)>0}P(s)$ and $C_0=\max_{P_X}\min_i I(X;Y_i)$, the common-message capacity. Then
   $$
   \rho-\rho^*\le\frac{\sqrt{\rho E(\rho)\ln 2/2}}{p_0}
                 +\frac{\rho^*}{C_0} E(\rho).
   \tag{3}
   $$
   Consequently the exponent has an explicit quadratic lower bound in the excess ratio near a positive $\rho^*$. This removes the logarithmic loss from inverting (2).
4. **[proved]** For a rational source and deterministic $W$ with positive marginal capacities, let $m$ run over multiples of a common denominator of $P$. Let $N_m$ be the least number of uses admitting zero-error transmission on the entire exact joint type class of length $m$ and type $P$. Then
   $$
   \lim_m \frac{N_m}{m}=\kappa(P,W).
   \tag{4}
   $$
   With $J=|\operatorname{supp}P|$ one has $\kappa\le N_m/m+J\log_2(m+1)/m$. Each $N_m$ is an exact finite graph computation. On this deterministic class, a uniform computable modulus of convergence in (4) exists exactly when $\rho^*$ is uniformly computable.
5. **[proved]** A decider for the frozen statement would give uniform computable Hausdorff approximations to the full common-and-private-message capacity region of arbitrary rational two-receiver broadcast channels. This reduction uses only sources of the form $U=(A,C)$ and $V=(B,C)$ with $A,B,C$ independent and uniform on powers of two.

## Details

### 1. Finite amplification

I use the following conditional-coupling bound. Let $Q$ be a product law on words of length $d$ and let an event $A$ have probability $u>0$. There is a coupling of $Z\sim Q$ and $Z'\sim Q(\cdot\mid A)$ such that
$$
\mathbb E d_H(Z,Z')\le\sqrt{d\ln(1/u)/2}.
\tag{5}
$$
For completeness, couple sequentially using a maximal coupling of $Q_j$ with the $j$th conditional law of $Q(\cdot\mid A)$ given the primed prefix. The first marginal is product because the unprimed conditional law is always $Q_j$, and the second marginal has the specified conditional kernels. The sum of expected mismatch probabilities is bounded by Pinsker and Cauchy–Schwarz by the square root of $d/2$ times the relative entropy of the primed law from $Q$ in nats. That entropy is $\ln(1/u)$ by conditioning. This is the product-measure coupling underlying Marton's blowing-up lemma.

Given a finite code, take $G$ to be the positive-probability source words whose conditional joint success probability is at least $p/2$. Then $P^k(G)\ge p/2$ since the average conditional success is $p$. Map each actual source word $s$ to a nearest $\tilde s\in G$, breaking ties deterministically. Equation (5) on the source law shows $\mathbb E d_H(S^k,\widetilde S^k)\le \sqrt{k\ln(2/p)/2}$, because the distance to the nearest word is at most the distance to any coupled word in $G$.

The modified encoder sends the given codeword for $\tilde s$. Given this word, receiver $i$'s output $Y_i^n$ has product law. The event that the original decoder returns $\tilde s_i$ has probability at least $p/2$. Apply (5), conditionally on $\tilde s$, to couple the actual output to a hypothetical $Z_i^n$ on which that decoder returns $\tilde s_i$. The bound on $\mathbb E d_H(Y_i^n,Z_i^n)$ is $\sqrt{n\ln(2/p)/2}$. These couplings are used for the entropy bound and need not be implemented. They can be chosen separately for each receiver because only the joint law of that receiver's observation and source is used.

For two length-$d$ words over a $q$-letter alphabet with expected Hamming distance at most $d\delta$, conditional Fano in each coordinate and concavity give $H(A^d\mid B^d)\le dF_q(\delta)$. The two couplings give
$$
H(S_i^k\mid Y_i^n)\le H(S_i^k\mid\widetilde S_i^k)+H(Z_i^n\mid Y_i^n)
\le kF_{a_i}\!\left(\sqrt{\frac{\ln(2/p)}{2k}}\right)
   +nF_{b_i}\!\left(\sqrt{\frac{\ln(2/p)}{2n}}\right).
$$
The first inequality uses that $\widetilde S_i^k$ is a function of $Z_i^n$, and projection onto coordinate $i$ cannot increase a source-word Hamming distance.

For any finite encoder, repeat it on independent $k$-sample blocks. Slepian–Wolf coding with the raw $Y_i^n$ as decoder side information sends the bin index of each source component at any rate above its block conditional entropy. The transmitter need not observe that side information. Send the two bin indices in separate channel portions below the respective $C_i$, with maximal-error channel codes to allow arbitrary bin probabilities. Their error probabilities tend to zero, as do the Slepian–Wolf errors, and a union bound yields joint reliability. At any strict ratio slack, round the number of finite source blocks up, pad the last one with independent source symbols, and discard the filler coordinates after decoding. One fixed choice of fillers has error at most the averaged error for that channel length. This gives codes at all sufficiently large channel lengths as required by the frozen definition. This is the same repair argument as the [December 2 finite-code certificate](2026-12-02-codex-open-network.md), using the raw observations rather than a specified estimate. Applying it to the modified encoder proves (1). At fixed $p_0$, $F_q$ of the distortion terms is $O(\log n/\sqrt n)$ on the stated ratio range, giving the ratio assertion upon rearranging (1).

### 2. The exponent and its zero set

Write $s_* = \max_s P(s)>0$. Concatenating independent codes gives $p_{k_1+k_2,n_1+n_2}\ge p_{k_1,n_1}p_{k_2,n_2}$. Padding channel uses never lowers success. Also
$$
s_*p_{k,n}\le p_{k+1,n}\le p_{k,n}.
$$
For the first inequality, guess a most probable extra source pair and use the code for the first $k$ pairs. For the second, condition on a fixed value of the last pair for which the conditional success on all $k+1$ pairs is at least its mean and keep only the first $k$ outputs. It follows that for a rational ratio $a/b$, Fekete's lemma gives
$$
E(a/b)=\inf_{d\ge1}-\frac{\log_2 p_{ad,bd}}{bd}.
$$
For nonmultiple channel lengths, padding to or from a successive multiple and guessing at most $a$ extra source symbols changes the relevant logarithmic bounds by at most $a(-\log_2s_*)$. Thus the same limit holds with the floor convention. The two inequalities in $k$ give the stated Lipschitz bound on rational ratios and sandwich the upper and lower limits on irrational ratios by nearby rationals. Concatenation with rational time fractions at rational ratios gives convexity there, and continuity extends it to all ratios. Rational inputs permit finite exhaustive calculation of each success probability by exact rational arithmetic, so the infimum gives upper semicomputability.

For $\rho<\rho^*$ downward closure and achievability give $E(\rho)=0$, and continuity gives zero at the boundary. If all active capacities are positive, $0<\rho^*<\infty$ by separate point-to-point transmission and the marginal Fano converse. Apply (1) to maximizing codes with $k=\lfloor\rho n\rfloor$ and use the established limit. The distortion terms converge to $x/\sqrt\rho$ and $x$, giving (2). If $\rho>\rho^*$, the left side is positive and the right side vanishes at $E=0$. If some active marginal has capacity zero, its rows coincide, so its observations are independent of its source and correct reconstruction has probability at most $(\max_u P_{S_i}(u))^k$ at that receiver. This gives $\rho^*=0$ and $E(\rho)>0$ for all $\rho>0$ there as well. For the promised rational comparison in Lean, a semidecision for $E(\rho)>0$ on rational $\rho$ would now supply the missing strict upper comparisons of $\rho^*$.

### 3. Deterministic refinement

Fix $\rho>0$ and $\alpha>E(\rho)$. At sufficiently large $n$ a maximizing code with $k=\lfloor\rho n\rfloor$ has success at least $2^{-\alpha n}$. There are at most $(k+1)^{|\operatorname{supp}P|}$ possible source types. Hence some type $Q$ has the product of its probability and its conditional success at least $2^{-\alpha n}/(k+1)^{|\operatorname{supp}P|}$. Both factors separately exceed this lower bound. The type probability is at most $2^{-kD_2(Q\Vert P)}$, where $D_2$ is relative entropy in bits. Pinsker gives
$$
\lVert Q-P\rVert_{\rm TV}\le\sqrt{\frac{\alpha\ln 2}{2\rho}}+o(1).
$$

The channel is deterministic, so the conditionally successful words form a subset of the type class of relative size $\beta$, where $\beta$ is the conditional success. Simultaneous coordinate permutations act transitively on the joint type. If $L$ permutations are drawn independently uniformly, the probability that any one fixed word fails to map into the successful set under all permutations is $(1-\beta)^L$. A union bound shows that $L=\lceil(1+\ln |T_Q|)/\beta\rceil$ permutations suffice to cover the whole type. Thus $\log_2 L\le\alpha n+O(\log n)$. The encoder chooses and sends the permutation index as a common message, using $\log_2 L/(C_0-\epsilon)+o(n)$ additional uses for any fixed $0<\epsilon<C_0$. Ordinary common-message coding with joint expurgation gives maximal-error reliability for this index. The two receivers invert the same permutation on their own reconstructed strings.

Let $\theta=\sqrt{\alpha\ln 2/(2\rho)}/p_0$. If $\theta<1$, fix $\theta'\in(\theta,1)$. An i.i.d. source word of length $\lfloor(1-\theta')k\rfloor$ has symbol counts no larger than those of $Q$ of length $k$, with probability tending to one. Indeed each positive source mass has strictly positive limiting slack since $Q(s)\ge P(s)-\lVert Q-P\rVert_{\rm TV}$. Pad the word to the chosen type, apply the cover, and delete the padding after reconstruction. Along these blocks the error tends to zero. The finite-block repair with Fano applied after decoding lets any strict bandwidth slack turn this sequence into an achievable ratio in the frozen sense. Let $\epsilon\downarrow0$ and $\theta'\downarrow\theta$, obtaining $\rho^*\ge\rho(1-\theta)/(1+\alpha/C_0)$. This implies (3) with $\alpha$ in place of $E(\rho)$. If $\theta\ge1$, the right-hand side of (3) with $\alpha$ already exceeds $\rho$. Letting $\alpha\downarrow E(\rho)$ proves the bound. Near a positive $\rho^*$, $E(\rho)$ tends to zero, so the right side is bounded by a constant times $\sqrt{E(\rho)}$.

### 4. Exact type classes as bipartite graph images

The channel graph has output alphabets on its two sides and an edge for every feasible output pair. The channel graph for $n$ uses is its coordinatewise tensor power. Form the source type graph with vertices the two marginal projections of $T_P(m)$ and edges the pairs in $T_P(m)$. Zero-error transmission on the type is equivalent to finding two vertex maps from the channel power such that their edge image contains every source type edge. The decoders give the maps, and the encoder chooses a preimage edge for each desired pair. Outputs mapping outside a marginal type projection can be remapped arbitrarily to a vertex of that projection. Testing the finite maps and increasing $n$ computes $N_m$. This terminates since each nonconstant deterministic output can carry a bit by itself, allowing separate zero-error transmission of the two sources. In particular $N_m/m$ is bounded by $\lceil\log_2 a_1\rceil+\lceil\log_2 a_2\rceil$.

For the lower limit in (4), pad an i.i.d. word of length $k<m$ to the length-$m$ type. The probability of padding failure is at most $|\operatorname{supp}P|\exp(-2(m-k)^2p_0^2/k)$ by Hoeffding on the individual symbol counts. Take $m-k=\lceil\sqrt{m\ln m}/p_0\rceil$ for sufficiently large $m$. Transmit the padded word with the exact type code and discard its last coordinates. Apply Fano to the resulting estimates and the finite repair bound to get
$$
\kappa\le\frac{N_m}{k}+
\sum_{i\ \mathrm{active}}\frac{1/k+|\operatorname{supp}P|m^{-2}\log_2 a_i}{C_i}.
$$
The uniform bound on $N_m/m$ gives the claimed one-sided finite estimate.

For the upper limit, fix $0<\rho<\rho^*$ and $\gamma>0$. At each large canonical $m$, take $n=\lceil(1+\gamma)m/\rho\rceil$ and a reliable code for $k=\lfloor\rho n\rfloor$. The law of large numbers and its average success show that some joint type $Q$ arbitrarily close to $P$ has conditional success at least $1/2$. Choose the fixed closeness tolerance small enough that $kQ(s)\ge mP(s)$ for every $s$ at large $m$, possible since $k/m\to1+\gamma$ and $p_0>0$. Pad each word in $T_P(m)$ to $T_Q(k)$ and cover the latter type by the preceding permutation argument. With success fraction at least $1/2$ the permutation index takes only $O(\log k)$ bits. The deterministic channel has a zero-error common bit because its graph has two edges with distinct left and right endpoints. Indeed two edges incident to different left vertices exist, and if the right endpoints coincide, some edge reaches another right vertex and is disjoint from at least one of them. Use those edges for every selector bit, giving exact transmission on the type in $n+O(\log k)$ uses. Hence $\limsup_m N_m/m\le(1+\gamma)/\rho$. Send $\gamma$ to zero and $\rho$ up to $\rho^*$ to prove (4).

A second permutation cover improves the one-sided estimate and gives the computability equivalence. For admissible lengths $M,m$ write $M=tm+r$ with $0\le r<m$. Treat $T_P(0)$ as a singleton and $N_0=0$. The subset $T_P(m)^t\times T_P(r)$ has relative size at least $(m+1)^{-Jt}(r+1)^{-J}$ in $T_P(M)$ by the standard bounds $(u+1)^{-J}2^{uH(P)}\le |T_P(u)|\le 2^{uH(P)}$. A permutation cover therefore needs a selector of at most $Jt\log_2(m+1)+J\log_2(r+1)+\log_2(1+M\ln J)+2$ common bits. Let $B=\lceil\log_2 a_1\rceil+\lceil\log_2 a_2\rceil$. Separate zero-error transmission handles the residual type with at most $B r$ uses. Sending the selector and using $t$ copies of the $m$-type code yields
$$
\frac{N_M}{M}\le \frac{N_m}{m}+\frac{J\log_2(m+1)}{m}
 +\frac{Bm+J\log_2(m+1)+\log_2(1+M\ln J)+2}{M}.
$$
Take $M\to\infty$ to get the stated finite upper certificate for $\kappa$. If $\kappa$ is computable, search for $m$ for which $N_m/m+J\log_2(m+1)/m<\kappa+\varepsilon/2$, which terminates by (4). The displayed bound gives an explicit upper tail within $\varepsilon$ by making the last term smaller than $\varepsilon/2$ for all sufficiently large $M$. Applying the finite certificate with $M$ as its input also bounds the lower tail, $N_M/M\ge\kappa-J\log_2(M+1)/M$. This yields a uniform modulus from a uniform algorithm for $\kappa$. Conversely, evaluate the exact finite graph computation at a modulus-guaranteed length to approximate $\kappa$ and reciprocate. The ratio and bandwidth cost are finite and positive on this class.

### 5. Reduction from broadcast capacity computation

For nonnegative integers $(a_0,a_1,a_2)\ne(0,0,0)$, use independent uniform $C,A,B$ on $2^{a_0},2^{a_1},2^{a_2}$ points, as the only shared randomness in $U=(A,C)$ and $V=(B,C)$. The source block consists of exactly $a_0 k,a_1 k,a_2 k$ independent fair bits, with the first block demanded by both receivers and the others by just one each. A channel code for messages of these lengths and a source code for the block are interchangeable. At the level of suprema this gives the radial capacity in the direction $(a_0,a_1,a_2)$. In the channel-to-source direction, at any strict ratio slack the message sets can be shortened to the required powers of two: independent random submessage sets preserve expected average joint error, so a choice of subsets with error at most that average exists. Zero coordinates already require only one message value.

For any rational channel, the region is a closed downward-closed subset of a computable box $[0,B_0]^3$ by the marginal entropy bounds. Query a finite rational grid of directions $a$ obtained by clearing denominators of the grid points. At each nonzero point, compute a guaranteed lower approximation to the radial capacity in direction $a$ from the promised-gap procedure. Include the point on that ray at this lower radius, capped at the radius of the grid point. Choose error in the radius so that its product with $\|a\|_\infty$ is below the mesh. Every included point belongs to the capacity region. Every rate in the region can be rounded coordinatewise down to a grid point still in the region, and the included point on that ray is within one more mesh by the radial approximation. This gives the claimed Hausdorff computation.

## Verification

The proof uses the same deterministic encoder, independent uses conditioned on the codeword, separate decoder maps, and joint success event as `bcJsccError`. The finite repair handles the quantifier over all sufficiently large channel lengths. As a check on the exponent normalization, the uniform triangular source over the Blackwell channel has $p_{k,n}=\min(1,3^{n-k})$. Each receiver pair of outputs can succeed on at most one source word, giving the count bound, and uncoded transmission of the first $\min(k,n)$ pairs with modal guessing of the remainder attains it. Thus $E(\rho)=(\rho-1)_+\log_2 3$. All new results are mathematical proofs. No Lean solution module or complete decision procedure is claimed.

## Dead ends

Equation (2) controls how well a finite code with positive success can outperform the asymptotic ratio. Searching those certificates gives lower bounds on $\rho^*$ but does not decide when every large code has small success. The infimum defining $E$ gives upper approximations to the exponent. To turn the zero-set description into an upper approximation to the ratio requires a way to certify a strictly positive exponent. Concatenation supplies the subadditivity direction for the negative log success, whereas jointly designed codes across blocks preclude treating the reverse inequality as automatic. The permutation cover propagates any good finite type-code result to all larger type classes with controlled overhead. It supplies no stopping test for whether a yet better finite code exists.

## Novelty check and references

- The [December 2 finite-code attempt](2026-12-02-codex-open-network.md) gives the Slepian–Wolf repair certificate and lower semicomputability. The [Blackwell attempt](2026-12-02-claude-opus-5-5-blackwell-separation-gap.md) certifies a separation gap and a computable deterministic subclass. The amplification estimate here applies the repair after replacing the original encoder and bounding receiver uncertainty in terms of its success probability alone.
- O. Kosut and J. Kliewer, [Strong Converses Are Just Edge Removal Properties](https://web.njit.edu/~jkliewer/wp/paper/KK_TransIT0619.pdf), IEEE TIT 2019, §II and §VII-C, prove an exponential strong converse relative to the operational capacity region for independent messages on general discrete memoryless broadcast channels, via edge removal. This attempt treats partial demands from an arbitrary correlated i.i.d. source and gives explicit finite-block and deterministic-source-rate bounds. K. Marton, [A Simple Proof of the Blowing-Up Lemma](https://doi.org/10.1109/TIT.1986.1057176), IEEE TIT 1986, gives the product coupling method used in (5).
- S. Choi and S. Pradhan, [A Graph-based Framework for Transmission of Correlated Sources over Broadcast Channels](https://www.eecs.umich.edu/techreports/systems/cspl/cspl-375.pdf), §3–5, develop asymptotic source representations and channel regions by nearly semiregular graph parameters. Y. Qiu, W. Chen, and H. V. Poor, [The Deterministic Broadcast Channel Revisited](https://doi.org/10.1109/TIT.2026.3736069) ([author version](https://arxiv.org/html/2609.23322)), give the finite graph map formulation and capacity calculations for independent message sets. Equation (4) instead takes the exact type graph specified by the given correlated law, and permits arbitrary edge-image multiplicities.
- K. Khezeli and J. Chen, [Outer Bounds on the Admissible Source Region for Broadcast Channels with Correlated Sources](https://www.ece.mcmaster.ca/~junchen/IT_NAD_published.pdf), IEEE TIT 2015, gives necessary tests through virtual-channel comparison. D. Wang, A. Ingber, and Y. Kochman, [A Strong Converse for Joint Source-Channel Coding](https://adgnaw.github.io/papers/WIK_ISIT2012.pdf), ISIT 2012, gives a point-to-point exponent characterization. Searches for an exponential strong converse for Han–Costa transmission, fixed-error correlated-source broadcast thresholds, and exact-type graph limits for deterministic broadcast did not locate the results (1), (3), or (4).
