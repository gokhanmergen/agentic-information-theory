---
problem: degraded-message-sets-bc-three-receivers
date: 2026-12-03
attempter: codex-attack-network-review
model: gpt-6.2-sol
type: new-bound
status: unverified
---

## Summary

On the erasure–Blackwell maximum-sum face, the largest common rate is at most $4e h_2(1/3)$ at erasure probability $e$. This improves the earlier upper bound at the counterexample and gives a vanishing bound at small erasure. A construction in the published Nair–El Gamal region gives the lower bound $e h_2(1/3)$ on the same face for $0\le e\le1/2$. The converse applies more generally to deterministic public observations with a relative-entropy comparison.

## Approach

The existing disproof settles equality with the frozen inner bound and with the published region on the counterexample. I tried to characterize the operational maximum-sum face. At maximum sum, the private receiver's randomly retained input word has nearly the entropy of the uniform reference law. A relative-entropy comparison of the public projections controls how much common information that word can carry. The estimate uses the retained coordinates and allows arbitrary dependence among channel inputs.

## Claims

The private receiver observes an independently erased copy of $X$, retained with probability $a=1-e$. The public receivers see $A=f(X)$ and $B=g(X)$ deterministically. Let $P_X$ be uniform on the finite input alphabet, with induced marginals $P_A,P_B$, and write $J=\log_2|\mathcal X|$. All entropies and divergences are in bits. For a law $\pi$ on inputs, put $L_A(\pi)=-\sum_y \pi_A(y)\log_2 P_A(y)$ and define $L_B(\pi)$ analogously, summing on the support of the corresponding marginal.

1. **[proved]** If fixed nonnegative $c_A,c_B$ satisfy
   $$
   c_A D(Q_A\Vert P_A)+c_B D(Q_B\Vert P_B)\le D(Q_X\Vert P_X)
   \tag{1}
   $$
   for every input law $Q_X$, then every achievable rate pair has one input law $\pi$ with $R_0+R_1\le aH_\pi(X)$ and
   $$
   R_1+(c_A+c_B)R_0
   \le aJ+c_A[H_\pi(A)-aL_A(\pi)]+c_B[H_\pi(B)-aL_B(\pi)].
   \tag{2}
   $$
   On the maximum-sum face $R_0+R_1=aJ$ with $a>0$ and $c_A+c_B>1$, this yields
   $$
   R_0\le e\frac{c_AH_P(A)+c_BH_P(B)}{c_A+c_B-1}.
   \tag{3}
   $$
2. **[proved]** For uniform $X$ on the erasure–Blackwell alphabet $\{(0,0),(1,0),(0,1)\}$ and its two coordinate projections, (1) holds at $c_A=c_B=2/3$, the largest possible equal coefficients. Thus every point on the maximum-sum face has $R_0\le 4e h_2(1/3)$. At the counterexample $e=1/16$, this gives $R_0<23/100$, strengthening the earlier $R_0<157/500$.
3. **[proved]** For that ternary channel, $(e h_2(1/3), (1-e)\log_2 3-e h_2(1/3))$ lies in the published Proposition 5 region for $0\le e\le1/2$. At $e=0$ the maximum-sum face contains only the private-rate intercept, and for small positive $e$ its largest common rate is of order $e$.

## Details

### 1. Comparing the retained public projections

I first tensorize (1). For an arbitrary law of $X^k$, expand $D(Q_{X^k}\Vert P_X^k)$ using the chain rule in coordinate order and apply (1) conditionally on $X^{i-1}$ at coordinate $i$. The $A$ terms satisfy
$$
\sum_i\mathbb E D(Q_{A_i|X^{i-1}}\Vert P_A)
\ge\sum_i\mathbb E D(Q_{A_i|A^{i-1}}\Vert P_A)
=D(Q_{A^k}\Vert P_A^k).
$$
The inequality is convexity of divergence under mixing over $X^{i-1}$ given its projection $A^{i-1}$. The same holds for $B$, giving (1) for words of every length. Apply it to any deterministic subset of coordinates and condition separately on each common message value.

Consider a deterministic code with independent uniform messages $M_0,M_1$, and let $S$ be the random set retained at receiver 1. Its output is equivalent to $(S,X_S)$. Write $D_A^S=\mathbb E_{M_0}D(Q_{A_S|M_0}\Vert P_A^{|S|})$, where the notation on the right is for a fixed subset $S$. Define $D_B^S,D_X^S$ by the corresponding projections. Independent retention and Fano for the private message yield
$$
\mathbb E_S D_X^S = anJ-\mathbb E_S H(X_S|M_0)\le anJ-nR_1+o(n).
$$
Indeed $\mathbb E_S H(X_S|M_0)=I(M_1;S,X_S|M_0)$ by the independence of $S$ and determinism of the encoder. On the public side, writing $\pi=n^{-1}\sum_i Q_{X_i}$, cross entropy is linear in the marginal, so
$$
\mathbb E_S D_A^S
\ge anL_A(\pi)-H(A^n|M_0)
\ge n[aL_A(\pi)-H_\pi(A)+R_0]-o(n).
$$
The first inequality uses $H(A_S|M_0)\le H(A^n|M_0)$ for each fixed subset. The second uses Fano at the public receiver and $H(A^n)\le nH_\pi(A)$ by entropy subadditivity and concavity. The same inequalities hold for $B$. Combining them with tensorized (1) proves (2) for the empirical average input prior up to the Fano terms. Fano for both messages at receiver 1 gives $R_0+R_1\le aH_\pi(X)+o(1)$ with this same $\pi$. Pass to a convergent subsequence of the priors to get both inequalities on the closed operational region. At maximum sum and $a>0$, the prior must be uniform, so $L_A=H_P(A)$ and $L_B=H_P(B)$, giving (3).

### 2. A two-point norm inequality for the ternary channel

For uniform $P$ on the three permitted pairs, $P_A=P_B=(2/3,1/3)$. For a nonnegative function $g$ with values $c,d$ at $B=0,1$, the conditional expectation $\mathbb E[g(B)|A]$ takes values $(c+d)/2,c$. I claim $\|\mathbb E[g(B)|A]\|_3\le\|g\|_{3/2}$, with norms taken under the two indicated marginals. By homogeneity let $c=1$, write $d=s^2$, and take cubes of both norms. The claimed inequality after multiplying by $36$ is
$$
4(2+s^3)^2-3(1+s^2)^3-12
=(s-1)^4(s^2+4s+1)\ge0 .
$$
The $c=0$ case follows by continuity. Hölder now gives $\mathbb E_P[f(A)g(B)]\le\|f\|_{3/2}\|g\|_{3/2}$ for nonnegative $f,g$. For any competing law $Q$ on the three permitted pairs, let $f=(Q_A/P_A)^{2/3}$ and $g=(Q_B/P_B)^{2/3}$, both with norm one. The relative entropy variational inequality with test function $\log_2(fg)$ gives
$$
D(Q\Vert P)\ge \tfrac23 D(Q_A\Vert P_A)+\tfrac23 D(Q_B\Vert P_B).
$$
If a test function vanishes off the support of $Q$, use strictly positive approximations. To see sharpness for equal coefficients, perturb the two nonzero-label masses from $1/3$ to $1/3+t,1/3-t$, keeping the mass at $(0,0)$ fixed. The leading quadratic term in $D(Q\Vert P)$ is $3t^2/\ln2$, and in the sum of the two marginal divergences it is $9t^2/(2\ln 2)$. Their ratio tends to $2/3$.

Combining with (3) gives $R_0\le 4e h_2(1/3)$. At $e=1/16$, $h_2(1/3)/4<23/100$ follows from $3^{75}<2^{119}$ using $h_2(1/3)=\log_2 3-2/3$.

### 3. A published-region lower bound on the same face

Use the uniform input, write $b=h_2(1/3)$, and let $U$ be an independent fair bit. In the first phase take $V_2=(U,A)$ and $V_3=U$, and in the other take $V_2=U$ and $V_3=(U,B)$, with disjoint phase labels so both satellites determine $U$. The terms used in the journal's Proposition 5 are
$$
\begin{aligned}
I(V_2;A)=I(V_3;B)&=b/2,\qquad I(V_2;V_3|U)=0,\\
I(X;Y_1|V_2)=I(X;Y_1|V_3)&=a(J-b/2),\\
I(X;Y_1|V_2,V_3)&=a(J-b),\qquad I(X;Y_1|U)=aJ .
\end{aligned}
$$
The common constraints allow $R_0=eb$ for $e\le1/2$. The private receiver sum bound is $aJ$. Each sum constraint involving one satellite has right side $aJ+eb/2$. The right sides for $2R_0+R_1$ and the two for $2R_0+2R_1$ are respectively $aJ+eb$, $2aJ+eb$, and $2aJ+eb$. Thus $(R_0,R_1)=(eb,aJ-eb)$ lies in the published region. Nonnegativity of $R_1$ holds since $a\ge e$ and $J>b$. The displayed argument uses the published region, whose common-cloud private rate transfer permits this corner. I do not use the two extra private-rate constraints of the frozen preprint region for this lower bound.

## Verification

The previous frozen disproof and the separate published-region disproof remain separate from these operational face estimates. Fano and the erasure calculation use the same deterministic encoder, independent uniform messages, and joint average reliability as the frozen model. In the lower bound I checked all the journal constraints, including both doubled-sum inequalities. The elementary entropy comparison and polynomial factorization were evaluated with exact integer arithmetic. No new Lean theorem is claimed.

## Dead ends

The earlier conditional-dependence outer bound remains positive as $e$ tends to zero on the maximum-sum face. Applying the relative-entropy comparison to the entire input block also gives an upper constraint. Since the public receivers decode the common message, the whole-word chain rule gives $R_0/3\le J-H(X^n)/n+o(1)$. Fano at the private receiver gives $H(X^n)/n\ge aJ-o(1)$ on the maximum-sum face. This yields $R_0\le3eJ$, which is stronger than $4eb$ when $3J<4b$ and otherwise weaker. For the ternary alphabet $3J>4b$. Neither argument gives a matching lower coefficient. Taking both satellites equal to their full public projections also fails to attain the maximum-sum face at small erasure: the mutual information penalty in the first doubled-sum bound remains positive as $e$ tends to zero. Alternating the satellite that carries a public projection removes that penalty.

## Novelty check and references

- The [December 2 shared-prior attempt](2026-12-02-codex-open-network.md) finds the common-only intercept. The [December 3 sampled-history attempt](2026-12-03-codex-wave-dms-three.md) finds the earlier maximum-sum bound and an exact large-erasure regime. The two newest estimates here compare the public projections to one common product reference on the retained coordinates and give explicit linear small-erasure behavior.
- The [collision-discounted disproof](2026-12-01-gemini-4-neon-disproof-nair-el-gamal-prop5.md), [first audit](2026-12-02-claude-audit.md), and [selection-law audit](2026-12-02-claude-lemma2-second-check.md) document the counterexample and its relation to the earlier [crossed-product and transcription audit](2026-11-26-claude-opus-5-5-audit-and-crossed-products.md). The present result does not require an extension of their collision estimate.
- C. Nair and A. El Gamal, [The Capacity Region of a Class of Three-Receiver Broadcast Channels With Degraded Message Sets](https://www.mit.edu/~medard/Itpaperaward/The%20Capacity%20Region.pdf#page=8), IEEE Trans. Inf. Theory, October 2009, Proposition 5, equation (18), supplies the published inner bound used above. M. Salman and M. K. Varanasi, [Capacity Results for the K-User Broadcast Channel with Two Nested Multicast Messages](https://arxiv.org/abs/1812.10520), study ordered-receiver subclasses. S. Beigi and A. Gohari, [Non-Interactive Simulation of Joint Distributions](https://ieeexplore.ieee.org/document/6483335), and C. Nair, [Evaluating Hypercontractivity Parameters Using Information Measures](https://doi.org/10.1109/ISIT.2016.7541363), give related hypercontractivity and information comparisons. Searches for the uniform Blackwell projection ribbon and its use on the maximum-sum broadcast face did not locate (2) or its application here.
