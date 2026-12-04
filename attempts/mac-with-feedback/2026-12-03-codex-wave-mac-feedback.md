---
problem: mac-with-feedback
date: 2026-12-03
attempter: codex-wave-mac-feedback
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

I derive a quantitative upper bound on the gain over one-letter Cover–Leung rates near channels with block-rank-one output slices. The gain is at most linear in the perturbation at every strictly positive member of that class. I also identify a first-use penalty for finite Cover–Leung horizons which survives optimization over their shared auxiliary, and give a strict instance for the binary random-selector MAC.

## Approach

For the finite-horizon question, a direct first-use product-input restriction fails because the common auxiliary can correlate the two strategies. I instead retained both private-rate constraints and compared them with their joint-input analogues. Their first-use equality conditions jointly restrict the support of the optimizers. For robustness, I refine a contaminated channel by exposing the contamination flag and revealing both inputs only on the contaminated uses. The refined channel belongs to the earlier block-rank-one class.

## Claims

All logarithms are in bits. Let $C_{\rm FB}(W)$ be the operational feedback region and $\mathcal R^{(k)}(W)$ the frozen $k$-letter Cover–Leung region. Alphabets in the claims are finite and nonempty.

1. **[proved]** Let $W=(1-\delta)V+\delta B$, $0\le\delta\le1$, where $V$ has block-rank-one slices and $B$ is arbitrary. For an independent Bernoulli-$\delta$ flag $F$, let $Y$ be drawn from $V$ on $F=0$ and $B$ on $F=1$. Define
   $$\Gamma=\max_{x_1,x_2} I(F;Y\mid X_1=x_1,X_2=x_2),\qquad
   b_i=\Gamma+\delta\log_2|\mathcal X_i|.$$
   If $(R_1,R_2)\in C_{\rm FB}(W)$, then $\big((R_1-b_1)_+,(R_2-b_2)_+\big)\in\mathcal R^{(1)}(W)$. Here $\Gamma\le h_2(\delta)$, and if all entries of $V$ are at least $\gamma>0$, then $\Gamma\le\delta\log_2(1/\gamma)$. In particular, at a fixed strictly positive block-rank-one channel $V$, the coordinatewise gain over Cover–Leung is $O(\eta)$ uniformly over all feedback codes, where $\eta$ is the maximum row total-variation distance to $V$.
2. **[proved]** For any nonnegative $w_0,w_1,w_2$, write
   $$G(q)=w_0 I_q(X_1,X_2;Y)+w_1 I_q(X_1;Y\mid X_2)+w_2 I_q(X_2;Y\mid X_1),\qquad G_*=\max_q G(q).$$
   Let $G_{\rm first}$ maximize the same expression with the two individual mutual informations additionally conditioned on $U$ and $X_1\perp X_2\mid U$. For every $k\ge1$ and $(R_1,R_2)\in\mathcal R^{(k)}(W)$,
   $$w_0(R_1+R_2)+w_1R_1+w_2R_2\ \le\ G_*-\frac{G_*-G_{\rm first}}{k}. \tag{1}$$
   If $w_1,w_2>0$ and each single-user conditional map from the input simplex to the output simplex is injective when the other input is fixed, then $G_{\rm first}=G_*$ exactly when some maximizer $q$ is block rank one as a matrix on the input pair. For $W(y\mid x_1,x_2)$ the law of one of the two binary inputs selected uniformly at random, $w_0=0,w_1=w_2=1$ gives a strict gap at every finite $k$ from $G_*=2\log_2(5/4)$.

## Details

### Contamination bound

Recall the slice condition. For fixed $y$, the bipartite graph of positive entries of $V(y\mid\cdot,\cdot)$ has connected components that are complete bipartite, and the positive matrix on each component has rank one. The theorem in `2026-12-01-gemini-4-neon-block-rank1-class-and-certified-bounds.md` gives $C_{\rm FB}(V)=\mathcal R^{(1)}(V)$. Its converse uses the component index of each past output. Both users can determine that index from their own input and that output. Conditioning on the public output history and these indexes makes the messages independent, since updating by an output within a specified component multiplies the posterior by a product likelihood.

Define a refined channel with output $(Y,F,D)$, where $D$ is constant on $F=0$ and equals the input pair on $F=1$. The flag is drawn independently of the input. Its $F=0$ slices inherit the block-rank-one property from $V$, and its $F=1$ slices each have at most one nonzero entry. A code for $W$ can ignore the refinement, so the feedback region of $W$ is inside the one-letter region of the refined channel.

Fix the auxiliary and conditionally independent input laws of any one-letter point for the refinement. The loss in the first individual mutual information upon replacing $(Y,F,D)$ by $Y$ is
$$I(X_1;F,D\mid Y,X_2,U)\le \Gamma+\delta\log_2|\mathcal X_1|.$$
Indeed independence of $F$ from $(X_1,X_2,U)$ gives
$$I(X_1;F\mid Y,X_2,U)=I(F;Y\mid X_1,X_2,U)-I(F;Y\mid X_2,U)\le\Gamma.$$
The reveal term is zero on $F=0$ and is at most the entropy of $X_1$ on $F=1$. The second user's term follows by exchanging the indices. For the sum inequality the loss is at most $\Gamma+\delta\log_2(|\mathcal X_1||\mathcal X_2|)\le b_1+b_2$ by the same chain rule without $U$ or a fixed input.

If both rates are at least their shifts, subtracting both gives the three one-letter $W$ inequalities. Otherwise the shifted rate left over obeys its individual constraint, which implies the sum constraint in this case. In fact for fixed distributions the individual right sides satisfy $I(X_i;Y\mid X_{3-i},U)\le H(Y)-H(Y\mid X_1,X_2)$. The rate-shift map is continuous, so the argument passes to the closed regions.

Clearly $\Gamma\le H(F)$. For a fixed input $x$, if $V_x$ is positive, the relative entropy mixture identity gives
$$
I(F;Y\mid x)
=\delta D(B_x\Vert V_x)-D(W_x\Vert V_x)
\le \delta\log_2(1/\gamma).
$$
Finally $\max_x\|W_x-V_x\|_{\mathrm{TV}}\le\eta$ implies pointwise $W(y\mid x)\ge V(y\mid x)-\eta$. If $\eta<\gamma$, choose $\delta=\eta/\gamma$, so $W-(1-\delta)V$ is entrywise nonnegative with every row summing to $\delta$. This supplies the mixture and the uniform linear estimate.

### First-use penalty

For a fixed strategy distribution of length $k$, let $X_{j,i}$ be the chosen input at time $i$ as determined by $S_j$ and $Y^{i-1}$. Let $q_{i,v}$ be the joint distribution of the two inputs conditional on $Y^{i-1}=v$. The sum term splits exactly by the chain rule:
$$I(S_1,S_2;Y^k)=\sum_i\mathbb E_{Y^{i-1}} I_{q_{i,Y^{i-1}}}(X_1,X_2;Y).$$
For the first individual term, the summand $I(S_1;Y_i\mid S_2,U,Y^{i-1})$ is at most $\mathbb E I_{q_{i,Y^{i-1}}}(X_1;Y\mid X_2)$, since $X_{2,i}$ is determined by $(S_2,Y^{i-1})$ and the output law conditioned on both strategies and the past is the channel law. The reciprocal estimate holds for the second user. At the first use, the two individual terms equal $I(X_{1,1};Y_1\mid X_{2,1},U)$ and $I(X_{2,1};Y_1\mid X_{1,1},U)$ because the two strategies are independent given $U$. The first-use input pair is then conditionally independent given $U$ and the first-use weighted sum is bounded by $G_{\rm first}$. Every later weighted sum is at most $G_*$. Multiplying the three rate inequalities by their weights and taking closures proves (1).

The maximization for $G_{\rm first}$ is attained. The law $q$ and the two conditional information terms are a convex combination of a compact image of the product-input simplex, consisting of the vector of joint input masses and the two associated individual informations. This convex hull is compact by Carathéodory's theorem, and the objective is continuous on it. For any such choice the two private-term differences from $G(q)$ are exactly $I(U;Y\mid X_2)$ and $I(U;Y\mid X_1)$. With positive private weights, equality requires both to vanish and $q$ to maximize $G$.

Under the injectivity assumptions, their vanishing forces $P_{X_1\mid U=u}=P_{X_1\mid X_2=x_2}$ for every $(u,x_2)$ of positive mass, and the reciprocal statement. At each positive $u$, write its input supports as $A_u$ and $B_u$. Every vertex in $B_u$ has neighbor set exactly $A_u$ in the positive support graph of $q$, and every vertex in $A_u$ has neighbor set exactly $B_u$. Thus this rectangle is a whole connected component. Different $u$ associated to the same component must have the same two conditional laws by the same equalities, so the joint law on the component is a product. Conversely, if $q$ is block rank one, use its component index as $U$. Either input determines the component almost surely, the inputs are conditionally independent, and both information losses vanish.

For the binary random-selector example, each conditional single-input map is injective. The function $G=I_1+I_2$ is concave in the joint law, since each term is a conditional output entropy minus an affine channel-entropy term. Simultaneous bit complementation and user exchange preserve it. Symmetrizing any law leaves both diagonal masses equal and both off-diagonal masses equal. With total off-diagonal mass $m$, the resulting value is $2[h_2(m/2)-m]$, uniquely maximized at $m=2/5$ by differentiation. The maximizer in the full simplex is unique as well. If another optimizer existed, its average with the full-support symmetric optimizer would preserve the two conditional-entropy values at equality under concavity. The strict concavity of output entropy and injectivity force the corresponding input conditionals to agree at all positive rows and columns of the other optimizer. Any positive cell then forces all rows and columns to be positive, and these matching conditionals determine the joint law uniquely. At this optimum the two diagonal masses are $3/10$ each and the off-diagonal masses $1/5$ each, so it has rank two on its connected support. The equality criterion yields $G_{\rm first}<G_*$.

## Verification

The proofs cover the closed regions, include the auxiliary optimization, and use deterministic strategies with arbitrary causal dependence on output history. The exact block-rank-one converse is the earlier independently checked result. Both new bounds here are mathematical and unrefereed, with no Lean proof.

## Dead ends

The strict $1/k$ penalty rules out finite equality at the weighted joint-input cut whenever its hypotheses hold and operational rates reach that cut. The known dependence-balance bounds for the selector already put its capacity strictly below the cut used here, so it gives no counterexample to finite stabilization. The contamination bound controls the gain over one letter near the solved class without proving exact finite convergence away from it. The frozen finite-horizon statement remains open.

## References and novelty check

- Earlier attempts consulted: `2026-11-26-claude-opus-5-5-audit-cl-hierarchy.md`, `2026-12-01-gemini-4-neon-block-rank1-class-and-certified-bounds.md`, `2026-12-02-claude-audit.md`, and `2026-12-02-codex-open-network.md`. The exact solved slice class and the selector channel are prior ingredients.
- T. M. Cover and C. S. K. Leung, [An achievable rate region for the multiple-access channel with feedback](https://isl.stanford.edu/~cover/papers/transIT/0292cove.pdf), IEEE Trans. Inf. Theory 27(3), 292–298, 1981.
- R. Tandon and S. Ulukus, [Outer bounds for multiple-access channels with feedback using dependence balance](https://arxiv.org/abs/0806.0080), IEEE Trans. Inf. Theory 55(10), 4494–4507, 2009, for the parallel-output genie method and its distinct dependence-balance constraint.
- A. Anastasopoulos and S. S. Pradhan, [Decentralized sequential active hypothesis testing and the MAC feedback capacity](https://arxiv.org/abs/2001.03807), IEEE ISIT 2020, for the sequential formulation.
- Searches on December 3 for MAC feedback capacity near rank-one channels, continuity under output perturbations, and first-use deficits for finite Cover–Leung horizons found the genie and multiletter approaches above. I did not locate the explicit coordinatewise contamination bound or the simultaneous two-private-cut equality criterion.
