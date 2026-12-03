---
problem: quantum-entropy-cone-four-party
date: 2026-12-03
attempter: codex-attack-qentropy
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

Any sequence approximating either of the two remaining Linden–Winter rays in entropy must converge, after local basis changes, to a pure product state in trace norm. Every nonempty marginal retains positive von Neumann entropy in a spectral tail of vanishing probability, and its Rényi entropy of every fixed order below one diverges. The proof extends the exact Linden–Winter inequality to separable Hilbert spaces and decomposes the entropy of a sequence into the entropy of its trace limit and a residual vector in the closed quantum entropy cone.

## Approach

The exact constrained inequality excludes both rays at finite dimension. I tried to extend the exclusion to the closure by taking a trace-norm limit with no bound on local dimensions. Bounded local von Neumann entropies give compactness after aligning local eigenbases, but trace convergence can lose entropy. Local binary projections show that the lost entropy vector belongs to the closed cone. Extremality and the exact constrained inequality then force all the limiting entropy to be lost from the trace limit.

## Claims

1. **[proved]** The Linden–Winter constrained inequality holds for normal states on tensor products of separable Hilbert spaces with finite one-party entropies. Namely, if $I(A:C|B)=I(B:C|A)=I(A:B|D)=0$, then $I(C:D)\ge I(C:AB)$.

2. **[proved]** If the entropy vectors of a sequence of finite-dimensional multipartite states converge to $h$, embed each space into a fixed separable Hilbert space with each local eigenbasis in descending eigenvalue order. The aligned states have a trace-norm convergent subsequence. For every trace-norm limit $\rho$ of such a subsequence, both $s(\rho)$ and $h-s(\rho)$ belong to the closed finite-dimensional quantum entropy cone, where $s(\rho)$ is the vector of marginal von Neumann entropies.

3. **[proved]** If $h$ is a positive multiple of either Linden–Winter ray, the entire aligned sequence converges in trace norm to the product of the first basis vectors. Thus for every nonempty subset $T$, $s_T(\rho_n)\to h_T>0$ and $\varepsilon_{n,T}:=1-\lambda_{\max}(\rho_{n,T})\to0$. The corresponding ranks satisfy, for all sufficiently large $n$,
   $$
   \operatorname{rank}(\rho_{n,T})\ge
   1+2^{[s_T(\rho_n)-h_2(\varepsilon_{n,T})]/\varepsilon_{n,T}}.
   $$
   For every fixed $0<\alpha<1$, $S_\alpha(\rho_{n,T})\to\infty$. In particular, even allowing arbitrary dimensions on the other parties, a bound on one local Rényi entropy of order below one excludes both rays from the closure of that restricted family.

## Details

### 1. The constrained inequality for separable spaces

First extend the exact Markov decomposition to normal states of finite marginal entropy. If $I(X:Z|Y)=0$, this is equality under tracing out $Z$ in
$$
D(\rho_{XYZ}\Vert\rho_X\otimes\rho_{YZ})
-D(\rho_{XY}\Vert\rho_X\otimes\rho_Y)=I(X:Z|Y).
$$
The relative entropies are finite by the entropy assumption. The exact Petz recovery theorem for separable spaces gives a normal channel $\mathcal R:Y\to YZ$ recovering $\rho_{XYZ}$ from $\rho_{XY}$, with $\mathcal R(\rho_Y)=\rho_{YZ}$. The recovery acts trivially on $X$ because the reference state is a product across $X$ and $YZ$ and the channel acts trivially on $X$. Work on the support of $\rho_Y$. The $Y$ output of $\mathcal R$ stays in that support for every input there. Indeed, the pullback of the complementary support projection is positive and has zero expectation in the faithful state $\rho_Y$ on its support, so it is zero.

Let $\Phi$ be the Heisenberg adjoint of $\operatorname{Tr}_Z\circ\mathcal R$ on this support. The state $\rho_Y$ is faithful and invariant. By Carbone–Jenčová, §3.2 and Lemma 2, the point-ultraweak Cesàro limit of $\Phi$ is a normal conditional expectation onto an atomic algebra
$$
\operatorname{Fix}(\Phi)=\bigoplus_j(\mathcal B(Y^L_j)\otimes I_{Y^R_j}),
\qquad
Y=\bigoplus_j(Y^L_j\otimes Y^R_j).
$$
The index set is countable. On the predual the expectation pinches the blocks and replaces the right tensor factor by a fixed state in each block. It fixes $\rho_{XY}$ after tensoring with the identity, since $\rho_{XY}$ is invariant under every power of the predual of $\Phi$. This follows by testing against simple tensor operators and taking the point-ultraweak limit. Thus $\rho_{XY}$ has blocks $p_j\rho^j_{X Y^L_j}\otimes\tau^j_{Y^R_j}$.

For $L\in\operatorname{Fix}(\Phi)$, $\mathcal R^*(L\otimes I_Z)=L$ and the same holds for $L^*L$ and $LL^*$. Hence $L\otimes I_Z$ lies in the multiplicative domain of $\mathcal R^*$. In a normal Stinespring isometry for $\mathcal R$, this gives intertwining with the algebra $\operatorname{Fix}(\Phi)$. The central projections force the isometry to be block diagonal, and on each block intertwining every element of $\mathcal B(Y_j^L)$ forces it to act as the identity on $Y_j^L$ tensored with an isometry on $Y_j^R$. Applying recovery to $\rho_{XY}$ therefore gives the countable decomposition
$$
\rho_{XYZ}=\bigoplus_j p_j\rho^j_{X Y^L_j}\otimes\rho^j_{Y^R_j Z}.
\tag{1}
$$
The entropy of the block label is at most $S(\rho_Y)$ by orthogonality.

Apply (1) first with $X=A,Y=B,Z=C$, and write $J$ for the block index in $B$. Copying $J$ isometrically from $B$ into a classical record preserves $I(B:C|A)$ if both the original system and the record are kept on the same side. The chain rule gives
$$
0=I(J:C|A)+\sum_j p_j I(B^R_j:C)_{\rho^j}.
$$
Both terms are nonnegative. In particular, each positive-weight $B^R_jC$ state is a product, so conditional on $J$ the marginal $ABC$ is a product between $AB$ and $C$. Write $\gamma^j_C$ for the conditional $C$ state. This proves $I(C:AB)=I(C:J)$.

Apply (1) again with $X=C,Y=A,Z=J$, using $I(J:C|A)=0$, and denote the block index in $A$ by $i$. In this second decomposition, conditioned on $i$ the $C$ marginal is a state $\eta_C^i$ independent of $J$. In the first decomposition, conditioned on $j$, $C$ is independent of $AB$ including the measurement of the $i$ block of $A$. Therefore $\eta_C^i=\gamma_C^j$ whenever the two outcomes $i,j$ have positive joint probability. Coarsen the labels in $A$ and $B$ by grouping equal conditional $C$ states, using one countable alphabet for the two. The two resulting local records $K_A,K_B$ agree almost surely, and $I(C:K_B)=I(C:J)$ because the conditional $C$ state depends on $J$ only through $K_B$. Taking both records from the original state leaves the marginal on $CD$ unchanged.

The endpoint channel monotonicity of conditional mutual information gives $I(K_A:K_B|D)=0$ from $I(A:B|D)=0$. Exact recovery with $D$ in the middle now extracts the classical label $K_B$ from $D$ because the original two labels were identical. More explicitly, for each label $k$ of positive weight, the recovery channel followed by discarding $D$ maps the conditional state $\rho_D^k$ to the point mass at $k$. This same readout on the original $CD$ state produces the $CK_B$ marginal. In the sector with label $k$, every other outcome has probability zero, so its unnormalized conditional $C$ state is the zero operator. Data processing gives $I(C:D)\ge I(C:K_B)=I(C:AB)$. All record entropies are finite because each record was obtained by coarsening a countable orthogonal-block label of a finite-entropy marginal. Subadditivity then keeps the other entropies in the chain rules finite.

### 2. Splitting the limiting entropy vector

Write $K$ for the closed cone of finite-dimensional quantum entropy vectors. Place every party in $\ell^2(\mathbb N)$ using its local eigenvectors in decreasing eigenvalue order and pad with zeros. Fix $M$ bounding the single-party entropies of the sequence. For the local projection onto the first $R$ coordinates, its complement has mass at most $M/\log_2(R+1)$. Every corresponding eigenvalue is at most $1/(R+1)$, so its entropy contribution is at least its mass times $\log_2(R+1)$. The union bound gives a uniform mass estimate for the product projection $P_R$ onto the first $R$ coordinates of every party. The gentle projection estimate $\|\rho_n-P_R\rho_nP_R\|_1\le 2\sqrt{1-\operatorname{Tr}(\rho_nP_R)}$ then yields trace precompactness, since at any fixed $R$ the compressed operators form a bounded set in a finite-dimensional space.

For each state $\sigma$ in the sequence or its trace limit, simultaneously pinch each party by the projection onto the first $R$ coordinates and its complement. Let $p_u$ be the probabilities of the resulting binary pattern $u$, and $\sigma^u$ the normalized conditional states. Write $u=0$ for the branch with all parties in their first $R$ coordinates. For each marginal $T$ one has
$$
\left|s_T(\sigma)-\sum_u p_u s_T(\sigma^u)\right|\le H(p).
\tag{2}
$$
Indeed, the pinched marginal is a mixture of the conditional marginals. Its entropy is between their weighted average and that average plus $H(p)$. It is also between the original entropy and the original entropy plus the entropy of the local pinching flags on $T$, at most $H(p)$. The lower pinching bound is concavity for the pinching written as an average of phase unitaries. For the upper bound, use the isometry that writes a coherent record of the orthogonal local projectors. The record has entropy $H(p_T)$, and the entropy triangle inequality bounds the change when the record is discarded. Subadditivity of classical entropy and the preceding mass estimate make $H(p)$ tend to zero uniformly as $R\to\infty$.

Suppose $\rho_n\to\rho$ in trace norm along a subsequence. Every marginal entropy of $\rho$ is finite by lower semicontinuity. At fixed sufficiently large $R$, the contribution of branch zero converges to $w_R=p_0s(\rho^0)$ because the branch is finite dimensional with nonzero probability. The terms from the other branches of each finite-dimensional $\rho_n$ form a vector in $K$, by convexity and conicity. Equation (2) therefore gives
$$
\operatorname{dist}_\infty(h-w_R,K)\le\sup_n H(p(\rho_n,R)).
$$
For the limit state, $p_0\to1$ and $\rho^0\to\rho$ as $R\to\infty$. Applying (2) to $\rho$ and dropping the nonnegative contributions of the other branches gives $p_0s_T(\rho^0)\le s_T(\rho)+H(p)$. Lower semicontinuity gives the reverse bound in the limit. Consequently $w_R\to s(\rho)$, and closedness of $K$ gives both $s(\rho)\in K$ and $h-s(\rho)\in K$.

### 3. Forced spectral tails on the two rays

For either ray, $h$ is extreme in the SSA and weak-monotonicity outer cone, which contains $K$. Therefore Claim 2 forces $s(\rho)=\lambda h$ for every trace cluster point, with $0\le\lambda\le1$. A positive $\lambda$ would satisfy the three constraints and violate the conclusion of Claim 1 by $2\lambda$, using the representatives in the problem. Thus $lambda=0$. A state with pure marginals is their product because its support lies in the tensor product of their one-dimensional supports. In the aligned bases all marginals are diagonal with decreasing eigenvalues, so this product is the same at every cluster point. Trace precompactness now gives convergence of the whole aligned sequence.

For a marginal of rank $r$, the entropy is at most $h_2(\varepsilon)+\varepsilon\log_2(r-1)$ where $\varepsilon=1-\lambda_{\max}$. This follows by normalizing the remaining $r-1$ eigenvalues and bounding their entropy by $\log_2(r-1)$. Rearrangement proves the rank bound. For $0<\alpha<1$, if $S_\alpha$ is bounded on a subsequence, then $\sum_j\lambda_j^\alpha$ is bounded there. Its von Neumann tail entropy is bounded by this power sum times $\sup_{0<x\le\varepsilon} x^{1-\alpha}\log_2(1/x)$, which goes to zero. The leading eigenvalue contributes vanishing entropy as well. This contradicts $h_T>0$ for every nonempty $T$.

## Verification

I checked the normal recovery and fixed-point claims against the cited primary sources, and the extremality and exact constraint violations against Linden–Winter §4 and the two earlier repository attempts. Independently enumerating the SSA and WM rows over the 16 subsets and row-reducing the tight rows over the rationals gave rank 14 at each ray, with no negative slack. The earlier attempt includes the reproducible enumeration in `code/analyze_sigma4.py`. The finite-dimensional projection arguments apply in a common local dimension by zero padding, as in the frozen definition. Claim 3 is a necessary condition on a hypothetical approximating sequence. It does not settle whether such a sequence exists.

## Dead ends

The direct compactness proof fails to force continuity of marginal entropy. Even for one subsystem, a state with weights $1-\varepsilon$ and $\varepsilon/m$ repeated $m$ times converges in trace norm to a pure state as $\varepsilon\to0$, while the entropy stays positive if $\log m$ grows like $1/\varepsilon$. The ray proof rules out every trace limit with positive entropy on the target ray but cannot rule out the growth of these tails. The linear stability estimate using only the three Linden–Winter conditional mutual informations is also excluded by the prior classical counterexample.

## References

- N. Linden and A. Winter, “A new inequality for the von Neumann entropy,” *Commun. Math. Phys.* **259**, 129–138 (2005), Theorem 1 and §4. [Published version](https://doi.org/10.1007/s00220-005-1361-2) · [Author version](https://arxiv.org/abs/quant-ph/0406162)
- N. Pippenger, “The inequalities of quantum information theory,” *IEEE Trans. Inf. Theory* **49**, 773–789 (2003). [Published version](https://doi.org/10.1109/TIT.2003.809569)
- M. Junge, R. Renner, D. Sutter, M. M. Wilde and A. Winter, “Universal Recovery Maps and Approximate Sufficiency of Quantum Relative Entropy,” *Ann. Henri Poincaré* **19**, 2955–2978 (2018), §1 for separable spaces and exact Petz recovery. [Published version](https://doi.org/10.1007/s00023-018-0716-0)
- R. Carbone and A. Jenčová, “On Period, Cycles and Fixed Points of a Quantum Channel,” *Ann. Henri Poincaré*, §3.2, Eqs. (5)–(6) and Lemma 2. [Published version](https://doi.org/10.1007/s00023-019-00861-9) · [Author version](https://arxiv.org/abs/1905.00857)
- M. Hayashi and J. Zhao, “Double Markovity for quantum systems” and “Sufficient Algebras for Conditional Double Markovity,” which give finite-dimensional statements on common labels. [arXiv:2601.09995](https://arxiv.org/abs/2601.09995) · [arXiv:2611.37023](https://arxiv.org/abs/2611.37023)
- M. Christandl, B. Durhuus and L. H. Wolff, “Tip of the Quantum Entropy Cone,” *Phys. Rev. Lett.* **131**, 240201 (2023). [Published version](https://doi.org/10.1103/PhysRevLett.131.240201)
- Earlier attempts: [exact cone facets and the obstruction to linear stability](2026-11-30-gemini-4-neon-cone-facets-and-search.md) and [Zhang–Yeung for restricted five-party supports](2026-12-02-codex-open-quantum.md).
- For novelty I checked the exact and approximate quantum Markov results and searched for “Linden Winter entropy inequality infinite dimensional,” “quantum entropy cone extreme ray entropy truncation,” and “quantum entropy cone entropy tails.” The Markov argument adapts the known operator-algebraic decomposition to countable blocks. I did not find a prior statement of the residual-cone decomposition or its consequence that every approximating sequence for these rays has a pure product trace limit.
