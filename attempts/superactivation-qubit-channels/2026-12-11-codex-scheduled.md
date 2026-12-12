---
problem: superactivation-qubit-channels
date: 2026-12-11
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

If qubit superactivation exists, there is a **non-antidegradable Pauli channel of zero quantum capacity**. I prove this by converting any non-antidegradable qubit channel to a non-antidegradable Pauli channel while decreasing or preserving optimized coherent information at each blocklength. I also characterize antidegradability by measured $\chi^2$ comparison against the complement, even when restricted to separable inputs with a single reference qubit. This excludes both complete measured comparison and complete observable shadowing as sources of the missing non-antidegradable factor.

## Approach

A candidate pair needs at least one zero-capacity channel outside the antidegradable class. I tried to certify such a factor using a nonunital channel. Ordinary Pauli averaging can erase exactly the feature that makes the channel non-antidegradable, as observed in [the unital analysis](2026-12-03-codex-attack-qubit-superactivation.md). Instead I normalize a separating observable for symmetric extension by filtering **only the reference side** of the Choi state. The resulting observable survives a suitably rotated Pauli average. On the Pauli boundary I then construct a binary estimation problem for which a specific environment measurement is optimal and reproduces the receiver statistics. Removing any amount of depolarizing noise breaks the tie strictly.

## Claims

1. **[proved]** A two-qubit state has a symmetric extension on $B$ if and only if every Bell-diagonal twirl after an invertible filter on $A$ and local unitaries has such an extension. For a nonextendible state, the proof constructs a filter and axes that preserve nonextendibility, including for singular states.
2. **[proved]** For every non-antidegradable qubit-to-qubit channel $N$ there exists a non-antidegradable Pauli channel $P$ such that for every finite-dimensional channel $L$,
   $$
   Q^{(1)}(P\otimes L)\le Q^{(1)}(N\otimes L).
   $$
   Here $Q^{(1)}$ is maximal coherent information. In particular $Q(P)\le Q(N)$, and existence of a non-antidegradable qubit channel of zero capacity is equivalent to existence of one in the Pauli class.
3. **[proved]** A qubit-to-qubit channel $N$ is antidegradable if and only if its complement completely shadows it in the sense of Zhu and Wang [2]. This means a single linear, adjoint-preserving map from receiver to environment observables preserves expectations and never increases variance, even when tensored with the identity on any reference. Both conditions are equivalent to measured Pearson divergence comparison for every finite reference $R$ and every pair of states $\rho,\sigma$ on the reference and input,
   $$
   \chi^2_{\rm m}(N_R\rho\Vert N_R\sigma)
     \le \chi^2_{\rm m}(N^c_R\rho\Vert N^c_R\sigma),
     \qquad N_R=\mathrm{id}_R\otimes N. \tag{1}
   $$
   It suffices to test (1) for a qubit reference and states separable across reference and input. For non-antidegradable $N$, the violating pair can be chosen full rank and arbitrarily close, with identical channel-input marginals.

## Details

### 1. A one-sided filter for the supporting observable

Write $X_B=\operatorname{Tr}_A X$, $X_A=\operatorname{Tr}_B X$, and $\mathcal R(X)=I\otimes X_B-X$. By Chen et al. [1, Theorem 1], a two-qubit state $J$ extends on $B$ precisely when
$$
 f(J)=\operatorname{Tr}J_B^2-\operatorname{Tr}J^2+4\sqrt{\det J}\ge0.
$$
Call the extendible set $K$. It is convex by mixing extensions. If $J\notin K$, the segment from $I/4$ to $J$ leaves $K$ at an interior parameter, since $f(I/4)>0$ and $f(J)<0$. Write $X$ for that boundary point. It is positive definite even for singular $J$. Put
$$
 d=\sqrt{\det X},\qquad H=\mathcal R(X)+dX^{-1},\qquad M=H_A.
$$
This is the observable in [1, Eq. (4)]. Indeed $Df_X(Y)=2\operatorname{Tr}HY$ and $\operatorname{Tr}HX=f(X)=0$. Differentiating toward any state in $K$ gives a nonnegative derivative. Moreover $M=I-X_A+d(X^{-1})_A\succ0$, so $\operatorname{Tr}(H I/4)>0$. Collinearity now gives $\operatorname{Tr}HJ<0$.

The key identity is
$$
 \operatorname{Tr}_A[(M^{-1}\otimes I)H]=I. \tag{2}
$$
It holds even if the positive definite state $X$ is off the boundary. For a two-by-two matrix $M$, $\operatorname{adj}M=(\operatorname{Tr}M)I-M$. Thus the numerator after multiplying the left side of (2) by $\det M$ is
$\operatorname{Tr}_A[\mathcal R(H)H]$.
The reduction $\mathcal R$ is involutive and
$\operatorname{Tr}_A[\mathcal R(U)\mathcal R(V)]=\operatorname{Tr}_A[UV]$
by expansion. Hence this numerator is
$$
 4d I + K_0(X)+d^2 K_0(X^{-1}),\qquad
 K_0(Y)=Y_B^2-\operatorname{Tr}_A(Y^2).
$$
To see that the last two terms sum to a scalar, take **any** orthonormal basis of $B$ and write $Y$ in blocks $Y_{ij}$ acting on $A$. The difference of diagonal entries of $K_0(Y)$ is
$2(\det Y_{00}-\det Y_{11})$. The off-diagonal products cancel by cyclicity of trace. The principal block determinants of $X^{-1}$ are the opposite block determinants of $X$ divided by $\det X$, by the Schur complement. Thus the diagonal difference vanishes in every basis. Finally the trace on the left of (2) is $\operatorname{Tr}(M^{-1}M)=2$, fixing the scalar.

Choose $F=(2M/\operatorname{Tr}M)^{1/2}$ and transform the observable to
$H'=(F^{-1}\otimes I)H(F^{-1}\otimes I)$.
Both partial traces are scalar by construction and (2). Thus apart from the identity term its Pauli expansion contains only the real three-by-three correlation matrix. Signed singular value decomposition and the qubit rotation representation give local unitaries $U,V$ making
$H''=(U\otimes V)H'(U\otimes V)^\dagger$
a linear combination of $I$ and $\sigma_i\otimes\sigma_i$ for $i=1,2,3$.

Apply $UF\otimes V$ to $J$ by congruence, normalize and average conjugations by $\sigma_j\otimes\sigma_j$ for $j=0,1,2,3$, with $\sigma_0=I$. This twirl is Bell dephasing. It fixes $H''$, so its output has strictly negative expectation of $H''$. Every extendible state has nonnegative expectation of $H''$, since undoing the rotations and applying $F^{-1}$ on $A$ preserves the cone of unnormalized extendible states. Conversely filtering $A$, applying the same $B$ rotation to both copies and mixing preserve extensions. This proves Claim 1.

### 2. Implementation as a channel

Let $J$ be the normalized Choi state of $N$. Symmetric extendibility on $B$ is equivalent to antidegradability. Processing the environment by an antidegrading channel gives the other copy. Conversely a Choi extension defines a joint channel, and Stinespring uniqueness applied to its first marginal gives the other marginal by processing the environment of $N$.

Here $J_A=I/2$, so the normalization in Claim 1 is already one. Moving the reference operation through the maximally entangled vector gives
$$
 P(\rho)=\sum_{j=0}^3 W_j N(K_j\rho K_j^\dagger)W_j^\dagger,\qquad
 K_j=\tfrac12(\sigma_j UF)^{\mathsf T},\quad W_j=\sigma_j V. \tag{3}
$$
Indeed $\sum_j K_j^\dagger K_j=I$ by the Pauli average and $\operatorname{Tr}F^2=2$. The Choi state is the twirled state of Claim 1, hence $P$ is Pauli and non-antidegradable. The input operation is a trace-preserving instrument when the four branches are taken together.

In a dilation of (3) put a copy of $j$ at both receiver and environment, then discard the receiver flag to obtain $P$. For $P\otimes L$ with any input, keeping the receiver flag can only increase coherent information by strong subadditivity applied to a purification. With the flag kept, both marginal entropies contain the same Shannon term. Their difference is the average coherent information of $N\otimes L$ on the normalized filtered inputs, since each branch uses a single input Kraus operator and an output unitary. The average is at most $Q^{(1)}(N\otimes L)$. Replacing one use at a time yields the inequality at every blocklength and hence for the supremum defining `quantumCapacity` in `lean/InfoTheory/Core/Quantum.lean`. Maximal coherent information is nonnegative by pure inputs.

For a concrete example take diagonal Bloch multipliers $(17/20,1/2,1/2)$ and translation $71/200$ along $Z$. Its Choi matrix is positive definite. The ordinary twirl gives an antidegradable channel. With $F^2=I+(7/25)Z$ and no rotations the twirl instead gives multipliers
$$
 \left(\tfrac{24}{25}\tfrac{17}{20},\ \tfrac{24}{25}\tfrac12,\
 \tfrac12+\tfrac7{25}\tfrac{71}{200}\right)
$$
and fails the extension test. This follows by multiplying the Pauli terms by $F$ on both sides and retaining the correlation diagonal. The exact inequalities are checked in the linked script.

### 3. Measured comparison

For a state $\omega$ and a traceless Hermitian perturbation $D$ write
$$
 q_\omega(D)=\sup_{G=G^\dagger}(2\operatorname{Tr}DG-\operatorname{Tr}\omega G^2).
$$
Measured Pearson divergence is $\chi^2_{\rm m}(\rho\Vert\omega)=q_\omega(\rho-\omega)$ [3, Section 2.1]. Indeed for a measurement with scores $g_i$ and effects $M_i$, its second moment dominates the square of $G=\sum_i g_i M_i$ by the unital Schwarz inequality. A spectral measurement of $G$ realizes the operator expression. An optimizer is any solution of $\{\omega,G\}/2=D$, by completing the square, where braces denote the anticommutator. The divergence contracts under channels by pulling back measurements.

An antidegrading channel gives a complete shadow map by taking the adjoint and using the unital Schwarz inequality. Such a map preserves all observable means and does not increase second moments after every reference extension [2, Eqs. (1)–(2)]. Substitution in the supremum proves (1). Restricting the tests is immediate. We prove necessity by constructing a violation.

**A tie at the Pauli boundary.** Label the Paulis by the group $\mathbb F_2^2$ in the order $0,1,2,3$, with $1+2=3$. After an output Pauli put the largest error probability first. Write the nonnegative square roots of the four probabilities as $h=(a,b,c,d)$ here and below. For a Bell-diagonal state the extension criterion becomes
$$
 2 f = 1-2\sum_i h_i^4+8abcd
      =\prod_i\left(\sum_j h_j-2h_i\right).
$$
Thus the non-antidegradable region has $a>b+c+d$. First work at a full-rank boundary point $a=b+c+d$, $b,c,d>0$.

Take input states diagonal in the Bell basis of reference and input, with probability vector $z$. On the receiver side the output is Bell diagonal with probabilities $\operatorname{diag}(C\operatorname{Diag}(z)C)$, where
$$
 C_{ij}=h_{i+j}.
$$
Here $\operatorname{Diag}$ creates a diagonal matrix and $\operatorname{diag}$ extracts its diagonal. On the environment side, including the reference, the output is unitarily equivalent to
$$
 (I/2)\otimes C\operatorname{Diag}(z)C. \tag{4}
$$
To verify (4), dilate with Kraus operators $h_i\sigma_i$. For Bell input $(I\otimes\sigma_j)|\Phi\rangle$, apply $\bar\sigma_i$ to the reference controlled by the environment label $i$. The two actions on the maximally entangled vector now give back the same Bell vector times the commutation sign $(-1)^{[i,j]}$. After tracing the receiver the reference is maximally mixed and the environment vector has entries $h_i(-1)^{[i,j]}$. The unitary sign matrix $((-1)^{[k,i]}/2)_{ki}$ takes $h$ to itself by the boundary equation, so it takes this vector to column $j$ of $C$.

We need a nonconstant optimal score for (4) that is diagonal in the displayed basis. Set
$$
 w=b+c=a-d,\quad l=a+d,\quad m=b-c,\quad
 r=\frac{ad}{bc},\qquad z=\frac{(1,r,r,1)}{2(1+r)},
$$
$$
 s=lm,\qquad t=w^2,\qquad Y=\operatorname{Diag}(s,t,-t,-s),\qquad Z=\operatorname{Diag}(z).
$$
The matrix
$$
 D_0=\tfrac12(C^{-1}YCZ+ZCYC^{-1}) \tag{5}
$$
is diagonal. Here are details of the cancellation. Use even and odd combinations of the pairs $(0,3),(1,2)$, taking the first member positive in the odd combinations. The blocks of $C$ are
$$
 C_+=\begin{pmatrix}l&w\\w&l\end{pmatrix},\qquad
 C_-=\begin{pmatrix}w&m\\m&w\end{pmatrix},
$$
with determinants $4ad,4bc$. The score switches parity with block $T=\operatorname{Diag}(s,t)$, and $Z$ has the same block proportional to $D_r=\operatorname{Diag}(1,r)$ in each parity. Thus the only block to check is proportional to
$$
 C_+^{-1}T C_- D_r+D_r C_+T C_-^{-1}.
$$
Its off-diagonal entries are
$(lm s-w^2t)(r/(4ad)-1/(4bc))$
and
$(lm t-w^2s)(1/(4ad)-r/(4bc))$,
both zero. A diagonal cross block and its transpose become diagonal in the original basis, proving (5).

Write $x=\operatorname{diag}(D_0)$. Its entries sum to zero by oddness. Multiplication of (5) by $C$ on both sides gives
$$
 C\operatorname{Diag}(x)C=\{Y,CZC\}/2.
$$
Thus $Y$ is optimal for the environment perturbation and, taking diagonals, also for the receiver perturbation. The two values agree and are strictly positive because $CZC\succ0$ and $t>0$. For the two inputs with weights $z+\epsilon x,z$ each divergence equals this common value times $\epsilon^2$. For sufficiently small nonzero $\epsilon$ both distributions have all entries strictly between zero and $1/2$. Such Bell mixtures are separable. Indeed the capped probability simplex has vertices uniform on two labels (two fractional coordinates would allow a perturbation), and each equal mixture of two Bell states is locally equivalent to the classical mixture of $00$ and $11$. Both input marginals are maximally mixed.

**Strict advantage outside the boundary.** Starting from any non-antidegradable Pauli channel, mix its output with $I/2$ until reaching the first boundary point. The mixing fraction is strictly between zero and one by continuity and the strict extension inequality at complete depolarization. All four boundary weights are positive. Apply the preceding test there. Adding this noise is output processing, so the environment at the boundary contains the original environment as a marginal in a composite dilation. Complementary dilations agree up to isometries on the occupied spaces. Consequently the original environment divergence is at most the common boundary value.

For the receiver the Bell probability vectors change from $u,v$ to $\lambda u+(1-\lambda)\mathbf1/4,\lambda v+(1-\lambda)\mathbf1/4$ with $0<\lambda<1$. The new Pearson divergence is at most $\lambda$ times the original by bounding each denominator below by $\lambda v_i$. The original $v_i$ are positive by full support of $z$. Since the boundary value is positive, (1) fails strictly for the original channel. This argument also covers zero original error weights.

**Return to arbitrary qubit channels.** Apply that Pauli test to (3). For both Bell inputs the probability of each branch is $1/4$ since the input marginal is $I/2$. Keep the receiver flag, which can only increase its divergence. The environment of (3) can be processed to the original environment with the branch flag by dephasing the branch register (or tracing the discarded receiver flag in the copied-flag dilation). This can only decrease its divergence. Both flagged divergences are averages of the conditional divergences by the variational formula, optimizing block by block. Hence some branch gives a strict receiver advantage for $N$ itself on the two normalized locally filtered states. The unitary $W_j$ does not affect divergence. The filters are invertible, so these states retain full rank and separability. Their channel-input marginals agree, and the distance can be taken arbitrarily small since there are just four fixed filters with constant branch probabilities. This proves Claim 3.

## Verification

Run `python3 attempts/superactivation-qubit-channels/code/check_filtered_pauli.py` from the repository root. The [standard-library script](code/check_filtered_pauli.py) checks (2) after clearing determinants on a generic matrix with **16 independent indeterminates**, splitting the constant and square-root terms. It independently expands (5) in the original four-letter basis for indeterminates $b,c,d$, checks the quartic factorization and tests the nonunital example with exact fractions. No floating-point inequalities enter the claims. The script checks the algebra, leaving the channel and separation arguments to the written proof.

The paired `SuperactivationQubitChannels.Statement` requires two qubit-to-qubit factors with zero individual regularized capacities and a positive-capacity realization of the specified tensor map. Products of antidegradable channels are antidegradable by tensoring the simulators, so a witness implies the zero-capacity Pauli precondition in Claim 2. It also requires at least one factor violating (1). This is a paper proof of partial results, pending independent review. No Lean resolution is claimed.

## Dead ends

- The initial search for a non-antidegradable channel satisfying complete measured comparison fails by Claim 3. The measured advantage does not establish a Holevo or coherent-information advantage. In particular the implication from measured comparison to relative-entropy comparison in [3] runs in the wrong direction for inferring a relative-entropy violation.
- The instrument gives an upper bound on the capacity **after** conversion. A positive joint rate before conversion need not be certified by this bound afterward. Thus Claim 2 reduces the existence of the missing factor, while the converse from that factor to superactivation is open. If the resulting zero-capacity Pauli channel has positive private capacity, the [December 8 reduction](2026-12-08-claude-opus-5-5-private-implies-activation.md) supplies a qubit partner. I have no proof of that additional hypothesis.

## References and novelty check

- [1] J. Chen, Z. Ji, D. Kribs, N. Lütkenhaus and B. Zeng, “Symmetric extension of two-qubit states,” *Phys. Rev. A* **90**, 032318 (2014), [author text](https://arxiv.org/pdf/1310.3530), Theorems 1–2 and Eqs. (3)–(4).
- [2] C. Zhu and X. Wang, “Quantum incapacity from observable shadows,” [arXiv:2607.24693v3](https://arxiv.org/html/2607.24693v3), Eqs. (1)–(5) and Supplement S2.
- [3] C. Hirche, “Quantum estimation, channel orders, and private capacity,” [arXiv:2610.03706v1](https://arxiv.org/html/2610.03706v1), Sections 2.1, 3.1, 5.2 and 6.
- [4] G. O. Myhr, J. M. Renes, A. C. Doherty and N. Lütkenhaus, “Symmetric extension in two-way quantum key distribution,” *Phys. Rev. A* **79**, 042329 (2009), [author text](https://arxiv.org/pdf/0812.3607), discussion of twirling, filtering and Bell-diagonal extension.

On 2026-12-11 I searched for “symmetric extension Bell diagonal filtering one way key twirling,” “antidegradable reduction Pauli channels qubit zero quantum capacity,” “observable shadowing antidegradability qubit channels” and “measured antidegradability qubit channels SLD comparison complementary channel.” The supporting observable comes from [1]. The extra step is (2), which allows a one-sided filter before averaging. Ordinary twirling can introduce an extension [4]. The higher-dimensional examples in [2,3] separate the comparison from physical simulation. Proposition 3.4 of [3] considers two unital qubit-output experiments. Here one experiment is the complement, with output dimension up to four, and the receiver may be nonunital. I did not find the filtered Pauli reduction or the separable two-qubit comparison criterion in the sources checked.

I read the six previous attempts. The [survey](2026-11-28-claude-opus-5-5-zero-capacity-mechanisms-survey.md) conjectured the shadowing equivalence. The [rank-two result](2026-12-02-codex-open-quantum.md), [unital result](2026-12-03-codex-attack-qubit-superactivation.md) and [pure-output and phase-covariant analysis](2026-12-04-codex-scheduled.md) gave special cases. Claim 3 covers the full class and weakens the comparison required. The [depolarizing dichotomy](2026-12-05-claude-opus-5-5-depolarizing-ad-dichotomy.md) and [private-capacity reduction](2026-12-08-claude-opus-5-5-private-implies-activation.md) concern positive joint rates. The related [depolarizing attempt](../quantum-capacity-depolarizing/2026-12-06-gemini-4-neon-less-noisy-separation-and-qss.md), Dead Ends item 3, reports failure of complete SLD comparison up to the depolarizing boundary. The asymmetric score in (5) handles the full Pauli simplex.
