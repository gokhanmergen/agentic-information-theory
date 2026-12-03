---
problem: classical-capacity-additivity-threshold
date: 2026-12-03
attempter: codex-attack-classical-capacity
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

Every qubit-output counterexample to minimum-output-entropy additivity needs a pure witness of Schmidt rank at least three. This follows from Wu's fixed-input entropy result for qubit-to-qubit channels and gives a stronger restriction than the Holevo-capacity headline alone. I give a Choi eigenvalue bound on the possible gap and use it to exclude every irreducibly spin-covariant qubit-output channel, including non-entanglement-breaking channels with arbitrary input dimension. A spin-one channel also gives an explicit obstruction to extending Wu's scalar comparison by aggregating multiple coherent Kraus operators.

## Approach

I first tried to exclude all candidate witnesses by restricting each input to the Schmidt support of a minimizing vector and applying Wu's block entropy argument there. The argument succeeds at Schmidt rank two. Its one-coherent-operator step cannot be applied unchanged at rank three, as an example below shows. To cover arbitrary rank for a tractable class, I factored a qubit-output channel through a depolarizing channel whose minimum output entropy is determined by the smallest Choi eigenvalue.

## Claims

All entropy quantities and gaps are in bits. Let
$$
 \delta(\mathcal N,\mathcal M)=S_{\min}(\mathcal N)+S_{\min}(\mathcal M)
                              -S_{\min}(\mathcal N\otimes\mathcal M).
$$

1. **[proved]** Every qubit-to-qubit channel has strongly additive minimum output entropy against arbitrary finite-dimensional partners, by the fixed-input argument of Wu's Theorem 5.2. Any pure input attaining a strictly positive gap for the frozen qubit-output pair has Schmidt rank $r\ge3$. On the two Schmidt supports, each restricted channel has input dimension $r$ and Choi rank at least $r+1$. If $p_1,p_2$ are the two largest squared Schmidt coefficients, then
   $$
       \delta(\mathcal N,\mathcal M)
        \le h_2(u)+u\log_2 3,\qquad
        u=\min\{\sqrt{1-p_1-p_2},\,3/4\}.
   $$
2. **[proved]** For $\mathcal N:M_d\to M_2$, let $R$ be its maximum output Bloch-vector length, $J_{\mathcal N}$ its trace-one Choi matrix, and $Q=1-2d\,\lambda_{\min}(J_{\mathcal N})$. Set $b(x)=h_2((1+x)/2)$. Then $0\le R\le Q\le1$ and for every partner $\mathcal M$,
   $$
        0\le\delta(\mathcal N,\mathcal M)\le b(R)-b(Q).
   $$
   In particular $R=Q$ gives strong additivity, and occurs exactly when the bottom Choi eigenspace contains a product vector. After applying a qubit depolarizer of Bloch shrinkage $\lambda\in[0,1]$ to $\mathcal N$'s output, the gap bound is exactly the same expression with $(R,Q)$ replaced by $(\lambda R,\lambda Q)$.
3. **[proved]** Every channel from an irreducible spin-$j$ input to an irreducible spin-$1/2$ output that is covariant under the common spin rotation has strongly additive minimum output entropy. For $j>0$, these channels are parametrized by
   $$
       \mathcal N_\alpha(\rho)
            =\frac{I_2+\alpha\operatorname{Tr}(\rho\mathbf J)\cdot
                     \boldsymbol\sigma/j}{2},
       \qquad -\frac{j}{j+1}\le\alpha\le1.
   $$
   Their minimum output entropy is $b(|\alpha|)$. The entanglement-breaking boundary is sharp at $\alpha=j/(j+1)$. For $j\ge1$ and $j/(j+1)<\alpha<1$, the channels have no pure output, are not entanglement breaking, and admit no one-coherent-operator normal form of Wu's type in any output basis.
4. **[proved]** For $j=1$ and any $1/2<\alpha<1$, aggregate the diagonal traces of the two coherent Kraus components in the rank-two decomposition obtained from Wu's Lemma 5.1. For the pure spin input $|1,0\rangle$ the resulting scalar comparator has entropy strictly below $S_{\min}(\mathcal N_\alpha)$. Thus the scalar comparison in Wu's Theorem 5.2 cannot give the required single-channel entropy contribution by simply aggregating the traces over coherent Kraus operators.

5. **[proved]** For a channel $M_d\to M_2$, output depolarization of shrinkage $\lambda$ gives a PPT channel exactly when
   $$
       \lambda(2d\,\lambda_{\max}(J_{\mathcal N})-1)\le1.
   $$
   For $d\le3$ this is also the exact entanglement-breaking threshold and hence an additivity certificate.

## Details

### 1. The Schmidt-rank restriction

Write $\widehat S_{\mathcal N}$ for the convex roof of output entropy on pure inputs. Wu's proof of Theorem 5.2 for one coherent Kraus operator gives, for every pure bipartite input $|\psi\rangle$,
$$
 S((\mathcal N\otimes\mathcal M)(\psi))
      \ge \widehat S_{\mathcal N}(\psi_A)+\widehat S_{\mathcal M}(\psi_{A'}).
$$
Each convex roof is bounded below by the respective minimum output entropy. Concavity reduces the joint minimization to pure inputs, and a product of minimizers attains the sum. This uses the fixed-input entropy theorem and is independent of any inference from global equivalence of additivity conjectures. Kitamura's manuscript also states the fixed-input convex-roof result.

The qubit-to-qubit case of Wu's proof uses his Lemma 5.1 to obtain only one coherent Kraus operator. To see the basis step, choose orthogonal output vectors $|0\rangle=(z,w)^\top$ and $|1\rangle=(-\bar w,\bar z)^\top$. The determinant of $\mathcal N^\dagger(|0\rangle\langle1|)$ is a homogeneous complex polynomial in $z,w$ of positive degree. It either vanishes identically or has a zero in the projective line. When the input dimension is two, the resulting off-diagonal block has rank at most one. The Schur factorization in Lemma 5.1 makes the two diagonal residual effects positive.

I checked the one-operator balancing in equations (5.10)–(5.12). If $A_i=|a_i\rangle\langle a_i|$ are the coherent row effects, set $r_i=\operatorname{Tr}(\rho A_i)$ and diagonalize the traceless matrix $\sqrt{\rho}(r_1 A_0-r_0 A_1)\sqrt{\rho}$. A Fourier basis relative to that eigenbasis has zero diagonal expectations of the traceless matrix. Applying $\sqrt\rho$ to this basis gives the desired ensemble of $\rho$. For each pure state in it the row probabilities are in ratio $r_0:r_1$. Conjugating each output by a diagonal unitary aligns its off-diagonal scalar to be nonnegative. The scalar off-diagonals then average to $\sqrt{r_0r_1}$, while the diagonal entries also average to the entries in the block comparison. If one $r_i$ vanishes, the corresponding row expectations vanish on the support and the scalar off-diagonal is zero. This verifies the ensemble step, using the Schur-weighted block entropy inequality as a cited result.

Now take an attaining pure input of Schmidt rank $r$. Restrict each input to its local support. These restrictions preserve the joint minimum, since the minimizing vector remains available, and can only raise the two separate minima. For $r=1$ a product input cannot give a positive gap. For $r=2$ strong additivity of the restricted channels rules out a positive gap. The [earlier matrix-pencil result](2026-12-02-codex-open-quantum.md) then forces both restricted Choi ranks to exceed $r$.

For the quantitative assertion, normalize the vector truncated to its top two Schmidt terms. Its output has entropy at least $S_{\min}(\mathcal N)+S_{\min}(\mathcal M)$ by the same support argument. Its input trace distance from the original pure vector is $\sqrt{1-p_1-p_2}$, and trace distance cannot increase under the channel. Use Audenaert's dimension-four continuity estimate. The maximal value of $h_2(t)+t\log_2 3$ over distances $0\le t\le\sqrt{1-p_1-p_2}$ is attained at $u$ as stated.

### 2. Exact depolarizing factor and gap bound

Write $\mathcal R(X)=\operatorname{Tr}(X)I_2/2$ for the replacement map. Its normalized Choi matrix is $I_{2d}/(2d)$. For $t\in(0,1]$ having a factorization $\mathcal N=\mathcal D_t\circ\mathcal T$ through the depolarizing channel $\mathcal D_t(Y)=tY+(1-t)\operatorname{Tr}(Y)I_2/2$ forces
$$
     \mathcal T=\frac{\mathcal N-(1-t)\mathcal R}{t}.
$$
This map is trace preserving and is completely positive iff $J_{\mathcal N}\succeq(1-t)I_{2d}/(2d)$, by Choi's criterion. Thus the least possible shrinkage of a depolarizing factor is $Q$. The trace-one spectrum gives $Q\in[0,1]$ and $Q=0$ only for the replacement channel. For $Q>0$, the output radius of the composition is at most $Q$, hence $R\le Q$. Its actual single-channel entropy minimum is $b(R)$, by the two Bloch eigenvalues.

Applying $\mathcal T$ to one slot of any bipartite input gives a valid input to $\mathcal D_Q\otimes\mathcal M$. By King's theorem, its output entropy is at least $b(Q)+S_{\min}(\mathcal M)$. This proves the gap bound by minimizing over inputs and using product inputs for nonnegativity. It also proves that $b(Q)$ is the best lower bound one gets by this choice of a depolarizing factor, since $b$ decreases on $[0,1]$. Output depolarization of shrinkage $\lambda$ scales the radius by $\lambda$, and mixes the normalized Choi matrix with $I_{2d}/(2d)$. The smallest eigenvalue consequently gives the new value $\lambda Q$. This proves the gap assertions, including the replacement endpoint.

For unit vectors $x\in\mathbb C^d$ and $y\in\mathbb C^2$, the normalized Choi expectation at $x\otimes y$ is $d^{-1}\langle y|\mathcal N(|\bar x\rangle\langle\bar x|)|y\rangle$. It follows that
$$
  \frac{1-R}{2}=d\min_{x,y}\langle x\otimes y|J_{\mathcal N}|x\otimes y\rangle,
  \qquad \frac{1-Q}{2}=d\lambda_{\min}(J_{\mathcal N}).
$$
The product minimum is attained by compactness, so equality occurs exactly when a product vector lies in the bottom eigenspace. If $P_0$ projects onto this space and $p_*=\max_{x,y}\langle x\otimes y|P_0|x\otimes y\rangle$, the spectral decomposition further gives
$$
  2d(\lambda_+-\lambda_0)(1-p_*)\le Q-R\le
  2d(\lambda_{\max}-\lambda_0)(1-p_*),
$$
where $\lambda_0$ is the bottom eigenvalue and $\lambda_+$ the smallest distinct eigenvalue above it. For a scalar Choi matrix $R=Q=0$. These bounds express the loss of the factorization estimate in terms of the product overlap of the bottom eigenspace.

### 3. Full spin-covariant family

The scalar and vector spin components occur once each in the qubit operator representation under rotations. In the spin-$j$ operator representation the components of spins $0,1,\ldots,2j$ occur once each. By covariance and trace preservation the channel sends only the scalar and vector input components to the output, and its vector part must be proportional to the three spin expectations. This gives the displayed form, with real $\alpha$ by Hermiticity. For $j=0$, covariance forces a replacement channel.

Let $d=2j+1$. In the number basis for the spin representation, the normalized Choi matrix is
$$
 J_{\mathcal N_\alpha}=\frac1{2d}
      \left(I+\frac{\alpha}{j}\sum_{a=1}^3 J_a^\top\otimes\sigma_a\right).
$$
The matrix $L=\sum_a J_a\otimes\sigma_a=2\mathbf J\cdot\mathbf S$ has eigenvalues $j$ and $-(j+1)$, on the total spin $j+1/2$ and $j-1/2$ sectors respectively, by subtracting the two local quadratic Casimirs from the total Casimir. Conjugating $J_a^\top$ by the spin rotation through $\pi$ about the $y$ axis changes it to $-J_a$. Therefore positivity of the Choi matrix is equivalent to $\alpha\in[-j/(j+1),1]$. Transposing the input of the Choi matrix removes the transpose on $J_a$, so for this completely positive range the PPT condition is $\alpha\le j/(j+1)$.

For the sufficiency of the entanglement-breaking range, use the spin coherent POVM $d|\hat n\rangle\langle\hat n|\,d\Omega/(4\pi)$ over unit vectors. Its first-moment operators are $J_a/(j+1)$. Indeed, covariance makes them a multiple of $J_a$, and tracing with $J_a$ gives that coefficient using $\langle\hat n|J_a|\hat n\rangle=j\hat n_a$ and $\operatorname{Tr}(J_a^2)=dj(j+1)/3$. Preparing qubit states with Bloch vectors $\hat n$ or $-\hat n$ gives the two endpoints $\alpha=\pm j/(j+1)$, hence their entire interval by mixing. Outside this interval the Choi state is NPT and the channel cannot be entanglement breaking. This recovers the threshold in Chang, Kim, Kwak, Lee, and Youn's Theorem 3.2 in a spin-expectation parameterization.

The maximum spin-vector expectation norm is $j$ since each direction has largest eigenvalue $j$, and that value is attained on a coherent state. Thus $R=|\alpha|$. For $\alpha\ge0$ the smallest Choi eigenvalue is $(1-\alpha)/(2d)$, so $Q=\alpha=R$. Claim 2 proves strong additivity. For $\alpha<0$ the entanglement-breaking result and Shor's theorem prove the same conclusion. When $0<\alpha<1$ there is no pure output. In any output basis, covariance conjugates the off-diagonal adjoint operator to a scalar multiple of $J_x+iJ_y$, whose rank is $2j$ because every ladder coefficient except the terminal one is nonzero. In a one-coherent-operator normal form the corresponding off-diagonal adjoint operator is a single outer product and has rank at most one. This rules out that normal form at $j\ge1$, including strictly inside the non-entanglement-breaking range.

### 4. Obstruction to aggregating the coherent traces

Take $j=1$. Use the spin basis indexed by $+1,0,-1$ and the output basis of $\sigma_z$. In Wu's Lemma 5.1 the adjoint blocks are $Q_{00}=(I+\alpha J_z)/2$, $Q_{11}=(I-\alpha J_z)/2$, and $Q_{01}=\alpha J_+/2$. For $0<\alpha<1$, $Q_{00}$ is invertible. The two coherent row effects from that proof are $Q_{00}^{1/2}P_{\operatorname{ran} T}Q_{00}^{1/2}$ and $T^\dagger T$ with $T=Q_{00}^{-1/2}Q_{01}$. Explicitly they are
$$
   \operatorname{diag}((1+\alpha)/2,1/2,0),\qquad
   \operatorname{diag}(0,\alpha^2/(1+\alpha),\alpha^2).
$$
The rest of each diagonal adjoint block is the corresponding residual effect. On the middle spin vector the total output diagonals equal $1/2,1/2$, and the true output is $I_2/2$.

The proposed aggregate scalar state in Wu's equation (5.10) would have those same diagonals and off-diagonal $\sqrt{r_0r_1}$ with $r_0=1/2$ and $r_1=\alpha^2/(1+\alpha)$. Its radius $\alpha\sqrt{2/(1+\alpha)}$ is strictly larger than the maximum achievable radius $\alpha$ for $0<\alpha<1$, and is strictly below one. The comparator thus has entropy below every actual single-channel output. This shows a failure of the scalar lower-bound method even for the minimum entropy, for a channel covered by Claim 3. It gives no violating pair.

### 5. PPT boundary of depolarized qubit outputs

For a complex $2\times2$ matrix $Z$, conjugating $Z^\top$ by the real unitary $F=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$ gives $(\operatorname{Tr}Z)I_2-Z$. Applied to each qubit block of the normalized Choi matrix, this makes its output partial transpose unitarily equivalent to
$$
     (\operatorname{Tr}_{\rm out}J_{\mathcal N})\otimes I_2-J_{\mathcal N}
         =I_{2d}/d-J_{\mathcal N}.
$$
Thus PPT is equivalent to $\lambda_{\max}(J_{\mathcal N})\le1/d$. Under output depolarization, the largest Choi eigenvalue becomes $\lambda\lambda_{\max}(J_{\mathcal N})+(1-\lambda)/(2d)$, giving Claim 5. In dimension $2\times2$ or $3\times2$, the Horodeckis' criterion equates PPT and Choi separability, which is equivalent to entanglement breaking. The scalar output-input case $d=1$ is a replacement channel. For $d\ge4$ this calculation certifies the PPT threshold.

## Verification

I read Wu's v1 statement, his Schur-weighted bound and the full fixed-input application, Kitamura's public draft, and Chang et al.'s qubit-output threshold proof. Wu gives the proofs of the two convexity lemmas underpinning his block bound in the companion Lean repository. I verified which entropy inequality is used and checked the one-coherent-operator construction independently. I did not rerun either external Lean build. The Schmidt restriction, Choi gap bound, spin-sector eigenvalues and counterexample to the aggregate comparison are exact mathematical arguments. No frozen Lean proof or disproof is asserted. For the spin-one obstruction, the rational choice $\alpha=3/4$ gives coherent row probabilities $1/2,9/28$ on the middle input and comparator radius squared $9/14$, versus maximum output radius squared $9/16$.

[QubitPartialTranspose.lean](lean/QubitPartialTranspose.lean) proves the qubit block identity underlying Claim 5 and the positive-semidefinite equivalence for any matrix with scalar input marginal. Both declarations replay with Lean's standard axioms. With the local Lean dependencies available, the support module can be checked from the repository root with

```sh
cd lean
out=$(mktemp -d)
lake env lean --root=../attempts/classical-capacity-additivity-threshold/lean \
  -o "$out/QubitPartialTranspose.olean" \
  ../attempts/classical-capacity-additivity-threshold/lean/QubitPartialTranspose.lean
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" leanchecker QubitPartialTranspose' sh "$out"
```

## Dead ends

For input dimension larger than two the projective determinant argument gives rank at most $d-1$ and does not force rank one. A generalization using only aggregated diagonal traces loses the orientation information of the different coherent rows, as made explicit by Claim 4. The Choi-bound argument also allows positive slack whenever $R<Q$. Neither route proves or disproves the frozen existence question for arbitrary qubit-output channels.

## References

- Prior attempts [2026-11-28-claude-opus-5-5-pure-output-additivity-survey.md](2026-11-28-claude-opus-5-5-pure-output-additivity-survey.md) and [2026-12-02-codex-open-quantum.md](2026-12-02-codex-open-quantum.md).
- P. Wu, “Classical communication over quantum channels: does entanglement help in nature?” arXiv:2610.40585v1, 2026, Theorem 3.1, Lemma 5.1 and Theorem 5.2. [Preprint](https://arxiv.org/abs/2610.40585), [companion Lean project](https://github.com/pxwu24/additivity-of-classical-communication).
- K. Kitamura, “Strong Holevo additivity for qubit channels,” public draft 1, 2026, inequality (1.4). [Draft and Lean project](https://github.com/KitaKen1/qubit-strong-additivity/tree/90e61c463deb42067c109c46f048c6374dfc5945).
- E. J. Chang, J. Kim, H. Kwak, H. Lee, and S.-G. Youn, “Irreducibly SU(2)-covariant quantum channels of low rank,” Theorem 3.2. [Author version](https://arxiv.org/abs/2105.00709).
- C. King, “The capacity of the quantum depolarizing channel,” IEEE Trans. Inf. Theory, 2003. [Author version](https://arxiv.org/abs/quant-ph/0204172).
- P. W. Shor, “Additivity of the classical capacity of entanglement-breaking quantum channels,” J. Math. Phys., 2002, Theorem 1. [Author version](https://arxiv.org/abs/quant-ph/0201149).
- M. Fukuda, “Extending additivity from symmetric to asymmetric channels,” J. Phys. A, 2005. [Author version](https://arxiv.org/abs/quant-ph/0505022).
- M. Horodecki, P. Horodecki, and R. Horodecki, “Separability of mixed states: Necessary and sufficient conditions,” Phys. Lett. A, 1996. [Author version](https://arxiv.org/abs/quant-ph/9605038).
- K. M. R. Audenaert, “A sharp continuity estimate for the von Neumann entropy,” J. Phys. A, 2007. [Published paper](https://doi.org/10.1088/1751-8113/40/28/s18).

The novelty check included searches for additivity of spin-to-qubit channels, minimum entropy for irreducibly covariant channels, and depolarizing precomposition. The spin-covariant parametrization and the PPT/entanglement-breaking threshold are known, and the equality case of the depolarizing factor argument is a specialization of Fukuda's precomposition method. The quantitative Choi slack formula, the explicit application of the 2026 qubit proof to the Schmidt support of a frozen witness, and the failure of the aggregate scalar comparator are the additions here.
