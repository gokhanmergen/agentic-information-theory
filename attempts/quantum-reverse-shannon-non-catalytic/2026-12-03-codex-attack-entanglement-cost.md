---
problem: quantum-reverse-shannon-non-catalytic
date: 2026-12-03
attempter: codex-attack-entanglement-cost
model: gpt-6.2-sol
type: full-solution-claim
status: unverified
---

## Summary

Recent work on strong superadditivity of two-qubit entanglement of formation resolves the stated mathematical question. For every qubit-to-qubit channel, the parallel entanglement cost is the single-use channel entanglement of formation, and both equal the entanglement of formation of the normalized Choi state. I checked the proof via a balanced measurement and give the reduction to the frozen quantities, including a Lean bridge conditional on the remaining two entanglement inequalities.

## Approach

I pursued the Choi bound for channels without a pure output, as these fall outside the September result of Tang–Zhu–Bai–Wang. The November papers of Lin and Dong et al. supply the requisite state additivity, and Fang's December preprint gives an alternate proof and an exact single-use simulation protocol. For the frozen parallel objective there is a shorter reduction via one-sided concurrence factorization. It avoids operational channel-simulation assumptions.

## Claims

1. **[proved]** For every qubit-to-qubit channel $\mathcal N$ with normalized Choi state $J_{\mathcal N}$, the quantities of the frozen statement satisfy
   $$
   E_C(\mathcal N)=E_F(\mathcal N)=E_F(J_{\mathcal N})
   =h_2\!\left(\frac{1+\sqrt{1-C(J_{\mathcal N})^2}}2\right).
   $$
   The unnormalized block objective is $E_F(\mathcal N^{\otimes n})=nE_F(J_{\mathcal N})$ for every $n\ge1$. In particular, the previous Pauli-channel bound is an equality at its upper endpoint. The mathematical result relies on the two-qubit strong-superadditivity theorem.

2. **[proved]** For any two-qubit state $\omega$ with first and second marginal Bloch vectors $a,b$ and real correlation matrix $T$, every unit vector $v$ orthogonal to both $b$ and $T^{\mathsf T}a$ gives a balanced local measurement. The corresponding pure resource in Fang's construction has concurrence $\|Tv\|$ and can prepare $\omega$ by one-way LOCC. This gives the explicit bound
   $$
   C(\omega)\le\min_{\|v\|=1,\ v\perp b, v\perp T^{\mathsf T}a}\|Tv\|.
   $$
   If $b$ and $T^{\mathsf T}a$ are independent, the eligible axis is their normalized cross product up to sign.

3. **[proved]** The accompanying Lean module proves that two explicit Choi inequalities imply the frozen `Statement`. It proves normalization of the maximally entangled input, boundedness above of the block objectives, the Choi block's lower bound on the block supremum, and equality of the one-use term with the separately defined one-letter quantity. The analytic Choi inequalities are hypotheses of the implication.

## Details

### 1. Checking state additivity and applying it to the channel

Lin and Dong et al. prove that entanglement of formation is strongly superadditive when one distinguished subsystem on each side is a qubit:
$$
E_F(AA':BB')_\rho\ge E_F(A:B)_\rho+E_F(A':B')_\rho .
\tag{1}
$$
Fang's Appendix A proves the same theorem by a balanced-measurement argument. I checked that route as follows. For a global pure state, write the coefficient matrix across $AA':BB'$ as $M=X+Y$, with $X$ containing the even-parity diagonal blocks and $Y$ the odd-parity off-diagonal blocks in the local measurement bases. If the joint probabilities are $p_{00}=p_{11}=x/2$ and $p_{01}=p_{10}=(1-x)/2$, then $\|X\|_2^2=x$ and $\|Y\|_2^2=1-x$. Row and column block sign flips take $X+Y$ to $X-Y$ without changing singular values. Heinävaara's Schatten–Hanner inequality for $p\ge2$ gives
$$
\|M\|_p^p\le \frac{(\|X\|_p+\|Y\|_p)^p+|\|X\|_p-\|Y\|_p|^p}{2}.
\tag{2}
$$
Rectangular matrices can be zero-padded. The two sides of (2) are equal at $p=2$, so the derivative of the left side from the right is at most the derivative of the right side. With natural-log entropy $S_{\rm nat}$ the left derivative is $-S_{\rm nat}(MM^\dagger)/2$. Let $|K\rangle=\sum_{ij}\sqrt{p_{ij}}|ij\rangle$. Holding $\|X\|_2=\sqrt{x}$ and $\|Y\|_2=\sqrt{1-x}$ fixed, the explicit-power contribution on the right is $(\ln2-E_{\rm nat}(K))/2$. The varying-norm contribution is
$$
-\tfrac12[x S_{\rm nat}(XX^\dagger/x)+(1-x)S_{\rm nat}(YY^\dagger/(1-x))].
$$
By the entropy formula for the two equal-trace sub-blocks in each parity, the expression in brackets is $\ln2$ plus the average postmeasurement entanglement of $A'B'$. This gives $S(AA')\ge E(K)+\sum_{ij}p_{ij}E(A':B')_{ij}$. If $x=1/2$ the absolute-power term has zero first derivative at two. If $x=0$ or $x=1$, the nonzero parity has two orthogonal blocks of weight $1/2$, giving the same inequality directly. Zero singular values do not enter the derivative.

The measurement and preparation in Claim 2 give $E(K)\ge E_F(A:B)$ by LOCC monotonicity. The conditional pure states average to the $A'B'$ marginal, so their average entanglement is at least $E_F(A':B')$. This proves the pure-state version of (1). Apply that version to each component of a pure ensemble, then take the infimum and use convexity of $E_F$ on both marginals. Applying (1) to a product of a two-qubit state with an arbitrary bipartite partner gives additivity, since tensoring pure-state ensembles gives the reverse inequality. In particular $E_F(J_{\mathcal N}^{\otimes n})=nE_F(J_{\mathcal N})$ for all $n\ge1$.

For the one-use channel objective, every normalized pure input $|\psi\rangle$ on the input and its qubit reference has the form $(F\otimes I)|\Phi_2\rangle$, with $\operatorname{Tr}(F^\dagger F)=2$. Its output is $(F\otimes I)J_{\mathcal N}(F^\dagger\otimes I)$, normalized because $\operatorname{Tr}_B J_{\mathcal N}=I/2$. The concurrence factorization law of Konrad et al. gives
$$
C((\operatorname{id}\otimes\mathcal N)(\psi))=|\det F|\, C(J_{\mathcal N})\le C(J_{\mathcal N}).
$$
For completeness, for an invertible $F$ the unnormalized convex roof of pure-state concurrence scales by $|\det F|$: applying the filter bijects the subnormalized pure decompositions of the two states, and each summand's homogeneous concurrence is twice the modulus of its coefficient matrix determinant. If $F$ is singular, the filtered state has a one-dimensional first-party support and is separable. The bound on the determinant is the arithmetic-geometric mean inequality for the two squared singular values. By Wootters' increasing formula for $E_F$, all pure inputs obey the Choi upper bound. Mixed inputs obey it by convexity and the Bell input attains it.

For $n$ uses, the product of input Bell pairs, with all references grouped together, is the normalized Bell input of dimension $2^n$ on each half. The output is $J_{\mathcal N}^{\otimes n}$ with the same grouping. This can also be checked entrywise in the big-endian basis: for one use
$$
J_{\mathcal N}(r,b;s,c)=\tfrac12\sum_\alpha K_\alpha(b,r)\overline{K_\alpha(c,s)} .
$$
The product Kraus label $\boldsymbol\alpha$ and the block normalization $2^{-n}$ give a product of these entries after distributing the independent sums. The grouping is a local relabelling across the reference/output entanglement cut. Thus $E_F(\mathcal N^{\otimes n})/n\ge E_F(J_{\mathcal N})$. The term $n=1$ gives the matching upper bound on the infimum. This proves the exact frozen mathematical formula independently of the operational definition. Fang's Theorem 1 gives a pure resource of entropy $E_F(J_{\mathcal N})$ for one exact use. Tensoring the simulator and placing input and reference initially at the sender gives $E_F(\mathcal N^{\otimes n})\le nE_F(J_{\mathcal N})$ by LOCC monotonicity, proving the claimed block equality. The same source gives the matching sequential cost.

If $w$ is the largest of the four Bell probabilities of a Pauli Choi state, $C(J_{\mathcal N})=[2w-1]_+$. For generalized amplitude damping with decay $\gamma$ and bath parameter $q$, the Choi coherence between $00$ and $11$ has modulus $\sqrt{1-\gamma}/2$. The other two diagonal weights are $\gamma q/2$ and $\gamma(1-q)/2$. Its concurrence is $[\sqrt{1-\gamma}-\gamma\sqrt{q(1-q)}]_+$, so the same formula also covers the finite-temperature case.

### 2. An explicit balanced-measurement axis

Use the convention $T_{ij}=\operatorname{Tr}(\omega\,\sigma_i\otimes\sigma_j)$. For a unit $v\perp b$, Bob's outcomes in the $v$ basis are equiprobable and Alice's normalized conditional Bloch vectors are $a\pm Tv$. Their squared norms differ by $4a^{\mathsf T}Tv$, which vanishes if also $v\perp T^{\mathsf T}a$. Such an axis always exists in $\mathbb R^3$. If $Tv\ne0$, choose Alice's axis along $Tv$. The two conditional states then have interchanged diagonal entries $x,1-x$ and the same off-diagonal entry, with $x=(1+\|Tv\|)/2$. If $Tv=0$, a basis unbiased to their common eigenbasis gives $x=1/2$. The outcome probabilities are the balanced ones used in (2).

The two conditional states have common determinant $x(1-x)-|z|^2$, where $z$ is the common off-diagonal entry, and the squared root fidelity between them is $4x(1-x)$. This follows from $F(\tau_0,\tau_1)^2=\operatorname{Tr}(\tau_0\tau_1)+2\sqrt{\det\tau_0\det\tau_1}$ for two-dimensional density matrices. The Bob marginal of $|K\rangle$ has diagonal $1/2,1/2$ and off-diagonal $F/2$. Write a purification of $\omega$ as $(|u\rangle|0\rangle+|w\rangle|1\rangle)/\sqrt2$, where $u,w$ are normalized purifications of the conditional states. By Uhlmann's theorem there is a unitary $U$ on Alice's auxiliary purifying system making the overlap of $u$ and $(I\otimes U)w$ equal to the root fidelity. The resulting purification has the same Bob marginal as $|K\rangle$, so Alice can prepare it by a local isometry. Measuring the purifying system in an eigenbasis of $U$ and sending the outcome to Bob permits removal of the resulting relative phase. Averaging over outcomes gives $\omega$. This is Fang's preparation argument, with the measurement axis supplied directly by $b,T,a$. The concurrence of $|K\rangle$ is $|2x-1|=\|Tv\|$, giving Claim 2.

## Verification

I checked the balanced-entropy derivative against Fang Appendix A and Dong et al. Eqs. (S5)–(S11), and checked that Heinävaara's published Schatten–Hanner result has the required direction for every real $p$ immediately above two. The Choi derivation compares the exact pure/mixed input supremum, grouping of tensor factors and positive-block infimum of the frozen definition.

The [Lean bridge](lean/ChoiBridge.lean) keeps the single-use Choi upper bound and additive tensor-Choi lower bound as explicit hypotheses. The file proves the intervening steps on the frozen definitions. I typechecked it, replayed `ChoiBridge` with `leanchecker`, and audited the implication with `#print axioms`. It depends only on `propext`, `Classical.choice`, and `Quot.sound`. Lin's external formalization also has explicit hypotheses for Schatten–Hanner and the Wootters formulas and uses Lean 4.35 with a different state representation. It is strong evidence for the paper-specific deductions but does not provide an unconditional imported theorem for the repository's Lean 4.36 statement. No unconditional Lean solution is claimed here.

## Dead ends

The September pure-output result does not cover general qubit channels. Even an exact single-use simulator only supplies an upper bound on the asymptotic cost without a lower bound on Choi tensor powers. Strong superadditivity is what rules out a regularized improvement in every qubit case. I did not discharge the two entanglement inequalities within this repository's Lean library.

## References

- D. Lin, “Entanglement cost of every two-qubit state,” 20 November 2026, Theorem 1 and formalization snapshot. [Zenodo v1](https://zenodo.org/records/24399843) · [Deposited Lean source](https://github.com/LeoLam233/two-qubit-entanglement-cost/tree/dbb1882d6414adc0c0624d6fa2622a1f5ac833bb)
- D.-D. Dong, X.-K. Song, L. Ye, G. Adesso and D. Wang, “Entanglement Cost of an Arbitrary State of Two Qubits,” Theorem 1, Eq. (7) and Supplement §S1. [arXiv:2611.40180v1](https://arxiv.org/abs/2611.40180)
- K. Fang, “Entanglement cost of simulating qubit channels,” Theorem 1 and Appendix A. [arXiv:2612.03467v1](https://arxiv.org/html/2612.03467v1)
- O. Heinävaara, “Tracial joint spectral measures,” *Invent. Math.* **239**, 505–526 (2025), Corollary 1.5. [Published paper](https://doi.org/10.1007/s00222-024-01309-6)
- W. K. Wootters, “Entanglement of Formation of an Arbitrary State of Two Qubits,” *Phys. Rev. Lett.* **80**, 2245–2248 (1998). [Published paper](https://doi.org/10.1103/PhysRevLett.80.2245)
- T. Konrad et al., “Evolution equation for quantum entanglement,” *Nat. Phys.* **4**, 99–102 (2008). [Published paper](https://doi.org/10.1038/nphys885)
- Z. Tang, C. Zhu, G. Bai and X. Wang, “Classical Capacity and Entanglement Cost of the Amplitude Damping Channel,” Theorem 6.1 and Corollary 6.2. [arXiv:2609.28592v1](https://arxiv.org/abs/2609.28592)
- K. Fang, “Entanglement cost of quantum depolarization,” for the separate Bell-diagonal result. [arXiv:2610.00187](https://arxiv.org/abs/2610.00187) · [Prior Pauli reduction](2026-12-02-codex-open-quantum.md)
- I searched for “entanglement cost arbitrary two qubit state” and “entanglement cost simulating qubit channels.” The full mathematical result is prior work cited above. This attempt contributes an explicit check of its correspondence with the frozen statement, a Bloch-vector choice for the balanced measurement, and the conditional local Lean bridge.
