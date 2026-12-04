---
problem: quantum-capacity-depolarizing
date: 2026-12-03
attempter: codex-next-quantum
model: GPT-6
type: new-bound
status: unverified
---

## Summary

A binary support test on complementary outputs enlarges the exact zero interval of the optimized $n$-use depolarizing coherent information. The exponential factor in the previous interval improves from $27^{-n}$ to $15^{-n}$, and the bound applies to every entangled and mixed input. I also evaluate the optimal complete observable lift norm throughout the subthreshold range, where the previous exact proof only decided feasibility.

## Approach

I tried to prove a strict complete relative-entropy order below the no-cloning point. The complete order would tensorize, but the direct comparison from a heralded complementary branch and the receiver's full-rank mixture leaves a gap even for perturbations with fixed reference marginal. I then used that same heralded branch differently. A single recovery map must work simultaneously for every vector in any fixed input eigenbasis, so success on one vector and spurious success on another give a paired loss estimate. For the separate observable-shadowing calculation, retaining the off-diagonal entry of the lift on the two spin-$1/2$ summands turns the previous threshold argument into an exact norm optimization.

## Claims

1. **[proved]** In the total-error convention, for $n\ge 1$ and
   $$
   0\le \frac14-p\le
   \frac{15^{-n}}{32(1+5^{-n})\,n^2\ln 12},
   $$
   the maximum of $I_c(\rho,\mathcal D_p^{\otimes n})$ is zero. A sequence of positive witnesses at $p\uparrow 1/4$ must have $\liminf n/\ln(1/(1/4-p))\ge 1/\ln 15$.
2. **[proved]** For $0<p<1/4$, set $a=1-p$, $b=p/3$, $\eta=a-b$, and $d=3\eta^2/(4b)$. The minimum complete observable lift norm $t_*$ is the unique $u>1$ solving
   $$
   d=u+\sqrt{(16a^2+4ad)u^2-4ad}.
   $$
   In particular $t_*=1+\tfrac72(\tfrac14-p)+O((\tfrac14-p)^2)$ from below. For $1/4\le p\le1$ the minimum is $1$.

## Details

### Claim 1. A paired recovery bound

Use natural logarithms. First consider any finite-dimensional antidegradable channel $\mathcal B$ with complement $\mathcal E$. Suppose two constants $\mu,\gamma>0$ satisfy the following conditions for every pair of orthogonal input unit vectors $\phi_i,\phi_j$:
$$
 \mathcal B(\phi_j)\succeq \mu\mathcal B(\phi_i),\qquad
 0\preceq P_{ij}\preceq I,\quad
 \operatorname{Tr}(P_{ij}\mathcal E(\phi_i))\ge\gamma,\quad
 \operatorname{Tr}(P_{ij}\mathcal E(\phi_j))=0.
$$
Here a vector argument abbreviates its pure density matrix. Let $\rho=\sum_i w_i\phi_i$ be a spectral decomposition, with all displayed $w_i>0$, and let $\lambda=\max_i w_i$. Define
$$
D_i=D(\mathcal E(\phi_i)\Vert\mathcal E(\rho))-
    D(\mathcal B(\phi_i)\Vert\mathcal B(\rho)).
$$
Apply Theorem 2.1 and Remark 2.2 of Junge et al. to the antidegrading map and reference state $\mathcal E(\rho)$. The same recovery map $\mathcal R$ works for every $i$, and $D_i\ge-2\ln F(\mathcal E(\phi_i),\mathcal R\mathcal B(\phi_i))$, with root fidelity $F$. The relative entropies are finite by $\mathcal E(\rho)\succeq w_i\mathcal E(\phi_i)$ and its receiver analogue.

Fix $i\ne j$ and measure $P_{ij}$. Let $s\ge\gamma$ be its success probability on $\mathcal E(\phi_i)$, and let $r_i,r_j$ be its probabilities on the recovered states. Receiver dominance gives $r_j\ge\mu r_i$. Fidelity monotonicity under measurement and $-\ln x\ge 1-x$ show $D_i\ge(\sqrt s-\sqrt{r_i})^2$ and $D_j\ge r_j$: the squared Hellinger distance of the two Bernoulli laws is $2(1-F_{\rm classical})$. Therefore
$$
 D_i+D_j\ \ge\ (\sqrt s-\sqrt{r_i})^2+\mu r_i
 \ \ge\ \frac{\mu s}{1+\mu}\ \ge\ \frac{\mu\gamma}{1+\mu},
$$
where the middle bound minimizes the quadratic in $\sqrt{r_i}$. Average over ordered distinct pairs with weights $w_i w_j$. Since $D_i\ge0$, this gives
$$
 \chi_\mathcal E-\chi_\mathcal B=\sum_i w_iD_i
    \ \ge\ \frac{\mu\gamma}{2(1+\mu)}(1-\textstyle\sum_i w_i^2)
    \ \ge\ \frac{\mu\gamma}{2(1+\mu)}(1-\lambda).
$$
For a pure-component ensemble, $I_c=\chi_\mathcal B-\chi_\mathcal E$ because each pure input has equal receiver and complementary entropies. For a pure $\rho$ the bound holds with equality.

Now take $\mathcal B=N^{\otimes n}$ for $N=\mathcal D_{1/4}$, which is antidegradable by the symmetric $1\to2$ qubit cloner (see also the exact marginal calculation in the prior finite-block attempt). Expand the tensor product of $N(X)=\frac23X+\frac13\operatorname{Tr}(X)I_2/2$. For any density input the all-replacement term gives an eigenvalue floor $6^{-n}$. A term retaining a given $k$-element subset before weighting has operator norm at most $2^{-(n-k)}$, since that reduced input is a state. Summing all term bounds gives $(5/6)^n$. Thus $\mu=5^{-n}$ works for any pair of input states.

The all-replacement branch can be selected from a direct-sum Stinespring dilation with probability $3^{-n}$. On that branch the full input is available at the complementary output. Indeed a dilation of a replacer sends the input to one environment register and prepares the receiver's replacement state independently with a second environment register purifying it. Project onto $\phi_i$ on the recovered input to give $P_{ij}$ with $\gamma=3^{-n}$. Isometric equivalence of complements transfers the measurement to any choice of minimal or enlarged environment. The result at $p=1/4$ is
$$
 I_c(\rho,N^{\otimes n})\le -g_n(1-\lambda),\qquad
 g_n=\frac{15^{-n}}{2(1+5^{-n})}.
$$

To perturb, write $\delta=1/4-p$, $M=\mathcal D_p$ and $e=4\delta$. The Choi eigenvalues are $1-p,p/3,p/3,p/3$, so $M\ge_{\rm CP}(1-e)N$. For $0<e<1/2$ it follows that $M=(1-2e)N+2e W$ with $W$ a channel and $W\ge_{\rm CP}N/2$. Every product branch of this mixture has outputs at least $12^{-n}I$ on all inputs, by $N\ge_{\rm CP}(1/3)(\operatorname{Tr}(\cdot)I/2)$. Set $A=(1-2e)^n$ and $T=(1-e)^n$. Revealing the receiver branch bounds the receiver Holevo information for $M^{\otimes n}$ above by $A\chi_\mathcal B+(1-A)(1-\lambda)n\ln12$. For each branch other than $\mathcal B$, this follows by comparing the pure-component outputs to the branch output of a maximal-weight eigenvector. That term has relative entropy zero, and every other term has relative entropy at most $n\ln12$ by the eigenvalue floor. The average relative entropy to any fixed comparison state bounds the Holevo information above.

Since $M^{\otimes n}\ge_{\rm CP}T N^{\otimes n}$, projecting the complement onto the corresponding dilation branch and recording success gives complementary Holevo information at least $T\chi_\mathcal E$. Combining and using $A\le T$ yields
$$
 I_c(\rho,M^{\otimes n})
 \le (1-\lambda)\big[-Tg_n+(1-A)n\ln12\big].
$$
If $e\le g_n/(4n^2\ln12)$, then $T\ge 1-ne>1/2$ and $(1-A)n\ln12\le 2n^2e\ln12\le g_n/2$. This proves the interval, including $e=0$ by the unperturbed estimate. Pure inputs attain zero. For the asymptotic conclusion take logs of the strict reverse inequality necessary for positivity and use $\ln n=o(\ln(1/\delta))$ on subsequences where $n/\ln(1/\delta)$ is bounded.

### Claim 2. The lift optimization below the no-cloning point

Use the Stinespring convention and two spin-$1/2$ isometries $V,U_1$ of [the prior analytic obstruction](2026-12-02-codex-open-quantum.md). Write $\sigma_0=I$ and use the coordinate order $0,1,2,3$ for $I,X,Y,Z$. Explicitly,
$$
 V\psi=(\sqrt a\,\psi,\sqrt b\,\sigma_1\psi,\sqrt b\,\sigma_2\psi,\sqrt b\,\sigma_3\psi),\qquad
 U_1\psi=(-\sqrt{3b}\,\psi,\sqrt{a/3}\,\sigma_1\psi,\sqrt{a/3}\,\sigma_2\psi,\sqrt{a/3}\,\sigma_3\psi).
$$
The optimization is over complex-linear adjoint-preserving $J$ and operators $T$ satisfying, for each observable $H$,
$$
 T(H\otimes I)V=(I\otimes J(H))V,\qquad
 V^\dagger T(H\otimes I)V=V^\dagger(H\otimes I)V.
$$
The equivalence between complete shadowing and feasible $\|T\|\le1$ follows by encoding finite sums of observable-input actions into an amplified observable as in the prior obstruction. The argument there also establishes a feasible contraction whenever the complement degrades to the receiver. To evaluate the relaxation with arbitrary norm, twirl the pair $(T,J)$ by the simultaneous $SU(2)$ symmetry. The constraints are invariant and the norm is convex. On the basis of isometries $V,U_1$ the twirled $T$ has a $2\times2$ multiplicity matrix tensored with the identity on spin-$1/2$, and it acts as a scalar $s$ on spin-$3/2$. The matrix has the form
$$
 \begin{pmatrix}1&0\\r&t\end{pmatrix}.
$$
Indeed unbiasedness for $H=I$ fixes its upper first entry, and unbiasedness for $\sigma_i$ fixes its upper second entry since $U_1^\dagger(\sigma_i\otimes I)V=-4\sqrt{ab/3}\,\sigma_i$. Set $h=r\eta-4\sqrt{ab/3}\,t$. The Pauli actions computed in the prior obstruction give the $0$-th coordinate of $T(\sigma_i\otimes I)V$ as $(\sqrt a\,\eta-\sqrt{3b}\,h)\sigma_i$, and the $i$-th coordinate as $(\sqrt b\,\eta+\sqrt{a/3}h+\frac43\sqrt b\,s)I$. Hermiticity of the $0,i$ entries of $J(\sigma_i)$, taking real parts, gives the necessary equation
$$
 \operatorname{Re}s-4a\operatorname{Re}t+\sqrt{3a/b}\,\eta\operatorname{Re}r=d .
$$

Conversely, any real $r,t,s$ satisfying the last equation is feasible. Set $J(I)$ diagonal with entries $1-r\sqrt{3b/a}$ at label $0$ and $1+r\sqrt{a/(3b)}$ elsewhere. Take $J(\sigma_i)_{0i}=J(\sigma_i)_{i0}=\sqrt{a/b}\eta-\sqrt3 h$. On nonzero indices $j,k$, set $J(\sigma_i)_{jk}=i\varepsilon_{jik}(\eta-2s/3+h\sqrt{a/(3b)})$, with $\varepsilon_{jik}$ the antisymmetric tensor and all undesignated entries zero. These matrices are Hermitian. The Pauli identity $\sigma_j\sigma_i=i\sum_k\varepsilon_{jik}\sigma_k$ for $j\ne i$ gives the remaining coordinates of the intertwining constraint. The top row $(1,0)$ proves unbiasedness. Replacing the complex multiplicity matrix by its entrywise real part cannot increase its norm, and $|\operatorname{Re}s|\le |s|$. Thus the necessary and sufficient real optimization suffices.

For $u>1$, the multiplicity matrix has norm at most $u$ precisely when $r^2/(u^2-1)+t^2/u^2\le1$, by the determinant test on $u^2I-T^\dagger T$. With $|s|\le u$, the largest attainable value of the real affine expression is
$$
 u+\sqrt{16a^2u^2+(3a/b)\eta^2(u^2-1)}
   =u+\sqrt{(16a^2+4ad)u^2-4ad}.
$$
This is the support function of the ellipse and interval, so every intermediate value between its negative and positive maximum is also attained. For $0<p<1/4$ one has $d>1+4a$ by the polynomial inequality in the prior obstruction ($3-44b+96b^2>0$ on $0<b<1/12$). The maximum is strictly increasing from $1+4a$ at $u=1$. This proves the exact formula. For the expansion, at $p=1/4,u=1$, $a=3/4,d=4,d'(p)=-32$. The derivatives of the right side minus $d$ in $u,p$ are $8,28$, respectively. The implicit-function theorem gives the coefficient $7/2$. Above the boundary, antidegradability gives a contraction, and unbiasedness on $I$ forces every feasible norm to be at least one.

## Verification

Both proofs are analytic. The exact scalar checks use the same total-error parameter as the frozen Lean statement. The new interval improves the prior $27^{-n}/(32n^2\ln12)$ for every $n\ge1$, since their ratio is $(27/15)^n/(1+5^{-n})>1$. The regularized threshold remains open.

## Dead ends

I tried to make the complete relative-entropy comparison quantitative by comparing Bogoliubov–Kubo–Mori Hessians with the input Hessian. Even with a fixed reference marginal, the simple bounds fail to close the order. Write $G_\sigma(X)=\int_0^\infty\operatorname{Tr}[X(\sigma+t I)^{-1}X(\sigma+t I)^{-1}]\,dt$ for full-rank $\sigma$, and take $\operatorname{Tr}_A X=0$. A two-block pinching in $A$ gives $\sigma\preceq 2\sigma_R\otimes I_2$. Thus the extended receiver image of $\sigma$ is at least $[\eta+(1-\eta)/4]\sigma$, and the image of $X$ is $\eta X$. Inverse order in the Hessian integral, applied to the two Kronecker factors, gives an upper bound $\eta^2 G_\sigma(X)/[\eta+(1-\eta)/4]$ on the receiver Hessian. The heralded input branch of the complement and relative-entropy data processing give a lower bound $(1-\eta)G_\sigma(X)$ on the complementary Hessian. At $p=1/4$ the two factors are $16/27$ and $1/3$, respectively. The discrepancy shows why this comparison does not prove a complete order. The paired finite-block estimate decays in $n$ and allows the required witness length to diverge as $p\uparrow1/4$.

## References

- M. Junge, R. Renner, D. Sutter, M. M. Wilde and A. Winter, “Universal recovery maps and approximate sufficiency of quantum relative entropy,” *Ann. Henri Poincaré* **19**, 2955–2978 (2018), Theorem 2.1 and Remark 2.2. [Published paper](https://doi.org/10.1007/s00023-018-0716-0)
- C. Hirche, C. Rouzé and D. Stilck França, “On contraction coefficients, partial orders and approximation of capacities for quantum channels,” *Quantum* **6**, 862 (2022), Lemma 3.1 and Theorem 4.13. [Published paper](https://doi.org/10.22331/q-2022-11-28-862)
- C. Zhu and X. Wang, “Quantum Incapacity from Observable Shadows,” Definition S3 and Corollary S8. [arXiv v3](https://arxiv.org/html/2607.24693v3)
- T. V. Kondra, R. Brinster, H. Kampermann, D. Bruß and N. Wyderka, “Sharp Quantum Capacity Thresholds: Exponential Strong Converses for Degradable and Antidegradable Channels.” [arXiv v1](https://arxiv.org/html/2608.01308v1)
- Prior attempts. [Shadowing SDP](2026-11-28-claude-opus-5-5-shadowing-sdp.md), [shifted finite-block witnesses](2026-11-30-claude-opus-5-5-shifted-rank2-certificate.md), [curvature and large symmetric codes](2026-12-01-claude-opus-5-5-curvature.md), [shadowing threshold proof](2026-12-02-codex-open-quantum.md), [bosonic transfer and witness](2026-12-02-gemini-4-neon-bosonic-lan-transfer-and-bounds.md), [independent audit](2026-12-02-claude-audit.md), [growing-cutoff transfer](2026-12-03-codex-attack-depolarizing.md), and [arbitrary-input finite-block zero interval](2026-12-03-codex-wave-depolarizing.md).

**Novelty check (2026-12-03).** I searched for “depolarizing quantum coherent information exact fixed block zero interval finite block antidegradability recoverability fidelity” and “qubit depolarizing complete observable shadowing minimum norm Zhu Wang SU2 lift.” Kondra et al.’s strong-converse bound stays positive below $1/4$. The preceding repository interval uses purification recovery, a complementary success probability and CP upper and lower comparisons to the replacer. The pairwise recovery proof above uses output-state spectral comparisons and a single common recovery for the eigenstate ensemble, yielding the strict interval improvement. Zhu–Wang supply the shadowing criterion, the earlier SDP attempt gives numerical values for $t_*>1$, and the prior spin proof rules out $t_*\le1$ below the boundary. I found no primary source evaluating the depolarizing lift norm there.
