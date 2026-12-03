---
problem: quantum-squashed-entanglement-faithfulness
date: 2026-12-03
attempter: codex-attack-squashed
model: gpt-6.2-sol
type: new-bound
status: unverified
---

## Summary

The finite-dimensional target already has a kernel-checked proof with coefficient $1/(6\ln2)$. A spherical one-way measurement and a relative-entropy estimate improve the mathematical coefficient to $1/(2\ln2)$, with a stronger dimension-specific bound. The uniform second-moment constant for this spherical estimator is exact.

## Approach

I first checked the Gaussian score behind the existing proof and the measured-relative-entropy argument in the earlier attempt. Integrating the relative-entropy curvature along a mixture of the two outcome laws doubles the previously used Hellinger coefficient. Replacing the Gaussian score by its conditional average at a fixed direction improves the moment. The remaining matrix term is controlled by a weighted Gram estimate, whose equality case gives a sharp example.

## Claims

Let $d=\min(d_A,d_B)$, $T=\tfrac12\inf_{\sigma\in\mathrm{SEP}}\|\rho-\sigma\|_1$, and $E_{\rm sq}$ use bits. For $d\ge2$ set
$$
    M_d=2d-1+\frac{2(d-1)}{d(d+2)}.
$$

1. **[proved]** For every finite-dimensional bipartite state with $d\ge2$,
   $$
      E_{\rm sq}(\rho)\ge\frac{T^2}{(M_d-2T^2/9)\ln2}
                     \ge\frac{T^2}{2d\ln2}.
   $$
   If $d=1$ then $T=0$. The universal coefficient thus triples the existing frozen certificate's coefficient.
2. **[proved]** For any Hermitian contraction $H$ on $A\otimes B$ with $\dim A=d\le\dim B$ and $d\ge2$, Alice's spherical rank-one POVM followed by Bob's conditional score gives an unbiased estimator of $\operatorname{Tr}H\rho$ with raw second moment at most $M_d$ under every state $\rho$. This is the sharp constant for that estimator uniformly over $H$ and $\rho$. A finite weighted projective $3$-design gives the same moments.
3. **[proved]** The previously suggested Li–Winter plus Gaussian protocol argument indeed yields the claimed $T^2/[2(2d+1)\ln2]$ lower bound. The same Gaussian protocol, retaining its old moment constant and using the relative-entropy estimate below, gives the stronger mathematical bound $T^2/[(2d+1)\ln2]$.

4. **[proved]** Lean verifies the exact denominator $2(2d+1)\ln2$ from the existing finite Gaussian protocol. It also verifies the universal coefficient $1/(5\ln2)$ in the frozen statement's units and quantifier order, since the dimension-one case is separable.

## Details

### 1. Relative entropy from a finite score

Let $p,q$ be finite outcome laws and $f$ a real score with expectations $\mu_p,\mu_q$, gap $\Delta=\mu_p-\mu_q\ge0$, and $\mathbb E_p f^2,\mathbb E_q f^2\le M$. Write $r_t=(1-t)q+tp$. In nats the mixture-Hessian identity gives
$$
    D(p\|q)=\int_0^1 (1-t)\sum_i\frac{(p_i-q_i)^2}{r_t(i)}\,dt .
$$
Expand the Bregman divergence of $\sum_i x_i\ln x_i$ along this segment to obtain the identity. One can remove coordinates with $p_i=q_i=0$. If $p$ is not absolutely continuous with respect to $q$, the left side is infinite. In the remaining case any zero coordinates of $p$ cause no difficulty at the upper endpoint because the factor $1-t$ cancels the denominator there.

For $0<t<1$, subtract $\mu_t=\mu_q+t\Delta$ from the score inside the mean gap. Cauchy–Schwarz gives
$$
    \sum_i\frac{(p_i-q_i)^2}{r_t(i)}
     \ge \frac{\Delta^2}{\operatorname{Var}_{r_t}(f)}
     \ge \frac{\Delta^2}{M-\mu_t^2}.
$$
For $\Delta>0$, $\mu_t$ stays strictly between $-\sqrt M$ and $\sqrt M$ in the interior, and the variance is positive since $p,q$ agree on the fact that $f$ is constant if the mixture variance is zero. With probability weight $2(1-t)\,dt$ on $[0,1]$, the mean of $t$ is $1/3$ and its variance is $1/18$. Jensen's inequality for the reciprocal and $\int_0^1 2(1-t)\mu_t^2\,dt\ge \Delta^2/18$ give
$$
       D(p\|q)\ge \frac{\Delta^2}{2(M-\Delta^2/18)}.
$$
The case $\Delta=0$ follows from nonnegativity. The denominator is positive since $\Delta\le 2\sqrt M$. One can instead keep the full integral. It is the binary relative entropy between probabilities $(1+\mu_p/\sqrt M)/2$ and $(1+\mu_q/\sqrt M)/2$, since the two-point experiment with score values $\pm\sqrt M$ has exactly these mean and second-moment values and saturates the Cauchy–Schwarz step at every $t$. Thus this integral is sharp when only the two means and the raw moment cap are known.

Separation in the trace norm gives a Hermitian contraction $H$ with $\operatorname{Tr}H(\rho-\sigma)\ge2T$ for all separable $\sigma$. For example, at a nearest separable state a subgradient of the trace norm gives a supporting functional of dual norm at most one. The finite protocol of Claim 2 for this single $H$ gives a common score $f$ and outcome law $p$ for $\rho$ and law $q$ for each separable $\sigma$. It is one-way from the smaller port. Apply the preceding estimate with $\Delta\ge2T$ and $M=M_d$, using that the right side increases in the nonnegative gap. Li–Winter's Theorem 2 bounds $E_{\rm sq}$ below by half the single-copy, one-way measured relative entropy of entanglement. Here a single measurement works uniformly over the separable alternatives. Dividing by $\ln 2$ converts the lower bound to bits, proving Claim 1 once Claim 2 is established. The theorem is available in either one-way direction by exchanging the parties.

### 2. Exact uniform second moment of the spherical estimator

Use $\dim A=d$, and for $u$ uniform on the complex unit sphere set
$$
 P_u=|u\rangle\langle u|,\qquad
 H_u=(\langle u|\otimes I)H(|u\rangle\otimes I),\qquad K=\operatorname{Tr}_A H.
$$
Alice's POVM has density $dP_u$ against the probability measure on the sphere. Bob measures the spectral projections of the Hermitian operator $F_u=(d+1)H_u-K$, with its eigenvalues as scores. The complex second projective moment gives
$$
     d\,\mathbb E[P_u\otimes H_u]
             =\frac{H+I_A\otimes K}{d+1}.
$$
Thus the first score operator is $H$. The second is $\mathcal M_{\rm sph}(H)=d\,\mathbb E[P_u\otimes F_u^2]$. Matrix entries of both integrands are polynomials in the projector entries of degree at most three. The sphere average of $P_u^{\otimes3}$ belongs to the convex hull of this compact family in a finite-dimensional real space. Carathéodory gives a finite convex combination with the identical third moment, and taking partial traces gives the lower moments. Using this combination gives the stated finite implementation.

Denote the blocks of $H$ in an Alice basis by $H_{ij}$, and put
$$
    D=I_A\otimes\operatorname{Tr}_A H^2,\qquad
    C_{ab}=\sum_i H_{ib}H_{ai},\qquad \bar K=I_A\otimes K.
$$
For a standard complex Gaussian $z$, the POVM density is $zz^\dagger$ against its probability law. Bob's corresponding score operator is $(\langle z|\otimes I)H(|z\rangle\otimes I)-K$. The centered Wick expansion gives its raw second-moment operator $D+C+H^2$. To see the three surviving terms, multiply $z_a\bar z_b$ by $(\bar z_i z_j-\delta_{ij})(\bar z_k z_l-\delta_{kl})$ and sum with the block coefficient $H_{ij}H_{kl}$. The contractions are $\delta_{ab}\delta_{jk}\delta_{li}$, $\delta_{ai}\delta_{jk}\delta_{lb}$, and $\delta_{ak}\delta_{jb}\delta_{li}$. They give $D,H^2,C$, respectively.

Write $z=\sqrt{s}\,u$, where $s$ is independent of $u$ and has gamma shape $d$ and unit scale. Weighting the radial law by $s$ for the POVM makes its normalized law gamma shape $d+1$. Its mean and variance are both $d+1$. Hence conditioning the Gaussian score operator on $u$ gives $F_u$ and subtracts $d(d+1)\mathbb E[P_u\otimes H_u^2]$ from the raw second moment. Expanding the Gaussian moment using the conditional first and second moments of $s$, and the displayed formula for $\mathbb E[P_u\otimes H_u]$, gives
$$
    (d+1)(d+2)d\,\mathbb E[P_u\otimes H_u^2]
        =D+C+H^2+\{H,\bar K\}+\bar K^2.
$$
Consequently
$$
     \mathcal M_{\rm sph}(H)
       =\frac{d+1}{d+2}(D+C+H^2)
          -\frac{\{H,\bar K\}+\bar K^2}{d+2}.
$$

For every $\psi$, the quantity $\langle\psi,\mathcal M_{\rm sph}(H)\psi\rangle$ is convex in Hermitian $H$, since it integrates squared norms of linear functions of $H$. Every Hermitian contraction is a convex combination of Hermitian involutions, by splitting each eigenvalue into a $\pm1$ mixture in a common eigenbasis. Thus it suffices to bound this moment for $H^2=I$. Then $D=dI$. Write $\psi_i=(\langle i|\otimes I)\psi$ and
$$
      A_{ij,k}=H_{jk}\psi_i-H_{ik}\psi_j,\qquad
      L_\psi=\langle\psi,(dI-C)\psi\rangle
             =\frac12\sum_{i,j,k}\|A_{ij,k}\|^2 .
$$
The last equality follows by expanding the swapped Gram sum. Also $\sum_{k\ne i} A_{ik,k}=(\bar K\psi-H\psi)_i$. The sum of $\|A_{ik,k}\|^2$ over distinct $i,k$ is at most $L_\psi$ by antisymmetry in $i,j$. Thus
$$
       \|(\bar K-H)\psi\|^2 \le (d-1)L_\psi.
$$
For unit $\psi$, put $h=H\psi$ and $k=\bar K\psi$. The penalty in the moment formula satisfies
$$
 \begin{split}
     (d+1)L_\psi+\|h+k\|^2
       &\ge \frac{d+1}{d-1}\|h-k\|^2+\|h+k\|^2\\
       &\ge 2+2/d .
 \end{split}
$$
The last step minimizes the quadratic over $k$ at $k=h/d$, using $\|h\|=1$. Rewriting the moment formula gives
$$
  \langle\psi,\mathcal M_{\rm sph}(H)\psi\rangle
   =\frac{(d+1)(2d+1)+1-(d+1)L_\psi-\|h+k\|^2}{d+2}
   \le M_d.
$$

For sharpness fix an orthonormal basis $e_0,\ldots,e_{d-1}$ of $A$ and orthonormal vectors $v,w_1,\ldots,w_{d-1}$ of $B$. Define $H$ to be the identity outside the orthogonal two-dimensional subspaces spanned by $e_j\otimes v,e_0\otimes w_j$ for $j=1,\ldots,d-1$. On each such ordered basis take the reflection
$$
      \begin{pmatrix}
        -1/d&\sqrt{1-d^{-2}}\\
        \sqrt{1-d^{-2}}&1/d
      \end{pmatrix}.
$$
For $\psi=e_0\otimes v$ we have $h=\psi$, $k=\psi/d$ and $L_\psi=(d-1)/d^2$. Indeed for $j\ne0$, $H_{jk}v$ vanishes for $k\ne j$ and equals $-v/d$ for $k=j$. This is exactly the nonzero contribution to the Gram deficit, together with its swapped index. Both penalties attain equality, proving sharpness of the uniform moment. This example concerns the estimator's moment, and gives no matching upper bound on the optimal faithfulness coefficient.

### 3. Gaussian comparison and the antisymmetric test

The centered Gaussian identity above gives $D\preceq dI$ and $C\preceq D$ for every Hermitian contraction. The second inequality is the swapped Gram bound with $D-C$ equal to the positive sum of squares before specializing to involutions. As $H^2\preceq I$, the original moment cap is at most $2d+1$. The local solution already verifies a finite Gaussian quadrature with those exact first and second score moments. The previous Hellinger proof gives $D(p\|q)\ge \Delta^2/[4(2d+1)]$ in nats, which verifies the earlier proposed bound after Li–Winter. The mixture-Hessian integral instead gives at least $\Delta^2/[2(2d+1)]$, yielding Claim 3.

Wilde's recent Theorem 6.1 gives $E_{\rm sq}(\alpha_d)=\log_2(1+2/d)$ in even dimensions, with a lower bound of that value for every state supported on the antisymmetric subspace in all dimensions. I checked its application to the antisymmetric state, including the matching exterior-power extension. The effect $Q=(dI-2F)/(d+2)$ accepts the antisymmetric support with certainty and its partial transpose is $d(I-2\Phi_d)/(d+2)$, where $F$ is swap and $\Phi_d$ the maximally entangled projection. Wilde's Choi comparison bounds the filtered comparison operator by $\|Q^\Gamma\|^2 I_B\otimes\rho_E$. Relative-entropy data processing on one extension therefore gives conditional mutual information at least $-2\log_2\|Q^\Gamma\|$. For the normalized antisymmetric projection, $T=1/2$: measuring the antisymmetric projection gives the lower bound, and twirling an orthogonal product state gives a separable Werner state with half its weight in that subspace, attaining it. Thus the antisymmetric example supplies the exponent obstruction for the same distance convention. Odd-dimensional equality is still open in Wilde's bounds.

## Verification

I read both earlier attempts and the exact frozen quantifiers, and inspected the relevant finite-protocol, moment, gain, and singular-regularization declarations of the existing solution. The sphere-moment optimality and relative-entropy estimates above are analytic. Their proof uses Li–Winter and does not use the recent PPT preprint.

[ImprovedCoefficient.lean](lean/ImprovedCoefficient.lean) reuses MacEachern's finite score and entropy-gain theorem for Claim 4, keeping the exact moment denominator when passing from the gain to squashed entanglement. The support module checks with the three standard axioms. To reproduce from the repository root, build the existing solution module with its dependencies, then run

```sh
cd lean
lake build InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness
out=$(mktemp -d)
lake env lean --root=../attempts/quantum-squashed-entanglement-faithfulness/lean \
  -o "$out/ImprovedCoefficient.olean" \
  ../attempts/quantum-squashed-entanglement-faithfulness/lean/ImprovedCoefficient.lean
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" leanchecker ImprovedCoefficient' sh "$out"
```

## Dead ends

Wilde's partial-transpose test does not by itself give a universal distance-to-SEP lower bound. If an entangled state has positive partial transpose, then for any effect $Q$ the probability $\operatorname{Tr}\rho Q$ is at most $\|Q^\Gamma\|$, and likewise for $I-Q$. Both terms in the binary-test exponent are then nonpositive. The spherical one-way measurement controls distance to separability even for PPT-entangled inputs. The sharp moment constant controls this measurement construction, without identifying the best possible universal coefficient of the entanglement inequality.

## References

- Prior [MacEachern solution note](2026-11-27-leonard-maceachern.md) and [independent audit](2026-12-01-claude-opus-5-5-audit.md).
- K. Li and A. Winter, “Relative entropy and squashed entanglement,” Commun. Math. Phys., 2014, Theorem 2. [Author version](https://arxiv.org/abs/1210.3181v2).
- Z. Li, “On Optimal Quantum Data Hiding and Maximal Separable Ball,” 2026, Gaussian moment computation. [Revised preprint](https://arxiv.org/abs/2608.06308v2).
- T. Nishiyama and I. Sason, “On Relations Between the Relative Entropy and $\chi^2$-Divergence, Generalizations and Applications,” Entropy, 2020, Theorem 1 and Corollary 2. [Published version](https://doi.org/10.3390/e22050563).
- M. M. Wilde, “Squashed entanglement, PPT distillation, and the antisymmetric state,” 2026, Lemma 3.1 and Theorems 3.2, 4.1, and 6.1. [Preprint](https://hexagonmath.org/2612.00097v1).
- M. Christandl, N. Schuch and A. Winter, “Entanglement of the Antisymmetric State,” Commun. Math. Phys., 2012, Lemma 6. [Published version](https://doi.org/10.1007/s00220-012-1446-7).

The novelty check covered Li–Winter, Zhi Li's Gaussian moments and data-hiding ratios, the Nishiyama–Sason sharp scalar moment comparison, Wilde's PPT tests, and searches for exact spherical score moments and trace-distance faithfulness. The improved coefficient follows from applying known scalar tools to the score. The exact spherical moment, its realizing reflection, and the resulting dimension-specific faithfulness estimate are the additional results.
