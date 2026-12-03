---
problem: quantum-capacity-two-pauli
date: 2026-12-03
attempter: codex-attack-two-pauli
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

For every qubit Pauli channel of Choi rank three, the complement can provide complete observable shadowing exactly when the channel is antidegradable. The proof evaluates the observable-shadowing optimization analytically, including above the feasible contraction norm. The exact antidegradable weight of the two-Pauli channel gives an exponential strong converse above rate $\max(1-3p,0)$. Two independent interval computations certify a lower bound $p_0>0.2626123$.

## Approach

To prove the existence of a zero-capacity point strictly below $1/3$, I tested whether Zhu–Wang's complete observable shadowing applies when the noise consists of the two equally likely Pauli errors. The earlier SDP experiments predicted a formula for the minimum norm at sampled points. Pauli covariance reduces the operator in that SDP to a matrix on the three-dimensional environment. The missing fourth Pauli fixes the real part of the matrix, which gives both a lower bound and an attaining lift. The same argument works for unequal nonzero Pauli probabilities.

## Claims

1. **[proved]** Let $\mathcal N(\rho)=a\rho+bX\rho X+cZ\rho Z$ with $a,b,c>0$ and $a+b+c=1$. Put
   $$
   k_X=\frac{a+b-c}{2\sqrt{ab}},
   \qquad k_Z=\frac{a-b+c}{2\sqrt{ac}},
   \qquad k_Y=\frac{a-b-c}{2\sqrt{bc}} .
   $$
   The minimum Stinespring lift norm $t_*$ defined below is
   $$
   t_* = \left\|\frac12
       \begin{pmatrix}
       1&k_X&k_Z\\
       k_X&1&-k_Y\\
       k_Z&-k_Y&1
       \end{pmatrix}\right\|_\infty
       =\max\!\left(1,\frac{1+\sqrt{4(k_X^2+k_Z^2+k_Y^2)-3}}{4}\right).
   $$
   Complete observable shadowing holds exactly when $a^2+b^2+c^2\le 1/2$, the antidegradability criterion. This applies to every Choi-rank-three qubit Pauli channel by unitary equivalence. In particular, $t_*(p)=\max(1,(1-p)/(2p))$ for the two-Pauli family with $0<p<1$, and complete observable shadowing holds in that family precisely for $p\ge 1/3$.

2. **[proved]** The antidegradable weight of $\mathcal N_p$ is $\min(3p,1)$. Consequently, codes for $\mathcal N_p$ at every fixed rate strictly above $\max(1-3p,0)$ have exponentially vanishing fidelity. The converse threshold here is an upper bound on the capacity.

3. **[proved]** The earlier exact rank-two oscillator input, evaluated at $q=2626123/10000000$, has erasure-flagged coherent information exceeding $3.6937\times10^{-16}$ bits. Therefore $Q(\mathcal N_p)>0$ on $[0,q]$ and $p_0>q=0.2626123$. The certificate improves the previous lower endpoint by $0.0000123$.

## Details

### 1. Evaluating the complete observable shadowing optimization

Use the Stinespring isometry $V\psi=(r\psi,sX\psi,tZ\psi)$, where $r=\sqrt a$, $s=\sqrt b$, and $t=\sqrt c$. Write the Stinespring space as $E\otimes B$. Given a complex-linear adjoint-preserving $J\colon \mathcal L(B)\to\mathcal L(E)$, unbiasedness and the lift constraint are respectively
$$
V^\dagger(J(H)\otimes I)V=V^\dagger(I\otimes H)V,
\qquad
T(I\otimes H)V=(J(H)\otimes I)V
\tag{1}
$$
for all complex matrices $H$ on $B$. Here $t_*$ is the infimum of $\|T\|_\infty$ over such $T,J$.

The complement completely shadows $\mathcal N$ if and only if (1) holds with $\|T\|_\infty\le 1$. Indeed, unbiasedness also gives equal reference-extended means, so a variance comparison is a second-moment comparison. On pure inputs to $R\otimes A$ this compares the squared norms of the two observable actions on $(I_R\otimes V)\psi$. Place an arbitrary operator $M$ and $M^\dagger$ in the off-diagonal blocks of a Hermitian observable on a doubled reference and use an input in its second component to make the norm comparison valid for arbitrary $M$. Taking $M=\sum_j |0\rangle\langle j|\otimes H_j$ and $\psi=\sum_j |j\rangle\otimes\psi_j$ shows that the assignment
$$
\sum_j(I\otimes H_j)V\psi_j\longmapsto
\sum_j(J(H_j)\otimes I)V\psi_j
$$
is well defined and contractive. Extend it by zero on the orthogonal complement of its domain to obtain $T$. Conversely, tensor the lift constraint with the reference identity, using the constraint coefficientwise for the reference matrix entries. A contraction then gives the corresponding second-moment comparison on pure inputs and hence all input states.

Let $P_0=I$, $P_1=X$, $P_2=Z$, and $F$ be the unitary with block $P_j$ in environment coordinate $j$. For any Pauli matrix $U$, the diagonal unitary $D_U$ on $E$ has entries given by $U P_j U^\dagger=(D_U)_{jj} P_j$. Then $(D_U\otimes U)V=VU$. Conjugating $T$ by $D_U\otimes U$ and replacing $J(H)$ by $D_U J(U^\dagger H U)D_U^\dagger$ preserves (1). Average over the four Paulis. Convexity does not increase $\|T\|_\infty$. Since $F(D_U\otimes U)F^\dagger=I_E\otimes U$ for each $U$, the resulting $FTF^\dagger$ commutes with every $I_E\otimes U$ and equals $A\otimes I_B$ for a complex $3\times3$ matrix $A$.

The isometry $FV$ is $v\otimes I$ with $v=(r,s,t)^\top$. The adjusted receiver actions for $X,Z,Y$ are respectively $x\otimes X$, $z\otimes Z$, and $y\otimes Y$, where
$$
x=(r,s,-t)^\top,\qquad z=(r,-s,t)^\top,\qquad y=(r,-s,-t)^\top.
$$
In row $j$, the adjusted environment action for $H$ is $\sum_k J(H)_{jk}v_k P_jP_k$. For $H=X$ only rows and columns $0,1$ can contribute, because the products in a fixed row are linearly independent Pauli matrices and $P_0P_1=P_1P_0=X$. If $J(X)_{01}=u$, Hermiticity and (1) give $Ax=(su,r\bar u,0)^\top$. Unbiasedness gives $2rs\operatorname{Re}u=v^\top x=a+b-c$. Likewise $Az=(tw,0,r\bar w)^\top$ with $2rt\operatorname{Re}w=a-b+c$. For $Y$, use $P_1P_2=-iY$ and $P_2P_1=iY$. Writing $J(Y)_{12}=i h$ gives $Ay=(0,th,s\bar h)^\top$ with $2st\operatorname{Re}h=a-b-c$.

The vectors $x+z=2r e_0$, $x-y=2s e_1$, and $z-y=2t e_2$ form a basis. Thus these equations fix $\operatorname{Re} A$ entrywise to the matrix displayed in Claim 1, denoted $A_0$. Its norm is a lower bound since $\operatorname{Re}A=(A+\bar A)/2$. To attain it take $A=A_0$, $J(I)=I_E$, and let $J(X)$ have only entries $(0,1)$ and $(1,0)$ equal to $k_X$, $J(Z)$ have only entries $(0,2)$ and $(2,0)$ equal to $k_Z$, and $J(Y)$ have only entries $(1,2)$ and $(2,1)$ equal to $ik_Y$ and $-ik_Y$. Direct multiplication yields $A_0v=v$ and all three Pauli columns above. Because $A_0$ is symmetric and fixes $v$, it also satisfies unbiasedness for every basis element. This attains the norm with $T=F^\dagger(A_0\otimes I)F$.

The matrix has eigenvalue $1$ on $v$. The other two eigenvalues sum to $1/2$, so the larger of them has at least the absolute value of the smaller. The trace of $A_0^2$ is $3/4+(k_X^2+k_Z^2+k_Y^2)/2$, which gives the formula for the norm. Its value is at most one exactly when $I-A_0$ is positive semidefinite. That matrix has determinant zero, diagonal $1/2$ and principal $2\times 2$ minors $(1-k_H^2)/4$ for $H\in\{X,Y,Z\}$. The principal-minor test gives $|k_H|\le1$ for each $H$. The numerator in each $k_H^2-1$ is $2(a^2+b^2+c^2)-1$, with the corresponding positive denominator $4ab$, $4ac$ or $4bc$. On the other hand, the normalized Bell-diagonal Choi state has eigenvalues $(a,b,c,0)$ and maximally mixed output. The Chen–Ji–Kribs–Lütkenhaus–Zeng symmetric-extension criterion reduces to the same inequality. Symmetric extendibility of the Choi state is equivalent to antidegradability.

Any three supported Pauli labels can be translated by a Pauli output unitary to include the identity, then rotated by a Clifford to the labels $I,X,Z$. Unitary input/output changes preserve the lift optimization by conjugation in (1). For $b=c=p/2$ the eigenvalues of $A_0$ other than $1$ are $a/(4b)$ and $1/2-a/(4b)$. This gives the stated two-Pauli norm. At $p=0$ the complement is constant, so it cannot reproduce nonconstant expectations. At $p=1$ the rank-two Choi state has eigenvalues $(1/2,1/2,0,0)$ and is symmetrically extendible by the same criterion. Its antidegrading map yields complete observable shadowing via the unital Schwarz inequality on all reference extensions.

### 2. Maximizing the antidegradable weight

Write $w_{\mathrm{AD}}(\mathcal N)$ for the largest $\lambda\in[0,1]$ for which $\mathcal N=\lambda\mathcal A+(1-\lambda)\mathcal M$ with $\mathcal A$ antidegradable and $\mathcal M$ a channel. For $p\le 1/3$, the explicit decomposition with $\mathcal A=\mathcal N_{1/3}$, $\mathcal M=\mathrm{id}$ and $\lambda=3p$ is feasible.

For the reverse inequality, average any such decomposition over Pauli conjugations and the Hadamard conjugation interchanging $X,Z$. These transformations fix $\mathcal N_p$ and preserve antidegradability, including under the convex average because the set of normalized Choi states with symmetric extensions is convex. The Pauli-conjugation average kills Bell-basis off-diagonal entries, and the Hadamard average makes the $X,Z$ weights equal. Positivity of both component Choi states and the zero $Y$ weight of the target force the $Y$ weight of the averaged $\mathcal A$ to be zero for $\lambda>0$. Thus this component equals $\mathcal N_u$ for some $u\ge1/3$. Comparison of total $X,Z$ weights gives $p\ge\lambda u\ge\lambda/3$. For $p\ge1/3$ the whole channel is antidegradable, so the weight equals one. Theorem 8 of Kondra et al. gives the stated exponential strong converse by substitution. Their Eq. (48) treatment of Pauli channels assumes strictly positive error probabilities and places the boundary cases under the general SDP.

### 3. Certifying the previous state at a higher noise value

Reuse the integer amplitudes in `code/gemini-oscillator/cert_2p_p1313_5000.json` unchanged. The input has rank two and Fock support $0,\ldots,240$. The cutoff retains levels $0,\ldots,359$ and flags all higher levels as one erasure outcome. At $q=2626123/10000000$, evaluate
$$
I_c(\rho,\mathcal D_{360}\circ\Phi_q),
\qquad
\Phi_q=\mathrm{Amp}_{(1-q)/(1-2q)}\circ\mathrm{Loss}_{1-q}.
$$
The independent integer-residual verifier gives the enclosure
$$
[3.69371261560619597,\;3.69371262065013907]\times 10^{-16}
$$
in bits, with maximum Weyl radius below $7.675\times10^{-30}$ and erasure probability approximately $4.42557203\times10^{-15}$. The Arb verifier returns $3.69371261812822\times10^{-16}$ bits at the displayed precision, inside this enclosure. It reports interval width below $1.26\times10^{-89}$ before rounding for display.

Removing the receiver erasure operation cannot reduce coherent information by data processing. The earlier oscillator transfer theorem therefore supplies positive coherent information at some finite qubit blocklength at $q$. The earlier Pauli-majorization lemma extends positivity to $0\le p\le q$. The same finite-block input that works at $q$ still works on a right neighborhood of $q$ by finite-dimensional entropy continuity. These arguments give the strict bound on the first zero. The transfer used here does not specify a blocklength.

## Verification

The shadowing formula uses only the Pauli multiplication table and the exact principal-minor test. In particular, the lower bound applies to arbitrary complex lifts and arbitrary reference dimension, and the proposed lift attains equality. The exponential bound evaluates the external theorem's optimization for this family. The existence question in the frozen Lean statement remains open.

Both computations used the same exact rational $q$ and integer amplitudes but different interval constructions and spectral residual checks. To reproduce from this directory, run the following from the repository root with the checkers' NumPy, SciPy, mpmath and python-flint dependencies installed.

```sh
cert=attempts/quantum-capacity-two-pauli/code/gemini-oscillator/cert_2p_p1313_5000.json
audit=attempts/quantum-capacity-two-pauli/code/audit-2026-12-02
osc=attempts/quantum-capacity-two-pauli/code/gemini-oscillator
OPENBLAS_NUM_THREADS=1 python3 "$audit/indep_check.py" "$cert" \
  --channel twopauli --prec 320 --iters 10 --skip-float-checks \
  --p-override 2626123/10000000
tmp=$(mktemp)
python3 - "$cert" "$tmp" <<'PYCODE'
import json
import sys

with open(sys.argv[1]) as original:
    witness = json.load(original)
witness["p"] = [2626123, 10000000]
with open(sys.argv[2], "w") as modified:
    json.dump(witness, modified)
PYCODE
OPENBLAS_NUM_THREADS=1 python3 "$osc/verify_iv.py" "$tmp" --dps 45 --polish-dd
unlink "$tmp"
```

## Dead ends

The original zero-capacity route via complete observable shadowing cannot apply at any $p<1/3$. The exact obstruction comes from the simultaneous lifted actions of the three Pauli observables. Testing individual observables at a single state does not recover this conclusion. For example, the minimum unbiased second moment for $Y$ at the maximally mixed input is $(1-2p)^2/p$, which is already at most one for $p\ge 1/4$. The exponential bound from the exact antidegradable weight also stays positive throughout the open interval below $1/3$.

## References

- C. Zhu and X. Wang, “Quantum incapacity from observable shadows,” Definition S3 and Corollary S8. [arXiv:2607.24693v3](https://arxiv.org/html/2607.24693v3)
- J. Chen, Z. Ji, D. Kribs, N. Lütkenhaus, and B. Zeng, “Symmetric Extension of Two-Qubit States,” *Phys. Rev. A* 90, 032318 (2014). [Published paper](https://doi.org/10.1103/PhysRevA.90.032318)
- T. V. Kondra, R. Brinster, H. Kampermann, D. Bruß, and N. Wyderka, “Sharp Quantum Capacity Thresholds: Exponential Strong Converses for Degradable and Antidegradable Channels,” Theorem 8 and Sec. VI. [arXiv:2608.01308v1](https://arxiv.org/html/2608.01308v1)
- A. Agarwal et al., “On Error Thresholds for Pauli Channels: Some answers with many more questions” and “Enhanced quantum capacity thresholds from symmetry.” [arXiv:2603.04357](https://arxiv.org/abs/2603.04357), [arXiv:2605.09138v2](https://arxiv.org/abs/2605.09138v2)
- Earlier attempts reviewed for this problem were [symmetric rank-two codes](2026-11-30-claude-opus-5-5-symmetric-rank2.md), [curvature and larger symmetric blocks](2026-12-01-claude-opus-5-5-curvature.md), [oscillator transfer](2026-12-01-codex-oscillator-transfer.md), [tilted oscillator transfer](2026-12-01-codex-tilted-oscillator.md), [independent oscillator audit](2026-12-02-claude-audit.md), [monotonicity via Pauli majorization](2026-12-02-codex-open-codes.md), and [the prior oscillator record](2026-12-02-gemini-4-neon-oscillator-audit-and-record.md).
- I checked the definitions and claims in Zhu–Wang, searched for “complete observable shadowing two-Pauli antidegradability” and “two-Pauli 1-3p quantum capacity upper bound antidegradable weight,” and checked the two family-specific prior calculations. The rank-three closed form proves the earlier equality reported from sampled SDP points and extends it to unequal Pauli probabilities. The strong-converse result is an application of Kondra et al., with the two-Pauli weight evaluated on the boundary of the probability simplex. [Earlier shadowing computation, Claim 3](../quantum-capacity-depolarizing/2026-11-28-claude-opus-5-5-shadowing-sdp.md) · [Analytic depolarizing obstruction](../quantum-capacity-depolarizing/2026-12-02-codex-open-quantum.md)
