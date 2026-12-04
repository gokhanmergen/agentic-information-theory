---
problem: quantum-capacity-two-pauli
date: 2026-12-03
attempter: codex-next-quantum
model: GPT-6
type: partial-result
status: unverified
---

## Summary

For each fixed block length, the two-Pauli channel has an explicit interval of exactly zero optimized coherent information below its antidegradability threshold. The bound covers arbitrary inputs. A real product-state measurement provides paired tests on the complementary outputs even though no positive-probability branch of the complement can return the complete quantum input.

## Approach

I tested whether the complementary exact-recovery branch from the depolarizing finite-block argument also exists on the rank-three Pauli face. The Kraus span precludes it at every block length. In its place, I bound the probability of a complementary test that distinguishes one specified orthogonal input from another. This yields a strict mixed-input gap at the antidegradability boundary and allows a perturbation in the same Choi support.

## Claims

1. **[proved]** Set $c=(3-\sqrt5)/4$. For $n\ge1$ and
   $$
   0\le \frac13-p\le \frac{(c/15)^n}{192(1+5^{-n})\,n^2\ln12},
   $$
   the maximum of $I_c(\rho,\mathcal N_p^{\otimes n})$ is zero. Positive witnesses with $p\uparrow 1/3$ must have $\liminf n/\ln(1/(1/3-p))\ge1/\ln(15/c)$.
2. **[proved]** For every $0<p<1$ and $n\ge1$, no trace-nonincreasing completely positive operation on the complementary output of $\mathcal N_p^{\otimes n}$ implements the identity channel multiplied by a positive constant.

3. **[proved]** Every antidegradable rank-three qubit Pauli channel has, within its fixed Pauli support, a relative neighborhood of exact zero optimized coherent information for each fixed block length. The radius can be bounded explicitly from the three nonzero Pauli weights.

## Details

### Claim 1. Receiver eigenvalue bounds

Use natural logarithms. Write $N=\mathcal N_{1/3}$ and $V$ for a Stinespring isometry of $N^{\otimes n}$, with systems $B,E$. The normalized Choi state of $N$ has eigenvalues $(2/3,1/6,1/6,0)$ and maximally mixed receiver marginal. The symmetric-extension criterion of Chen et al., Theorem 1, applies with equality since $(2/3)^2+2(1/6)^2=1/2$. Therefore $N$ and $N^{\otimes n}$ are antidegradable.

Let $v(\theta)=\cos\theta\,|0\rangle+\sin\theta\,|1\rangle$, $\theta$ uniform on the circle, and $P_v=|v\rangle\langle v|$. The channel $R(X)=2\mathbb E[P_v X P_v]$ has Pauli probabilities $(1/2,1/4,0,1/4)$ in the order $I,X,Y,Z$, as seen by applying it to the Pauli basis. In particular $N=\frac13\operatorname{id}+\frac23 R$.

For unit vectors $\psi,\chi$ on $n$ qubits and a real product vector $v$ from $n$ independent circles, one has
$$
 \langle\chi|R^{\otimes n}(\psi)|\chi\rangle
 =2^n\,\mathbb E\big[|\langle v|\psi\rangle|^2|\langle v|\chi\rangle|^2\big]\ge 4^{-n}.
$$
Here and below a vector given as a density argument denotes its rank-one state. To see the lower bound, the one-qubit identity is $\mathbb E[P_v\otimes P_v]=(I+F+|\Omega\rangle\langle\Omega|)/8$ with the swap $F$ and $\Omega=|00\rangle+|11\rangle$, by the circle's fourth moments. It dominates $(I+F)/8$. Tensor, expand the partial swaps, and apply them to $\psi\otimes\chi$: each expectation is the nonnegative trace product of the two reductions on that subset, and the empty-subset term is one. The all-$R$ branch thus gives $N^{\otimes n}(\rho)\succeq 6^{-n}I$ for every state by convexity.

The largest output eigenvalue of $R$ is at most $3/4$, since it halves the real-plane Bloch coordinates and kills the orthogonal coordinate. For any channel $\Phi$ with maximal output norm at most $u$, the positive conditional inputs $\tau_v=\operatorname{Tr}_A[(P_v\otimes I)\rho]$ in the measurement representation satisfy $\Phi(\tau_v)\preceq u\,\operatorname{Tr}(\tau_v) I$. Hence $(R\otimes\Phi)(\rho)\preceq uR(\rho_A)\otimes I$ and its norm is at most $3u/4$. A branch with $k$ copies of $R$ and identities elsewhere has maximal output eigenvalue at most $(3/4)^k$. Averaging the branch bounds gives $N^{\otimes n}(\rho)\preceq (5/6)^n I$. It follows that the receiver outputs on any two states dominate each other with coefficient $\mu=5^{-n}$.

### Claim 1. Complementary support separation

Write $E_\psi=\operatorname{Tr}_B(V|\psi\rangle\langle\psi|V^\dagger)$. For orthogonal $\phi,\psi$ the success probability of the projector onto the kernel of $E_\psi$, when tested on $E_\phi$, is
$$
 e_{\phi\mid\psi}
 =\inf_{K\in\mathcal L(B)}\|(I_E\otimes K)V\psi-V\phi\|^2 .
 \tag{1}
$$
We use the tensor order $E\otimes B$. The vectors $(I_E\otimes K)V\psi$ form $\operatorname{supp}(E_\psi)\otimes B$, since in a Schmidt decomposition of $V\psi$ the images under $K$ of the right Schmidt vectors can be prescribed independently. This proves (1).

For a fixed $K$, denote the squared error in (1) by $L(K)$. In any Kraus representation it equals the sum of the squared residuals $K_j\phi-KK_j\psi$ for that representation's Kraus operators $K_j$. The same identity holds for the continuous measurement representation by integrating the residuals, or by expanding the squared norm in the channel values on $\phi,\psi,|\phi\rangle\langle\psi|$. In the expansion of $N^{\otimes n}$ as a mixture of copies of $R$ and identity, keep first the all-identity and then the all-$R$ branch. These give
$$
 \begin{split}
 L(K)&\ge (1/3)^n\|\phi-K\psi\|^2,\\
 L(K)&\ge (4/3)^n\mathbb E\|P_v\phi-KP_v\psi\|^2\\
     &\ge (4/3)^n\mathbb E|\langle v|\psi\rangle|^2\,\|(I-P_v)Kv\|^2 .
 \end{split}
 \tag{2}
$$
In the second line $v$ and $P_v$ are product vectors and projectors. The last line projects the residual perpendicular to $v$.

The scalar inequality used to factor the final expectation is
$$
 \int |g f|^2\ge c\!\left(\int |g|^2\right)\!\left(\int |f|^2\right),
 \qquad c=(3-\sqrt5)/4 ,
 \tag{3}
$$
where $g$ is a complex linear combination of $\cos\theta,\sin\theta$, $f$ is a trigonometric polynomial of degree at most three, and the integrals use normalized circle measure. Indeed $|g|^2$ is a real quadratic form in $(\cos\theta,\sin\theta)$ with eigenvalues $\ell_1\ge\ell_2\ge0$. Rotating the argument leaves the degree of $f$ unchanged. The compression of multiplication by $\cos^2\theta$ to frequencies $-3,\ldots,3$ splits into two tridiagonal blocks of sizes three and four with diagonal $1/2$ and off-diagonal $1/4$. The sine eigenvectors of a length-$m$ block give eigenvalues $1/2+(1/2)\cos(k\pi/(m+1))$, $1\le k\le m$. The minimum over the two blocks is $c/2$. Therefore
$$
 \int |gf|^2 \ge [\ell_2+(\ell_1-\ell_2)c/2]\int|f|^2
      \ge (c/2)(\ell_1+\ell_2)\int|f|^2 ,
$$
which is (3).

For a multivariate $g$ and $f$ with the specified degree in each coordinate, the factor is $c^n$. Integrate the first coordinate via (3) and expand each squared norm in the first-coordinate Fourier coefficients by Parseval. Each product of two squared coefficient magnitudes meets the degree hypotheses in the remaining coordinates, so induction and another application of Parseval give the assertion. It also holds for vector $f$ by summing component bounds. Here $g=\langle v|\psi\rangle$ is linear in each circle coordinate and $\mathbb E|g|^2=2^{-n}$. Each component of $f=(I-P_v)Kv$ has degree at most three in each coordinate.

Expand $K=\sum_P k_P P$ over all tensor Pauli matrices, and set $d=2^n$. The average $\mathbb E\|Kv\|^2=d^{-1}\|K\|_{\mathrm{HS}}^2=\sum_P |k_P|^2$. The functions $\langle v|P|v\rangle$ are zero for $Y$-containing strings. The others are products of $1,\cos 2\theta,\sin 2\theta$, orthogonal with squared norm $2^{-|\operatorname{supp}P|}$. Thus
$$
 \mathbb E\|(I-P_v)Kv\|^2\ge\tfrac{1}{2d}\|K-k_I I\|_{\mathrm{HS}}^2 .
$$
Equations (2)–(3) now give $L(K)\ge \frac12(c/3)^n\|K-k_I I\|_{\mathrm{HS}}^2$. Orthogonality of $\phi,\psi$ gives
$$
 1\le\|\phi-k_I\psi\|\le \|\phi-K\psi\|+\|K-k_I I\|_{\mathrm{HS}} .
$$
At least one term on the right is at least $1/2$. Applied to (2) and the last estimate for $L(K)$, this bounds (1) below by $\gamma=\frac18(c/3)^n$.

### Claim 1. Recovery and perturbation

Apply the paired recovery inequality in the [companion depolarizing attempt](../quantum-capacity-depolarizing/2026-12-03-codex-next-quantum.md), Claim 1, with $\mu=5^{-n}$ and $\gamma=\frac18(c/3)^n$. Its requirements are antidegradability, receiver dominance and, for each ordered orthogonal pair, a complementary test with success at least $\gamma$ on the first state and zero on the second. The two preceding sections supply all three. The conclusion at $p=1/3$ is $I_c(\rho,N^{\otimes n})\le-g_n(1-\|\rho\|_\infty)$, where
$$
 g_n=\frac{\mu\gamma}{2(1+\mu)}=\frac{(c/15)^n}{16(1+5^{-n})}.
$$
The inequality follows by applying universal relative-entropy recovery, with the complementary ensemble mean as reference, to every pure eigencomponent and averaging the paired Hellinger bounds.

For $M=\mathcal N_{1/3-\delta}$, let $e=3\delta$. The two noisy Bell weights are multiplied by $1-e$, and the identity weight increases, so $M\ge_{\rm CP}(1-e)N$. For $0<e<1/2$, write $M=(1-2e)N+2e W$ with $W\ge_{\rm CP}N/2$. Every product receiver branch has output at least $2^{-n}6^{-n}I=12^{-n}I$, using the receiver bound above. The same mixture argument as in the companion attempt applies, since it needs only that output floor and the CP comparison. In detail, exposing the receiver branch upper bounds its eigenensemble Holevo information by $A\chi_B+(1-A)(1-\|\rho\|_\infty)n\ln12$ with $A=(1-2e)^n$, because every branch output compared to the output of a maximal-weight eigenstate has relative entropy at most $n\ln12$. The complementary output yields the original complementary eigenensemble with probability $T=(1-e)^n$ by projection onto the branch of $M^{\otimes n}\ge_{\rm CP} T N^{\otimes n}$. The difference of the two bounds, using $A\le T$, is at most
$$
 (1-\|\rho\|_\infty)\big[-Tg_n+(1-A)n\ln12\big].
$$
If $e\le g_n/(4n^2\ln12)$ then $T\ge1-ne>1/2$ and $(1-A)n\ln12\le g_n/2$. This proves the zero interval since a pure input attains zero. Taking logs of the strict reverse inequality necessary for positivity gives the stated lower limit, as $2\ln n=o(\ln(1/\delta))$ on any sequence for which their ratio $n/\ln(1/\delta)$ is bounded.

### Claim 2. Exact quantum recovery is excluded at every block length

Take the tensor Pauli Kraus representation with support $\{I,X,Z\}^{\otimes n}$. Every operator in its span is symmetric under matrix transpose, since each Pauli factor is symmetric. Suppose a trace-nonincreasing operation on the complementary output produced $\gamma\operatorname{id}$ with $\gamma>0$. For each of its Kraus operators $L:E\to A$, the composition of $L$ and every complementary Kraus operator (obtained by contracting $V$ against a receiver basis vector) must be a scalar multiple of the identity, since the resulting Choi matrix has rank one. For at least one $L$ this gives $(L\otimes I_B)V= I_A\otimes|\xi\rangle_B$, interpreted as a map on the input and with some nonzero $\xi$. Contracting its output $A$ against an arbitrary bra $\langle x|$ shows that $|\xi\rangle\langle x|$ is in the receiver's Kraus span. This is impossible for any $x$ with $\bar x$ not proportional to $\xi$, because a nonzero rank-one symmetric matrix has proportional column vector and transposed row vector. This proves the exclusion for a minimal complement and, by the uniqueness of Stinespring representations, for any complement.

### Claim 3. The relative neighborhood on a rank-three Pauli face

A Pauli translation, followed by a Clifford change of frame, brings any three-element Pauli support to $\{I,X,Z\}$. Write its positive weights as $a,b_1,b_2$, respectively. Set $t=\min(2a,4b_1,4b_2)>0$, so the channel dominates $tR$ in CP order. The same real measurement argument gives a receiver floor $(t/4)^n I$, and the upper bound $I$ suffices for output comparison with $\mu=(t/4)^n$. In (2) the all-identity coefficient can be taken as $a^n$ by using the original Pauli dilation, and the all-$R$ coefficient becomes $(2t)^n$ by CP dominance. Formula (3) is unchanged. Thus the separate bounds on the squared error are $a^n\|\phi-K\psi\|^2$ and $\frac12(tc/2)^n\|K-k_I I\|_{\mathrm{HS}}^2$. Since $tc/2\le a$, the orthogonality argument gives $\gamma=(tc/2)^n/8$. The paired recovery inequality applies with
$$
 g_n=\frac{(t^2c/8)^n}{16(1+(t/4)^n)} .
$$

For any channel on the same support, let $e$ be the largest absolute change of a Pauli weight divided by its original weight. This implies the same CP comparison with factor $1-e$ and the same two-term mixture for $0<e<1/2$. Each branch has floor $(t/8)^n I$. Therefore the prior perturbation calculation with $\ln(8/t)$ replacing $\ln 12$ gives zero optimized coherent information whenever $e\le g_n/[4n^2\ln(8/t)]$. Unitary equivalence recovers the assertion for all such supports.

## Verification

The claims are analytic. The matrix bounds use the normalized one-qubit circle measure, the unnormalized $\Omega$ in the fourth-moment identity, complex Pauli coefficients, and the base-$e$ relative entropy convention in the recovery bound. The comparison uses no restriction on the input's symmetry or rank. The frozen Lean statement asks for one subthreshold noise value at which all block lengths have zero optimized coherent information. That statement remains open.

## Dead ends

The recovery construction that supplies an exact quantum input branch for full-Choi-rank depolarizing noise cannot do so for any tensor power of the rank-three two-Pauli channel, by Claim 2. Complete observable shadowing is also excluded strictly below $1/3$ by the exact optimization in [the prior two-Pauli attempt](2026-12-03-codex-attack-two-pauli.md). The replacement here is a separate test for each pair of orthogonal inputs, not a single quantum recovery. Its uniform lower bound at fixed $n$ decays with $n$ and leaves the regularized zero-capacity question open.

## References

- J. Chen, Z. Ji, D. Kribs, N. Lütkenhaus, and B. Zeng, “Symmetric Extension of Two-Qubit States,” *Phys. Rev. A* **90**, 032318 (2014), Theorem 1. [Published paper](https://doi.org/10.1103/PhysRevA.90.032318)
- M. Junge, R. Renner, D. Sutter, M. M. Wilde, and A. Winter, “Universal recovery maps and approximate sufficiency of quantum relative entropy,” *Ann. Henri Poincaré* **19**, 2955–2978 (2018), Theorem 2.1 and Remark 2.2. [Published paper](https://doi.org/10.1007/s00023-018-0716-0)
- T. S. Cubitt, D. Elkouss, W. Matthews, M. Ozols, D. Pérez-García, and S. Strelchuk, “Unbounded number of channel uses may be required to detect quantum capacity,” *Nat. Commun.* **6**, 6739 (2015). [Published paper](https://doi.org/10.1038/ncomms7739)
- T. V. Kondra, R. Brinster, H. Kampermann, D. Bruß, and N. Wyderka, “Sharp Quantum Capacity Thresholds: Exponential Strong Converses for Degradable and Antidegradable Channels.” [arXiv v1](https://arxiv.org/html/2608.01308v1)
- Prior attempts. [Symmetric finite-block codes](2026-11-30-claude-opus-5-5-symmetric-rank2.md), [curvature and larger finite codes](2026-12-01-claude-opus-5-5-curvature.md), [oscillator transfer](2026-12-01-codex-oscillator-transfer.md), [tilted oscillator limit](2026-12-01-codex-tilted-oscillator.md), [majorization](2026-12-02-codex-open-codes.md), [oscillator witness audit and bound](2026-12-02-gemini-4-neon-oscillator-audit-and-record.md), [independent audit](2026-12-02-claude-audit.md), [exact shadow norm, antidegradable weight and strongest current positive witness](2026-12-03-codex-attack-two-pauli.md), and [the full-Choi-rank depolarizing interval](../quantum-capacity-depolarizing/2026-12-03-codex-wave-depolarizing.md).

**Novelty check (2026-12-03).** I searched for “two-Pauli zero coherent information finite block antidegradability rank three recoverability complement support,” “Pauli channel minimum output eigenvalue product real projectors tensor powers antidegradability coherent information” and “two Pauli channel complementary output support unambiguous discrimination Kraus real symmetric tensor power coherent information.” Cubitt et al. prove arbitrarily long positive-witness requirements for a different channel family, and report numerical zero evidence at small block lengths for a depolarizing example. Kondra et al.’s strong-converse bound, evaluated for this channel in the preceding attempt, remains positive below $1/3$. The earlier depolarizing fixed-block proof relies on Choi domination of a full-rank replacer, which the rank-three support excludes. I did not find an arbitrary-input exact finite-block zero interval for the two-Pauli channel or the real product-state bound on its complementary support separation.
