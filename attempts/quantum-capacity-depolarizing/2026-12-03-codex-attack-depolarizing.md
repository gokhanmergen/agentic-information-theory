---
problem: quantum-capacity-depolarizing
date: 2026-12-03
attempter: codex-attack-depolarizing
model: gpt-6.2-sol
type: new-bound
status: unverified
---

## Summary

The coherent information of the Dicke-encoded depolarizing channel converges to that of its emergent thermal attenuator with error $O_\eta((K+1)\log(M+1)/M)$, uniformly over inputs with at most $K$ excitations on $M$ qubits. This sharpens the fixed-cutoff estimate of Ahmed et al. and also allows the cutoff to grow as $K=o(M/\log M)$. Reusing the exact rank-two witness from the previous attempt and increasing the noise in the independent Arb checker gives a separate improvement to the certified threshold lower bound.

## Approach

I tried to resolve the frozen statement by using the antidegradability of the emergent Gaussian channel as a zero-capacity criterion below the qubit antidegradability threshold. The transfer applies to a restricted input subspace. I therefore studied what happens when that subspace grows with block length. The Schur decomposition identifies the physical channel as a flagged mixture of loss-cloning channels. Matching each branch to its own Gaussian parameters avoids the square root of a first-order deviation in the published estimate. Averaging the Gaussian channels cancels the leading parameter deviations. A separate upper bound controls how much coherent information the flags can restore.

## Claims

1. **[proved]** Fix $0<\eta<1$, let $p=3(1-\eta)/4$, and write
   $$
   \Psi_\eta=\mathrm{Amp}_{(1+\eta)/(2\eta)}\circ
      \mathrm{Loss}_{2\eta^2/(1+\eta)} .
   $$
   There is $C_\eta<\infty$ such that for $M\ge1$, $0\le K\le M$, and every state $\rho$ on Fock levels $0,\ldots,K$,
   $$
   \left|I_c(J_M\rho J_M^\dagger,\mathcal D_p^{\otimes M})-
          I_c(\rho,\Psi_\eta)\right|
       \le C_\eta\,\frac{(K+1)\log_2(M+1)}{M}.
   $$
   Here $J_M|k\rangle=|D^M_k\rangle$ is the Dicke isometry. The estimate is uniform over the input rank.
2. **[proved]** The emergent channel $\Psi_\eta$ is antidegradable exactly when $\eta\le 1/\sqrt 2$. Consequently at fixed $p\in[\tfrac34(1-1/\sqrt2),\tfrac34)$ and $K_M=o(M/\log M)$, the maximum block coherent information on the indicated Dicke subspaces tends to zero.
3. **[proved]** *(Computer-assisted.)* $p_0>507849/2500000=0.2031396$ in the total-error convention of the problem. The previous explicit certified value was $0.2031$. The channel cutoff and exact state are reused from that certificate.

## Details

### Claims 1–2

All constants below may depend on $\eta$ and are independent of $K,M,\rho$. Put $\alpha=2\eta/(1+\eta)$. Write $C_{s\to N}$ for the symmetric universal cloner and $L_{M\to s}$ for partial trace onto $s$ symmetric qubits. Dicke bases on their respective output spaces are identified with Fock basis vectors. Theorem 9 and Theorem 12 of Ahmed et al., arXiv:2609.39747v3, give the output on symmetric inputs up to a Schur unitary as a direct sum over $N$, with a maximally mixed multiplicity factor in each summand. Its channel on the spin sector $N$ is the mixture of
$$
\Lambda_{N,s}=C_{s\to N}\circ L_{M\to s}
$$
over $0\le s\le N$. Let $\mathbb E$ refer to the joint weights $p_N\pi_s$ of those theorems. The weights are independent of the input. The original receiver can discard multiplicity registers and retain $N$ without changing coherent information, since the multiplicity state is then independent of the input and the other output registers conditional on $N$. Discarding $N$ as well gives the unflagged mixture $\overline\Lambda=\mathbb E\Lambda_{N,s}$. Giving the receiver $N,s$ gives an extension, because forgetting $s$ recovers the original $N$-flagged mixture. Thus the coherent information of the original channel lies between those of the unflagged and $(N,s)$-flagged mixtures by data processing on the receiver.

**Parameter moments.** Write $q=N/M$ and $u=(s+1)/(N+1)$. Then
$$
   |\mathbb E(q-\eta)|+|\mathbb E(u-\alpha)|=O_\eta(M^{-1}),
   \qquad
   \mathbb E\big[(q-\eta)^2+(u-\alpha)^2\big]=O_\eta(M^{-1}).
\tag{1}
$$
For $q$, let $X\sim\mathrm{Bin}(M,(1+\eta)/2)$ and $q_* = 2X/M-1$. By Eq. (III.2) and the exact expression preceding it, the law of $q$ is the reweighting of $q_*$ by $w_M$, where $w_M=0$ for negative arguments and, for $x\ge0$ in the support of $q_*$,
$$
 w_M(x)=\frac{1+\eta}{2\eta}
        \left[1-\left(\frac{1-\eta}{1+\eta}\right)^{Mx+1}\right]
        \frac{2x+2/M}{1+x+2/M}.
$$
The weight is bounded by $(1+\eta)/(2\eta)$. Since $q_*$ has mean $\eta$ and variance $(1-\eta^2)/M$, this proves the second moment estimate. On $|x-\eta|\le\eta/2$, the weight differs from $w_\infty(\eta)=1$ by at most $O_\eta(|x-\eta|+M^{-1})$: the power term is exponentially small there and $2x/(1+x)$ is Lipschitz. The complementary event under $q_*$ has probability $O_\eta(M^{-1})$ by Chebyshev. Thus $\mathbb E[(q_*-\eta)(w_M(q_*)-1)]=O_\eta(M^{-1})$, which proves the $q$-bias estimate. For $u$, Theorem 12 says $s+1$ has the law of $\mathrm{Bin}(N+1,\alpha)$ conditioned on its being positive. Consequently its normalized bias is
$$
  \mathbb E[u-\alpha\mid N]
     =\frac{\alpha(1-\alpha)^{N+1}}{1-(1-\alpha)^{N+1}},
$$
and its second moment about $\alpha$ is bounded by $(1-\alpha)/(N+1)$, by dropping the conditioning in the numerator and bounding its probability from below by $\alpha$. Average first on $N\ge M\eta/2$, then use $\Pr(q<\eta/2)=O_\eta(M^{-1})$ and boundedness on the remaining event. This proves (1).

**Matching the branch parameters.** Use a fixed closed rectangle strictly inside $(0,1)^2$ with $(\eta,\alpha)$ in its interior. Call a pair good when $(q,u)$ lies in this rectangle. Its complement has probability $O_\eta(M^{-1})$ by (1). On good pairs both $s$ and $M-s$ are at least $c_\eta M$ for large enough $M$, with $c_\eta>0$, because $s/M=qu+(u-1)/M$. Assume $K\le c_\eta M/2$. The estimates (IV.10) and (IV.16) in Ahmed et al. with matched $T=s/M$ and $G=1/u$ give
$$
 \begin{split}
 \|L_{M\to s}-\mathrm{Loss}_{s/M}\|_{\diamond,K}
      &\le 2\sqrt{\frac{K(K-1)}{2(M-1)(M-K+1)}},\\
 \|C_{s\to N}-\mathrm{Amp}_{1/u}\|_{\diamond,K}
      &\le 2\sqrt{\frac{(K+1)(K+2)}{(s+2)(s+1-K)}} .
 \end{split}
\tag{2}
$$
Both bounds are $O_\eta((K+1)/M)$; for $K=0$ the first numerator is zero. In particular the first-order parameter differences that were bounded in (IV.27)–(IV.29) of that paper vanish in (2). The cutoff on the second line is valid after either loss channel since neither adds excitations. Define the proxy $\Gamma_{N,s}$ to be
$$
  \Gamma(q,u)=\mathrm{Amp}_{1/u}\circ\mathrm{Loss}_{qu}
$$
on good pairs and $\Psi_\eta=\Gamma(\eta,\alpha)$ on bad pairs. Replacing $s/M$ by $qu$ incurs an additional $O_\eta(\sqrt{K+1}/M)$ by the dilation derivative bound below. On bad pairs the diamond distance is at most 2. Hence
$$
   \mathbb E\|\Lambda_{N,s}-\Gamma_{N,s}\|_{\diamond,K}
     =O_\eta((K+1)/M).
\tag{3}
$$

**Dilation smoothness.** A shared choice of isometry $V(q,u)$ for $\Gamma(q,u)$ applies a beam splitter of angle $\arccos\sqrt{qu}$ to the input and a vacuum environment, and then a two-mode squeezer of parameter $\operatorname{arcosh}(1/\sqrt u)$ to the surviving signal and a second vacuum. The angles have bounded derivatives up to order two on the rectangle. For the beam splitter generator $a^\dagger e-ae^\dagger$, its first and second powers on input supported in levels $0,\ldots,K$ tensored with the vacuum have operator norms $O(\sqrt{K+1})$ and $O(K+1)$, respectively. For the first power use $a$ on the input. For the second use $a^\dagger a$ and $\sqrt 2\, a^2$ on the input in orthogonal environment levels. For the squeezer generator $a^\dagger e^\dagger-ae$, the corresponding operators are $a^\dagger$ and, for the second power, $aa^\dagger$ and $\sqrt 2(a^\dagger)^2$. All these finite-support input vectors lie in the domain of the corresponding generator powers. The generated unitaries preserve the generator norms on those vectors, so these are bounds on isometry derivatives in the angle parameters. The loss isometry and its derivatives have total signal and loss-environment excitation number at most $K$, so the amplifier estimates apply also when composing with those derivatives. The first partial derivatives of $V$ are therefore $O_\eta(\sqrt{K+1})$ and the second partial derivatives $O_\eta(K+1)$ in operator norm, including mixed derivatives. Partial trace of $V X V^\dagger$ gives first and second derivative bounds of the same orders for $\Gamma$ in restricted diamond norm, by differentiating the two factors and bounding $\|A X B^\dagger\|_1\le\|A\|\|B\|\|X\|_1$, also after tensoring with an identity. The same beam-splitter calculation bounds the change from $s/M$ to $qu$ in (3), with angle derivative bounded on a fixed compact subinterval of $(0,1)$.

**Unflagged mixture.** A second-order Taylor estimate in restricted diamond norm at $(\eta,\alpha)$, applied on the good rectangle, gives
$$
   \|\overline\Gamma-\Psi_\eta\|_{\diamond,K}
          = O_\eta((K+1)/M),
          \qquad \overline\Gamma=\mathbb E\,\Gamma_{N,s}.
\tag{4}
$$
Indeed the first-order terms average to $O_\eta(\sqrt{K+1}/M)$ by the bias estimates (1), which remain valid when multiplied by the good-pair indicator since the deviations are bounded and the bad event has probability $O_\eta(M^{-1})$. Averaging the Taylor remainder uses the second moment in (1).

**Information in the flags.** For a purification $\varphi_{RA}$ of $\rho$, write $\psi_{N,s}=(I_R\otimes V(q,u))\varphi$ for good pairs and $\psi_{N,s}=\psi_*=(I_R\otimes V(\eta,\alpha))\varphi$ for bad pairs. The first derivative bound shows that
$\mathbb E\|\psi_{N,s}-\psi_*\|^2=O_\eta((K+1)/M)$.
The mixture $\omega=\mathbb E|\psi_{N,s}\rangle\langle\psi_{N,s}|$ has rank at most $d=(M+1)^2$ and largest eigenvalue at least $1-b$ where $b=\mathbb E\|\psi_{N,s}-\psi_*\|^2$. This follows by taking the Rayleigh quotient on $\psi_*$ and using $1-|\langle v,w\rangle|^2\le\|v-w\|^2$ for unit vectors. If $b\le1/2$, then $S(\omega)\le h_2(b)+b\log_2(d-1)$ by maximizing the entropy of the remaining eigenvalues. Writing $F$ for the joint flag $(N,s)$ and $E$ for the environments of the proxy dilations, the increase from the unflagged coherent information to the flagged one is $I(R:F\mid B)$. It is bounded by $I(RB:F)\le I(RBE:F)=S(\omega)$, using the pure conditional states. In the range $b\le C_\eta (K+1)/M\le1/2$ this is $O_\eta((K+1)\log(M+1)/M)$.

Finally, (3) gives the same trace-distance bound $O_\eta((K+1)/M)$ for both the unflagged outputs and the $(N,s)$-flagged outputs of the real mixture and its proxy on the purified input. Equation (4) estimates the unflagged proxy against $\Psi_\eta$. Winter's conditional entropy bound (Lemma 2) converts each half-trace-distance bound $t$ to $2t\log_2(\dim R)+(1+t)h_2(t/(1+t))$, with $\dim R\le K+1$. Combining with the flag information bound and the data-processing sandwich proves Claim 1 when $(K+1)/M$ is sufficiently small. In the other range use $|I_c|\le\log_2(K+1)$ for both channels and enlarge $C_\eta$; this also covers the finitely many small $M$. The conditional entropies involving the oscillator are well defined with finite $R$; their entropy-difference form also holds since the oscillator outputs have bounded mean photon number for finite $K$.

For Claim 2, Lami–Khatri–Adesso–Wilde Eq. (11) characterizes 2-extendibility, equivalent to antidegradability, for a single-mode Gaussian channel with signal and noise matrices $X,Y$ in vacuum variance 1 units. Here $X=\sqrt\eta I$, $Y=(\eta^{-1}-\eta)I$. The condition is $\eta^{-1}-\eta\ge\tfrac12+|\eta-\tfrac12|$; it holds automatically for $\eta\le1/2$ and otherwise is equivalent to $\eta\le1/\sqrt2$. This supplies the converse left open in Claim 3 of the previous bosonic attempt, by a direct application of the published characterization. Antidegradability implies $I_c(\rho,\Psi_\eta)\le0$ by data processing and the opposite signs of coherent information for complementary outputs on a pure dilation. Thus Claim 1 upper-bounds the maximum block coherent information by a sequence tending to zero when $K_M=o(M/\log M)$. A pure input has coherent information zero, giving the matching lower limit.

### Claim 3

The exact vector amplitudes, residue decomposition and $L=320$ output truncation come from the previous interval-certified $p=0.2031$ witness. The independent checker evaluates its coherent information after $\Psi_{\eta(p)}$ followed by an erasure flag for occupancy outside levels $0,\ldots,319$. At $p=507849/2500000$, the checker gives strictly positive coherent information $1.65182931348465\times10^{-16}$ bits, with enclosure width about $3.25\times10^{-89}$. I use the conservative lower bound $1.65\times10^{-16}$. Finite witness and cutoff imply continuity in $p$. For a slightly larger $p'$ with the same positive sign, data processing gives positivity before the erasure truncation, and Theorem 6 of Ahmed et al. transfers positivity to a finite $M$ of qubit channel uses. For $0\le p''\le p'<3/4$, composing $\mathcal D_{p''}$ with a depolarizing channel of Bloch multiplier $\eta(p')/\eta(p'')$ gives $\mathcal D_{p'}$. Thus the coherent information witness stays positive for every $p''\le p'$, proving strictness at $0.2031396$. This transfer is the existing argument in the preceding attempt.

## Verification

Run from the repository root with Python and python-flint 0.9.0. The exact certificate specifies the state; the noise override changes only the channel parameters.

```sh
OPENBLAS_NUM_THREADS=1 python3 \
  attempts/quantum-capacity-depolarizing/code/audit-2026-12-02/indep_check_depol.py \
  attempts/quantum-capacity-depolarizing/code/gemini-oscillator/cert_depol_p2031_10000.json \
  --skip-float-checks --p-override 507849/2500000
```

The run printed CERTIFIED POSITIVE, zero Hermiticity violations, and maximum Weyl residual around $3.74\times10^{-94}$. It lasted about one minute on the local machine. The proof of Claim 1 uses the analytic loss and cloner estimates in arXiv:2609.39747v3 and conditional entropy continuity. It has not been formalized in Lean.

The separate multi-limb Weyl verifier also printed CERTIFIED POSITIVE and enclosed the value in $[1.65179808372420739\times10^{-16},1.65185617139836115\times10^{-16}]$ bits. It uses mpmath interval arithmetic and integer residuals in place of Arb. To replay it, install NumPy, SciPy and mpmath, then copy the prior JSON to a temporary file and replace its `p` field with the integer pair `[507849, 2500000]`. Run `attempts/quantum-capacity-depolarizing/code/gemini-oscillator/verify_depol.py` on that file with `--dps 45 --polish-dd`.

## Dead ends

The antidegradability threshold of the oscillator channel is strictly below the qubit threshold, but Claim 1 gives an error bound at each finite $M$, and the estimated error allows positive coherent information even inside the restricted subspace. The cutoff also excludes Dicke inputs with macroscopic excitation number, other symmetry sectors and non-permutation-invariant inputs. Thus even the uniform growing-cutoff estimate gives no zero-capacity point for the qubit channel below $1/4$. This is the gap in the attempted proof of the frozen statement.

## References

- R. G. Ahmed et al., “A depolarizing choir sings in Gaussian harmony,” v3, Thms. 6, 9, 12 and Lemmas 17–18, especially Eqs. (IV.29), (IV.32), (IV.43), (IV.48). [Preprint](https://arxiv.org/html/2609.39747v3)
- L. Lami, S. Khatri, G. Adesso, and M. M. Wilde, “Extendibility of Bosonic Gaussian States,” *Phys. Rev. Lett.* **123**, 050501 (2019), Eq. (11). [Published article](https://doi.org/10.1103/PhysRevLett.123.050501), [author text](https://arxiv.org/html/1904.02692)
- A. Winter, “Tight uniform continuity bounds for quantum entropies,” *Commun. Math. Phys.* **347**, 291–313 (2016), Lemma 2. [Author text](https://arxiv.org/abs/1507.07775)
- C. Zhu and X. Wang, “Quantum Incapacity from Observable Shadows,” v3. [Preprint](https://arxiv.org/html/2607.24693v3)
- Local attempts consulted: [shadowing SDP](2026-11-28-claude-opus-5-5-shadowing-sdp.md), [finite Dicke certificates](2026-11-30-claude-opus-5-5-shifted-rank2-certificate.md), [curvature test](2026-12-01-claude-opus-5-5-curvature.md), [shadowing obstruction](2026-12-02-codex-open-quantum.md), [Gaussian transfer and record](2026-12-02-gemini-4-neon-bosonic-lan-transfer-and-bounds.md), and [independent audit](2026-12-02-claude-audit.md).

**Novelty check (2026-12-03).** I checked Ahmed et al. v3 through the coherent information proof in Appendix IV. Its displayed estimate at fixed $K$ has order $O_\eta(M^{-1/4}(\log M)^{5/4})$, using (IV.32)/(IV.33), (IV.43) and (IV.48). Searches for “depolarizing choir convergence rate quantum capacity coherent information,” “quantum local asymptotic normality second order convergence quantum channels depolarizing symmetric Dicke,” and “depolarizing channel Gaussian limit coherent information finite block convergence second order loss cloning Schur” did not locate a bound of the stated order for this coherent-information transfer. Claim 1 uses their channel decomposition and comparison lemmas at matched parameters, with fluctuation averaging and the flag information estimate supplying the improvement. Claim 2 uses the existing Gaussian criterion. Claim 3 uses an existing state and verifier and advances the certified value by $0.0000396$ over the preceding repository attempt. A search for “qubit depolarizing channel quantum capacity threshold 2026 Ahmed choir emergent Gaussian 0.2031 lower bound upper bound” returned Ahmed et al.'s $0.2029161$ and did not locate a stronger external certified value.
