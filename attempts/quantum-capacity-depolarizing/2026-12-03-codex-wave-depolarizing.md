---
problem: quantum-capacity-depolarizing
date: 2026-12-03
attempter: codex-wave-depolarizing
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

For every block length $n$, the maximum coherent information of the qubit depolarizing channel is exactly zero throughout an explicit interval below $p=1/4$. The proof covers arbitrary mixed and entangled inputs and gives a logarithmic lower bound on the block length required for a positive witness approaching $1/4$. The same construction gives a zero neighborhood at each fixed block length around every full-Choi-rank antidegradable channel. A smaller neighborhood gives zero optimized private information at that block length.

## Approach

I tried to extend antidegradability's entropic converse across its boundary by analyzing the strict loss of mutual information under an antidegrading map. A full-rank Choi matrix allows a complementary output to reveal the original input exactly on a fixed-probability branch. The receiver has a completely depolarizing component, so any recovery it simulates has some spurious successful outcomes. Quantitative recoverability converts this obstruction into a strict coherent-information gap. A channel mixture then extends the exact sign of the gap to an explicit neighborhood at each finite block length.

## Claims

Use base-two entropy and relative entropy. For a completely positive (CP) map $\mathcal A$, write $\mathcal A\le_{\mathrm{CP}}\mathcal B$ when $\mathcal B-\mathcal A$ is CP. Let $\mathcal T(X)=\operatorname{Tr}(X) I_B/d_B$, with $d_B=\dim B$.

1. **[proved]** Let $\mathcal N$ be antidegradable with $\beta\mathcal T\le_{\mathrm{CP}}\mathcal N\le_{\mathrm{CP}}\kappa\mathcal T$, where $0<\beta\le1\le\kappa$. For any input $\rho$ to $n$ copies, putting $g=(\beta^2/\kappa)^n$ and $\lambda=\|\rho\|_\infty$,
   $$
   I_c(\rho,\mathcal N^{\otimes n})
      \le \tfrac12\log_2\!\bigl(1-g(1-\lambda^2)\bigr).
   $$
   In particular the coherent information is strictly negative at every mixed input.
2. **[proved]** For a channel $\mathcal M$ with the same input and output spaces, let $J_{\mathcal M}$ be its normalized Choi matrix and put
   $$
   e=\bigl\|J_{\mathcal N}^{-1/2}(J_{\mathcal M}-J_{\mathcal N})J_{\mathcal N}^{-1/2}\bigr\|_\infty.
   $$
   Under the assumptions of Claim 1, if $e\le g/[8n^2\ln(2d_B/\beta)]$, then
   $$
   I_c(\rho,\mathcal M^{\otimes n})\le -\frac{g}{8\ln 2}(1-\lambda)
   $$
   for every input. This gives an open neighborhood on which the optimized $n$-use coherent information is exactly zero.
3. **[proved]** In the total Pauli error convention of the frozen problem, if
   $$
   0\le \delta=\tfrac14-p\le
        \frac{27^{-n}}{32n^2\ln 12},
   $$
   then $\max_\rho I_c(\rho,\mathcal D_p^{\otimes n})=0$. In particular any family of positive witnesses along $p\uparrow1/4$ must have block lengths $n$ with
   $\liminf n/\ln(1/(1/4-p))\ge 1/\ln27$.
4. **[proved]** Fix $n$ and set $b=\beta^n$, $k=\kappa^n$, $v=b/k$, and $\mu=(\beta/(2d_B))^n$. If $e\le b^2v^8\mu/(32n)$, then for every input pair with $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$,
   $$
   D\big((\mathcal M^c)^{\otimes n}(\rho)\big\|(\mathcal M^c)^{\otimes n}(\sigma)\big)
   \ \ge\
   D\big(\mathcal M^{\otimes n}(\rho)\big\|\mathcal M^{\otimes n}(\sigma)\big).
   $$
   Consequently the optimized private information of $\mathcal M^{\otimes n}$ is zero in this neighborhood.

## Details

### Claim 1. A strict gap from exact recovery on a complementary branch

First, if channels satisfy $c\mathcal N_1\le_{\rm CP}\mathcal N_2$, with $0<c\le1$, a CP trace-nonincreasing operation on the complement of $\mathcal N_2$ produces $c\mathcal N_1^c$. For $c<1$, realize $\mathcal N_2=c\mathcal N_1+(1-c)\mathcal V$ in a Stinespring dilation with the two environments in a direct sum. Projecting onto the first summand produces the specified operation. For another choice of complement, Stinespring uniqueness transfers the operation using an isometry out of the minimal environment. For $c=1$ the channels coincide. A failure flag turns the operation into a channel. The success probability is constant on all input states, also on joint inputs with a reference.

In particular, since $\beta^n\mathcal T^{\otimes n}\le_{\rm CP}\mathcal N^{\otimes n}$, the complementary output of $\mathcal N^{\otimes n}$ yields the whole input exactly on a branch with probability $b=\beta^n$. Indeed a dilation of $\mathcal T^{\otimes n}$ prepares a maximally entangled state between the receiver and an environment register of the same size, and sends the input unchanged to a separate environment register.

Let $\psi_{RA}$ be a pure-state purification of the input, with $A$ now the $n$-copy input, and let $\omega_{RB}$, $\omega_{RE}$ denote the receiver and complementary states. Write $\tau=I_{B^{\otimes n}}/d_B^n$. Tensoring the CP inequalities gives
$$
b\,\rho_R\otimes\tau\ \preceq\ \omega_{RB}\ \preceq\ k\,\rho_R\otimes\tau,
\qquad k=\kappa^n.
$$
For any proposed recovery channel from $B^{\otimes n}$ to $E$, compose with the complementary success operation into $A$, and call the resulting trace-nonincreasing map $\Gamma$. Let $s=\operatorname{Tr}[(\operatorname{id}_R\otimes\Gamma)(\omega_{RB})]$. Then $s\le k\,\operatorname{Tr}\Gamma(\tau)$. In the recovered state, the probability of a successful branch with joint $RA$ output orthogonal to $\psi_{RA}$ is at least
$$
b\bigl(\operatorname{Tr}\Gamma(\tau)-
     \langle\psi|\rho_R\otimes\Gamma(\tau)|\psi\rangle\bigr)
 \ \ge\ \frac{b}{k}(1-\lambda^2)s.
$$
The last step follows from the Schmidt expansion of $\psi$, since $\langle\psi|\rho_R\otimes T|\psi\rangle=\sum_i\lambda_i^2\langle i|T|i\rangle\le\lambda^2\operatorname{Tr}T$ for positive $T$.

The true complementary state gives measurement probabilities $(b,0,1-b)$ for successful output on $\psi$, successful output orthogonal to $\psi$, and failure. The recovered state's probabilities are bounded as above. Monotonicity of root fidelity $F$ under these operations and Cauchy–Schwarz give
$$
F\ \le\ \sqrt{b[1-(b/k)(1-\lambda^2)]s}+\sqrt{(1-b)(1-s)}
   \ \le\ \sqrt{1-(b^2/k)(1-\lambda^2)}.
$$
This holds for every recovery channel. The $n$-copy antidegrading map takes $\omega_{RE}$ to $\omega_{RB}$. Dilate it as an isometry from $E$ to $B^{\otimes n}C$ and apply the Fawzi–Renner inequality for $I(R:C\mid B^{\otimes n})$. Composing its recovery with a CPTP left inverse of the isometry gives a recovery from $B^{\otimes n}$ to $E$ with
$I(R:E)-I(R:B)\ge -2\log_2 F$.
Because $RBE$ before antidegradation is pure, this mutual-information difference is $-2I_c$. Substitution gives Claim 1.

### Claim 2. Preserving the sign when the channel is perturbed

The normalized Choi bound gives $(1-e)\mathcal N\le_{\rm CP}\mathcal M$. If $e>0$ and $e\le1/2$, it also gives
$$
\mathcal M=(1-2e)\mathcal N+2e\mathcal V,\qquad
\mathcal V\ge_{\rm CP}\tfrac12\mathcal N
$$
for a channel $\mathcal V$. These follow by subtracting the designated CP portion of $\mathcal M$ and normalizing the output trace. For $e=0$ use Claim 1 directly.

Fix the ensemble of pure eigenvectors $\psi_i$ of $\rho$ with weights $\lambda_i$, numbered with $\lambda_1=\lambda$. Let $\chi_B$, $\chi_E$ denote their receiver and complementary Holevo informations for $\mathcal N^{\otimes n}$. For a pure input the output entropy equals the complementary entropy, so $I_c(\rho,\mathcal N^{\otimes n})=\chi_B-\chi_E$. The same identity holds for $\mathcal M^{\otimes n}$ with the same ensemble.

On the receiver side expand the tensor product of the displayed mixture. Revealing the branch can only increase Holevo information, and its weights are input independent. The $\mathcal N^{\otimes n}$ branch has probability $a=(1-2e)^n$. Every other branch has output at least $\mu I$, with $\mu=(\beta/(2d_B))^n$, on every normalized input. For any such channel $\mathcal B$,
$$
\chi_{\mathcal B}\le \sum_i\lambda_i D(\mathcal B(\psi_i)\|\mathcal B(\psi_1))
  \le (1-\lambda)\log_2(1/\mu).
$$
The first inequality follows by subtracting the nonnegative relative entropy of the ensemble mean to $\mathcal B(\psi_1)$. The $i=1$ term vanishes and each other term is bounded by $\log_2(1/\mu)$ using the eigenvalue floor.

On the environment side, $(1-e)^n\mathcal N^{\otimes n}\le_{\rm CP}\mathcal M^{\otimes n}$ and the complementary branch comparison gives Holevo information at least $t\,\chi_E$ with $t=(1-e)^n$. Since $a\le t$, the trial coherent information is bounded by
$$
t(\chi_B-\chi_E) + (1-a)(1-\lambda)n\log_2(2d_B/\beta).
$$
By Claim 1 and $\ln(1-x)\le -x$, the first term is at most $-t\,g(1-\lambda)/(2\ln2)$. Bernoulli's inequality gives $1-a\le2ne$ and $t\ge1-ne$. With the stated bound on $e$, the positive term is at most $g(1-\lambda)/(4\ln2)$ and $t\ge3/4$. This proves the claimed cancellation including its strict margin. Pure inputs attain zero.

### Claim 3. The depolarizing interval

The symmetric channel $X\mapsto \frac23 P_{\rm sym}(X\otimes I_2)P_{\rm sym}$, with $P_{\rm sym}=(I+F)/2$ for the two-qubit swap $F$, has both marginals $\mathcal D_{1/4}(X)=\frac23 X+\operatorname{Tr}(X)I_2/6$. Indeed the four terms in the partial trace of the unscaled expression give $2X,X,X,\operatorname{Tr}(X)I_2$ divided by four. This is CP and the marginal identity proves trace preservation. A Stinespring dilation of the joint channel gives an antidegrader by keeping the other clone from the environment.

For $\mathcal D_{1/4}$, the normalized Choi eigenvalues in the Bell basis are $3/4,1/12,1/12,1/12$. Relative to $J_{\mathcal T}=I_4/4$, these give $\beta=1/3$, $\kappa=3$, and $g=27^{-n}$. For $\mathcal M=\mathcal D_{1/4-\delta}$, the first normalized relative Choi eigenvalue shift is $4\delta/3$ and the other three are $-4\delta$, giving $e=4\delta$. Claim 2 now gives the interval.

For the asymptotic statement, positivity requires $\delta>27^{-n}/(32n^2\ln12)$. Taking logs gives $\ln(1/\delta)<n\ln27+2\ln n+\ln(32\ln12)$. Along any subsequence with bounded $n/\ln(1/\delta)$, the $2\ln n$ term is $o(\ln(1/\delta))$. This proves the lower limit.

### Claim 4. Strict relative-entropy domination at fixed block length

Work first at $\mathcal N^{\otimes n}$, and denote its receiver and complementary channels by $\mathcal B,\mathcal E$. The universal recovery theorem of Junge et al. applied to the antidegrading map and the pair $\mathcal E(\rho),\mathcal E(\sigma)$ gives a recovery $\mathcal R:B^{\otimes n}\to E$ that satisfies $\mathcal R\mathcal B(\sigma)=\mathcal E(\sigma)$. The relative-entropy gap is at least $-2\log_2 F(\mathcal E(\rho),\mathcal R\mathcal B(\rho))$.

Let $\mathcal K:E\to A$ be the successful complementary operation from Claim 1, so $\mathcal K\mathcal E=b\,\operatorname{id}$. Define $L=\mathcal K\mathcal R\mathcal B/b$, so $L(\sigma)=\sigma$. Restrict inputs to the support of $\sigma$, which also contains the range of $L$ on that support by positivity and $L(\sigma)=\sigma$. The two CP bounds on $\mathcal B$ yield, for $X\ge0$,
$$
v\,\operatorname{Tr}(X)\sigma\ \preceq\ L(X)\
        \preceq\ v^{-1}\operatorname{Tr}(X)\sigma,
\qquad v=b/k.
$$
For example, $\mathcal K\mathcal R(\tau)\succeq b\sigma/k$ follows from $\mathcal B(\sigma)\preceq k\tau$, and substituting $\mathcal B(X)\succeq b\operatorname{Tr}(X)\tau$ proves the lower bound. The upper bound follows by interchanging the use of the two CP inequalities.

The compact convex set of $G\ge0$ on the support with $\operatorname{Tr}(G\sigma)=1$ is preserved by $L^\dagger$. A fixed point satisfies $vI\preceq G\preceq v^{-1}I$ by applying its defining functional to the last display. The conjugated map $\Lambda(X)=G^{1/2}L(G^{-1/2}XG^{-1/2})G^{1/2}$ preserves trace and obeys $\Lambda(X)\succeq v^2\operatorname{Tr}(X)G^{1/2}\sigma G^{1/2}$ for $X\ge0$. Thus $\|\Lambda(Y)\|_1\le(1-v^2)\|Y\|_1$ on traceless Hermitian $Y$, by subtracting the displayed replacer map and using trace-norm contractivity of positive trace-preserving maps on Hermitian inputs. If $v=1$ then $\Lambda$ is that replacer and the same inequality holds.

Take $X=\rho-\sigma$ and $Y=G^{1/2}(X-\operatorname{Tr}(GX)\sigma)G^{1/2}$. Its trace is zero, $\|Y\|_1\ge v\|X\|_1/2$ by the triangle inequality and $\operatorname{Tr}X=0$, and $\|\Lambda(Y)-Y\|_1\le v^{-1}\|L(X)-X\|_1$ by $L(\sigma)=\sigma$. Therefore $\|L(\rho)-\rho\|_1\ge v^4\|\rho-\sigma\|_1/2$. Applying the trace-nonincreasing operation $\mathcal K$ to the recovery error gives
$$
\|\mathcal E(\rho)-\mathcal R\mathcal B(\rho)\|_1
     \ge b v^4\|\rho-\sigma\|_1/2.
$$
The fidelity bound $F^2\le1-\|\cdot\|_1^2/4$ then gives an unperturbed relative-entropy gap of at least $b^2v^8\|\rho-\sigma\|_1^2/(16\ln2)$.

For the perturbation use the same branch comparison as in Claim 2, now with relative entropy. In every receiver branch bounded below by $\mu I$ on normalized inputs, its output relative entropy is at most $\|\rho-\sigma\|_1^2/(2\mu\ln 2)$. This follows by integrating the relative-entropy Hessian along the affine line between the two outputs. The derivative of the matrix logarithm there is the resolvent integral, whose quadratic form is bounded above by $\|\mathcal B(\rho)-\mathcal B(\sigma)\|_2^2/\mu$ in natural units. The trace-preserving CP branch contracts the input trace norm and $\|\cdot\|_2\le\|\cdot\|_1$. The unchanged receiver branch contributes the original receiver relative entropy with weight $a$; on the environment side, the original complementary relative entropy is retained with weight at least $t$, even after adding the failure outcome. With $a\le t$, the new gap is at least
$$
\left(\frac{t b^2v^8}{16\ln2}-\frac{1-a}{2\mu\ln2}\right)\|\rho-\sigma\|_1^2 .
$$
Using $1-a\le2ne$, $t\ge1-ne$, and the stated bound on $e$ shows this is nonnegative. Apply the comparison to each ensemble member against the ensemble mean and average to bound the private information. A singleton ensemble attains zero.

## Verification

The arguments are analytic. I also checked the cloning marginals and the Choi matrix eigenvalue ratios by exact integer matrix identities. The CP ordering uses normalized Choi matrices, the recoverability estimate uses root fidelity, and each channel comparison retains its specified success probability when a reference is present. The proof of Claim 4 compares input pairs on the channel input space with no quantum reference. The new statements are finite-block results, and the frozen Lean proposition quantifies over the regularized capacity.

## Dead ends

I tried to obtain a single strict margin at the antidegradable boundary that could absorb a fixed noise perturbation on every block length. An entropy-normalized coherent-information margin cannot be uniform. The uniform mixture of the two computational repetition words has entropy one and its pure-component Holevo information at the receiver tends to one, as the classical decoding error tends to zero on the resulting binary symmetric channel of crossover $1/6$. Its environment Holevo information is at most one, and antidegradability makes the coherent information nonpositive, so this mixed sequence has coherent information tending to zero. It witnesses the loss of a uniform entropy-proportional strict margin.

I also tried to use the relative-entropy comparison as a tensorized converse. The comparison in Claim 4 is the unassisted less-noisy order. The tensorization theorem applies to the complete order with arbitrary quantum side information. In its amplified setting the common replacer output is $\rho_R\otimes I_B/d_B$, which depends on the input's marginal on the reference. Consequently the scalar comparison of $L(X)$ to $\operatorname{Tr}(X)\sigma$ in the proof of Claim 4 does not apply to arbitrary amplified pairs. The frozen question of a single $p<1/4$ with zero regularized capacity remains open.

## References

- O. Fawzi and R. Renner, “Quantum conditional mutual information and approximate Markov chains,” *Commun. Math. Phys.* **340**, 575–611 (2015), Theorem 5.1. [Author text](https://arxiv.org/abs/1410.0664)
- M. Junge, R. Renner, D. Sutter, M. M. Wilde and A. Winter, “Universal recovery maps and approximate sufficiency of quantum relative entropy,” *Ann. Henri Poincaré* **19**, 2955–2978 (2018), Theorem 2.1 and Remark 2.2. [Published article](https://doi.org/10.1007/s00023-018-0716-0), [author text](https://arxiv.org/html/1509.07127)
- R. F. Werner, “Optimal cloning of pure states,” *Phys. Rev. A* **58**, 1827–1832 (1998). [Author text](https://arxiv.org/abs/quant-ph/9804001)
- C. Hirche, C. Rouzé and D. Stilck França, “On contraction coefficients, partial orders and approximation of capacities for quantum channels,” *Quantum* **6**, 862 (2022), Lemma 3.1 and Theorem 4.13. [Published article](https://doi.org/10.22331/q-2022-11-28-862)
- C. Zhu and X. Wang, “Quantum incapacity from observable shadows,” Section S2. [arXiv v3](https://arxiv.org/html/2607.24693v3)
- T. V. Kondra, R. Brinster, H. Kampermann, D. Bruß and N. Wyderka, “Sharp quantum capacity thresholds: Exponential strong converses for degradable and antidegradable channels,” Section VI and Eq. (49). [arXiv v1](https://arxiv.org/html/2608.01308v1)
- R. G. Ahmed et al., “A depolarizing choir sings in Gaussian harmony,” Theorem 6. [arXiv v3](https://arxiv.org/html/2609.39747v3)
- Prior attempts consulted. [Shadowing SDP](2026-11-28-claude-opus-5-5-shadowing-sdp.md), [finite Dicke certificates](2026-11-30-claude-opus-5-5-shifted-rank2-certificate.md), [curvature comparison](2026-12-01-claude-opus-5-5-curvature.md), [analytic shadowing obstruction](2026-12-02-codex-open-quantum.md), [Gaussian transfer](2026-12-02-gemini-4-neon-bosonic-lan-transfer-and-bounds.md), [independent audit](2026-12-02-claude-audit.md), and [growing-cutoff transfer and positivity record](2026-12-03-codex-attack-depolarizing.md).

**Novelty check (2026-12-03).** I searched for “depolarizing channel finite blocklength zero coherent information threshold strictly below antidegradability every n near no cloning Petz recoverability” and “antidegradable full rank Choi recoverability finite blocklength interior zero coherent information fidelity postselected complement replacement.” I checked the recovery theorems above and the exact antidegradable-weight bound in Kondra et al. Their bound is on regularized capacity and positive below $1/4$. Zhu–Wang prove a tensorizing zero-capacity criterion and the prior analytic attempt excludes their observable-shadowing witness below $1/4$. The symmetric-subspace upper bounds in the other prior attempts apply to restricted inputs. I found no arbitrary-input exact finite-block zero interval below the depolarizing antidegradability threshold, or a full-Choi-rank finite-block zero neighborhood from this recovery argument.
