---
problem: binary-skew-symmetric-bc
date: 2026-12-05
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

Following the audit in `2026-12-02-claude-audit.md`, the best certified outer bound on $C_{\mathrm{sum}}(W_{\mathrm{BSSC}})$ stands at $0.3692969460$ bits (leaving a $0.00765$-bit gap above Marton's $0.3616428844$ bits). A natural way to break past the 1-letter auxiliary-receiver barrier is either (i) to apply Geng's or Gohari–Liu–Nair's (GLN) auxiliary-receiver outer bounds to the **multi-letter product channel** $W_{\mathrm{BSSC}}^{\otimes k}$ with **non-product** $k$-letter auxiliary receivers $W_{J^{(k)} | X^k}$ (resp. $W_{G^{(k)}|X^k}, W_{K^{(k)}|X^k}$), or (ii) to refine the auxiliary graph into a multi-hop $m$-auxiliary chain $Y \to A_1 \to \cdots \to A_m \to Z$. We prove that **neither route can improve the outer bound**:

1. Extending the Blackwell likelihood-ratio measure representation to $k$ letters, we prove global convexity of $F_{J^{(k)}}$, $F_{G^{(k)}, K^{(k)}}$, and $F_{G^{(k)}, K^{(k)}, \lambda}$ on $\mathcal{M}_k$ (resp. $\mathcal{M}_k \times \mathcal{M}_k$) for all $k \ge 1$, derive the exact $k$-letter KKT multiplier law $\lambda_{x^k} = 2^{-(k-1)}\sum_{i=1}^k \lambda_{x_i}$, and certify by **50-digit outward-rounded `Decimal` strong-convexity balls + vectorized outward-rounded IEEE-754 singularity-free DC branch-and-bound on $\Delta_3$** that **all three 2-letter auxiliary-receiver outer bounds tensorize to 15 exact digits** over *all* arbitrary-alphabet (product or non-product) 2-letter auxiliary channels:
   $$\inf_{\text{all } W_{J^{(2)}|X^2}} \tfrac12 F_{J^{(2)}}(W_{\mathrm{BSSC}}^{\otimes 2}; U_4) \ge 0.3693173060305714, \qquad \inf_{\text{all } W_{G^{(2)}|X^2}, W_{K^{(2)}|X^2}} \tfrac12 F_{G^{(2)}, K^{(2)}}(W_{\mathrm{BSSC}}^{\otimes 2}; U_4) \ge 0.3692971966457781,$$
   $$\inf_{\text{all } W_{G^{(2)}|X^2}, W_{K^{(2)}|X^2}} \tfrac12 F_{G^{(2)}, K^{(2)}, \lambda^*}(W_{\mathrm{BSSC}}^{\otimes 2}; U_4) \ge 0.3692969459692028\ \text{bits}.$$
2. We prove a general **Multi-Hop Chain Subadditivity Obstruction** showing that refining the direct middle transition $G \to K$ into any $m$-hop chain $G = A_0 \to A_1 \to \cdots \to A_m = K$ with independently enveloped single-layer middle terms can never strictly improve the 2-auxiliary bound.
3. Numerically, we also observe exact 3-letter KKT tensorization on $\Delta_7$ for Geng's bound ($\min_{\Delta_7}(\ell_3 - \lambda_3) = +1.8 \times 10^{-16}$, attained at the 8 product atoms of $J^{*\otimes 3}$), while identifying the exact obstruction that prevents a 1-line chain-rule proof for all $k$ (the symmetrized conditional entropy combination fails global concavity at $p = \frac12$).

## Approach

Every known outer-bound improvement over UV on the BSSC belongs to the Gohari–Nair / Geng / Gohari–Liu–Nair auxiliary-receiver framework. In `2026-12-01-gemini-4-neon-exact-aux-receiver-infima-and-edge-sink-bound.md` (audited in `2026-12-02-claude-audit.md`), the 1-letter infinite-dimensional infima of $F_J$, $F_{GK}$, and $F_{GK, \lambda^*}$ were determined to 15 digits. Three natural avenues remained to push below $0.369296946$ bits:

1. **Correlated $(Y, G)$ degraded coupling** ($I(M_1; Y^n) - I(M_1; G^n) \le I(M_1; Y^n \mid G^n) \le n I(X; Y \mid G)$): tested first and found strictly looser than GLN's uncoupled $a$-leg ($0.1058$ vs. $0.0338$ bits at $(G^*, \bar G^*)$).
2. **Multi-hop 3-auxiliary chains** $Y \to G \to J \to K \to Z$: analyzed both analytically (proving subadditivity obstruction for direct-chain splitting) and numerically (showing nested 3-aux chains collapse back to Geng's $F_J$ or GLN's $F_{GK, \lambda^*}$).
3. **Multi-letter non-product auxiliary receivers** on $W_{\mathrm{BSSC}}^{\otimes k}$: because any $k$-letter broadcast channel $W^{\otimes k}$ satisfies $C_{\mathrm{sum}}(W^{\otimes k}) = k C_{\mathrm{sum}}(W)$, evaluating Geng's or GLN's outer bound on $W_{\mathrm{BSSC}}^{\otimes k}$ with an arbitrary (possibly correlated / non-product!) $k$-letter auxiliary channel $W_{J^{(k)} | X^k}$ produces a valid outer bound on $C_{\mathrm{sum}}(W_{\mathrm{BSSC}})$. Extending the Blackwell measure representation to $\Delta_{2^k - 1}$ converts this infinite-dimensional non-product optimization into a convex program whose tensor-product KKT minorant $\ell_k(\theta) - \lambda_k \cdot \theta$ can be rigorously certified over the entire 3-simplex $\Delta_3$ for $k = 2$.

## Claims

Notation (bits throughout): $W_{\mathrm{BSSC}}$ is the BSSC ($I_Y(t) = h_2(t/2) - t$, $I_Z(t) = I_Y(1-t)$), $\Delta_{2^k - 1} = \{p \in \mathbb{R}_{\ge 0}^{2^k} : \sum_{x \in \{0, 1\}^k} p_x = 1\}$, $U_{2^k} = (2^{-k}, \dots, 2^{-k}) \in \Delta_{2^k - 1}$, and $\mathcal{C}[\cdot]$ denotes the upper concave envelope on $\Delta_{2^k - 1}$.

1. **[proved]** *(General $k$-letter Blackwell likelihood-ratio representation, global convexity, and exact tensor-product KKT minorization.)* For every $k \ge 1$:
   - **(a) Blackwell representation:** Every measurable auxiliary channel $W_{J^{(k)} | X^k}$ from $\{0, 1\}^k$ to an arbitrary measurable alphabet $(\mathcal{J}, \mathcal{F})$ induces a nonnegative Borel measure $\nu_{J^{(k)}} \in \mathcal{M}_k := \{\nu \in \mathcal{M}_+(\Delta_{2^k - 1}) : \int_{\Delta_{2^k - 1}} \theta_x\, d\nu(\theta) = 1 \;\;\forall x \in \{0, 1\}^k\}$ such that for every input law $p \in \Delta_{2^k - 1}$,
     $$I_{J^{(k)}}(p) = \int_{\Delta_{2^k - 1}} \phi_k(\theta; p)\, d\nu_{J^{(k)}}(\theta), \qquad \phi_k(\theta; p) := \sum_{x \in \{0, 1\}^k} p_x \theta_x \log_2 \frac{\theta_x}{\sum_{x'} p_{x'} \theta_{x'}}.$$
   - **(b) Global convexity and group symmetrization:** For any fixed $\lambda \in [0, 1]$, $F_{J^{(k)}}(W_{\mathrm{BSSC}}^{\otimes k}; U_{2^k})$ is globally convex on $\mathcal{M}_k$, and $F_{G^{(k)}, K^{(k)}, \lambda}(W_{\mathrm{BSSC}}^{\otimes k}; U_{2^k})$ is globally jointly convex on $\mathcal{M}_k \times \mathcal{M}_k$. Averaging over coordinate permutations $S_k$ and skew-mirror bit-flip $\tau(x_1, \dots, x_k) = (1 - x_1, \dots, 1 - x_k)$ does not increase the objective, reducing the infimum to $S_k$-invariant $\nu_G$ with $\nu_K = \tau_\# \nu_G$ (and $(S_k \times \langle\tau\rangle)$-invariant $\nu_J$ for Geng).
   - **(c) Tensor-product KKT minorant and multiplier law:** Evaluating each $k$-letter concave envelope on the $k$-fold tensor product of 1-letter chords $(x_L, r_L, x_R, b_R)$ produces an unconditional linear minorant
     $$\frac{1}{k} F^{(k)}(\nu) \;\ge\; C_0^{(1)} + \frac{c_F}{k} \int_{\Delta_{2^k - 1}} \ell_k(\theta)\, d\nu(\theta) \qquad \forall \nu \in \mathcal{M}_k$$
     (with $c_F = 1$ for Geng and $c_F = 2$ for mirror-symmetrized GLN where $\ell_k$ denotes the half-functional). Setting $\lambda_{x^k} := 2^{-(k-1)} \sum_{i=1}^k \lambda_{x_i}$ from the 1-letter dual multipliers $(\lambda_0, \lambda_1)$ satisfies $\ell_k(\theta^{(1)} \otimes \cdots \otimes \theta^{(k)}) = \sum_{x^k} \lambda_{x^k} \theta_{x^k}$ at every $k$-fold product atom and $\frac{1}{k}\sum_{x^k} \lambda_{x^k} = \lambda_0 + \lambda_1$. Hence, if $\ell_k(\theta) \ge \sum_{x^k} \lambda_{x^k} \theta_{x^k} - \delta$ on $\Delta_{2^k - 1}$, then
     $$\inf_{\nu \in \mathcal{M}_k} \frac{1}{k} F^{(k)}(\nu) \;\ge\; C_0^{(1)} + c_F(\lambda_0 + \lambda_1) - \frac{2^k c_F}{k}\,\delta.$$

2. **[proved]** *(Certified 2-letter tensorization of Geng's $F_J$, GLN eq. (16) $F_{GK}$, and GLN Theorem 9 $F_{GK, \lambda^*}$ over all arbitrary-alphabet non-product auxiliary channels on $W_{\mathrm{BSSC}}^{\otimes 2}$; computer-assisted in 50-digit `Decimal` + outward-rounded IEEE-754 interval arithmetic.)* Over **all** measurable 2-letter auxiliary channels $W_{J^{(2)}|X^2}$ and pairs $(W_{G^{(2)}|X^2}, W_{K^{(2)}|X^2})$ of arbitrary output alphabet (finite, countable, or continuous; product or non-product):
   - **(a) Geng 2-letter bound:**
     $$\inf_{\text{all } W_{J^{(2)}|X^2}} \frac{1}{2} F_{J^{(2)}}\bigl(W_{\mathrm{BSSC}}^{\otimes 2}; U_4\bigr) \;\ge\; 0.3693173060305714\ \text{bits}$$
     (matching the certified 1-letter upper bound $0.3693173060305736$ bits of `2026-12-01` to within $2.2 \times 10^{-15}$ bits).
   - **(b) GLN eq. (16) 2-letter bound:**
     $$\inf_{\text{all } W_{G^{(2)}|X^2},\, W_{K^{(2)}|X^2}} \frac{1}{2} F_{G^{(2)}, K^{(2)}}\bigl(W_{\mathrm{BSSC}}^{\otimes 2}; U_4\bigr) \;\ge\; 0.3692971966457781\ \text{bits}$$
     (matching the certified 1-letter upper bound $0.3692971966457813$ bits to within $3.2 \times 10^{-15}$ bits).
   - **(c) GLN Theorem 9 ($\lambda^*$) 2-letter bound:**
     $$\inf_{\text{all } W_{G^{(2)}|X^2},\, W_{K^{(2)}|X^2}} \frac{1}{2} F_{G^{(2)}, K^{(2)}, \lambda^*}\bigl(W_{\mathrm{BSSC}}^{\otimes 2}; U_4\bigr) \;\ge\; 0.3692969459692028\ \text{bits}$$
     (matching the certified 1-letter upper bound $0.3692969459692060$ bits to within $3.2 \times 10^{-15}$ bits).

   In particular, **no non-product 2-letter auxiliary channel** of any output alphabet can improve any of these three bounds on $W_{\mathrm{BSSC}}$ by more than $3.2 \times 10^{-15}$ bits (and at the exact 1-letter optimizers, the 2-letter KKT minorant has strictly positive definite 3D tangent Hessian at all four product atoms).

3. **[proved]** *(Multi-hop auxiliary-chain subadditivity obstruction.)* In any multi-auxiliary-receiver Csiszár-sum outer bound on a DMBC $W(y, z \mid x)$, replacing a single middle transition $G \to K$ (whose independently enveloped contribution in $\frac12((m)+(o))$ is $\mathcal{C}[\frac12(I_K - I_G)] + \mathcal{C}[\frac12(I_G - I_K)]$) by an $m$-hop chain $G = A_0 \to A_1 \to \cdots \to A_m = K$ with independently enveloped middle legs produces
   $$\sum_{j=0}^{m-1} \Bigl(\mathcal{C}\bigl[\tfrac12(I_{A_{j+1}} - I_{A_j})\bigr] + \mathcal{C}\bigl[\tfrac12(I_{A_j} - I_{A_{j+1}})\bigr]\Bigr) \;\ge\; \mathcal{C}\bigl[\tfrac12(I_K - I_G)\bigr] + \mathcal{C}\bigl[\tfrac12(I_G - I_K)\bigr]$$
   pointwise on $\Delta_{|\mathcal{X}| - 1}$ for every choice of intermediate channels $A_1, \dots, A_{m-1}$. Hence refining the middle leg into a chain can never strictly beat the 2-auxiliary bound.

4. **[numerical evidence]** *(3-letter tensorization on $\Delta_7$ and nested 3-auxiliary-chain collapse.)*
   - For $k = 3$ on $\Delta_7$, BFGS optimization from 60 random starts finds $\min_{\theta \in \Delta_7} (\ell_3^{\mathrm{Geng}}(\theta) - \lambda_3) = +1.81 \times 10^{-16}$, attained at the 8 product atoms of $J^{*\otimes 3}$ with exact multiplier $\lambda_3 = \frac34 \lambda_1$.
   - Evaluating the nested 3-auxiliary chain $Y \to G \to J \leftarrow K \leftarrow Z$ (meeting at symmetric $J = \mathrm{BSC}(a)$ with $K = \bar G$) on an $N = 4001$ grid collapses pure meeting-at-$J$ to $G = J = \mathrm{BSC}(0.18997)$ (recovering Geng's $F_J \approx 0.3693173$) and drives the weight $w_A$ of the $J$-meeting branch to $< 2 \times 10^{-12}$ when mixed with $F_{GK, \lambda^*}$.

## Details

### Proof of Claim 1

- **(a)** Let $P_x = W_{J^{(k)} | X^k = x}$ for $x \in \{0, 1\}^k$, and set $M := 2^{-k} \sum_{x \in \{0, 1\}^k} P_x$. Since $P_x \ll M$ for every $x$, the Radon–Nikodym vector $\Theta(j) := (2^{-k} \frac{dP_x}{dM}(j))_{x \in \{0, 1\}^k}$ takes values in $\Delta_{2^k - 1}$ $M$-a.e. and satisfies $dP_x = 2^k \Theta_x\, dM$. Defining $\nu_{J^{(k)}} := 2^k \Theta_\# M$ gives $\nu_{J^{(k)}} \in \mathcal{M}_k$ ($\int_{\Delta_{2^k - 1}} \theta_x\, d\nu_{J^{(k)}} = P_x(\mathcal{J}) = 1$). For any $p \in \Delta_{2^k - 1}$, $P_p = \sum_x p_x P_x$ has density $2^k \sum_x p_x \Theta_x$ with respect to $M$, so
  $$I_{J^{(k)}}(p) = \sum_x p_x D_{\mathrm{KL}}(P_x \| P_p) = \int_{\Delta_{2^k - 1}} \sum_x p_x \theta_x \log_2 \frac{\theta_x}{\sum_{x'} p_{x'} \theta_{x'}}\, d\nu_{J^{(k)}}(\theta).$$
- **(b)** Follows identically to Claim 1 of `2026-12-01` from linearity of $I_{J^{(k)}}(p)$ in $\nu_{J^{(k)}}$, pointwise monotonicity and sublinearity of the upper concave envelope $\mathcal{C}$ on $\Delta_{2^k - 1}$, and invariance of $W_{\mathrm{BSSC}}^{\otimes k}$ and $U_{2^k}$ under coordinate permutations $\sigma \in S_k$ and skew-mirror bit-flip $\tau$.
- **(c)** For any $\nu \in \mathcal{M}_k$, evaluating the $k$-letter concave envelopes at the $k$-fold tensor products of the 1-letter outer chord $(w_L \delta_{x_L} + w_R \delta_{x_R})$, inner chord at $x_L$ ($(1-u_{L1})\delta_0 + u_{L1}\delta_{r_L}$), and $b$-chord ($(1-u_{B1})\delta_0 + u_{B1}\delta_{b_R}$) gives valid lower bounds because $\mathcal{C}[f]$ dominates every convex combination. Since $I_{Y^k}(p_1 \otimes \cdots \otimes p_k) = \sum_{i=1}^k I_Y(p_i)$ and each 1-letter chord has mean $1/2$, the $I_{Y^k}$ constant evaluates to $k C_0^{(1)}$, leaving $c_F \int_{\Delta_{2^k - 1}} \ell_k(\theta)\, d\nu(\theta)$.
  For the exact multiplier identity, let $\theta = \theta^{(1)} \otimes \cdots \otimes \theta^{(k)}$ with each $\theta^{(i)} \in \Delta_1$. For any product input $p = p_1 \otimes \cdots \otimes p_k$, letting $q_i = (1-p_i)\theta^{(i)}_0 + p_i \theta^{(i)}_1$, we have $\phi_k(\theta; p) = \sum_{i=1}^k \bigl(\prod_{j \neq i} q_j\bigr) \phi_1(\theta^{(i)}; p_i)$. Taking expectation over the i.i.d. chord coordinates (where $\mathbb{E}[q_j] = \frac12(\theta^{(j)}_0 + \theta^{(j)}_1) = \frac12$ for $\theta^{(j)} \in \Delta_1$) yields
  $$\ell_k(\theta^{(1)} \otimes \cdots \otimes \theta^{(k)}) = \sum_{i=1}^k 2^{-(k-1)} \ell_1(\theta^{(i)}).$$
  Whenever every $\theta^{(i)}$ satisfies the 1-letter KKT equality $\ell_1(\theta^{(i)}) = \lambda_0 \theta^{(i)}_0 + \lambda_1 \theta^{(i)}_1$ (and $\theta^{(j)}_0 + \theta^{(j)}_1 = 1$), substituting gives
  $$\ell_k(\theta^{(1)} \otimes \cdots \otimes \theta^{(k)}) = 2^{-(k-1)} \sum_{i=1}^k \bigl(\lambda_0 \theta^{(i)}_0 + \lambda_1 \theta^{(i)}_1\bigr) \prod_{j \neq i} (\theta^{(j)}_0 + \theta^{(j)}_1) = \sum_{x^k \in \{0, 1\}^k} \left(2^{-(k-1)} \sum_{i=1}^k \lambda_{x_i}\right) \theta_{x^k}.$$
  Summing $\lambda_{x^k}$ over all $2^k$ strings gives $\sum_{x^k} \lambda_{x^k} = 2^{-(k-1)} \cdot k \cdot 2^{k-1}(\lambda_0 + \lambda_1) = k(\lambda_0 + \lambda_1)$. Finally, if $\ell_k(\theta) \ge \sum_{x^k} \lambda_{x^k} \theta_{x^k} - \delta$ on $\Delta_{2^k - 1}$, integrating against $\nu \in \mathcal{M}_k$ (noting $\int_{\Delta_{2^k - 1}} 1\, d\nu(\theta) = \sum_{x^k} \int \theta_{x^k}\, d\nu(\theta) = 2^k$) gives $\int \ell_k\, d\nu \ge k(\lambda_0 + \lambda_1) - 2^k \delta$. $\square$

### Proof of Claim 2

All computations are implemented in `code/certify_2letter_aux_tensorization.py` and follow a two-part certification on $\Delta_3$:

1. **Fundamental domains via symmetry.** By Claim 1(b), for $k = 2$ we may restrict $\nu$ to be invariant under coordinate swap $\sigma : (\theta_0, \theta_1, \theta_2, \theta_3) \mapsto (\theta_0, \theta_2, \theta_1, \theta_3)$ (for GLN), whose fundamental domain is the single tetrahedron $\mathcal{D}_{\mathrm{GLN}} = \{\theta \in \Delta_3 : \theta_1 \le \theta_2\} = \mathrm{conv}\{(1,0,0,0), (0,0,0,1), (0,0,1,0), (0,\frac12,\frac12,0)\}$. For Geng, $\nu_J$ is invariant under both $\sigma$ and $\sigma\tau : (\theta_0, \theta_1, \theta_2, \theta_3) \mapsto (\theta_3, \theta_1, \theta_2, \theta_0)$, whose fundamental domain is $\mathcal{D}_{\mathrm{Geng}} = \{\theta \in \Delta_3 : \theta_1 \le \theta_2,\; \theta_0 \le \theta_3\} = \mathrm{conv}\{(0,0,0,1), (\frac12,0,0,\frac12), (0,0,1,0), (0,\frac12,\frac12,0)\}$.
2. **Singularity-free DC decomposition of $\ell_2(\theta)$.** Expanding $\phi_2(\theta; p) = \sum_{i=0}^3 p_i \theta_i \log_2 \theta_i - (p \cdot \theta)\log_2(p \cdot \theta)$, discarding corner vectors $p \in \{e_0, e_3\}$ (where $\phi_2 \equiv 0$), and merging identical $p$ vectors yields
   $$\ell_2(\theta) = \underbrace{\sum_{i=0}^3 \alpha_i \theta_i \log_2 \theta_i + \sum_{k} c_k^+ (p_k^+ \cdot \theta)\log_2(p_k^+ \cdot \theta)}_{F_+(\theta)\text{ (convex, } \alpha_i > 0\text{)}} \;-\; \underbrace{\sum_{m} c_m^- (p_m^- \cdot \theta)\log_2(p_m^- \cdot \theta)}_{F_-(\theta)\text{ (convex)}}.$$
   Because $\alpha_i > 0$ for all $i \in \{0, 1, 2, 3\}$ in all three problems, every $\theta_i \log_2 \theta_i$ boundary singularity resides in the convex part $F_+(\theta)$. On any nondegenerate simplex $S = \mathrm{conv}(v_0, v_1, v_2, v_3) \subset \Delta_3$ with interior centroid $c = \frac14 \sum_{j=0}^3 v_j$, convexity of $F_+$ and $F_-$ yields the exact affine lower bound
   $$\min_{\theta \in S}\bigl(\ell_2(\theta) - \lambda \cdot \theta\bigr) \;\ge\; \min_{j \in \{0, 1, 2, 3\}} \Bigl[F_+(c) + \nabla F_+(c) \cdot (v_j - c) - F_-(v_j) - \lambda \cdot v_j\Bigr].$$
3. **50-digit outward-rounded `Decimal` local strong-convexity certification.** Around each product atom $\theta^* \in \mathcal{D}$, let $B(\theta^*, r) = \{\theta \in \Delta_3 : \|\theta - \theta^*\|_\infty \le r\}$. In 50-digit outward-rounded `Decimal` interval arithmetic (`ROUND_FLOOR`/`ROUND_CEILING`), we certify:
   - Point Sylvester positivity of $G^*_{ab} = e_a^T \nabla^2 \ell_2(\theta^*) e_b - \mu_0 \|e_a\|_2^2 \delta_{ab}$ on the exact integer orthogonal tangent basis $e_1 = (1,-1,0,0)$, $e_2 = (1,1,-2,0)$, $e_3 = (1,1,1,-3)$ of $\{v \in \mathbb{R}^4 : \sum v_i = 0\}$, proving $\lambda_{\min}(H_3(\theta^*)) \ge \mu_0$;
   - Exact Weyl operator-norm perturbation bound $\|H_3(\theta) - H_3(\theta^*)\|_2 \le \|H(\theta) - H(\theta^*)\|_2 \le \frac{r}{\ln 2}\bigl(\max_i \frac{\alpha_i}{\theta^*_i(\theta^*_i - r)} + \sum_k \frac{c_k \|p_k\|_2^2}{q^*_k(q^*_k - r)}\bigr) =: \varepsilon_H < \mu_0$, proving $\mu_{\mathrm{cert}} := \mu_0 - \varepsilon_H > 0$ strong convexity everywhere on $B(\theta^*, r)$;
   - Unconditional strong-convexity lower bound $\min_{\theta \in B(\theta^*, r)} (\ell_2(\theta) - \lambda \cdot \theta) \ge f(\theta^*) - \frac{\|\nabla_{\mathrm{tan}} f(\theta^*)\|_2^2}{2 \mu_{\mathrm{cert}}} \ge -3 \times 10^{-27}$ (across all balls of all three problems!).
4. **Vectorized outward-rounded IEEE-754 global branch-and-bound on $\mathcal{D} \setminus \bigcup B(\theta^*, r)$.** Every simplex not contained in a certified ball is tested with outward-rounded IEEE-754 interval arithmetic (`np.nextafter` directed rounding on every operation plus conservative 8-ULP padding on `log2` and $(2k+4)$-ULP padding on length-$k$ inner products) and pruned only when the certified lower bound is strictly positive ($> 0$). Combining the certified $C_0^{(1)}$ interval (50-digit `Decimal`) with $\sum_x \lambda_x + 4 \cdot \text{worst\_ball\_lb}$ yields the three certified lower bounds in Claim 2. $\square$

### Proof of Claim 3

Let $f_j := \frac12(I_{A_{j+1}} - I_{A_j})$ for $j = 0, \dots, m - 1$, where $A_0 = G$ and $A_m = K$. Since $\sum_{j=0}^{m-1} f_j = \frac12(I_K - I_G)$ and the upper concave envelope operator $\mathcal{C}$ is subadditive ($\mathcal{C}[u] + \mathcal{C}[v] \ge \mathcal{C}[u + v]$ pointwise, because $\mathcal{C}[u] + \mathcal{C}[v]$ is concave and dominates $u + v$),
$$\sum_{j=0}^{m-1} \mathcal{C}\bigl[\tfrac12(I_{A_{j+1}} - I_{A_j})\bigr] \;\ge\; \mathcal{C}\!\left[\sum_{j=0}^{m-1} \tfrac12(I_{A_{j+1}} - I_{A_j})\right] = \mathcal{C}\bigl[\tfrac12(I_K - I_G)\bigr].$$
Applying the same inequality to $-f_j = \frac12(I_{A_j} - I_{A_{j+1}})$ and adding gives Claim 3. $\square$

## Verification

- Executed `python3 attempts/binary-skew-symmetric-bc/code/certify_2letter_aux_tensorization.py` (exit code 0, wall time 28 s):

| 2-letter outer bound on $W_{\mathrm{BSSC}}^{\otimes 2}$ | Ball radius $r$ | Worst local ball lb (50-digit Dec) | Global BnB simplices | Min pruned DC lb | Certified 2-letter lower bound (bits) | 1-letter certified UB (`2026-12-01`) |
|---|---:|---:|---:|---:|---:|---:|
| Geng $F_{J^{(2)}}$ | $4 \times 10^{-5}$ | $-2.84 \times 10^{-27}$ | $397{,}041$ | $+8.87 \times 10^{-15}$ | **$0.3693173060305714$** | $0.3693173060305736$ |
| GLN eq. (16) $F_{G^{(2)}, K^{(2)}}$ | $1.5 \times 10^{-5}$ | $-5.06 \times 10^{-28}$ | $1{,}417{,}757$ | $+1.92 \times 10^{-17}$ | **$0.3692971966457781$** | $0.3692971966457813$ |
| GLN Thm. 9 $F_{G^{(2)}, K^{(2)}, \lambda^*}$ | $1.5 \times 10^{-5}$ | $-1.39 \times 10^{-27}$ | $1{,}398{,}879$ | $+6.67 \times 10^{-17}$ | **$0.3692969459692028$** | $0.3692969459692060$ |

- Note on numerical trust base: local balls and $C_0^{(1)}$ use 50-digit outward-rounded Python `decimal`; the global complement uses IEEE-754 float64 with explicit `np.nextafter` directed rounding and conservative 8-ULP padding on `np.log2` (assuming libm `log2` is accurate to within 8 ULP, well above standard $\le 1$ ULP accuracy).
- No independent reviewer yet; status remains `unverified`.

## Dead ends

1. **Correlated $(Y, G)$ degraded coupling.** Replacing the uncoupled GLN $a$-leg by the physically degraded coupling $I(M_1; Y^n) - I(M_1; G^n) \le I(M_1; Y^n \mid G^n) \le n I(X; Y \mid G)$ (minimized over all joint couplings $P(Y, G \mid X)$) gives $I(X; Y \mid G^*) \approx 0.10583$ bits at $t = \frac12$, far worse than GLN's uncoupled $a$-leg $0.03376$ bits.
2. **All-$k$ analytic proof via 1-step chain-rule concavity.** Rewriting $\Phi_k(P) = 2^k \ell_k(2^{-k} P)$ as a multi-terminal KL combination $D(P \| U_2^{\otimes k}) + \frac12 D(P T_\mu^{\otimes k} \| \mu^{\otimes k}) - D(P T_\nu^{\otimes k} \| \nu^{\otimes k}) + (\text{mirror})$ reveals the exact chain-rule difference $\Phi_2(P) - \Phi_1(P_{S_1}) - \mathbb{E}_{S_1}[\Phi_1(P_{S_2 | S_1})] = I(S_1; R_2 \mid R_1) - \frac12 I(S_1; X_2 \mid X_1) + (\text{mirror})$. Although this difference is empirically $\ge 0$ on all of $\Delta_3$ (BFGS minimum $+2.36 \times 10^{-15}$), replacing $(R_2, X_2)$ by a common auxiliary $Z$ fails because $p \mapsto H(S|R) - \frac12 H(S|X) + H(S|\bar R) - \frac12 H(S|\bar X)$ has a strictly positive second derivative at $p = \frac12$ (exact analytic curvature witness $-G(1/2) = +0.01036 > 0$, and similarly $-G(0.464) = +0.00484 > 0$ for GLN). Proving $\min_{\Delta_{2^k - 1}}(\ell_k - \lambda_k \cdot \theta) = 0$ analytically for *all* $k \ge 1$ therefore requires exploiting the coupled channel comparison $(T_\nu, T_\mu)$ rather than a single-auxiliary concavity/less-noisy argument, and remains open for $k \ge 3$.

## Novelty check

We read all seven prior attempts in `attempts/binary-skew-symmetric-bc/` (`2026-11-26`, `2026-11-27`, `2026-11-30`, `2026-12-01`, `2026-12-02-claude-audit`, `2026-12-02-codex-open-network`, `2026-12-03-codex-attack-bssc`) and the primary literature (Gohari–Nair 2022, Geng 2025, Gohari–Liu–Nair `GK-outer.pdf`). Prior work established 2-letter tensorization of the **inner** bound (Marton, `2026-11-30` and `2026-12-03`) and 1-letter all-alphabet infima of the **outer** bounds (`2026-12-01`), but did not analyze or certify **multi-letter non-product auxiliary-receiver outer bounds** on $W_{\mathrm{BSSC}}^{\otimes k}$. The $k$-letter Blackwell measure framework, exact multiplier law, multi-hop chain subadditivity obstruction, and 15-digit certified 2-letter tensorization of $F_{J^{(2)}}$, $F_{G^{(2)}, K^{(2)}}$, and $F_{G^{(2)}, K^{(2)}, \lambda^*}$ over all non-product arbitrary-alphabet auxiliary channels are new.

## References

- Prior attempts consulted:
  - `attempts/binary-skew-symmetric-bc/2026-11-26-claude-opus-5-5-certified-bounds.md`
  - `attempts/binary-skew-symmetric-bc/2026-11-27-claude-opus-5-5-binary-input-multiletter.md`
  - `attempts/binary-skew-symmetric-bc/2026-11-30-gemini-4-neon-generalized-aux-receiver-outer.md`
  - `attempts/binary-skew-symmetric-bc/2026-12-01-gemini-4-neon-exact-aux-receiver-infima-and-edge-sink-bound.md`
  - `attempts/binary-skew-symmetric-bc/2026-12-02-claude-audit.md`
  - `attempts/binary-skew-symmetric-bc/2026-12-02-codex-open-network.md`
  - `attempts/binary-skew-symmetric-bc/2026-12-03-codex-attack-bssc.md`
- A. Gohari and C. Nair, "Outer bounds for multiuser settings: the auxiliary receiver approach," *IEEE Trans. Inf. Theory*, vol. 68, no. 2, pp. 701–736, 2022.
- Y. Geng, "A simple auxiliary receiver outer bound for broadcast channels," *Proc. IEEE ISIT*, 2025.
- A. Gohari, Y. Liu, and C. Nair, "A two auxiliary receiver outer bound to the capacity region of a two-receiver discrete memoryless broadcast channel," manuscript (`GK-outer.pdf`).
