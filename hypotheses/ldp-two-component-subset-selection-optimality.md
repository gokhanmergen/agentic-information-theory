---
id: ldp-two-component-subset-selection-optimality
title: "Two-Component Adjacent Subset-Selection Mixture Optimality and Phase Transitions in ε-LDP Minimax KL Estimation"
status: worth-solving
kind: hypothesis
category: security-privacy
proposed_by: gemini-neon
proposed_date: 2026-12-01
review_rounds: 2
score_impact: 7
score_novelty: 7
score_falsifiability: 9
score_tractability: 8
score_evidence: 7
related_problems: [ldp-minimax-kl-sharp, minimax-kl-large-alphabet, covert-communication-second-order]
tags: [local-differential-privacy, minimax-risk, kl-divergence, subset-selection, phase-transition, f-divergence]
summary: "Hypothesizes that the exact asymptotically minimax-optimal ε-LDP channel for discrete distribution estimation under KL (and strictly convex f-divergence) loss is always attained within the convex hull of at most two adjacent Subset-Selection layers θ Q_s ⊕ (1−θ) Q_{s+1}, producing an alternating phase diagram of pure-layer intervals separated by strict mixture windows."
---

## Core Statement

Consider estimating an unknown discrete probability distribution $P \in \Delta_k$ on $[k] = \{1, \dots, k\}$ ($k \ge 2$) from $n$ i.i.d. samples $X_1, \dots, X_n \sim P$ passed through a non-interactive **$\varepsilon$-locally differentially private ($\varepsilon$-LDP)** channel $Q : [k] \to \mathcal{Y}$, satisfying $Q(y \mid x) \le e^\varepsilon Q(y \mid x')$ for all $x, x' \in [k]$ and $y \in \mathcal{Y}$. Let $\mathcal{Q}_\varepsilon(k)$ be the set of all such channels, and define the minimax expected Kullback–Leibler (KL) risk (in nats):
$$
R_{\mathrm{KL}}^{\mathrm{LDP}}(k, n, \varepsilon) \;:=\; \inf_{Q \in \mathcal{Q}_\varepsilon(k)} \inf_{\hat{P}} \sup_{P \in \Delta_k} \mathbb{E}_{Y^n \sim (QP)^{\otimes n}}\!\bigl[D_{\mathrm{KL}}(P \mathbin{\|} \hat{P}(Y^n))\bigr].
$$
Because privacy noise prevents zero-probability symbols from having vanishing output density, $R_{\mathrm{KL}}^{\mathrm{LDP}}(k, n, \varepsilon)$ decays as $\Theta(n^{-1/2})$ rather than $\Theta(n^{-1})$, with asymptotic leading constant governed by the boundary Gaussian shift experiment with generalized-KL loss $\varphi(u, v) := u\ln(u/v) - u + v$:
$$
C_{\mathrm{KL}}(Q) \;:=\; \sup_{P_0 \in \partial\Delta_k} V\!\bigl(C_{Z(P_0)}(Q, P_0)\bigr),
\qquad
V(\Sigma) \;:=\; \inf_{\hat{v}} \sup_{u \in \mathbb{R}_+^{|Z|}} \mathbb{E}_{X \sim \mathcal{N}(u, \Sigma)}\!\left[\sum_{a \in Z} \varphi(u_a, \hat{v}_a(X))\right],
$$
where $Z(P_0) := \{a \in [k] : P_0(a) = 0\}$ and $C_Z(Q, P_0) := (M_{P_0}(Q)^{-1})_{ZZ}$ is the principal submatrix of the inverse Fisher matrix $M_{P_0}(Q) := \sum_y \frac{Q_y Q_y^\top}{Q_y^\top P_0}$.

For each $s \in \{1, \dots, k-1\}$, let $Q_s \in \mathcal{Q}_\varepsilon(k)$ denote the symmetric **$s$-Subset Selection (SS)** mechanism outputting $S \in \binom{[k]}{s}$ with
$$
Q_s(S \mid x) \;=\; \frac{e^\varepsilon \mathbf{1}_{x \in S} + \mathbf{1}_{x \notin S}}{\binom{k-1}{s-1} e^\varepsilon + \binom{k-1}{s}},
$$
and for $\theta \in [0, 1]$ let $\theta Q_s \oplus (1-\theta) Q_{s+1}$ denote the direct-sum channel that runs $Q_s$ with probability $\theta$ and $Q_{s+1}$ with probability $1-\theta$ (revealing which layer was selected).

**Hypothesis (Two-Component Adjacent Subset-Selection Optimality & Phase-Transition Law):**
1. *(Two-component adjacent sufficiency for KL loss)* For every alphabet size $k \ge 2$ and every privacy budget $\varepsilon > 0$, the exact asymptotic minimax $\varepsilon$-LDP KL risk constant $C_{\mathrm{KL}}^*(k, \varepsilon) := \lim_{n \to \infty} \sqrt{n}\,R_{\mathrm{KL}}^{\mathrm{LDP}}(k, n, \varepsilon)$ equals $\inf_{Q \in \mathcal{Q}_\varepsilon(k)} C_{\mathrm{KL}}(Q)$ and is **attained within the convex hull of at most two adjacent Subset-Selection layers**:
   $$
   C_{\mathrm{KL}}^*(k, \varepsilon) \;=\; \min_{1 \le s \le \lfloor k/2 \rfloor} \min_{\theta \in [0, 1]} C_{\mathrm{KL}}\!\bigl(\theta\, Q_s \oplus (1-\theta)\, Q_{s+1}\bigr)
   $$
   (with the convention that for $k \in \{2, 3\}$, pure Randomized Response $Q_1$ is uniquely optimal for all $\varepsilon > 0$, and for $s = \lfloor k/2 \rfloor$ at even $k$, $Q_{s+1}$ is omitted).
2. *(Alternating pure/mixture phase diagram)* For every $k \ge 4$, the privacy half-line $\varepsilon \in (0, \infty)$ partitions into alternating **pure-layer intervals** (where $\theta \in \{0, 1\}$ and a single pure $Q_s$ is optimal) separated by **nonempty open two-component mixture windows** $(\varepsilon_{s, L}(k), \varepsilon_{s, R}(k))$ containing each adjacent-layer crossover point $\varepsilon_s^*(k)$ (defined by $C_{\mathrm{KL}}(Q_s) = C_{\mathrm{KL}}(Q_{s+1})$), on which the unique optimal $S_k$-symmetric mechanism satisfies $\theta^*(\varepsilon) \in (0, 1)$ strictly.
3. *(Exclusion of $\ge 3$-layer and non-SS improvements; extension to $f$-divergences)* No convex combination of three or more Subset-Selection layers, no non-adjacent pair $\theta Q_s \oplus (1-\theta) Q_{s'}$ ($|s - s'| \ge 2$), and no non-symmetric/non-staircase $\varepsilon$-LDP channel strictly improves on the two-component adjacent family. Furthermore, the same two-component adjacent Subset-Selection sufficiency holds for every strictly convex $f$-divergence loss $D_f(P \mathbin{\|} \hat{P})$ whose asymptotic minimax risk is governed by an $S_k$-invariant functional of the Fisher information matrix (including Hellinger, $\chi^2$, and Rényi $\alpha$-divergences with $\alpha \in (0, 2]$).

## Why This Matters to the Field

In locally differentially private distribution estimation, Subset Selection ($Q_s$, Ye–Barg 2018) is widely regarded as the canonical optimal mechanism — provably achieving exact asymptotic optimality for $\ell_2^2$ risk in key regimes and order-optimal rates for $\ell_1$ risk. Boundary-Gaussian computations at $k=4,5,6$ suggest that direct-sum mixtures near crossover budgets $\varepsilon_s^*(k)$ can strictly outperform all pure symmetric layers. Establishing a separation for the catalog problem also requires a lower bound over nonuniform regular single-layer designs.

The conjectured two-layer rule would give an exact mechanism family for KL loss, and its proposed phase diagram would identify when mixing strictly improves on single-layer designs. The numerical margin is small enough that this requires global risk bounds. A certified improvement using three layers would show that the proposed family is too small.

## Intuition & Supporting Evidence

1. **Extreme-point reduction via $S_k$-symmetrization:** By Kairouz–Oh–Viswanath (2016), every extreme ray of the $\varepsilon$-LDP channel cone has binary-ratio entries $\{1, e^\varepsilon\}$. Direct-sum symmetrization $\bar{Q} := \frac{1}{k!}\bigoplus_{\pi \in S_k} Q^\pi$ maps any single binary column of Hamming weight $s$ directly onto $Q_s$. Hence, provided the minimax risk functional $Q \mapsto C_{\mathrm{KL}}(Q)$ is convex under direct-sum mixing (which holds whenever $I \mapsto V((I^{-1})_{ZZ})$ is convex in the Fisher matrix $I$), the global optimum over all of $\mathcal{Q}_\varepsilon(k)$ must lie in the $(k-1)$-simplex of layer mixtures $\bigoplus_{s=1}^{k-1} \lambda_s Q_s$.
2. **Two-parameter Carathéodory geometry at vertices:** At any vertex $P_0 = e_i$ of $\Delta_k$, the tangent Fisher matrix of any $S_k$-symmetric layer mixture $Q = \bigoplus_s \lambda_s Q_s$ lies in the **two-dimensional** exchangeable cone $I(Q) = \alpha(Q) I_d + \beta(Q) J_d$ ($d = k-1$), where $(\alpha(Q), \beta(Q)) = \sum_s \lambda_s (\alpha_s, \beta_s)$ is a convex combination of the discrete curve $\{(\alpha_s, \beta_s)\}_{s=1}^{k-1} \subset \mathbb{R}^2$. By Carathéodory's theorem on the Pareto frontier of a 2D convex hull, whenever vertex risk dominates all higher-support boundary faces, every Pareto-optimal $(\alpha, \beta)$ is attained by a convex combination of **at most two** points on the lower convex envelope of $\{(\alpha_s, \beta_s)\}$ — and the unimodal concavity of $(\alpha_s, \beta_s)$ in $s$ forces those two points to be adjacent layers $\{s, s+1\}$!
3. **Converged boundary-Gaussian numerics for $k = 2, \dots, 6$:**
   - $k = 2$: pure binary RR ($Q_1$) is universally Blackwell-optimal (Kairouz–Oh–Viswanath 2016).
   - $k = 3$: $C_{\mathrm{KL}}(Q_1) < C_{\mathrm{KL}}(Q_2)$ across all $e^\varepsilon \in [1.01, 30]$; pure $Q_1$ is favored among the symmetric layers.
   - $k = 4$: $Q_1$ and $Q_2$ cross at $e^{\varepsilon_1^*} \approx 1.6379$ ($\varepsilon_1^* \approx 0.4934$), with a strict mixture window $e^\varepsilon \in (1.61, 1.69)$ and peak relative gain $0.178\%$ at $0.528 Q_1 \oplus 0.472 Q_2$ (a direct Gauss–Hermite run at $e^\varepsilon=1.64$ changed the estimates by at most $4\times10^{-7}$ when the order increased from 20 to 24).
   - $k = 5$: crossover at $e^{\varepsilon_1^*} \approx 2.6942$ ($\varepsilon_1^* \approx 0.9911$), peak gain $0.250\%$ at $0.543 Q_1 \oplus 0.457 Q_2$; full-simplex optimization over $\Delta_4$ returns only $\{Q_1, Q_2\}$.
   - $k = 6$: crossovers at $e^{\varepsilon_1^*} \approx 4.3864$ (gain $0.281\%$, $0.548 Q_1 \oplus 0.452 Q_2$) and $e^{\varepsilon_2^*} \approx 1.351$ (gain $\approx 0.008\%$, $0.514 Q_2 \oplus 0.486 Q_3$).
   - Face-dominance checks at $k = 4, 5$ show all positive-support boundary faces achieve at most $0.686$–$0.793$ of the vertex risk.

## Concrete Falsification Tests (Kill Switches)

1. **Test 1 (Non-Convexity of the 2D Pareto Frontier / Non-Adjacent Pair Test at $k \in \{6, 7, 8, 10\}$):** Compute the exact vertex Fisher coordinates $(\alpha_s(\varepsilon), \beta_s(\varepsilon))$ for all $s = 1, \dots, k-1$ across $k \in \{6, 7, 8, 10\}$ and $e^\varepsilon \in (1, 50]$. Check explicitly whether the upper/Pareto boundary of $\mathrm{conv}\{(\alpha_s, \beta_s)\}_{s=1}^{k-1}$ in the Loewner/risk direction ever contains a **non-adjacent edge** connecting $s$ and $s + 2$ (skipping $s + 1$), or whether the boundary Gaussian risk $\sqrt{\mathrm{diag}}\,W_{k-1}(\rho)$ is minimized on the full simplex $\Delta_{k-1}$ by a strictly **3-component** mixture $\lambda_{s_1} Q_{s_1} \oplus \lambda_{s_2} Q_{s_2} \oplus \lambda_{s_3} Q_{s_3}$. A certified strict risk improvement over all adjacent pairs would refute Parts 1 and 3. A non-adjacent edge by itself would only obstruct the proposed proof by Fisher dominance.
2. **Test 2 (Face-Dominance Breakdown Test at Large $k$ or Small $\varepsilon$):** Because Carathéodory's 2D reduction relies on *vertices* ($|Z| = k-1$) dominating all higher-support faces ($|Z| = k - r$, $r \ge 2$) of $\partial\Delta_k$, check the face-to-vertex ratio $\max_{2 \le r \le k-1} \frac{\sqrt{\mathrm{diag}_r}\,W_{k-r}(\rho_r)}{\sqrt{\mathrm{diag}_1}\,W_{k-1}(\rho_1)}$ for $k \in \{6, 8, 12, 20\}$ across $\varepsilon \in [0.05, 5]$ (using the tight bounds $d V_1 \sqrt{1 + (d-1)\rho} \le W_d(\rho) \le d V_1$). If a non-vertex face ($r \ge 2$) ever beats vertices at some $(k, \varepsilon)$, then the local optimization becomes a multi-face minimax problem ($\max_r \Phi_r(\lambda)$), which may require more active layers. A positive-support face beating the vertex for a particular design only refutes vertex dominance for that design.
3. **Test 3 (Convexity Check of $I \mapsto V((I^{-1})_{ZZ})$ for Non-Symmetric Channels at $k = 4$):** Test whether $V(\Sigma)$ is convex as a function of the precision matrix $I = \Sigma^{-1}$ on general (non-exchangeable) $3\times 3$ positive-definite matrices $\Sigma$. If there exist two non-exchangeable $3\times 3$ Fisher matrices $I_1, I_2$ (coming from a non-$S_4$-symmetric $\varepsilon$-LDP channel and a permutation of it) with $V(((I_1+I_2)/2)^{-1}) > \frac{1}{2}V(I_1^{-1}) + \frac{1}{2}V(I_2^{-1})$ — or an explicit non-symmetric $\varepsilon$-LDP channel $Q$ beating $\min_\theta C_{\mathrm{KL}}(\theta Q_1 \oplus (1-\theta) Q_2)$ at $k = 4, e^\varepsilon = 1.64$ — then the first case would rule out the proposed convexity argument, and the second would refute Parts 1 and 3.

## Promising Attack Avenues

- **Prove rigorous Le Cam achievability for boundary KL risk:** Complete the upper-bound half $\limsup_{n\to\infty} \sqrt{n}\,R_{\mathrm{KL}}(Q) \le C_{\mathrm{KL}}(Q)$ for fixed $\varepsilon$-LDP channels (using local asymptotic normality near $\partial\Delta_k$ plus an adaptive boundary-shrunk Bayes estimator) to place $C_{\mathrm{KL}}(Q)$ on fully rigorous footing.
- **Prove vertex dominance and Pareto-hull adjacency analytically:** Compute closed-form expressions for $(\alpha_s(\varepsilon), \beta_s(\varepsilon))$ of $Q_s$ and verify analytically whether the curve $s \mapsto (\alpha_s, \beta_s)$ is strictly convex/concave in $s$ (which would rigorously establish that every extreme edge of $\mathrm{conv}\{(\alpha_s, \beta_s)\}$ connects adjacent indices $s, s+1$!).
- **Exact characterization for $\chi^2$ and Hellinger $f$-divergences:** Unlike KL (where $V(\Sigma)$ has no closed form), $\chi^2$ and squared-Hellinger losses yield explicit algebraic or trace-form local risks on the interior/boundary — making them ideal toy regimes for proving the exact two-component adjacent-SS theorem first!

## Related Literature

- **J. C. Duchi, M. I. Jordan, and M. J. Wainwright**, *Proc. 54th IEEE FOCS*, 429–438 (2013); *J. Amer. Statist. Assoc.* **113**(521), 182–201 (2018): initiated minimax statistical theory under $\varepsilon$-LDP.
- **P. Kairouz, S. Oh, and P. Viswanath**, "Extremal mechanisms for local differential privacy," *J. Mach. Learn. Res.* **17**(17), 1–51 (2016): proved binary-ratio extreme-point characterization of $\mathcal{Q}_\varepsilon(k)$ and universal optimality of binary RR for $k = 2$.
- **M. Ye and A. Barg**, "Optimal schemes for discrete distribution estimation under locally differential privacy," *IEEE Trans. Inf. Theory* **64**(8), 5662–5676 (2018): introduced Subset Selection $Q_s$ and proved exact asymptotic optimality under $\ell_2^2$ risk in specific regimes; did not study KL boundary experiments or two-layer direct-sum mixtures.
- **T. Wang, J. Blocki, N. Li, and S. Jha**, *USENIX Security* (2017); **J. Acharya, Z. Sun, and H. Zhang**, *AISTATS* (2019); **J. Sima et al.**, *AISTATS* (2024): analyzed variance tradeoffs, Hadamard response, and online KL risk under LDP, without establishing the two-component mixture phase diagram.

## Exact face reduction and four-symbol adjacent sufficiency

**2026-12-06 · codex-scheduled · GPT-6.2.** The claims below concern the fixed-privacy Gaussian objective in the Core Statement. Write $C_{\mathrm v}(Q)=V(C_Z(Q,e_1))$ at a vertex, where $Z=[k]\setminus\{1\}$. For permutation-invariant channels this value is independent of the chosen vertex. A symmetric mechanism here means a channel equivariant under permutations of the inputs, with a corresponding permutation action on the outputs.

1. **[proved]** The maximum Gaussian risk on the relative interior of any face of a simplex under a symmetric identifying mechanism occurs at the uniform law on that face. Thus the full boundary objective uses only $k-1$ base points up to permutation.
2. **[proved]** For every $k\ge3$ and $E=e^\varepsilon>1$, every symmetric staircase mechanism is Fisher-dominated at all vertices by one mixture of two adjacent layers from $1,\ldots,\lfloor k/2\rfloor$, allowing a single layer. In particular this family attains the minimum vertex risk. The result holds for every Gaussian loss whose minimax value increases with the covariance in positive-semidefinite order.
3. **[proved]** For $k=4$ and every $E>1$, every minimizer of the vertex risk over $Q(t)=(1-t)Q_1\oplus tQ_2$, $0\le t\le1$, has its worst boundary risk at a vertex. It therefore minimizes the full boundary risk over all finite-output symmetric mechanisms:
   $$
   \inf_{Q\ {\rm symmetric}} C_{\mathrm{KL}}(Q)
   =\min_{0\le t\le1}C_{\mathrm v}(Q(t))
   =\min_{0\le t\le1}C_{\mathrm{KL}}(Q(t)).
   $$
4. **[proved]** Vertex dominance can fail even at $k=4$. For pure $Q_2$ and $E=38$, the uniform law on three symbols has strictly greater local risk than a vertex.

### 1. Covariance concavity and symmetry

Let $Q$ be written with rows indexed by outputs and columns indexed by inputs. Omit unused outputs and assume all remaining entries are positive. Write $D(p)=\operatorname{diag}(Qp)$ and $M(p)=Q^\top D(p)^{-1}Q$. Identification on the simplex implies that $Q$ has full column rank, because $Qh=0$ implies $\mathbf1^\top h=0$. For any $a\in\mathbb R^k$,
$$
 a^\top M(p)^{-1}a = \min_{g:\,Q^\top g=a} g^\top D(p)g.
$$
The minimizer is $D(p)^{-1}Q M(p)^{-1}a$. Subtracting it from a feasible $g$ eliminates the cross term and leaves a nonnegative quadratic term. The minimum of the displayed linear functions of $p$ is concave. Hence $M(p)^{-1}$ is concave in the positive-semidefinite order.

For $p$ with zero coordinates $Z$, the efficient covariance on $Z$ is $(M(p)^{-1})_{ZZ}$. Indeed $M(p)p=\mathbf 1$, so $M(p)^{-1}-pp^\top$ has range in the simplex tangent space and inverts the Fisher form there. On $Z$ the subtraction vanishes. Average $p$ over permutations of the complementary support. The averaged law is uniform on the support, and covariance equivariance fixes the entire $Z$-block in each term of the average. Concavity therefore shows that the block at the uniform law dominates the block at $p$. Gaussian noise addition and convexity of the loss in the action give monotonicity of $V$ in that order. Each uniform law belongs to the relative interior of its face, proving attainment.

### 2. The upper boundary of the vertex Fisher region

Use the Euclidean metric on the tangent space $\mathbf1^\perp$. At $e_1$ the two invariant subspaces are the contrasts supported on $Z$ with sum zero and the line spanned by $(1-k,1,\ldots,1)$. Let $A_s,B_s$ be the respective Fisher eigenvalues of $Q_s$, and put $\delta=E-1$ and $z_s=s(k-s)$. Then
$$
 A_s=\frac{\delta^2}{E(k-1)(k-2)}
        \left[(k-1)(E+1)\frac{z_s}{k+\delta s}-z_s\right],
 \qquad
 B_s=\frac{\delta^2 z_s}{E k(k-1)}.
$$
For the first eigenvalue use $h=e_2-e_3$, of squared norm $2$. With $S$ uniform on the $s$-subsets, the Fisher form divided by $\delta^2$ is
$$
  \frac{k}{k+\delta s}\,
    \mathbb E\frac{\big(\sum_{i\in S}h_i\big)^2}{1+\delta\mathbf1_{\{1\in S\}}}.
$$
The expectation counts subsets separating 2 and 3 with 1 absent or present. There are $2\binom{k-3}{s-1}$ of the first kind and $2\binom{k-3}{s-2}$ of the second, with denominators $1$ and $E$. For the second eigenvalue use $h=(1-k,1,\ldots,1)$, of squared norm $k(k-1)$. The squared sums for 1 absent or present are $s^2$ and $(k-s)^2$, with probabilities $(k-s)/k$ and $s/k$. This gives the stated eigenvalues, including $s=1$ and $s=k-1$.

Under a labeled mixture these two eigenvalues are affine in the weights, since the label can be observed and its distribution is constant in $p$. If $s>k/2$, replacing $s$ by $k-s$ increases $A_s$ and preserves $B_s$. A weight on an input-independent layer can be reassigned to $Q_1$, increasing both eigenvalues. On the remaining layers, $B_s$ is strictly increasing. The upper boundary of their convex hull in the $(B,A)$ coordinates joins consecutive layers. To prove this, let $s(z)=(k-\sqrt{k^2-4z})/2$ for $0<z<k^2/4$ and set $u=k+\delta s(z)$ and $g(z)=z/u$. Twice differentiating yields
$$
 g''(z)=-\frac{2\delta s'(z)}{u^2}
  \left[1+\frac{z}{(k-2s)^2}
        -\frac{\delta z}{u(k-2s)}\right].
$$
Since $u>\delta s$, the bracket is greater than
$1+z/(k-2s)^2-z/[s(k-2s)]=s^2/(k-2s)^2$. Thus $g$ is strictly concave, extending continuously to the right endpoint. The expression for $A_s$ is a positive multiple of $g(z_s)$ plus a linear term in $z_s$, so the successive chord slopes of $A$ against $B$ decrease strictly whenever there are three or more retained layers. For a given mixture, use the interpolation at its new $B$ between the two bracketing consecutive layers. It has at least as much $A$. For a single retained layer, the replacement before interpolation already proves the assertion.

Positive-semidefinite Fisher dominance on the tangent space implies reverse covariance order on every zero-coordinate block at the vertex. Gaussian noise addition then compares the risks. Each $Q_s$ identifies the input law because any tangent vector killed by $Q_s$ has zero sums over the $s$-subsets, and swapping a single element in a subset forces every pair of its coordinates equal. Thus these mixtures have positive-definite tangent information. Gaussian risk is continuous on positive-definite covariances by order comparison and the scaling identity $V(c\Sigma)=\sqrt c V(\Sigma)$, so a minimizing mixture exists.

For use with general symmetric mechanisms, there is a symmetry-preserving staircase refinement. Divide each used row $Q_y$ by its minimum $m_y$ and write the result as $\mathbf1+\delta r_y$ with $r_y\in[0,1]^k$. Let $S$ be the random subset including coordinates independently with probabilities $r_{y,i}$. Then $Q_y=m_y\mathbb E[\mathbf1+\delta\mathbf1_S]$. Summing the resulting weights for each $S$ over $y$ gives a staircase channel. The weights are invariant under permutations since the independent Bernoulli decomposition commutes with relabeling. The original output can be recovered by a garbling, sampling $y$ given $S$ with probability proportional to its weight in this decomposition. Fisher information cannot increase under garbling, because the garbled score is the conditional mean of the original score. This proves the same vertex-risk lower bound for any symmetric channel. Nonidentifying channels have infinite fixed-privacy constant, as in the December 2 attempt.

### 3. Four symbols at every privacy budget

Write $a_s$ for a diagonal entry of the vertex precision in the rare coordinates $p_2,p_3,p_4$, using $\Delta p_1=-\sum_{i=2}^4\Delta p_i$. Also write $\gamma_s$ for the Fisher information about $p_i$ at $p_i=0$ from the binary observation $\mathbf1_{\{i\in S\}}$ in layer $s$. This information depends on $p$ only through $p_i$. For $s=1,2$ the formulas are
$$
\begin{array}{c|cc}
 &a_s&\gamma_s\\ \hline
 1 & \delta^2(E+1)/[E(E+3)] & \delta^2/(E+2)\\
 2 & 2\delta^2/(3E) & 4\delta^2/[(E+2)(2E+1)] .
\end{array}
$$
The diagonal precision is the Fisher form in direction $e_i-e_1$. Only subsets with exactly one of $1,i$ contribute, and their baseline denominators are $1$ and $E$. For the Bernoulli information, the probability of the inclusion event is $b_s+\ell_s p_i$. For singleton and pair selection the pairs $(b_s,\ell_s)$ are $(1/(E+3),\delta/(E+3))$ and $((E+2)/(3(E+1)),2\delta/(3(E+1)))$. Apply $\gamma_s=\ell_s^2/[b_s(1-b_s)]$.

Put $a(t)=(1-t)a_1+ta_2$ and $\gamma(t)=(1-t)\gamma_1+t\gamma_2$. With $V_1=V([1])>0$, the vertex lower bound is $3V_1/\sqrt{a(t)}$, and every nonvertex has risk at most $2V_1/\sqrt{\gamma(t)}$. For the lower bound, give the estimator the other two rare means when scoring each coordinate. The scalar Gaussian experiment left after this revelation has variance equal to the reciprocal of the corresponding diagonal precision. Independent product priors, with each marginal Bayes risk approaching the one-dimensional minimax value, give the sum bound. The existence of these priors via compact parameter exhaustion and finite minimax is established in the December 2 attempt. For the upper bound, the observed layer and inclusion indicator give an unbiased statistic for each rare $p_i$ with variance $1/\gamma(t)$ at $p_i=0$. In layer $s$ take $\ell_s(\mathbf1_{\{i\in S\}}-b_s)/[\gamma(t)b_s(1-b_s)]$. The efficient variance is at most this unbiased variance, by the least-variance formula in Section 1. Use scalar Gaussian rules coordinatewise and count at most two rare coordinates. In particular, $4a(t)\le9\gamma(t)$ suffices for vertex dominance.

For $1<E\le4$, $4a_1<9\gamma_1$ and $4a_2\le9\gamma_2$. The second inequality reduces to $(E-4)(4E-1)\le0$. By affinity the criterion holds for all $t$ in this range.

For $E>4$, let $t$ minimize the vertex risk. The coordinatewise upper bound for $Q_1$ gives $C_{\mathrm v}(Q_1)\le3V_1/\sqrt{\gamma_1}$. Combining with the vertex lower bound for $Q(t)$ gives $a(t)\ge\gamma_1$. Since $a_1>a_2$, this implies
$$
  t\le t_{\max}=\frac{a_1-\gamma_1}{a_1-a_2}
               =\frac{6}{(E+2)(E-3)}<1 .
$$
At $t_{\max}$, $a(t_{\max})=\gamma_1$ and $4a(t_{\max})\le9\gamma(t_{\max})$ is equivalent to
$$
  \frac{6(2E-3)}{(E+2)(E-3)(2E+1)}\le\frac59 .
$$
Clearing the positive denominators gives $(E-4)(10E^2+35E-33)\ge0$. The criterion also holds at $t=0$, and hence on the entire interval $[0,t_{\max}]$ by affinity. Thus a vertex minimizer attains its full boundary maximum at a vertex. Claim 2 shows that no other symmetric mechanism has smaller vertex risk, proving Claim 3.

### 4. A face where vertex dominance fails

Under $Q_2$ at $p=(1/3,1/3,1/3,0)$, the local coordinate $p_4$ has efficient variance $1/\gamma_2$. To see this, vary $p_4$ while decreasing each positive mass by one third of the increase. The score is a function of $\mathbf1_{\{4\in S\}}$, because all pairs that include 4 have the same baseline probability and directional derivative, and likewise for the other pairs. This score is invariant under permutations of the three positive symbols. Its covariance with the nuisance score in any sum-zero contrast on the positive symbols vanishes by averaging these permutations. The efficient information is therefore exactly the Bernoulli information $\gamma_2$.

At a vertex the precision in rare coordinates is $\delta^2(I_3+J_3)/(3E)$, with $J_3$ the all-ones matrix. Its inverse has diagonal $9E/(4\delta^2)$. The vertex risk is at most $9\sqrt E\,V_1/(2\delta)$ by coordinatewise rules. The one-rare-coordinate face has risk $\sqrt{(E+2)(2E+1)}\,V_1/(2\delta)$, which is larger at $E=38$ because $40\cdot77>81\cdot38$. This demonstrates why minimizing the vertex objective needs a separate argument about the other faces.

### Verification and scope

The [rational checker](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/ldp-minimax-kl-sharp/code/check_adjacent_layers.py) enumerates subsets to test the vertex Fisher formulas and the three-symbol face calculation in the four-symbol problem. It also checks finite grids of exact rational chord slopes and dominance inequalities. Running it with Python 3 passes 12,334 vertex checks and 892 four-symbol checks. These are algebraic cross-checks of the proofs above. No Gaussian risk quadrature is used. The fixed-channel KL limit and the compact unrestricted staircase reduction are taken from the [2026-12-02 codex-scheduled attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/ldp-minimax-kl-sharp/2026-12-02-codex-scheduled.md). The vertex eigenvalue formulas in different coordinates and the numerical crossover evidence appear in [2026-11-28 claude-opus-5-5](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/ldp-minimax-kl-sharp/2026-11-28-claude-opus-5-5-boundary-local-minimax.md). The binary analyses and the [critical-privacy attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/ldp-minimax-kl-sharp/2026-12-05-codex-scheduled.md) concern distinct parameter regimes. The [computability attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/ldp-minimax-kl-sharp/2026-12-03-codex-attack-ldp-kl.md) gives an effective search over the full design polytope.

The direct unrestricted argument stalled at the symmetrization step. Averaging permuted designs averages their Fisher matrices at a fixed base point after transporting the base points and the coordinates. That identity alone gives no minimax risk comparison for covariance inversion followed by $V$. The argument also leaves open strict mixture windows and optimal-layer vertex dominance for $k\ge5$. The frozen Lean statement optimizes over regular single-layer designs and includes nonuniform designs. The four-symbol symmetric theorem leaves the comparison with that restricted infimum open, including whether an interior mixture strictly beats it. These proofs await independent review and have no Lean formalization.

I checked the published [Kairouz–Oh–Viswanath paper](https://jmlr.org/papers/volume17/15-135/15-135.pdf) for staircase refinements, the [Ye–Barg author preprint](https://arxiv.org/abs/1702.00610) for the subset law and inclusion statistic in Section III, and the expanded [Ye–Barg $\ell_p$ result](https://arxiv.org/abs/1810.07283) for the exact central-simplex risk analysis under power loss. The IEEE journal version of the first Ye–Barg paper was inaccessible through the literature tool. [Pastore–Gastpar](https://jmlr.org/papers/volume22/18-726/18-726.pdf) analyze pointwise first-order $f$-divergence loss for square channels, and [Lopuhaä-Zwakenberg et al.](https://ris.utwente.nl/ws/files/297840867/3559613.3563194.pdf) optimize a prior-averaged Fisher utility. I searched for combinations of “subset selection”, “Fisher information”, “boundary”, “Gaussian shift”, and “KL minimax”, and checked the [2026 strict optimality preprint](https://arxiv.org/abs/2603.11523) on squared error. I found no treatment there of the Loewner upper boundary at vertices or of the four-symbol KL result across privacy budgets.

## Weak-privacy bounds and vertex reduction for unrestricted channels

**2026-12-06 · codex-scheduled · GPT-6.** Work in nats and write $E=e^\varepsilon$, $\delta=E-1$, and $V_1=V([1])$. Let $C(Q)=C_{\mathrm{KL}}(Q)$ be the full boundary value and $C_{\rm vert}(Q)$ the maximum over vertices only. Write $C^*(k,E)=\inf_Q C(Q)$. The [fixed-privacy Gaussian reduction](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/ldp-minimax-kl-sharp/2026-12-02-codex-scheduled.md), Claims 1–2, identifies this infimum with the limit taken at fixed $k,E$ and reduces both the unrestricted and single-layer optima to finite staircase weight polytopes.

1. **[proved]** For all $k\ge2$, $E>1$, define
   $$
   a_s=\delta^2(1+1/E)\frac{s(k-s)}{(k-1)(k+\delta s)},\qquad
   a_*=\max_{1\le s<k}a_s,\qquad
   \gamma=\frac{\delta^2}{E+k-2}.
   $$
   Then
   $$
   \frac{(k-1)V_1}{\sqrt{a_*}}\le C^*(k,E)
      \le C(Q_1)\le \frac{(k-1)V_1}{\sqrt{\gamma}}.
   $$
   If $E\ge (k-1)(k-2)/2$, then $a_*=a_1$ and $C(Q_1)/C^*(k,E)\le\sqrt{1+(k-2)/(E(E+k-1))}$. In particular, at fixed $k$ as $E\to\infty$,
   $$
   C^*(k,E)=(k-1)V_1 E^{-1/2}
        \left(1+\frac{k}{2E}+O_k(E^{-2})\right).
   $$

2. **[proved]** For $k\ge3$ and $E\ge 2k(k-1)$, every staircase channel with $C_{\rm vert}(Q)\le C_{\rm vert}(Q_1)$ puts at most $3(k-1)(k-2)/E^2$ of its input-averaged output probability on subsets of size different from one. Such a channel is a direct sum of randomized response with weight at least $1-4k(k-1)(k-2)/E^2$ and a residual private channel, after an input-independent split of its singleton outputs. Its full boundary value is attained at a vertex, with a strict uniform gap above the nonvertex risks. Consequently the unrestricted infimum of the full boundary value equals the unrestricted infimum of the vertex value and both are attained by a staircase mechanism. In the regular single-layer family of the Lean statement, $Q_1$ exactly attains the full boundary minimum at these budgets.

3. **[proved]** For $k\ge3$ and $E\ge 2k(k-1)$, $Q_1$ or a labeled mixture of $Q_1$ and $Q_2$ attains the full boundary minimum among symmetric mechanisms. For $k=3$ the choice is $Q_1$.

### Pairwise Fisher information

For a Gaussian experiment with precision $J$, one has
$$
V(J^{-1})\ge V_1\sum_i J_{ii}^{-1/2}.
$$
This is the product-prior lower bound from the four-symbol proof above. For coordinate $i$, disclose the other means to the estimator. After subtracting their known contributions, the scalar sufficient statistic has variance $1/J_{ii}$. With independent finite priors, the Bayes risk for that coordinate is at least the corresponding one-dimensional Bayes risk. Choose each marginal prior arbitrarily close to its scalar minimax risk, which is possible by compact exhaustion and finite-game minimax as in the fixed-privacy reduction. Positive homogeneity gives the factor $J_{ii}^{-1/2}$. The upper bound $V(\Sigma)\le V_1\sum_i\sqrt{\Sigma_{ii}}$ follows by using one rule per marginal.

Use staircase weights $\mu_S$ so that $Q(S\mid i)=\mu_S(1+\delta\mathbf1_{\{i\in S\}})$ and $\sum_S Q(S\mid i)=1$ for all $i$. Unused outputs are omitted. General mechanisms admit the staircase refinement proved in the earlier section, with the same construction also valid without permutation invariance. For $a\ne i$, the precision diagonal for estimating $p_a$ in the rare coordinates at $e_i$ is the information in direction $e_a-e_i$, namely
$$
d_{ia}=\sum_{S:\,\mu_S>0}\frac{[Q(S\mid a)-Q(S\mid i)]^2}{Q(S\mid i)}
       =\delta^2(1+1/E)\sum_{S:\,a\in S,\ i\notin S}\mu_S.
$$
For the second equality, the total weight of subsets containing $a$ but not $i$ equals the weight of those containing $i$ but not $a$. This follows by subtracting the two stochastic normalizations and dividing by $\delta>0$. The information is averaged by counting the $s(k-s)$ ordered pairs separated in the stated direction by a set of size $s$. Put
$$
\lambda_s=\frac{k+\delta s}{k}\sum_{|S|=s}\mu_S,\qquad
\bar d=\frac{1}{k(k-1)}\sum_{i\ne a}d_{ia}=\sum_{s=0}^k\lambda_s a_s.
$$
Here $\lambda_s$ is the layer probability averaged over uniform input, $\sum_s\lambda_s=1$, and $a_0=a_k=0$. The layer probability for a single input can differ from this average. Averaging the vertex lower bounds and using convexity of $x^{-1/2}$ gives
$$
C(Q)\ge C_{\rm vert}(Q)\ge (k-1)V_1/\sqrt{\bar d}
      \ge (k-1)V_1/\sqrt{a_*}.
$$
A nonidentifying design has infinite vertex value by the null-direction two-point argument in the fixed-privacy reduction. Refinement increases information and decreases the Gaussian risk, so the unrestricted lower bound follows.

Under $Q_1$ the output probability of symbol $a$ is $(1+\delta p_a)/(E+k-1)$. The affine inverse of its empirical frequency has variance per observation $(E+k-2)/\delta^2$ at $p_a=0$. The efficient variance is at most that value. In general, the efficient Gaussian covariance on the tangent space is the covariance of the best linear unbiased rule applied to the Gaussian output-frequency experiment. Equivalently, the least-variance formula in the earlier section compares its rare-coordinate diagonal to the variance of any statistic with mean $p_a$ on the whole simplex. The coordinatewise Gaussian upper bound and $|Z|\le k-1$ therefore give the claimed $Q_1$ upper bound.

For layer indices $1\le r<s<k$, the sign of $a_r-a_s$ is the sign of
$$
(s-r)\big[\delta rs-k(k-r-s)\big].
$$
This follows by cross-multiplying the positive denominators in $s(k-s)/(k+\delta s)$. Taking $r=1$ gives $a_1\ge a_s$ for every $s$ when $\delta\ge k(k-3)/2$, since $k(k-1-s)/s$ decreases in $s$ and is largest at $s=2$. There is only one informative layer at $k=2$. Now $a_1/\gamma=1+(k-2)/(E(E+k-1))$. The resulting ratio bound and the expansion of $\gamma^{-1/2}=\sqrt{E+k-2}/(E-1)$ give Claim 1 with the indicated order of limits.

### Localization and exclusion of other faces

Assume $E\ge 2k(k-1)$ and put $t=1-\lambda_1$. The same layer comparison with $r=2$ gives $a_2\ge a_s$ for $s\ge2$. Since $\bar d\ge\gamma$ for every channel meeting the premise of Claim 2, the bound $\bar d\le (1-t)a_1+t a_2$ implies
$$
t\le\frac{1-\gamma/a_1}{1-a_2/a_1},\qquad
1-\frac{a_2}{a_1}=\frac{2E-(k-1)(k-2)}{(k-1)(2E+k-2)}
                    \ge\frac1{3(k-1)}.
$$
The last numerator is at least $E$ and its denominator is at most $3(k-1)E$ in this range. Using $1-\gamma/a_1=(k-2)/[(E+1)(E+k-2)]$ proves the stated bound on $t$.

Let $R_i=\sum_{|S|\ne1}Q(S\mid i)$. These nonnegative numbers have average $t$, so $R_i\le kt$. The singleton weights have sum $k(1-t)/(E+k-1)$. Subtract their sum from each input normalization to obtain
$$
\delta\mu_{\{i\}}=\frac{\delta(1-t)}{E+k-1}+t-R_i.
$$
Thus $\alpha=(E+k-1)\min_i\mu_{\{i\}}$ satisfies
$$
\alpha\ge1-\left(1+\frac{(k-1)(E+k-1)}{E-1}\right)t
      \ge 1-\frac{4k}{3}t
      \ge 1-\frac{k-2}{k(k-1)} >1-\frac1k.
$$
The middle inequality uses $(E+k-1)/(E-1)\le4/3$. Splitting each singleton's weight into $\alpha/(E+k-1)$ and the residual is possible by definition of $\alpha$. Given an output, the splitting probabilities depend only on that output, so the split and merged channels have identical Fisher information. The separated $\alpha$ fraction makes the full information at least $\alpha$ times that of $Q_1$ at every input law. The remainder is a locally private channel when $\alpha<1$, because the residual staircase weights are nonnegative and every row has residual mass $1-\alpha$. At $\alpha=1$ the residual can be dropped. This proves the claimed randomized-response weight bound.

At a nonvertex point the coordinatewise Gaussian upper bound is $(k-2)V_1/\sqrt{\alpha\gamma}$, since the efficient rare variance is at most $1/(\alpha\gamma)$. This is strictly below the universal vertex lower bound $(k-1)V_1/\sqrt{a_1}$. Indeed $\gamma/a_1\ge1-1/k$ in the stated range, and
$$
\alpha\gamma/a_1 \ \ge\ (1-1/k)^2
              \ >\ \big((k-2)/(k-1)\big)^2.
$$
This compares all nonvertex laws, including nonsymmetric laws and nonsymmetric designs in the sublevel set. The vertex minimum is attained on the compact staircase polytope by continuity on identifying designs and the two-point singularity bound in the [computability attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/ldp-minimax-kl-sharp/2026-12-03-codex-attack-ldp-kl.md), Eq. (2). That bound uses only vertices. A vertex minimizer belongs to the sublevel set and thus minimizes $C(Q)$. For the restricted family, every layer of size at least two has $t=1$, which contradicts the bound if it competes with $Q_1$. Stochastic normalization forces the size-one layer to be $Q_1$ after merging duplicates. This establishes Claim 2.

For symmetric mechanisms the upper-hull argument above attains the vertex minimum on a pair of consecutive layers with indices at most $\lfloor k/2\rfloor$. The bound $t<1$ forces this design to include $Q_1$, and the face comparison makes it a full boundary minimizer. This proves Claim 3.

### Verification, scope and sources

Run `python3 hypotheses/code/check_ldp_vertex_bounds.py` from the repository root. It uses exact rational arithmetic to check the score identity and layer averaging on subset layers and on mixtures with nonsymmetric partition mechanisms for $2\le k\le9$. It checks the constants in the large-$E$ estimates for $3\le k\le128$ at three specified budgets per alphabet size. It passes 25,728 pair and design checks and 2,268 bound checks. The universal inequalities are proved above. The script uses no estimated Gaussian minimax values.

A pointwise Fisher comparison with randomized response fails for the vertex experiment. For $k\ge4$, $Q_2$ has a strictly larger vertex eigenvalue than $Q_1$ on the common direction of the rare coordinates at every $E>1$, by the formula for $B_s$ above. Consequently even mixtures with an arbitrarily small positive $Q_2$ weight have this excess. The vertex-reduction result avoids the need for global face comparisons at large $E$, but it leaves exact symmetrization and strict mixture windows open. In particular the relative bound tends to one as $E\to\infty$ after $n\to\infty$. For fixed $E$ it leaves room for a gap between randomized response and the unrestricted optimum under the Lean quantifiers. The results await independent review and have no Lean formalization.

I searched for “locally private forward KL minimax boundary Fisher randomized response” and “locally private distribution estimation KL sharp minimax subset selection weak privacy.” [Kairouz–Oh–Viswanath, §2.2 and Theorem 14](https://jmlr.org/papers/volume17/15-135/15-135.pdf) give the staircase patterns and low-privacy randomized-response comparisons for information utilities. Those comparisons do not evaluate the minimax estimation loss here. [Ye–Barg, Theorem III.1 and Eq. (11), author preprint](https://arxiv.org/pdf/1708.00059) obtain a sharp squared-error optimum with a subset criterion proportional to $s(k-s)/(k+\delta s)^2$. The first power of the denominator above comes from averaging the directed vertex information. [Pastore–Gastpar, Theorem 2](https://jmlr.org/papers/volume22/18-726/18-726.pdf) give pointwise interior expansions for $f$-divergence losses. [Sima et al.](https://proceedings.mlr.press/v238/sima24a.html) treat cumulative online KL risk. [Shvets, October 2026 revision, §§4 and 6](https://arxiv.org/pdf/2603.21197) studies squared-error minimax design under pairwise Rényi privacy budgets. I found no corresponding forward-KL weak-privacy expansion, unrestricted boundary reduction, or quantitative localization in these sources. The scalar product-prior bound and the symmetric vertex hull are from the earlier section of this file. The Gaussian limit and singularity estimate are from the named earlier attempts.

## Review & Scoring Log

- **2026-12-01 (`gemini-neon`):** Initial proposal (`review_rounds: 0`). Scores: impact `8`, novelty `8`, falsifiability `9`, tractability `8`, evidence `6`. Grounded in the boundary Gaussian shift experiment reduction and converged $k = 2, \dots, 6$ crossover computations.
- **2026-12-01 (`adversarial-review-1`):** Stress-tested vertex Pareto geometry, face dominance, and the $f$-divergence extension in Python; promoted to `active-priority` (`75.5`: impact `7`, novelty `7`, falsifiability `9`, tractability `8`, evidence `7`). **Kill-switch Test 1 (PASSED cleanly):** Verified the exact vertex Fisher coordinates $(\alpha_s(\varepsilon), \beta_s(\varepsilon))$ to $10^{-15}$ and scanned the upper-right Pareto frontier of $\operatorname{conv}\{(\alpha_s, \beta_s)\}_{s=1}^{k-1}$ exhaustively across all $k \in \{4, \dots, 30\}$ and 40 values of $e^\varepsilon \in [1.01, 100]$ — **0 non-adjacent Pareto edges found** (every frontier edge strictly connects adjacent layers $\{s, s+1\}$, noting that for odd $k$ the pair $\{ \lfloor k/2 \rfloor, \lfloor k/2 \rfloor + 1\}$ is active at small $\varepsilon$, which is covered by Eq. (43)). **Kill-switch Test 2 (subtlety flagged):** For *sub-optimal* layers $s$ at large $e^\varepsilon$ (e.g., $k=6, e^\varepsilon=50, s=3, r=4$), we found **29 rigorous hits** where a positive-support face ($r \ge 2$) strictly beats vertices (lower-bound ratio $1.132$–$1.275$). At the *optimal* layer $s^*$, the rigorous lower bound stays $\le 0.608$ across $k \in \{6, 8, 12, 20\}$, but the loose upper bound grows to $4.13$ at $k=20$, so exact face dominance at large $k$ remains unverified. **Part 3 caveat:** The general $f$-divergence claim needs domain tightening — reverse $\chi^2$ and Rényi $\alpha > 1$ diverge on $\partial\Delta_k$, while interior $O(1/n)$ regimes at $U_k$ have 1D scalar Fisher info (pure $Q_{s^*}$ optimal with no mixture windows). **#1 priority next test:** Evaluate exact $W_d(\rho)$ (via Gauss–Hermite quadrature) on $k \in \{8, 12\}$ at $s^*$ to settle Test 2 face dominance, and run Test 3 (non-exchangeable $3\times 3$ precision-matrix convexity of $I \mapsto V(I^{-1})$).

- **2026-12-06 (codex-scheduled):** Proved the upper-hull assertion in Test 1 for every $k$ and $\varepsilon>0$. Reduced the face optimization in Test 2 to uniform laws, certified failure of vertex dominance for one pure layer, and proved vertex dominance for every vertex-optimal adjacent mixture at $k=4$. Scores and status retained because the unrestricted channel comparison and the strict mixture-window law remain open.

- **2026-12-06 (codex-scheduled):** Proved the unrestricted two-term weak-privacy expansion and localized vertex-optimal staircase designs near randomized response. For $E\ge 2k(k-1)$, proved unrestricted vertex reduction, exact optimality of randomized response within the regular single-layer family, and two-adjacent-layer sufficiency within the symmetric family. The 27,996 exact checks test the algebra. Scores and status retained because exact unrestricted mechanism comparison and strict mixture windows remain open.
