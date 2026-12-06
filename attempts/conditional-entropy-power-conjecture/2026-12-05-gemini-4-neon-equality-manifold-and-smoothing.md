---
problem: conditional-entropy-power-conjecture
date: 2026-12-05
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

# Complete Gaussian Equality Manifold, Uniform Hermite Coercivity Beyond Proportionality, and One-Sided Gaussian Smoothing for the Strong EPI

## Summary

We first searched extensively for a counterexample to the unconstrained Strong Entropy Power Inequality
$$N(X + W)\, N(Y + W) \;\ge\; N(X + Y + W)\, N(W) + N(X)\, N(Y)$$
in both $d = 1$ and $d \ge 2$ — including non-parametric linear-convolution gradient descent (L-BFGS-B) on continuous 1D and 2D densities, 2,176 non-Gaussian 1D shape triples, 2,176 anisotropic 2D shape triples, heteroscedastic mixtures, and an exact $d$-dimensional anisotropic Fisher-information boundary test. Finding no counterexample (and refuting a coarse-grid heteroscedastic false alarm via adaptive quadrature), we uncovered a structural surprise about the equality locus in $d \ge 2$ and proved four new analytic theorems:

1. **Complete classification of Gaussian equality cases in all dimensions $d \ge 1$ (`Claim 1`, `[proved]`):** Via a 5-line matrix reduction to $\det(I - P^{1/2} Q P^{1/2})^{1/d} + \det(P^{1/2} Q P^{1/2})^{1/d} \le 1$, we prove that Gaussian triples $(X, Y, W)$ with positive-definite covariances $(A, B, C)$ attain equality **if and only if**
   $$A C^{-1} B \;=\; \kappa\,(A + B + C) \qquad \text{for some } \kappa > 0$$
   (equivalently, all $d$ conditional canonical correlations between $X + W$ and $Y + W$ given $X + Y + W$ are equal to $-\sqrt{s}$, where $s = \frac{\kappa}{1+\kappa}$). For $d \ge 2$, this equality manifold $\mathcal{M}_d$ has dimension $d(d + 1) + 1$, strictly larger than the proportional-covariance submanifold ($\dim = \frac{d(d+1)}{2} + 2$); e.g., $A = \operatorname{diag}(2, \tfrac{1}{2}), B = \operatorname{diag}(\tfrac{1}{2}, 2), C = I_2$ satisfies exact equality $\frac{9}{2} = \frac{7}{2} \cdot 1 + 1 \cdot 1$.
2. **Exact degree-2 rank-1 factorization, uniform strict Hermite coercivity on all of $\mathcal{M}_d$, and local $L^\infty$ stability (`Claim 2`, `[proved]`):** Extending `2026-12-02-codex-scheduled.md` from proportional Gaussians to the **entire** non-proportional equality manifold $\mathcal{M}_d$, we prove that the $3 \times 3$ Hermite second-variation matrix $M_{\mathbf{m}}(A, B, C)$ is identically rank-1 and positive semidefinite for every degree-2 mode $|\mathbf{m}| = 2$, and satisfies an exact degree-induction identity yielding a closed-form uniform coercivity constant $c_*(A, B, C) > 0$ such that $M_{\mathbf{m}}(A, B, C) \succeq c_*(A, B, C)\, I_3$ for all $|\mathbf{m}| \ge 3$. Consequently, the Strong EPI holds in an explicit $L^\infty$ density-ratio neighborhood of every point $(A, B, C) \in \mathcal{M}_d$ for covariance-matched perturbations.
3. **One-sided Gaussian smoothing of $W$ alone (`Claim 3`, `[proved]`):** Using an exact closed-form identity for $\chi^2(U + \sqrt{t} Z \,\|\, \mathcal{N}(0, t I_d + \Sigma_U))$ combined with a self-contained truncation at radius $\sqrt{t}$, we prove that $t^2 D(U + \sqrt{t} Z \,\|\, \mathcal{N}(0, t I_d + \Sigma_U)) \to 0$ as $t \to \infty$ for every random vector $U$ in $\mathbb{R}^d$ with finite fourth moment $\mathbb{E}[\|U\|^4] < \infty$. Hence for **arbitrary fixed non-Gaussian** independent $X, Y, W_0$ in $\mathbb{R}^d$ with finite entropies and finite fourth moments, setting $W_t := W_0 + \sqrt{t} Z$ ($Z \sim \mathcal{N}(0, I_d)$) gives
   $$\lim_{t \to \infty}\Bigl[N(X + W_t)\, N(Y + W_t) - N(X + Y + W_t)\, N(W_t)\Bigr] \;=\; \frac{1}{d} \operatorname{Tr}(\Sigma_X \Sigma_Y) \;\ge\; (\det \Sigma_X \det \Sigma_Y)^{1/d} \;\ge\; N(X)\, N(Y).$$
   Thus whenever either $X$ is non-Gaussian, or $Y$ is non-Gaussian, or $\Sigma_X \Sigma_Y \not\propto I_d$, the Strong EPI holds **strictly** for $(X, Y, W_0 + \sqrt{t} Z)$ for all sufficiently large $t$ — without smoothing $X$ or $Y$ (unlike `2026-12-04-codex-scheduled.md`, which required smoothing all three variables simultaneously).
4. **Structural closure and exact $d$-dimensional Fisher boundary condition (`Claim 4`, `[proved]`):** The Strong EPI is closed under independent direct products (tensorization) and invertible affine maps; and taking $Y \sim \mathcal{N}(0, u B)$ as $u \downarrow 0$ and optimizing over $B \succ 0$ yields the exact $d$-dimensional necessary condition $N(W) N(X + W) \det(J(W) - J(X + W))^{1/d} \ge N(X)$.

All algebraic identities, rational examples, coercivity bounds, $\chi^2$ formulas, and numerical searches are certified by `attempts/conditional-entropy-power-conjecture/code/verify_conditional_epi.py` (passing with exit code `0` in $< 1\text{ s}$).

---

## Relation to Prior Attempts

- `2026-11-28-claude-opus-5-5-courtade-remark-numerics.md` and `2026-12-06-claude-opus-5-5-comb-search-and-quantizer-check.md` conducted 1D numerical searches (small mixtures and narrow combs) and verified the quantizer counterexample to the unrestricted Markov-auxiliary extension. We extend the numerical search to **non-parametric** 1D and 2D linear-convolution L-BFGS-B optimization, a 2,176-triple 1D non-Gaussian shape zoo, a 2,176-triple 2D anisotropic shape zoo, and the exact $d = 2$ Fisher boundary functional $R_2(X, W)$.
- `2026-12-02-codex-open-entropy.md` proved the Strong EPI for Gaussian $X, Y$ with **proportional** covariances and arbitrary $W$ (via Costa's EPI) and analyzed narrow proportional mixtures.
- `2026-12-02-codex-scheduled.md` proved local $L^\infty$ Hermite stability around **proportional** Gaussian triples $(s_X \Sigma, s_Y \Sigma, s_W \Sigma)$. Our Claims 1 and 2 show that for $d \ge 2$ the true Gaussian equality locus $\mathcal{M}_d$ is much larger than the proportional family, and prove uniform strict Hermite coercivity and local $L^\infty$ stability across **all** of $\mathcal{M}_d$.
- `2026-12-03-codex-attack-conditional-epi.md` disproved the arbitrary Markov-auxiliary form and proved small smooth outer summands ($t U, s V$) and well-separated Gaussian-mixture $W$ with injective pair sums.
- `2026-12-04-codex-scheduled.md` proved local stability under small $\chi^2$ + bounded density ratio near proportional Gaussians, obtaining eventual validity when **all three** variables $(X, Y, W)$ are simultaneously smoothed by proportional Gaussians. Our Claim 3 eliminates smoothing of $X$ and $Y$ completely, requiring Gaussian smoothing of $W$ alone under finite fourth moments.

---

## Claims and Proofs

### Claim 1 (Complete Classification of Gaussian Equality Cases in $\mathbb{R}^d$) `[proved]`

**Statement.** Let $X \sim \mathcal{N}(\mu_X, A)$, $Y \sim \mathcal{N}(\mu_Y, B)$, and $W \sim \mathcal{N}(\mu_W, C)$ be independent nondegenerate Gaussians in $\mathbb{R}^d$ ($d \ge 1$, $A, B, C \succ 0$). Then
$$N(X + W)\, N(Y + W) \;\ge\; N(X + Y + W)\, N(W) + N(X)\, N(Y),$$
with equality **if and only if** there exists $\kappa > 0$ such that
$$A C^{-1} B \;=\; \kappa\,(A + B + C).$$
Equivalently, setting $\tilde{A} := C^{-1/2} A C^{-1/2}$, $\tilde{B} := C^{-1/2} B C^{-1/2}$, $P := \tilde{A}(I_d + \tilde{A})^{-1}$, and $Q := \tilde{B}(I_d + \tilde{B})^{-1}$, equality holds if and only if $P Q = s I_d$ for $s = \frac{\kappa}{1 + \kappa} \in (0, 1)$ (which automatically implies $\tilde{A}$ and $\tilde{B}$ commute, with eigenvalues $(a_i, b_i)$ satisfying $\frac{a_i b_i}{1 + a_i + b_i} = \kappa$ for every $i = 1, \dots, d$).

The equality set $\mathcal{M}_d := \{(A, B, C) \in (\mathbb{S}_{++}^d)^3 : A C^{-1} B = \kappa(A + B + C) \text{ for some } \kappa > 0\}$ is a smooth manifold of dimension $d(d + 1) + 1$: for any $A, C \succ 0$ and any $0 < \kappa < \lambda_{\min}(C^{-1/2} A C^{-1/2})$, there is a unique positive-definite
$$B \;=\; \kappa\, C^{1/2} (\tilde{A} - \kappa I_d)^{-1}(\tilde{A} + I_d) C^{1/2} \;\succ\; 0$$
achieving exact equality. For $d \ge 2$, $\dim(\mathcal{M}_d) = d(d + 1) + 1 > \frac{d(d + 1)}{2} + 2 = \dim(\text{proportional triples})$.

**Proof.**
Since $N(M U + v) = |\det M|^{2/d} N(U)$ for every invertible $M \in GL_d(\mathbb{R})$ and $v \in \mathbb{R}^d$, applying $M = C^{-1/2}$ and translating to zero mean reduces the inequality to $\tilde{A}, \tilde{B} \succ 0$ and $C = I_d$:
$$\bigl(\det(I_d + \tilde{A})\det(I_d + \tilde{B})\bigr)^{1/d} \;\ge\; \det(I_d + \tilde{A} + \tilde{B})^{1/d} + \det(\tilde{A}\tilde{B})^{1/d}.$$
Define $U := (I_d + \tilde{A})^{-1}$, $V := (I_d + \tilde{B})^{-1}$, $P := I_d - U = \tilde{A}(I_d + \tilde{A})^{-1}$, and $Q := I_d - V = \tilde{B}(I_d + \tilde{B})^{-1}$. Clearly $0 \prec P, Q \prec I_d$, $\tilde{A} = U^{-1} - I_d$, and $\tilde{B} = V^{-1} - I_d$. Compute the matrix product:
$$U (I_d + \tilde{A} + \tilde{B}) V \;=\; U (U^{-1} + V^{-1} - I_d) V \;=\; V + U - U V \;=\; I_d - (I_d - U)(I_d - V) \;=\; I_d - P Q.$$
Taking determinants gives
$$\frac{\det(I_d + \tilde{A} + \tilde{B})}{\det(I_d + \tilde{A})\det(I_d + \tilde{B})} \;=\; \det(I_d - P Q), \qquad \frac{\det(\tilde{A})\det(\tilde{B})}{\det(I_d + \tilde{A})\det(I_d + \tilde{B})} \;=\; \det(P Q).$$
Hence the Gaussian Strong EPI is **equivalent** to
$$\det(I_d - P Q)^{1/d} + \det(P Q)^{1/d} \;\le\; 1.$$
Let $S := P^{1/2} Q P^{1/2}$. Since $0 \prec P, Q \prec I_d$, $S$ is symmetric with $0 \prec S \prec P \prec I_d$, and $S$ is similar to $P Q$, so $\det(I_d - P Q) = \det(I_d - S)$ and $\det(P Q) = \det(S)$. Letting $s_1, \dots, s_d \in (0, 1)$ be the eigenvalues of $S$, the AM-GM inequality yields
$$\det(I_d - S)^{1/d} + \det(S)^{1/d} \;=\; \left(\prod_{i=1}^d (1 - s_i)\right)^{1/d} + \left(\prod_{i=1}^d s_i\right)^{1/d} \;\le\; \frac{1}{d}\sum_{i=1}^d (1 - s_i) + \frac{1}{d}\sum_{i=1}^d s_i \;=\; 1.$$
Equality holds in AM-GM if and only if $s_1 = \dots = s_d = s$ for some $s \in (0, 1)$, i.e., $S = s I_d \iff P Q = s I_d$. Substituting $P = \tilde{A}(I_d + \tilde{A})^{-1}$ and $Q = \tilde{B}(I_d + \tilde{B})^{-1}$:
$$P Q = s I_d \;\Longleftrightarrow\; \tilde{A}(I_d + \tilde{A})^{-1}\tilde{B}(I_d + \tilde{B})^{-1} = s I_d \;\Longleftrightarrow\; (1 - s) \tilde{A}\tilde{B} = s(I_d + \tilde{A} + \tilde{B}) \;\Longleftrightarrow\; \tilde{A}\tilde{B} = \kappa(I_d + \tilde{A} + \tilde{B})$$
with $\kappa = \frac{s}{1 - s} > 0$. Conjugating back by $C^{1/2}$ gives $A C^{-1} B = \kappa (A + B + C)$. Note that since the RHS is symmetric, $\tilde{A}\tilde{B}$ is symmetric, so $\tilde{A}$ and $\tilde{B}$ commute and are simultaneously orthogonally diagonalizable with eigenvalues $a_i, b_i > 0$ satisfying $a_i b_i = \kappa(1 + a_i + b_i)$, i.e., $b_i = \frac{\kappa(1 + a_i)}{a_i - \kappa} > 0$ iff $a_i > \kappa$. Finally, $\mathcal{M}_d$ is parametrized smoothly and bijectively by $(A, C, \kappa)$ with $A, C \in \mathbb{S}_{++}^d$ and $0 < \kappa < \lambda_{\min}(C^{-1/2} A C^{-1/2})$, so $\dim(\mathcal{M}_d) = \frac{d(d+1)}{2} + \frac{d(d+1)}{2} + 1 = d(d + 1) + 1$. $\square$

*Remark (Statistical meaning of $\mathcal{M}_d$ and concrete non-proportional examples).* In the simultaneous diagonal basis where $X \sim \mathcal{N}(0, \operatorname{diag}(a_i))$, $Y \sim \mathcal{N}(0, \operatorname{diag}(b_i))$, $W \sim \mathcal{N}(0, I_d)$, the conditional correlation between $X_i + W_i$ and $Y_i + W_i$ given $X_i + Y_i + W_i$ is
$$\rho(X_i + W_i,\, Y_i + W_i \mid X_i + Y_i + W_i) \;=\; -\sqrt{\frac{a_i b_i}{(1 + a_i)(1 + b_i)}} \;=\; -\sqrt{p_i q_i}.$$
Thus $\mathcal{M}_d$ is precisely the manifold on which all $d$ conditional canonical correlations between $X + W$ and $Y + W$ given $X + Y + W$ coincide ($p_i q_i = s$). Concrete rational non-proportional equality instances:
- $d = 2$: $A = \operatorname{diag}(2, \tfrac{1}{2})$, $B = \operatorname{diag}(\tfrac{1}{2}, 2)$, $C = I_2$ ($\kappa = \tfrac{2}{7}$): $N(X) = N(Y) = N(W) = 1$, $N(X + W) = N(Y + W) = \frac{3}{\sqrt{2}}$, $N(X + Y + W) = \frac{7}{2}$, giving $\frac{9}{2} = \frac{7}{2} \cdot 1 + 1 \cdot 1$.
- $d = 3$ (asymmetric, $N(X + W) \ne N(Y + W)$): $A = \operatorname{diag}(2, 1, \tfrac{1}{2})$, $B = \operatorname{diag}(\tfrac{3}{5}, 1, 3)$, $C = I_3$ ($\kappa = \tfrac{1}{3}$): $\det(I + A)\det(I + B) = (\frac{4}{3})^3 \det(I + A + B)$ and $\det(A)\det(B) = (\frac{1}{3})^3 \det(I + A + B)$, giving exact equality.

---

### Claim 2 (Exact Degree-2 Rank-1 Identity, Uniform Hermite Coercivity on All of $\mathcal{M}_d$, and Local $L^\infty$ Stability) `[proved]`

**Statement.** Fix any $(A, B, C) \in \mathcal{M}_d$ ($d \ge 1$). By linear invariance and Claim 1, choose coordinates in which $A = \operatorname{diag}(a_1, \dots, a_d)$, $B = \operatorname{diag}(b_1, \dots, b_d)$, $C = I_d$, with $p_i := \frac{a_i}{1 + a_i}$, $q_i := \frac{b_i}{1 + b_i}$, and $p_i q_i = s \in (0, 1)$ for all $i = 1, \dots, d$. For any multi-index $\mathbf{m} = (m_1, \dots, m_d) \in \mathbb{Z}_{\ge 0}^d$ of total degree $k = |\mathbf{m}| := \sum_{i=1}^d m_i \ge 2$, let
$$\alpha := \prod_{i=1}^d p_i^{m_i/2}, \qquad \beta := \prod_{i=1}^d q_i^{m_i/2}, \qquad \gamma := \prod_{i=1}^d (1 - p_i)^{m_i/2}, \qquad \delta := \prod_{i=1}^d (1 - q_i)^{m_i/2},$$
and define the second-variation quadratic form $Q_{\mathbf{m}}(c_X, c_Y, c_W) := c^T M_{\mathbf{m}} c$ on $\mathbb{R}^3$ by
$$Q_{\mathbf{m}}(c_X, c_Y, c_W) \;=\; (1 - s)\bigl(c_{XYW}^2 + c_W^2\bigr) + s\bigl(c_X^2 + c_Y^2\bigr) - c_{XW}^2 - c_{YW}^2,$$
where
$$c_{XW} = \alpha c_X + \gamma c_W, \qquad c_{YW} = \beta c_Y + \delta c_W, \qquad c_{XYW} = (1 - s)^{-k/2}\bigl(\alpha\delta c_X + \beta\gamma c_Y + \gamma\delta c_W\bigr).$$
Then:

- **(a) Degree $|\mathbf{m}| = 2$ (exact rank-1 factorization):** Writing $A_{\mathbf{m}} = \alpha^2/s$, $B_{\mathbf{m}} = \beta^2/s$, $G_{\mathbf{m}} = \gamma^2/(1 - s)$, $D_{\mathbf{m}} = \delta^2/(1 - s)$, we have $A_{\mathbf{m}} B_{\mathbf{m}} = 1$, $A_{\mathbf{m}}(1 - D_{\mathbf{m}}) + G_{\mathbf{m}} = 1$, $B_{\mathbf{m}}(1 - G_{\mathbf{m}}) + D_{\mathbf{m}} = 1$, $G_{\mathbf{m}}, D_{\mathbf{m}} \in (0, 1 - s)$, and
  $$Q_{\mathbf{m}}(c_X, c_Y, c_W) \;=\; \frac{1}{(1 - G_{\mathbf{m}})(1 - D_{\mathbf{m}})} \Bigl(\sqrt{1 - s}\,(1 - G_{\mathbf{m}})(1 - D_{\mathbf{m}})\, c_W - \sqrt{s A_{\mathbf{m}} G_{\mathbf{m}}}\,(1 - D_{\mathbf{m}})\, c_X - \sqrt{s B_{\mathbf{m}} D_{\mathbf{m}}}\,(1 - G_{\mathbf{m}})\, c_Y\Bigr)^2 \;\ge\; 0.$$
- **(b) Degree $|\mathbf{m}| = k \ge 3$ (exact induction identity and uniform strict coercivity):** For any $r \in \{1, \dots, d\}$ with $m_r \ge 1$, letting $x = \sqrt{\frac{p_r(1-q_r)}{1-s}}\, c_X$, $y = \sqrt{\frac{q_r(1-p_r)}{1-s}}\, c_Y$, $w = \sqrt{\frac{(1-p_r)(1-q_r)}{1-s}}\, c_W$,
  $$Q_{\mathbf{m}}(c_X, c_Y, c_W) \;=\; Q_{\mathbf{m} - e_r}(x, y, w) + \frac{1 - p_r}{1 - s}\Bigl[s c_X^2 + q_r(1 - s) c_W^2 - q_r c_{XW}^2\Bigr] + \frac{1 - q_r}{1 - s}\Bigl[s c_Y^2 + p_r(1 - s) c_W^2 - p_r c_{YW}^2\Bigr].$$
  In particular, setting $p_{\min} = \min_i p_i$, $p_{\max} = \max_i p_i$, $q_{\min} = \min_i q_i$, $q_{\max} = \max_i q_i$, and
  $$c_*(A, B, C) \;:=\; 2 \min\!\left(\frac{s\, p_{\min}(1 - p_{\max})^2}{1 - s},\; \frac{s\, q_{\min}(1 - q_{\max})^2}{1 - s},\; p_{\min} q_{\min}\bigl((1 - p_{\max})^2 + (1 - q_{\max})^2\bigr)\right) \;>\; 0,$$
  we have the **uniform** lower bound
  $$M_{\mathbf{m}}(A, B, C) \;\succeq\; c_*(A, B, C)\, I_3 \qquad \forall\, \mathbf{m} \in \mathbb{Z}_{\ge 0}^d,\; |\mathbf{m}| \ge 3.$$
- **(c) Local $L^\infty$ validity around all of $\mathcal{M}_d$:** For every $(A, B, C) \in \mathcal{M}_d$, there exists an explicit $\varepsilon_0 = \varepsilon_0(A, B, C, d) > 0$ such that every independent triple $(X, Y, W)$ in $\mathbb{R}^d$ matching the means and covariances of $(G_A, G_B, G_C)$ (i.e., $\mathbb{E}[X] = \mathbb{E}[Y] = \mathbb{E}[W] = 0$, $\operatorname{Cov}(X) = A$, $\operatorname{Cov}(Y) = B$, $\operatorname{Cov}(W) = C$) and satisfying $\max\bigl(\|r_X - 1\|_\infty, \|r_Y - 1\|_\infty, \|r_W - 1\|_\infty\bigr) \le \varepsilon_0$ (where $r_U := f_U / \phi_{\Sigma_U}$) obeys the Strong EPI, with strict inequality unless $(X, Y, W)$ is Gaussian.

**Proof.**

*Part (a):* Suppose $|\mathbf{m}| = 2$, so $\mathbf{m} = e_i + e_j$ (possibly $i = j$). Then $\alpha^2 = p_i p_j$, $\beta^2 = q_i q_j$, $\gamma^2 = (1 - p_i)(1 - p_j)$, $\delta^2 = (1 - q_i)(1 - q_j)$. Since $p_i q_i = p_j q_j = s$, we immediately have $A_{\mathbf{m}} B_{\mathbf{m}} = \frac{p_i p_j q_i q_j}{s^2} = 1$. Since $p_i > s$ and $q_i > s$, we have $1 - p_i < 1 - s$ and $1 - q_i < 1 - s$, so $G_{\mathbf{m}} = \frac{(1-p_i)(1-p_j)}{1-s} < 1 - s < 1$ and $D_{\mathbf{m}} < 1 - s < 1$. Next, compute $A_{\mathbf{m}}(1 - D_{\mathbf{m}}) + G_{\mathbf{m}}$:
$$1 - D_{\mathbf{m}} = \frac{1 - s - (1 - q_i)(1 - q_j)}{1 - s} = \frac{q_i + q_j - q_i q_j - s}{1 - s}.$$
Using $p_i p_j q_i = s p_j$, $p_i p_j q_j = s p_i$, and $p_i p_j q_i q_j = s^2$:
$$s(1 - s)\bigl(A_{\mathbf{m}}(1 - D_{\mathbf{m}}) + G_{\mathbf{m}}\bigr) = p_i p_j(q_i + q_j - q_i q_j - s) + s(1 - p_i)(1 - p_j)$$
$$= s(p_j + p_i - s - p_i p_j) + s(1 - p_i - p_j + p_i p_j) = s(1 - s),$$
so $A_{\mathbf{m}}(1 - D_{\mathbf{m}}) + G_{\mathbf{m}} = 1$; by symmetry $B_{\mathbf{m}}(1 - G_{\mathbf{m}}) + D_{\mathbf{m}} = 1$.

Now conjugate $M_{\mathbf{m}}$ by $D_s^{-1/2}$ where $D_s = \operatorname{diag}(s, s, 1 - s)$:
$$\widetilde{M} := D_s^{-1/2} M_{\mathbf{m}} D_s^{-1/2} = \begin{pmatrix} 1 - A_{\mathbf{m}}(1 - D_{\mathbf{m}}) & \sqrt{A_{\mathbf{m}} B_{\mathbf{m}} G_{\mathbf{m}} D_{\mathbf{m}}} & -\sqrt{A_{\mathbf{m}} G_{\mathbf{m}}}(1 - D_{\mathbf{m}}) \\ \sqrt{A_{\mathbf{m}} B_{\mathbf{m}} G_{\mathbf{m}} D_{\mathbf{m}}} & 1 - B_{\mathbf{m}}(1 - G_{\mathbf{m}}) & -\sqrt{B_{\mathbf{m}} D_{\mathbf{m}}}(1 - G_{\mathbf{m}}) \\ -\sqrt{A_{\mathbf{m}} G_{\mathbf{m}}}(1 - D_{\mathbf{m}}) & -\sqrt{B_{\mathbf{m}} D_{\mathbf{m}}}(1 - G_{\mathbf{m}}) & (1 - G_{\mathbf{m}})(1 - D_{\mathbf{m}}) \end{pmatrix}.$$
Using $1 - A_{\mathbf{m}}(1 - D_{\mathbf{m}}) = G_{\mathbf{m}} = \frac{A_{\mathbf{m}} G_{\mathbf{m}}(1 - D_{\mathbf{m}})^2}{(1 - G_{\mathbf{m}})(1 - D_{\mathbf{m}})}$, $1 - B_{\mathbf{m}}(1 - G_{\mathbf{m}}) = D_{\mathbf{m}} = \frac{B_{\mathbf{m}} D_{\mathbf{m}}(1 - G_{\mathbf{m}})^2}{(1 - G_{\mathbf{m}})(1 - D_{\mathbf{m}})}$, and $\sqrt{A_{\mathbf{m}} B_{\mathbf{m}} G_{\mathbf{m}} D_{\mathbf{m}}} = \sqrt{G_{\mathbf{m}} D_{\mathbf{m}}} = \frac{\sqrt{A_{\mathbf{m}} G_{\mathbf{m}}}(1 - D_{\mathbf{m}}) \cdot \sqrt{B_{\mathbf{m}} D_{\mathbf{m}}}(1 - G_{\mathbf{m}})}{(1 - G_{\mathbf{m}})(1 - D_{\mathbf{m}})}$ (since $A_{\mathbf{m}} B_{\mathbf{m}} = 1$), every single entry of $\widetilde{M}$ matches $\frac{1}{(1 - G_{\mathbf{m}})(1 - D_{\mathbf{m}})} u u^T$ for $u = \bigl(-\sqrt{A_{\mathbf{m}} G_{\mathbf{m}}}(1 - D_{\mathbf{m}}),\; -\sqrt{B_{\mathbf{m}} D_{\mathbf{m}}}(1 - G_{\mathbf{m}}),\; (1 - G_{\mathbf{m}})(1 - D_{\mathbf{m}})\bigr)^T$. Multiplying back by $D_s^{1/2}$ yields the stated exact rank-1 formula.

*Part (b):* Let $|\mathbf{m}| = k \ge 3$ and pick $r$ with $m_r \ge 1$. Let $\alpha', \beta', \gamma', \delta'$ correspond to $\mathbf{m}' = \mathbf{m} - e_r$ (degree $k - 1 \ge 2$), so $\alpha = \sqrt{p_r}\alpha'$, $\beta = \sqrt{q_r}\beta'$, $\gamma = \sqrt{1 - p_r}\gamma'$, $\delta = \sqrt{1 - q_r}\delta'$. Under $(x, y, w) = \bigl(\sqrt{\frac{p_r(1-q_r)}{1-s}}\, c_X,\; \sqrt{\frac{q_r(1-p_r)}{1-s}}\, c_Y,\; \sqrt{\frac{(1-p_r)(1-q_r)}{1-s}}\, c_W\bigr)$:
- $c'_{XYW}(x, y, w) = (1 - s)^{-(k-1)/2}(\alpha'\delta' x + \beta'\gamma' y + \gamma'\delta' w) = (1 - s)^{-k/2}(\alpha\delta c_X + \beta\gamma c_Y + \gamma\delta c_W) = c_{XYW}(c_X, c_Y, c_W)$;
- $c'_{XW}(x, y, w) = \alpha' x + \gamma' w = \sqrt{\frac{1 - q_r}{1 - s}}\, c_{XW}$;
- $c'_{YW}(x, y, w) = \beta' y + \delta' w = \sqrt{\frac{1 - p_r}{1 - s}}\, c_{YW}$.

Subtracting $Q_{\mathbf{m}'}(x, y, w)$ from $Q_{\mathbf{m}}(c_X, c_Y, c_W)$, the $c_{XYW}^2$ terms cancel identically, and using $p_r q_r = s$:
- $s c_X^2 - s x^2 = s\left(1 - \frac{p_r(1 - q_r)}{1 - s}\right) c_X^2 = \frac{s(1 - p_r)}{1 - s} c_X^2$;
- $s c_Y^2 - s y^2 = \frac{s(1 - q_r)}{1 - s} c_Y^2$;
- $(1 - s)(c_W^2 - w^2) = \bigl(1 - s - (1 - p_r - q_r + s)\bigr) c_W^2 = (p_r + q_r - 2 s) c_W^2 = \bigl((1 - p_r) q_r + (1 - q_r) p_r\bigr) c_W^2$;
- $-c_{XW}^2 + (c'_{XW})^2 = -\frac{q_r - s}{1 - s} c_{XW}^2 = -\frac{q_r(1 - p_r)}{1 - s} c_{XW}^2$;
- $-c_{YW}^2 + (c'_{YW})^2 = -\frac{p_r(1 - q_r)}{1 - s} c_{YW}^2$.

Grouping the $(1 - p_r)/(1 - s)$ and $(1 - q_r)/(1 - s)$ terms gives the exact induction identity.

Now observe that by Cauchy–Schwarz,
$$q_r c_{XW}^2 = q_r(\alpha c_X + \gamma c_W)^2 \le q_r \left(\frac{\alpha^2}{s} + \frac{\gamma^2}{q_r(1 - s)}\right)\bigl(s c_X^2 + q_r(1 - s) c_W^2\bigr).$$
Using $q_r \alpha^2 / s = \frac{q_r p_r}{s} (\alpha')^2 = (\alpha')^2$ and $\gamma^2 = (1 - p_r)(\gamma')^2$:
$$q_r\left(\frac{\alpha^2}{s} + \frac{\gamma^2}{q_r(1 - s)}\right) = (\alpha')^2 + \frac{1 - p_r}{1 - s}(\gamma')^2 < (\alpha')^2 + (\gamma')^2.$$
Since $|\mathbf{m}'| = k - 1 \ge 2$, choose any two (possibly equal) coordinate indices $i, j$ appearing in $\mathbf{m}'$. Dropping any remaining factors in $[0, 1]$ can only increase both products, so
$$(\alpha')^2 + (\gamma')^2 \;\le\; p_i p_j + (1 - p_i)(1 - p_j) \;=\; 1 - p_i(1 - p_j) - (1 - p_i) p_j \;\le\; 1 - 2 p_{\min}(1 - p_{\max}).$$
Thus the first bracket is at least $2 p_{\min}(1 - p_{\max})\bigl(s c_X^2 + q_r(1 - s) c_W^2\bigr)$. By symmetry the second bracket is at least $2 q_{\min}(1 - q_{\max})\bigl(s c_Y^2 + p_r(1 - s) c_W^2\bigr)$. By induction from part (a), $Q_{\mathbf{m}'}(x, y, w) \ge 0$ for every $|\mathbf{m}'| \ge 2$. Bounding the resulting coefficients of $c_X^2$, $c_Y^2$, and $c_W^2$ from below by their coordinate-independent minima yields $Q_{\mathbf{m}}(c_X, c_Y, c_W) \ge c_*(A, B, C)(c_X^2 + c_Y^2 + c_W^2)$.

*Part (c):* Let $X, Y, W$ have zero means, covariances $A, B, C = I_d$, and density ratios $r_U = 1 + \delta_U$ with $\|\delta_U\|_\infty \le \varepsilon \le \frac{1}{8}$ for $U \in \{X, Y, W\}$. Set $E_2 := \chi^2_X + \chi^2_Y + \chi^2_W = \sum_{|\mathbf{m}| \ge 3} (c_{X, \mathbf{m}}^2 + c_{Y, \mathbf{m}}^2 + c_{W, \mathbf{m}}^2)$, where the degrees $0, 1, 2$ vanish identically because $\int f_U = 1$, $\mathbb{E}[U] = 0$, and $\operatorname{Cov}(U) = \Sigma_U$.
1. *Convolution $L^\infty$ and cross-term control:* For $X + W$, $r_{X+W}(z) - 1 = L_{XW}(z) + R_{XW}(z)$ where $L_{XW}(z) := \mathbb{E}[\delta_X(X) + \delta_W(W) \mid X + W = z]$ has exact Hermite coefficients $c_{XW, \mathbf{m}} = \alpha_{\mathbf{m}} c_{X, \mathbf{m}} + \gamma_{\mathbf{m}} c_{W, \mathbf{m}}$ (vanishing for $|\mathbf{m}| \le 2$) and $R_{XW}(z) := \mathbb{E}[\delta_X(X)\delta_W(W) \mid X + W = z]$. By Jensen's inequality, $\|r_{X+W} - 1\|_\infty \le (1 + \varepsilon)^2 - 1 \le 3\varepsilon$, $\|L_{XW}\|_2 \le \|\delta_X\|_2 + \|\delta_W\|_2$, and $\|R_{XW}\|_2 \le \|\delta_X(X)\delta_W(W)\|_2 \le \varepsilon \|\delta_W\|_2$, so
   $$\bigl|\chi^2_{X+W} - \|L_{XW}\|_2^2\bigr| \;\le\; 2\|L_{XW}\|_2 \|R_{XW}\|_2 + \|R_{XW}\|_2^2 \;\le\; 4\varepsilon\, E_2.$$
   Similarly, $\|r_{Y+W} - 1\|_\infty \le 3\varepsilon$ with $|\chi^2_{Y+W} - \|L_{YW}\|_2^2| \le 4\varepsilon E_2$, and $\|r_{X+Y+W} - 1\|_\infty \le (1 + \varepsilon)^3 - 1 \le 4\varepsilon$ with $|\chi^2_{X+Y+W} - \|L_{XYW}\|_2^2| \le 12\varepsilon E_2$.
2. *KL vs. $\chi^2$ comparison:* For $t \in [1 - 4\varepsilon, 1 + 4\varepsilon]$ (with $4\varepsilon \le \frac{1}{2}$), $\psi(t) := t\log t - (t - 1)$ satisfies $\left|\psi(t) - \frac{1}{2}(t - 1)^2\right| \le \frac{4\varepsilon}{2(1 - 4\varepsilon)}(t - 1)^2 \le 4\varepsilon(t - 1)^2$. Integrating against $\phi_{\Sigma_U}$ yields $|D_U - \frac{1}{2}\chi^2_U| \le 4\varepsilon \chi^2_U$ for all six distributions, and also $\chi^2_U \le 16 E_2$ for each sum.
3. *Exponential expansion:* At $(A, B, I_d) \in \mathcal{M}_d$, $\frac{N(G_{XYW}) N(G_W)}{N(G_{XW}) N(G_{YW})} = 1 - s$ and $\frac{N(G_X) N(G_Y)}{N(G_{XW}) N(G_{YW})} = s$. Writing $D_U := D(U \,\|\, G_U)$,
   $$\frac{N(X+W) N(Y+W) - N(X+Y+W) N(W) - N(X) N(Y)}{N(X+W) N(Y+W)} = 1 - (1 - s)\, e^{-\frac{2}{d}(D_{XYW} + D_W - D_{XW} - D_{YW})} - s\, e^{-\frac{2}{d}(D_X + D_Y - D_{XW} - D_{YW})}.$$
   Since $|D_U| \le \chi^2_U \le 16\varepsilon^2 \le \frac{1}{4}$ and $e^{-u} \le 1 - u + \frac{e}{2} u^2$ for $|u| \le 1$, the quadratic exponential remainder is bounded by $\frac{C_1}{d^2} E_2^2 \le \frac{C_2}{d^2} \varepsilon^2 E_2$, while the linear term satisfies
   $$\frac{2}{d}\Bigl[(1 - s)(D_{XYW} + D_W) + s(D_X + D_Y) - D_{XW} - D_{YW}\Bigr] \;\ge\; \frac{1}{d}\sum_{|\mathbf{m}| \ge 3} Q_{\mathbf{m}}(c_{X,\mathbf{m}}, c_{Y,\mathbf{m}}, c_{W,\mathbf{m}}) - \frac{C_3 \varepsilon}{d} E_2 \;\ge\; \frac{c_*(A, B, C) - C_3 \varepsilon}{d}\, E_2$$
   for an explicit absolute constant $C_3$ (e.g. $C_3 \le 160$). Choosing $\varepsilon_0(A, B, C, d) := \min\bigl(\frac{1}{8},\; \frac{c_*(A, B, C)}{2(C_3 + C_2/d)}\bigr) > 0$, the RHS is strictly positive whenever $E_2 > 0$. $\square$

---

### Claim 3 (One-Sided Gaussian Smoothing of $W$ Alone Under Finite Fourth Moments) `[proved]`

**Statement.**
1. *(Exact $\chi^2$ identity and fourth-moment KL decay):* Let $U$ be a random vector in $\mathbb{R}^d$ with $\mathbb{E}[U] = 0$, covariance $\Sigma = \mathbb{E}[U U^T]$, and $Z \sim \mathcal{N}(0, I_d)$ independent of $U$. If $\mathbb{E}[e^{\|U\|^2 / (2 t)}] < \infty$, then
   $$1 + \chi^2\bigl(U + \sqrt{t} Z \,\|\, \mathcal{N}(0, t I_d + \Sigma)\bigr) \;=\; \frac{\det(t I_d + \Sigma)}{\sqrt{\det(t I_d)\det(t I_d + 2\Sigma)}}\, \mathbb{E}_{U, U'}\!\left[\exp\!\left(\frac{\langle U, U'\rangle}{t} - \frac{1}{2 t}(U + U')^T \Sigma (t I_d + 2\Sigma)^{-1} (U + U')\right)\right],$$
   where $U'$ is an independent copy of $U$. Moreover, for **every** random vector $U$ in $\mathbb{R}^d$ with finite fourth moment $\mathbb{E}[\|U\|^4] < \infty$ (no exponential moment required),
   $$\lim_{t \to \infty} t^2\, D\bigl(U + \sqrt{t} Z \,\|\, \mathcal{N}(0, t I_d + \Sigma)\bigr) \;=\; 0.$$
2. *(One-sided smoothing limit and eventual strict Strong EPI):* Let $X, Y, W_0$ be mutually independent random vectors in $\mathbb{R}^d$ ($d \ge 1$) with finite differential entropies and finite fourth moments $\mathbb{E}[\|X\|^4], \mathbb{E}[\|Y\|^4], \mathbb{E}[\|W_0\|^4] < \infty$, and let $W_t := W_0 + \sqrt{t} Z$ where $Z \sim \mathcal{N}(0, I_d)$ is independent of $(X, Y, W_0)$. Then
   $$\lim_{t \to \infty}\Bigl[N(X + W_t)\, N(Y + W_t) - N(X + Y + W_t)\, N(W_t)\Bigr] \;=\; \frac{1}{d}\operatorname{Tr}(\Sigma_X \Sigma_Y) \;\ge\; (\det \Sigma_X \det \Sigma_Y)^{1/d} \;\ge\; N(X)\, N(Y).$$
   In particular, whenever **either** $X$ is non-Gaussian, **or** $Y$ is non-Gaussian, **or** $\Sigma_X \Sigma_Y$ is not a scalar multiple of $I_d$, there exists $t_0(X, Y, W_0) < \infty$ such that the Strong EPI holds **strictly** for $(X, Y, W_0 + \sqrt{t} Z)$ for all $t \ge t_0$.

**Proof.**

*Step 1 (Exact $\chi^2$ formula):* Let $g_t(y) = (2\pi t)^{-d/2} e^{-\|y\|^2/(2t)}$ and $g_A(y) = (2\pi)^{-d/2}(\det A)^{-1/2} e^{-\frac{1}{2} y^T A^{-1} y}$ with $A := t I_d + \Sigma$. By Tonelli's theorem,
$$1 + \chi^2(U + \sqrt{t} Z \,\|\, \mathcal{N}(0, A)) = \mathbb{E}_{U, U'}\!\left[\int_{\mathbb{R}^d} \frac{g_t(y - U)\, g_t(y - U')}{g_A(y)}\, dy\right].$$
Setting $B := \frac{2}{t} I_d - A^{-1} = \frac{1}{t}(t I_d + 2\Sigma)(t I_d + \Sigma)^{-1} \succ 0$, completing the square in $y$ gives prefactor
$$t^{-d} (\det A)^{1/2} (\det B)^{-1/2} = \frac{\det(t I_d + \Sigma)}{\sqrt{\det(t I_d)\det(t I_d + 2\Sigma)}}$$
and exponent
$$\frac{1}{2 t^2}(u + u')^T B^{-1} (u + u') - \frac{\|u\|^2 + \|u'\|^2}{2 t} = \frac{1}{2 t}(u + u')^T\Bigl(\frac{1}{2} I_d + \frac{t}{2}(t I_d + 2\Sigma)^{-1}\Bigr)(u + u') - \frac{\|u\|^2 + \|u'\|^2}{2 t}$$
$$= \frac{\langle u, u'\rangle}{t} - \frac{1}{2 t}(u + u')^T \Sigma (t I_d + 2\Sigma)^{-1} (u + u'),$$
since $\frac{1}{2}(t I_d + 2\Sigma) + \frac{t}{2} I_d = t I_d + \Sigma$ and $\frac{1}{4}\|u + u'\|^2 - \frac{1}{2}(\|u\|^2 + \|u'\|^2) = \frac{1}{2}\langle u, u'\rangle - \frac{1}{4}\|u - u'\|^2$? Let us verify the algebra directly:
$$\frac{1}{2}(t I_d + \Sigma)(t I_d + 2\Sigma)^{-1} = \frac{1}{2} I_d - \frac{1}{2}\Sigma (t I_d + 2\Sigma)^{-1}.$$
Check: $\frac{1}{2}(t I_d + 2\Sigma) - \frac{1}{2}\Sigma = \frac{1}{2}(t I_d + \Sigma)$ (exact!). Therefore:
$$\frac{1}{2 t}(u + u')^T (t I_d + \Sigma)(t I_d + 2\Sigma)^{-1}(u + u') - \frac{\|u\|^2 + \|u'\|^2}{2 t} = \frac{\|u + u'\|^2 - \|u\|^2 - \|u'\|^2}{2 t} - \frac{1}{2 t}(u + u')^T \Sigma(t I_d + 2\Sigma)^{-1}(u + u')$$
$$= \frac{\langle u, u'\rangle}{t} - \frac{1}{2 t}(u + u')^T \Sigma(t I_d + 2\Sigma)^{-1}(u + u').$$
This is exact. Since the second term is nonpositive, the integrand is dominated by $\exp(\frac{\|U\|^2 + \|U'\|^2}{2 t})$.

*Step 2 (Proof that $t^2 D(U + \sqrt{t} Z \,\|\, \mathcal{N}(0, t I_d + \Sigma)) \to 0$ under $\mathbb{E}[\|U\|^4] < \infty$):*
For $t$ large enough that $p_t := \mathbb{P}(\|U\| > \sqrt{t}) \le \frac{1}{2}$, decompose the law of $U$ as the mixture $(1 - p_t) \mathcal{L}(U_1) + p_t \mathcal{L}(U_2)$, where $U_1 \sim U \mid \{\|U\| \le \sqrt{t}\}$ and $U_2 \sim U \mid \{\|U\| > \sqrt{t}\}$. By Markov and dominated convergence,
$$p_t \;\le\; \frac{\mathbb{E}[\|U\|^4 \mathbf{1}_{\|U\| > \sqrt{t}}]}{t^2} \;=\; o(t^{-2}).$$
By convexity of $D(\cdot \,\|\, G_{U,t})$ where $G_{U,t} := \mathcal{N}(0, t I_d + \Sigma)$,
$$D(U + \sqrt{t} Z \,\|\, G_{U,t}) \;\le\; (1 - p_t)\, D(U_1 + \sqrt{t} Z \,\|\, G_{U,t}) + p_t\, D(U_2 + \sqrt{t} Z \,\|\, G_{U,t}).$$
- *Tail term:* By joint convexity of KL divergence and the closed-form Gaussian KL formula,
  $$p_t\, D(U_2 + \sqrt{t} Z \,\|\, G_{U,t}) \;\le\; p_t\, \mathbb{E}\!\left[D\bigl(\mathcal{N}(U_2, t I_d) \,\|\, \mathcal{N}(0, t I_d + \Sigma)\bigr)\right]$$
  $$= \frac{p_t}{2}\left[\log\det\!\left(I_d + \frac{\Sigma}{t}\right) - \operatorname{Tr}\bigl(\Sigma(t I_d + \Sigma)^{-1}\bigr)\right] + \frac{1}{2}\mathbb{E}\bigl[U^T (t I_d + \Sigma)^{-1} U \mathbf{1}_{\|U\| > \sqrt{t}}\bigr]$$
  $$\le p_t \frac{\operatorname{Tr}(\Sigma^2)}{2 t^2} + \frac{1}{2 t}\mathbb{E}\bigl[\|U\|^2 \mathbf{1}_{\|U\| > \sqrt{t}}\bigr] \;\le\; p_t \frac{\operatorname{Tr}(\Sigma^2)}{2 t^2} + \frac{1}{2 t^2}\mathbb{E}\bigl[\|U\|^4 \mathbf{1}_{\|U\| > \sqrt{t}}\bigr] \;=\; o(t^{-2}).$$
- *Bulk term:* Let $\mu_1 := \mathbb{E}[U_1]$, $\Sigma_1 := \operatorname{Cov}(U_1)$, and $G_1 := \mathcal{N}(\mu_1, t I_d + \Sigma_1)$. Since $\mathbb{E}[U] = 0$, $\|\mu_1\| = \frac{1}{1 - p_t}\|\mathbb{E}[U \mathbf{1}_{\|U\| > \sqrt{t}}]\| \le \frac{2}{t^{3/2}} \mathbb{E}[\|U\|^4 \mathbf{1}_{\|U\| > \sqrt{t}}] = o(t^{-3/2})$, and similarly $\|\Sigma_1 - \Sigma\|_F = o(t^{-1})$. By the exact Gaussian Pythagorean identity,
  $$D(U_1 + \sqrt{t} Z \,\|\, G_{U,t}) = D(U_1 + \sqrt{t} Z \,\|\, G_1) + D(G_1 \,\|\, G_{U,t}).$$
  Here $D(G_1 \,\|\, G_{U,t}) = O(\|\mu_1\|^2 / t + \|\Sigma_1 - \Sigma\|_F^2 / t^2) = o(t^{-4})$. For the first term, let $\tilde{U} := U_1 - \mu_1$ and $\tilde{U}'$ be an i.i.d. copy. Since $\|\tilde{U}\| \le \sqrt{t} + \|\mu_1\| \le 2\sqrt{t}$ almost surely for large $t$, the exponent $E := \frac{\langle \tilde{U}, \tilde{U}'\rangle}{t} - \frac{1}{2 t}(\tilde{U} + \tilde{U}')^T \Sigma_1(t I_d + 2\Sigma_1)^{-1}(\tilde{U} + \tilde{U}')$ satisfies $|E| \le 4 + \frac{4\|\Sigma_1\|_{\mathrm{op}}}{t} \le 5$ uniformly for large $t$. Hence $|e^E - 1 - E - \frac{1}{2} E^2| \le C_0 |E|^3$ for an absolute constant $C_0$. Taking expectations:
  - $\mathbb{E}[E] = -\frac{1}{t}\operatorname{Tr}\bigl(\Sigma_1^2 (t I_d + 2\Sigma_1)^{-1}\bigr) = -\frac{\operatorname{Tr}(\Sigma_1^2)}{t^2} + O(t^{-3})$;
  - $\frac{1}{2}\mathbb{E}[E^2] = \frac{1}{2 t^2}\mathbb{E}[\langle \tilde{U}, \tilde{U}'\rangle^2] + O(t^{-3}) = \frac{\operatorname{Tr}(\Sigma_1^2)}{2 t^2} + O(t^{-3})$ (using $\mathbb{E}[\|\tilde{U}\|^4] \le 16(\mathbb{E}[\|U\|^4] + \|\mu_1\|^4) = O(1)$);
  - $\mathbb{E}[|E|^3] \le 4\left(\frac{(\mathbb{E}[\|\tilde{U}\|^3])^2}{t^3} + O(t^{-5})\right) = O(t^{-3})$ (using $\mathbb{E}[\|\tilde{U}\|^3] \le O(1)$ and $\|\tilde{U}\|^6 \le 4 t \|\tilde{U}\|^4$).
  Multiplying by $\frac{\det(t I_d + \Sigma_1)}{\sqrt{\det(t I_d)\det(t I_d + 2\Sigma_1)}} = \det(I_d - \Sigma_1^2(t I_d + \Sigma_1)^{-2})^{-1/2} = 1 + \frac{\operatorname{Tr}(\Sigma_1^2)}{2 t^2} + O(t^{-3})$, the $O(t^{-2})$ terms cancel identically, yielding $D(U_1 + \sqrt{t} Z \,\|\, G_1) \le \chi^2(U_1 + \sqrt{t} Z \,\|\, G_1) = O(t^{-3}) = o(t^{-2})$.

Combining both terms proves $t^2 D(U + \sqrt{t} Z \,\|\, G_{U,t}) \to 0$.

*Step 3 (One-sided smoothing limit):* For any $U \in \{W_0,\; X + W_0,\; Y + W_0,\; X + Y + W_0\}$, $U$ has finite fourth moment, so by Step 2,
$$N(U + \sqrt{t} Z) \;=\; \det(t I_d + \Sigma_U)^{1/d}\, \exp\!\left(-\frac{2}{d} D(U + \sqrt{t} Z \,\|\, G_{U,t})\right) \;=\; \det(t I_d + \Sigma_U)^{1/d}\bigl(1 + o(t^{-2})\bigr).$$
Expanding $\det(t I_d + \Sigma_U)^{1/d} = t \exp\!\left(\frac{1}{d}\log\det(I_d + \Sigma_U/t)\right)$:
$$\det(t I_d + \Sigma_U)^{1/d} \;=\; t + \frac{\operatorname{Tr}(\Sigma_U)}{d} + \frac{1}{2 d t}\left(\frac{(\operatorname{Tr}\Sigma_U)^2}{d} - \operatorname{Tr}(\Sigma_U^2)\right) + O(t^{-2}).$$
Therefore, with $q(\Sigma) := \frac{1}{2 d}\bigl(\frac{(\operatorname{Tr}\Sigma)^2}{d} - \operatorname{Tr}(\Sigma^2)\bigr)$,
$$N(X + W_t) N(Y + W_t) - N(X + Y + W_t) N(W_t)$$
$$= \frac{\operatorname{Tr}(\Sigma_X)\operatorname{Tr}(\Sigma_Y)}{d^2} + \Bigl(q(\Sigma_X + \Sigma_W) + q(\Sigma_Y + \Sigma_W) - q(\Sigma_X + \Sigma_Y + \Sigma_W) - q(\Sigma_W)\Bigr) + o(1).$$
Since $q(\Sigma)$ is quadratic, the second-difference bracket simplifies identically to
$$-\frac{1}{d}\left(\frac{\operatorname{Tr}(\Sigma_X)\operatorname{Tr}(\Sigma_Y)}{d} - \operatorname{Tr}(\Sigma_X \Sigma_Y)\right).$$
Adding $\frac{\operatorname{Tr}(\Sigma_X)\operatorname{Tr}(\Sigma_Y)}{d^2}$ cancels the trace-product term identically, yielding
$$\lim_{t \to \infty}\Bigl[N(X + W_t) N(Y + W_t) - N(X + Y + W_t) N(W_t)\Bigr] \;=\; \frac{1}{d}\operatorname{Tr}(\Sigma_X \Sigma_Y).$$
By AM-GM on the positive eigenvalues of $\Sigma_X^{1/2} \Sigma_Y \Sigma_X^{1/2}$, $\frac{1}{d}\operatorname{Tr}(\Sigma_X \Sigma_Y) \ge (\det \Sigma_X \det \Sigma_Y)^{1/d}$, with equality iff $\Sigma_X \Sigma_Y \propto I_d$; and by maximum differential entropy of the Gaussian, $(\det \Sigma_X \det \Sigma_Y)^{1/d} \ge N(X) N(Y)$, with equality iff both $X$ and $Y$ are Gaussian. Hence strict inequality holds in the limit — and therefore for all sufficiently large $t$ — whenever either $X$ is non-Gaussian, $Y$ is non-Gaussian, or $\Sigma_X \Sigma_Y \not\propto I_d$. $\square$

---

### Claim 4 (Tensorization Closure and Exact $d$-Dimensional Anisotropic Fisher Boundary Condition) `[proved]`

**Statement.**
1. *(Tensorization closure):* If independent triples $(X_j, Y_j, W_j)$ in $\mathbb{R}^{d_j}$ satisfy the Strong EPI for $j = 1, \dots, m$, then the independent direct product $X = (X_1, \dots, X_m)$, $Y = (Y_1, \dots, Y_m)$, $W = (W_1, \dots, W_m)$ in $\mathbb{R}^D$ ($D = \sum_{j=1}^m d_j$), and any invertible affine image $(M X + a, M Y + b, M W + c)$, satisfy the Strong EPI.
2. *(Exact $d$-dimensional anisotropic Fisher boundary condition):* Let $X, W$ be independent random vectors in $\mathbb{R}^d$ with finite entropies, finite second moments, and finite Fisher information matrix $J(W) = \mathbb{E}[\nabla \log f_W (\nabla \log f_W)^T] \prec \infty$. If the Strong EPI holds for $(X, Y_u, W)$ with $Y_u \sim \mathcal{N}(0, u B)$ for every $B \succ 0$ and small $u > 0$, then
   $$N(W)\, N(X + W)\, \det\!\bigl(J(W) - J(X + W)\bigr)^{1/d} \;\ge\; N(X).$$

**Proof.**
1. Set $\theta_j := d_j / D$ ($\sum_{j=1}^m \theta_j = 1$). By additivity of entropy for independent blocks, $N_D(U) = \prod_{j=1}^m N_{d_j}(U_j)^{\theta_j}$. By the weighted geometric-mean Minkowski inequality $\prod_{j=1}^m (u_j + v_j)^{\theta_j} \ge \prod_{j=1}^m u_j^{\theta_j} + \prod_{j=1}^m v_j^{\theta_j}$ ($u_j, v_j > 0$),
   $$N_D(X + W) N_D(Y + W) = \prod_{j=1}^m \bigl(N_{d_j}(X_j + W_j) N_{d_j}(Y_j + W_j)\bigr)^{\theta_j}$$
   $$\ge \prod_{j=1}^m \bigl(N_{d_j}(X_j + Y_j + W_j) N_{d_j}(W_j) + N_{d_j}(X_j) N_{d_j}(Y_j)\bigr)^{\theta_j}$$
   $$\ge \prod_{j=1}^m \bigl(N_{d_j}(X_j + Y_j + W_j) N_{d_j}(W_j)\bigr)^{\theta_j} + \prod_{j=1}^m \bigl(N_{d_j}(X_j) N_{d_j}(Y_j)\bigr)^{\theta_j} = N_D(X + Y + W) N_D(W) + N_D(X) N_D(Y).$$
   Affine invariance follows from $N_D(M U + v) = |\det M|^{2/D} N_D(U)$.
2. For $Y_u \sim \mathcal{N}(0, u B)$ ($B \succ 0$), the multivariate de Bruijn identity gives $\left.\frac{d}{du}\right|_{u=0^+} h(U + Y_u) = \frac{1}{2}\operatorname{Tr}(B J(U))$, hence $\left.\frac{d}{du}\right|_{u=0^+} N(U + Y_u) = \frac{1}{d} N(U) \operatorname{Tr}(B J(U))$, while $N(Y_u) = u (\det B)^{1/d}$. Differentiating $N(X + W) N(Y_u + W) - N(X + Y_u + W) N(W) - N(X) N(Y_u) \ge 0$ at $u = 0^+$ (where it vanishes) yields
   $$\frac{1}{d}\, N(W)\, N(X + W)\, \operatorname{Tr}\!\Bigl(B\bigl(J(W) - J(X + W)\bigr)\Bigr) \;\ge\; N(X)\, (\det B)^{1/d} \qquad \forall\, B \succ 0.$$
   By Zamir's matrix Fisher information inequality $J(X + W)^{-1} \succeq J(X)^{-1} + J(W)^{-1} \succ J(W)^{-1}$ (since $J(X) \prec \infty$ or $X$ is nondegenerate), $K := J(W) - J(X + W) \succ 0$. Choosing $B = K^{-1}$ gives $\frac{1}{d}\operatorname{Tr}(B K) = 1$ and $(\det B)^{1/d} = (\det K)^{-1/d}$, yielding $N(W) N(X + W) (\det K)^{1/d} \ge N(X)$. $\square$

---

### Claim 5 (Adversarial 1D and 2D Non-Parametric Numerical Evidence) `[numerical-evidence]`

Across five distinct families not previously tested in `2026-11-28`, `2026-12-03`, or `2026-12-06` — using exact linear convolution (zero wraparound) and adaptive quadrature verification — we observed **zero** genuine counterexamples:

1. **1D non-parametric L-BFGS-B** on Gaussian-smoothed histograms (`M = 24, 32, 48`, 45 diverse restarts, exact analytic gradients, exact linear convolution): minimum $\text{LHS}/\text{RHS} = 1.00000099$.
2. **1D non-Gaussian shape zoo** (16 shapes including Uniform, Arcsine, $\mathrm{Beta}(0.2, 0.2)$, skewed Beta, Exponential, $\mathrm{Gamma}(0.5)$, Laplace, Generalized Gaussian $p \in \{0.5, 4, 10\}$, Student-$t(2.2)$, and asymmetric 2-box mixtures; 2,176 triples on fine linear-convolution grid): minimum $\text{LHS}/\text{RHS} = 1.00001184$.
3. **2D anisotropic shape zoo** (16 shapes including horizontal/vertical/diagonal rectangles, Cross, L-shape, Ring, Disk, Square, rotated anisotropic Gaussians, Gaussian Cross, 2-point and 3-corner mixtures; 2,176 triples via exact 2D linear `fftconvolve`): minimum $\text{LHS}/\text{RHS} = 1.00001464$.
4. **2D non-parametric L-BFGS-B** (`M = 8 x 8` grids with isotropic and anisotropic Gaussian kernels, 16 restarts): minimum $\text{LHS}/\text{RHS} = 1.0000000006$.
5. **1D and 2D Fisher boundary tests** $R_1(X, W)$ (2,500 random & colliding-lattice 1D heteroscedastic mixtures: $\min R_1 = 1.000547$) and $R_2(X, W)$ (300 non-proportional Gaussian $(X, Y)$ + overlapping 2D mixture $W$, plus 400 dependent 2D mixture $W$ with $X \sim \mathcal{N}(0, I_2)$: $\min R_2 = 1.000354$).

*(Computation scope: numerical evidence only; does not rule out counterexamples with sharper multi-scale features, higher dimensions $d \ge 3$, or distributions outside the searched parameterizations.)*

---

## Dead Ends

1. **Heteroscedastic 1D mixture coarse-grid false alarm:** During Nelder–Mead optimization over 2-component heteroscedastic 1D Gaussian mixtures on a 600-point composite grid, trial 4 produced an apparent violation $\text{LHS}/\text{RHS} = 0.9994025$ (with component variance ratio $v_W / v_X \approx 5 \times 10^4$). Re-evaluating the exact same parameters with breakpoint-split adaptive `scipy.integrate.quad` (`epsabs=1e-12`, `epsrel=1e-11`, all six masses $= 1.00000000$) gave $\text{LHS}/\text{RHS} = 1.00014853 > 1$, confirming the apparent violation was purely a trapezoidal quadrature error across extreme scale ratios.
2. **Attempting to disprove via non-proportional $d \ge 2$ Gaussian equality manifold $\mathcal{M}_d$:** Discovering the unexpected non-proportional equality manifold $\mathcal{M}_d$ raised immediate hope that a Hermite perturbation off $\mathcal{M}_d$ (especially at extreme anisotropic points $p_1 \approx 1, p_2 \approx s \ll 1$) would produce a negative eigenvalue in the $3 \times 3$ second-variation matrix $M_{\mathbf{m}}$. Even though relaxing $(\bar{P}, \bar{Q})$ independently below $(1 - P, 1 - Q)$ does create large negative eigenvalues (`-0.884`), the coordinate coupling $p_i q_i = s$ forces the exact induction identity of Claim 2(b), making $M_{\mathbf{m}}$ strictly positive definite on all of $\mathcal{M}_d$ for every $|\mathbf{m}| \ge 3$.
3. **Attempting to prove $d \ge 2$ non-proportional Gaussian $(X, Y)$ + arbitrary $W$ via concavity of $F(d_1, \dots, d_d) = N(W + \mathcal{N}(0, \operatorname{diag}(d_i)))$:** By linear invariance, any Gaussian pair $(X, Y)$ can be simultaneously diagonalized to $(I_d, \operatorname{diag}(\lambda_i))$. However, even where $F(d_1, d_2)$ is concave, concavity does not directly imply the multiplicative inequality $F(1, 1) F(\lambda_1, \lambda_2) \ge F(1 + \lambda_1, 1 + \lambda_2) F(0, 0) + \sqrt{\lambda_1 \lambda_2}$ because the additive submodularity $N(X + W) + N(Y + W) \ge N(X + Y + W) + N(W)$ already fails (even for 1D uniforms and anisotropic 2D Gaussians), and the path derivative $\frac{d}{dt}[N(X+W)N(Y(t)+W) - N(X+Y(t)+W)N(W) - N(X)N(Y(t))]$ changes sign along $t \mapsto \operatorname{diag}(\lambda_1, \lambda_1 + t)$ even for Gaussian $W$.
4. **Attempting Claim 3 under finite second moments alone:** Under only $\mathbb{E}[\|U\|^2] < \infty$, one can prove $t\, D(U + \sqrt{t} Z \,\|\, G_{U,t}) \to 0$ (via $\mathrm{lmmse} - \mathrm{mmse} \to 0$), which is one power of $t$ short of canceling the $t^2$ prefactor in $N(X + W_t) N(Y + W_t) - N(X + Y + W_t) N(W_t)$. A dyadic heavy-tailed example $\mathbb{P}(|U| = 2^n) \propto n^{-2} 4^{-n}$ has $\mathrm{lmmse}(s) - \mathrm{mmse}(s) \asymp (\log s)^{-2}$, giving $D \asymp t^{-1} (\log t)^{-2}$ and $t^2 D \to \infty$, showing that a higher-moment condition (satisfied cleanly by $\mathbb{E}[\|U\|^4] < \infty$ in Claim 3) is genuinely needed for the $t^2 D \to 0$ mechanism.

---

## Verification

- Script: `attempts/conditional-entropy-power-conjecture/code/verify_conditional_epi.py`
- Run command: `python3 attempts/conditional-entropy-power-conjecture/code/verify_conditional_epi.py`
- Result: exit code `0` in `0.83s`:
  - **Claim 1:** Exact `fractions.Fraction` verification of the $d = 2$ and $d = 3$ non-proportional equality instances; 4,500 random non-commuting SPD triples across $d \in \{2, 3, 4\}$ (all gaps $> 0$); 4,500 random points on $\mathcal{M}_d$ (max relative equality error $1.22 \times 10^{-13}$).
  - **Claim 2:** Exact degree-2 rank-1 factorization verified to $4.75 \times 10^{-16}$ across 6,000 random trials ($d = 1..4$); exact induction identity verified to $5.33 \times 10^{-15}$ across 6,000 trials ($3 \le |\mathbf{m}| \le 8$); uniform coercivity bound verified with $\min(\lambda_{\min}(M_{\mathbf{m}}) / c_*) = 1.22995 \ge 1.0$ across all 6,000 trials.
  - **Claim 3:** Exact $\chi^2$ closed-form identity verified against adaptive `scipy.integrate.quad` to relative error $\le 4.03 \times 10^{-11}$; convergence of $N(X + W_t) N(Y + W_t) - N(X + Y + W_t) N(W_t) \to \frac{1}{2}\operatorname{Tr}(\Sigma_X \Sigma_Y) > N(X) N(Y)$ verified in $d = 2$ for non-Gaussian $X, Y, W_0$.
  - **Claim 4 & Claim 5:** Exact $R_2(X, W) = 1$ verified at non-proportional $d = 2$ Gaussians; heteroscedastic coarse-grid false alarm (`0.99940`) refuted via adaptive `quad` (`1.00014853`); 1D non-parametric L-BFGS-B check passed (`1.00000872 >= 1`).

---

## Novelty Check

We reviewed Courtade (2018), Courtade–Han–Wu (2018), Payaró–Palomar (2009), Prelov–Verdú (2004), Madiman (2008), and all six prior attempts in `attempts/conditional-entropy-power-conjecture/`.
- The complete $d(d+1)+1$-dimensional Gaussian equality manifold $\mathcal{M}_d = \{A C^{-1} B = \kappa(A + B + C)\}$ (and its 5-line $P Q$-reduction proof) corrects the proportional-only folklore assumption used in prior attempts (`2026-12-02`, `2026-12-04`) and the catalog problem description.
- The exact degree-2 rank-1 factorization, degree-induction identity, and uniform Hermite coercivity bound $M_{\mathbf{m}} \succeq c_*(A, B, C) I_3$ on all of $\mathcal{M}_d$ (Claim 2), as well as the self-contained one-sided smoothing theorem for $W_t = W_0 + \sqrt{t} Z$ with arbitrary fixed non-Gaussian $(X, Y)$ under finite fourth moments (Claim 3), do not appear in any prior attempt and strengthen `2026-12-02-codex-scheduled.md` and `2026-12-04-codex-scheduled.md`.

---

## What Remains Open

1. **Full unconstrained conjecture (proof or disproof):** Whether $N(X + W) N(Y + W) \ge N(X + Y + W) N(W) + N(X) N(Y)$ holds for all independent $X, Y, W$ in $\mathbb{R}^d$ remains open.
2. **Non-proportional Gaussian $(X, Y)$ + arbitrary $W$ in $d \ge 2$:** Claim 1 settles Gaussian $W$, and `2026-12-02` settles proportional Gaussian $(X, Y)$ for arbitrary $W$, but arbitrary (non-proportional) Gaussian $(X, Y)$ with arbitrary non-Gaussian $W$ in $d \ge 2$ remains open.
3. **One-sided smoothing when $X, Y$ are Gaussian with $\Sigma_X \Sigma_Y \propto I_d$:** Claim 3 leaves open the boundary case where $X, Y$ are both Gaussian with $\Sigma_X \Sigma_Y = c I_d$ ($d \ge 2$) and $W_0$ is non-Gaussian (note that in $d = 1$ this case is already covered by proportional Costa).
4. **Universal weakened constant $c > 0$:** Whether $N(X + W) N(Y + W) \ge N(X + Y + W) N(W) + c\, N(X) N(Y)$ holds unconditionally for some universal $c \in (0, 1)$ (or for all log-concave triples) remains open.

---

## References

- T. A. Courtade, "A strong entropy power inequality," *IEEE Trans. Inf. Theory*, 64(4):2173–2192, 2018 (preprint arXiv:1602.03033).
- T. A. Courtade, G. Han, and Y. Wu, "Counterexample to the vector generalization of Costa's entropy power inequality, and partial resolution," *IEEE Trans. Inf. Theory*, 64(7):5453–5454, 2018.
- M. H. M. Costa, "A new entropy power inequality," *IEEE Trans. Inf. Theory*, 31(6):751–760, 1985.
- M. Madiman, "On the entropy of sums," *Proc. IEEE ITW*, pp. 303–307, 2008.
- M. Payaró and D. P. Palomar, "Hessian and concavity of mutual information, differential entropy, and entropy power in linear vector Gaussian channels," *IEEE Trans. Inf. Theory*, 55(8):3613–3628, 2009.
- V. V. Prelov and S. Verdú, "Second-order asymptotics of mutual information," *IEEE Trans. Inf. Theory*, 50(8):1567–1580, 2004.
- R. Zamir, "A proof of the Fisher information inequality via a data processing argument," *IEEE Trans. Inf. Theory*, 44(3):1246–1250, 1998.
