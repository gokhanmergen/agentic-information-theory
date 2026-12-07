---
problem: edit-distance-code-capacity
date: 2026-12-05
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

# Exact Dual-Curve Calculus and Universal $\sqrt{2}-1$ Barrier for Separated-Scale Hierarchical Binary Deletion Codes

## Executive Summary

The frozen Lean statement `InfoTheory.Problems.EditDistanceCodeCapacity.Statement` asks whether the binary unique-deletion zero-rate threshold $\delta^* := \sup\{\delta : R_{\mathrm{del}}(\delta) > 0\}$ strictly exceeds the Bukh–Guruswami–Håstad (BGH) threshold $\sqrt{2} - 1 \approx 0.41421356$. Every known binary construction approaching $\sqrt{2} - 1$ (BGH 2017, Lemma 8 and Remark 2) concatenates a large-alphabet outer code with mutually scale-separated inner binary strings built from nested runs and minority-symbol "dirt." Prior attempts (`2026-12-03-codex-scheduled.md` and `2026-12-03-codex-attack-edit-distance.md`) checked two local perturbations of BGH Remark 2—varying the single dirt ratio $c$ by inner letter and linearly reweighting the two BGH span vectors—and found both blocked at span $2 + \sqrt{2}$.

This attempt first attacks the direct question by attempting to break $\sqrt{2} - 1$ using arbitrary-depth ($L \ge 2$) multi-scale zig-zag hierarchies, multi-state ($K \ge 3$) asymmetric transition matrices, unequal global $0$-densities $(p_X, p_Y)$, two-direction dirt-scale ladders, branching scale trees, and short non-scale-separated periodic inner words. None breaks $\sqrt{2} - 1$. Diagnosing why yields a **complete, exact, closed-form barrier theorem** for the entire class of separated-scale hierarchical binary codes:

1. **Dual-Curve Calculus & Area Conservation (Claim 1, `[proved]`):** Passing to the Fenchel-dual curve $\phi(a) := \sup_{r \ge 0} [F(r, 1) - a r]$ of the $1$-homogeneous asymptotic LCS profile $F(\alpha, \beta)$ turns the two scale-mixing operations (`mix_Y` and `mix_X`) into **exact vertical averaging** of $\phi$ and **exact horizontal averaging** of $\phi^{-1}$. The subgraph area $\mathcal{A}(\phi) = \int_0^1 \phi(a)\,da$ is an exact affine invariant equal to $\frac{1}{2}A(p_X, p_Y)$, where $A(p_X, p_Y) := p_X p_Y + (1 - p_X)(1 - p_Y)$, and the skewed LCS ratio $\Lambda(F) := \sup_{\alpha, \beta > 0} \frac{2 F(\alpha, \beta)}{\alpha + \beta}$ equals $2\lambda(\phi)$ at the unique fixed point $\phi(\lambda) = \lambda$.
2. **Exact Separately-Convex Dual Lower Envelope $\Psi(p, q; a)$ (Claim 2, `[proved]`):** We discover an explicit three-branch function $\Psi(p, q; a)$ whose subgraph $\mathcal{R}(p, q)$ is **exact and symmetric** under $(p, a) \leftrightarrow (q, b)$ via the elementary algebraic identity
   $$
   (1 - p)(1 - q) - (1 - q)a - (1 - p)b = \big[(1 - a)(1 - b) - (1 - A(p, q))\big] + (p - a)(b - q),
   $$
   and whose sections $q \mapsto \Psi(p, q; a)$ and $p \mapsto \Psi(q, p; b)$ are convex (maxima of at most three affine functions). Structural induction immediately proves $\phi_{X, Y}(a) \ge \Psi(p_X, p_Y; a)$ pointwise for **every** pair of scale-separated hierarchical binary words $(X, Y)$ of arbitrary finite depths $L_X, L_Y$, arbitrary state counts, arbitrary (possibly unequal and asymmetric) transition matrices, arbitrary interleavings, and arbitrary adaptive branching scale trees.
3. **Exact Phase-Transition Formula $\Lambda_*(p_X, p_Y)$ and Attainment on All of $[0, 1]^2$ (Claims 3–4, `[proved]`):** Evaluating Claim 2 on the diagonal gives
   $$
   \Lambda(X, Y) \ge \Lambda_*(p_X, p_Y) :=
   \begin{cases}
   2 - 2\sqrt{1 - A(p_X, p_Y)}, & (p_X, p_Y) \in \mathcal{D}_{\mathrm{BGH}}, \\[4pt]
   \max\!\left(\dfrac{2 p_X p_Y}{p_X + p_Y},\; \dfrac{2(1 - p_X)(1 - p_Y)}{2 - p_X - p_Y}\right), & (p_X, p_Y) \notin \mathcal{D}_{\mathrm{BGH}},
   \end{cases}
   $$
   where $\mathcal{D}_{\mathrm{BGH}} := \{(p_X, p_Y) \in [0, 1]^2 : 1 - \sqrt{1 - A(p_X, p_Y)} \le \min(p_X, 1 - p_X, p_Y, 1 - p_Y)\}$. We prove that $\Lambda_*(p_X, p_Y)$ is **sharp at every point $(p_X, p_Y) \in [0, 1]^2$**: attained in $\mathcal{D}_{\mathrm{BGH}}$ by an explicit $2$-state asymmetric BGH construction $(p_L, p_R, u)$ and outside $\mathcal{D}_{\mathrm{BGH}}$ by pure runs. On the equal-density diagonal $p_X = p_Y = \bar{p}$, this yields the exact phase-transition curve $\max(1 - \bar{p}, \bar{p})$ for $\bar{p} \notin (\frac{1}{3}, \frac{2}{3})$ and $2 - 2\sqrt{2\bar{p}(1 - \bar{p})}$ for $\bar{p} \in [\frac{1}{3}, \frac{2}{3}]$, uniquely minimized at $\bar{p} = \frac{1}{2}$ with value $2 - \sqrt{2}$.
4. **Universal Same-Half Bound and $q \ge 3$ Codebook Obstruction (Claim 5, `[proved]`):** Whenever $(p_X - \frac{1}{2})(p_Y - \frac{1}{2}) \ge 0$, we prove $\Lambda_*(p_X, p_Y) \ge 2 - \sqrt{2}$ (via the exact cancellation $(\sqrt{2} - 1) + 2(1 - \frac{1}{\sqrt{2}}) = 1$). Hence for **every** family of $q \ge 3$ mutually scale-separated hierarchical binary words $w_1, \dots, w_q$—even with completely arbitrary unequal densities—at least $\lfloor (q - 1)^2 / 4 \rfloor$ pairs (and in particular $\max_{i < j} \Lambda(w_i, w_j)$) satisfy $\Lambda(w_i, w_j) \ge 2 - \sqrt{2}$. Thus breaking $\sqrt{2} - 1$ requires genuinely non-scale-separated inner codes or a non-concatenated/global decoding mechanism.
5. **Finite-String & Short-Necklace Evidence (Claim 6, `[numerical-evidence]`):** Reproducible Python computations verify exact finite-string LCS convergence at $n \in \{1400, 2800\}$ across all three regimes ($\bar{p} = 0.5, 0.4, 0.3$), show that among all $23$ primitive binary necklaces of length $\le 6$ every triple has exact periodic skewed LCS $\ge \frac{2}{3}$, and confirm that random outer concatenation with pure-run inner words converges to $\Lambda = \frac{2}{3}$ rather than the equal-length LCS $\frac{1}{2}$.

---

## Setup and Definitions

### Hierarchical Separated-Scale Binary Words

A finite-depth **hierarchical block template** $T$ of depth $L \ge 1$ is specified by layer sizes $K_0 = 2, K_1, \dots, K_L = 1$ and row-stochastic matrices $M^{(t)} \in [0, 1]^{K_t \times K_{t-1}}$ ($t = 1, \dots, L$). Each state $a \in \{1, \dots, K_t\}$ at layer $t$ has a recursively defined **$0$-density** $p^{(t)}(a) \in [0, 1]$ with base $p^{(0)}(0) = 1$, $p^{(0)}(1) = 0$ and $p^{(t)} = M^{(t)} p^{(t-1)}$; the **global $0$-density** of $T$ is $p(T) := p^{(L)}(1)$.

For rational entries $M^{(t)}_{a, k} = c^{(t)}_{a, k} / M_t$ ($c^{(t)}_{a, k} \in \mathbb{Z}_{\ge 0}$, $\sum_k c^{(t)}_{a, k} = M_t$) and scale multipliers $m_1, \dots, m_L \in \mathbb{Z}_{\ge 1}$, a concrete binary string $w(T; m_1, \dots, m_L)$ is built recursively from $B^{(0)}_0 = \mathtt{0}$, $B^{(0)}_1 = \mathtt{1}$ by taking each layer-$t$ block $B^{(t)}_a$ to be $m_t$ repetitions of a fixed ordering of $c^{(t)}_{a, k}$ copies of $B^{(t-1)}_k$ ($k = 1, \dots, K_{t-1}$). Its layer-$t$ period is $P^{(t)} := M_t \ell_{t-1}$ and block length is $\ell_t := m_t P^{(t)}$.

Given two templates $T_X$ (depth $L_X$) and $T_Y$ (depth $L_Y$), a **scale interleaving** is a sequence $\sigma \in \{\mathtt{X}, \mathtt{Y}\}^{L_X + L_Y}$ with $L_X$ copies of $\mathtt{X}$ and $L_Y$ copies of $\mathtt{Y}$. Realizing $\sigma$ with scale-separation parameter $\varepsilon > 0$ means that whenever $\mathtt{X}$'s layer $t_x$ precedes $\mathtt{Y}$'s layer $t_y$ in $\sigma$, $P_X^{(t_x)} \le \varepsilon\,\ell_Y^{(t_y - 1)}$, and symmetrically whenever $\mathtt{Y}$'s layer $t_y$ precedes $\mathtt{X}$'s layer $t_x$, $P_Y^{(t_y)} \le \varepsilon\,\ell_X^{(t_x - 1)}$.

More generally, a **branching scale-mixing tree** $\mathcal{T}$ starts from base profiles at leaves $(x, y) \in \{0, 1\}^2$ (with $0$-densities $(p, q) \in \{0, 1\}^2$) and at each internal node either:
- applies **`mix_Y`** at fixed $p$ to children $(p, q_l)$ with weights $v_l \ge 0, \sum_l v_l = 1$ (yielding $q = \sum_l v_l q_l$), or
- applies **`mix_X`** at fixed $q$ to children $(p_k, q)$ with weights $u_k \ge 0, \sum_k u_k = 1$ (yielding $p = \sum_k u_k p_k$).

Every linear scale interleaving $\sigma$ (with arbitrary depths $L_X, L_Y$, state counts, and row-stochastic matrices) and every multi-direction dirt-scale ladder (where different block types reverse their relative scale order between $w_i$ and $w_j$) is a special case of a branching scale-mixing tree.

### Asymptotic LCS Profile and Skewed LCS Ratio

For a pair of states $(x, y)$, let $F_{x, y}(\alpha, \beta)$ ($\alpha, \beta \ge 0$) denote the asymptotic maximum common subsequence length per unit scale when aligning length $\alpha$ of an $x$-block against length $\beta$ of a $y$-block:
- **Base level:** $F_{0, 0}(\alpha, \beta) = F_{1, 1}(\alpha, \beta) = \min(\alpha, \beta)$ and $F_{0, 1}(\alpha, \beta) = F_{1, 0}(\alpha, \beta) = 0$.
- **`mix_Y` (fast $Y$-period inside homogeneous $X$-block):**
  $$
  \mathcal{M}_Y(\{(v_l, F_l)\})(\alpha, \beta) := \max_{\substack{\alpha_l \ge 0 \\ \sum_l \alpha_l = \alpha}} \sum_l F_l(\alpha_l, v_l \beta).
  $$
- **`mix_X` (fast $X$-period inside homogeneous $Y$-block):**
  $$
  \mathcal{M}_X(\{(u_k, F_k)\})(\alpha, \beta) := \max_{\substack{\beta_k \ge 0 \\ \sum_k \beta_k = \beta}} \sum_k F_k(u_k \alpha, \beta_k).
  $$

Each $F$ produced from the base level by $\mathcal{M}_X$ and $\mathcal{M}_Y$ is concave, positively $1$-homogeneous, non-decreasing, and satisfies $0 \le F(\alpha, \beta) \le \min(\alpha, \beta)$. Its **skewed LCS ratio** is
$$
\Lambda(F) := \sup_{\alpha, \beta > 0} \frac{2 F(\alpha, \beta)}{\alpha + \beta} \in [0, 1].
$$
For concrete finite binary strings $X, Y$, the periodic skewed LCS ratio is $\Lambda_{\mathrm{per}}(X, Y) := \sup_{a, b \ge 1} \frac{2\,\mathrm{LCS}(X^a, Y^b)}{a |X| + b |Y|}$, which equals the maximum reward-to-cost cycle ratio on the toroidal alignment graph on $(\mathbb{Z}/|X|\mathbb{Z}) \times (\mathbb{Z}/|Y|\mathbb{Z})$.

---

## Main Results

### Claim 1 (Exact Dual-Curve Calculus, Area Conservation, and Finite-String Bridge) `[proved]`

For any concave, positively $1$-homogeneous, non-decreasing function $F : \mathbb{R}_{\ge 0}^2 \to \mathbb{R}_{\ge 0}$ satisfying $F(\alpha, \beta) \le \min(\alpha, \beta)$, define its **dual curve** $\phi_F : [0, 1] \to [0, 1]$ by
$$
\phi_F(a) := \sup_{r \ge 0} \big[F(r, 1) - a r\big], \qquad a \in [0, 1],
$$
and its reflected dual curve $\phi_F^{\sharp}(b) := \sup_{s \ge 0} [F(1, s) - b s]$ ($b \in [0, 1]$). Then:

1. **Duality & Inversion:** Both $\phi_F$ and $\phi_F^{\sharp}$ are convex, non-increasing, continuous on $[0, 1]$, satisfy $\phi_F(0) \le 1$, $\phi_F(1) = 0$, and for all $a, b \in [0, 1]$,
   $$
   b \le \phi_F(a) \;\Longleftrightarrow\; \exists (\alpha, \beta) \in \mathbb{R}_{\ge 0}^2 \setminus \{(0, 0)\},\; F(\alpha, \beta) \ge a \alpha + b \beta \;\Longleftrightarrow\; a \le \phi_F^{\sharp}(b).
   $$
   Hence $\phi_F^{\sharp}$ is the exact generalized inverse $\phi_F^{-1}(b) := \sup\{a \in [0, 1] : \phi_F(a) \ge b\}$ (with $\sup \emptyset = 0$).
2. **Base Curves:** $\phi_{F_{0,0}}(a) = \phi_{F_{1,1}}(a) = 1 - a$ and $\phi_{F_{0,1}}(a) = \phi_{F_{1,0}}(a) = 0$.
3. **Exact Linearization of Mixing:**
   $$
   \phi_{\mathcal{M}_Y(\{(v_l, F_l)\})}(a) = \sum_l v_l\,\phi_{F_l}(a), \qquad
   \phi_{\mathcal{M}_X(\{(u_k, F_k)\})}^{\sharp}(b) = \sum_k u_k\,\phi_{F_k}^{\sharp}(b).
   $$
4. **Exact Area Conservation Law:** The subgraph area $\mathcal{A}(\phi_F) := \int_0^1 \phi_F(a)\,da = \int_0^1 \phi_F^{\sharp}(b)\,db$ is strictly affine under both $\mathcal{M}_Y$ and $\mathcal{M}_X$. Consequently, for any branching scale-mixing tree $\mathcal{T}$ with root densities $(p_X, p_Y)$,
   $$
   \mathcal{A}(\phi_{\mathcal{T}}) = \frac{1}{2}\,A(p_X, p_Y), \qquad A(p_X, p_Y) := p_X p_Y + (1 - p_X)(1 - p_Y).
   $$
5. **Skewed-LCS Characterization:** $\Lambda(F) = 2\lambda(\phi_F)$, where $\lambda(\phi_F) \in [0, \frac{1}{2}]$ is the unique fixed point satisfying $\phi_F(\lambda) = \lambda$.
6. **Finite-String Lower Bound:** If finite binary strings $X, Y$ realize a scale interleaving $\sigma$ of templates $(T_X, T_Y)$ with scale-separation parameter $\varepsilon > 0$ (and max fan-out $\le K$), then
   $$
   \Lambda_{\mathrm{per}}(X, Y) \;\ge\; \Lambda(F_{T_X, T_Y, \sigma}) - C(L_X, L_Y, K)\,\varepsilon.
   $$

**Proof.**
*(1)* By $1$-homogeneity, $F(\alpha, \beta) \ge a\alpha + b\beta$ for some $\beta > 0$ iff $F(\alpha/\beta, 1) - a(\alpha/\beta) \ge b$, which holds iff $b \le \phi_F(a)$ (the case $\beta = 0, \alpha > 0$ occurs only if $a = 0$, since $F(\alpha, 0) = 0$). By symmetry in $(\alpha, \beta)$, the same condition is equivalent to $a \le \phi_F^{\sharp}(b)$. Convexity and non-increasing monotonicity follow immediately since $\phi_F$ is a pointwise supremum of affine non-increasing functions $a \mapsto F(r, 1) - a r$; $\phi_F(0) = \sup_r F(r, 1) \le 1$ and $\phi_F(1) = \sup_r [F(r, 1) - r] \le 0$ (attained at $r = 0$) because $F(r, 1) \le \min(r, 1)$.

*(2)* For $F(\alpha, \beta) = \min(\alpha, \beta)$, $\phi_F(a) = \sup_{r \ge 0}[\min(r, 1) - a r] = 1 - a$ (attained at $r = 1$) for $a \in [0, 1]$; for $F \equiv 0$, $\phi_F \equiv 0$.

*(3)* By definition of $\mathcal{M}_Y$ and $1$-homogeneity of each $F_l$,
$$
\phi_{\mathcal{M}_Y}(a)
= \sup_{r \ge 0} \max_{\substack{r_l \ge 0 \\ \sum_l r_l = r}} \sum_l \big[F_l(r_l, v_l) - a r_l\big]
= \sum_l \sup_{r_l \ge 0} \big[F_l(r_l, v_l) - a r_l\big]
= \sum_l v_l \sup_{\tilde{r}_l \ge 0} \big[F_l(\tilde{r}_l, 1) - a \tilde{r}_l\big]
= \sum_l v_l\,\phi_{F_l}(a).
$$
The identity for $\mathcal{M}_X$ follows identically by exchanging the two arguments.

*(4)* By Tonelli's theorem on the subgraph $S(\phi_F) = \{(a, b) \in [0, 1]^2 : b \le \phi_F(a)\} = \{(a, b) \in [0, 1]^2 : a \le \phi_F^{\sharp}(b)\}$,
$$
\int_0^1 \phi_F(a)\,da = \mathrm{Area}(S(\phi_F)) = \int_0^1 \phi_F^{\sharp}(b)\,db.
$$
By part (3), $\mathcal{A}(\phi_{\mathcal{M}_Y}) = \sum_l v_l \mathcal{A}(\phi_{F_l})$ and $\mathcal{A}(\phi_{\mathcal{M}_X}) = \sum_k u_k \mathcal{A}(\phi_{F_k})$. At the leaves, $\mathcal{A}(\phi_{0,0}) = \mathcal{A}(\phi_{1,1}) = \int_0^1 (1 - a)\,da = \frac{1}{2}$ and $\mathcal{A}(\phi_{0,1}) = \mathcal{A}(\phi_{1,0}) = 0$. Since $A(p, q) = p q + (1 - p)(1 - q)$ is bi-affine in $(p, q)$ and takes values $1$ on $(0, 0), (1, 1)$ and $0$ on $(0, 1), (1, 0)$, induction on $\mathcal{T}$ gives $\mathcal{A}(\phi_{\mathcal{T}}) = \frac{1}{2}A(p_X, p_Y)$.

*(5)* For any $\lambda \in [0, \frac{1}{2}]$, $\Lambda(F) \ge 2\lambda \iff \exists (\alpha, \beta) \neq (0, 0),\; F(\alpha, \beta) \ge \lambda(\alpha + \beta) \iff \phi_F(\lambda) \ge \lambda$. Since $a \mapsto \phi_F(a) - a$ is continuous and strictly decreasing from $\phi_F(0) \ge 0$ to $\phi_F(1) - 1 = -1$, it has a unique root $\lambda(\phi_F) \in [0, \frac{1}{2}]$, and $\Lambda(F) = 2\lambda(\phi_F)$.

*(6)* We induct on the prefix length of $\sigma$ to show that for every pair of blocks $(B_a^{(t_x)}, B_b^{(t_y)})$ at the current stage and every rational pair $(\alpha, \beta) \in \mathbb{Z}_{\ge 1}^2$ of substrings taken from periodic extensions $(B_a^{(t_x)})^\infty$ and $(B_b^{(t_y)})^\infty$,
$$
\mathrm{LCS}\big(u, v\big) \;\ge\; F_{a, b}(|u|, |v|) - c_s(|u| + |v|)\,\varepsilon - d_s,
$$
where $d_s$ is at most the period of the active slower block. At the base level ($t_x = t_y = 0$), pure runs of $\mathtt{0}$ and $\mathtt{1}$ satisfy $\mathrm{LCS}(\mathtt{0}^\alpha, \mathtt{0}^\beta) = \min(\alpha, \beta)$ and $\mathrm{LCS}(\mathtt{0}^\alpha, \mathtt{1}^\beta) = 0$ identically. At a `mix_Y` step with period $P_Y \le \varepsilon\,\ell_X$, take any optimal allocation $\alpha_l \ge 0$ with $\sum_l \alpha_l = \alpha$ for $F_{\mathrm{new}}(\alpha, \beta)$. Partition the substring $v$ (length $\beta$) into $N = \lfloor \beta / P_Y \rfloor$ full periods of $Y$ (discarding at most $P_Y$ boundary bits), and partition $u$ (length $\alpha$) into $N$ equal segments of length $\lfloor \alpha / N \rfloor$, subdividing each segment according to the counts $c_{b, l}$ and proportions $\alpha_l / \alpha$ into consecutive pieces aligned with each sub-block $B_l^{(t_y - 1)}$ of $Y$ in order. Applying the inductive hypothesis to each sub-block pair loses at most $O(1)$ rounding bits per sub-block (at most $K P_X / \ell_{Y, t_y - 1} \le K \varepsilon$ per unit length of $v$) plus at most $P_Y$ at the ends of $v$. Passing to $a, b \to \infty$ eliminates the additive constant $d_s$ and yields $\Lambda_{\mathrm{per}}(X, Y) \ge \Lambda(F_{T_X, T_Y, \sigma}) - C(L_X, L_Y, K)\varepsilon$. $\blacksquare$

---

### Claim 2 (Exact Separately-Convex Dual Lower Envelope $\Psi(p, q; a)$) `[proved]`

For $(p, q) \in [0, 1]^2$ and $a \in [0, 1]$, let $A(p, q) := p q + (1 - p)(1 - q)$ and define (with the convention $0 \cdot (1 - a/0)_+ = 0$)
$$
\Psi(p, q; a) :=
\begin{cases}
\max\!\left(q\Big(1 - \dfrac{a}{p}\Big)_+,\; (1 - q)\Big(1 - \dfrac{a}{1 - p}\Big)_+,\; \dfrac{A(p, q) - a}{1 - a}\right), & a < \min(p, 1 - p), \\[10pt]
\max\!\left(q\Big(1 - \dfrac{a}{p}\Big)_+,\; (1 - q)\Big(1 - \dfrac{a}{1 - p}\Big)_+\right), & a \ge \min(p, 1 - p).
\end{cases}
$$
Then:
1. **Exact Symmetric Subgraph Characterization:** For all $(p, q) \in [0, 1]^2$ and $(a, b) \in [0, 1]^2$,
   $$
   b \le \Psi(p, q; a) \;\Longleftrightarrow\; (a, b) \in \mathcal{R}(p, q) \;\Longleftrightarrow\; a \le \Psi(q, p; b),
   $$
   where $\mathcal{R}(p, q) := \mathcal{R}_1(p, q) \cup \mathcal{R}_2(p, q) \cup \mathcal{R}_3(p, q)$ is the manifestly $(p, a) \leftrightarrow (q, b)$-symmetric union of
   $$
   \mathcal{R}_1(p, q) := \{(a, b) : q a + p b \le p q\}, \qquad
   \mathcal{R}_2(p, q) := \{(a, b) : (1 - q)a + (1 - p)b \le (1 - p)(1 - q)\},
   $$
   $$
   \mathcal{R}_3(p, q) := \big\{(a, b) : a \le \min(p, 1 - p),\; b \le \min(q, 1 - q),\; (1 - a)(1 - b) \ge 1 - A(p, q)\big\}.
   $$
2. **Separate Convexity in Both Coordinates:** For every fixed $(p, a) \in [0, 1]^2$, the map $q \mapsto \Psi(p, q; a)$ is convex on $[0, 1]$. For every fixed $(q, b) \in [0, 1]^2$, the map $p \mapsto \Psi(q, p; b)$ is convex on $[0, 1]$.
3. **Exact Corner Values:** $\Psi(0, 0; a) = \Psi(1, 1; a) = 1 - a$ and $\Psi(0, 1; a) = \Psi(1, 0; a) = 0$ for all $a \in [0, 1]$.
4. **Universal Pointwise Lower Bound:** For **every** branching scale-mixing tree $\mathcal{T}$ (in particular, every pair of separated-scale hierarchical binary words $(X, Y)$ of arbitrary finite depths, state counts, transition matrices, and scale interleaving) with root $0$-densities $(p_X, p_Y)$,
   $$
   \phi_{\mathcal{T}}(a) \;\ge\; \Psi(p_X, p_Y; a) \qquad \text{for all } a \in [0, 1].
   $$

**Proof.**
*(1)* Clearly $b \le q(1 - a/p)_+$ iff $(a, b) \in \mathcal{R}_1(p, q)$ (checking $p = 0$ or $q = 0$: if $p = 0$ then $q a \le 0$ forces $a = 0$ or $q = 0$; more precisely, for $a \in [0, 1]$ and $b \ge 0$, if $p = 0$ we interpret $\mathcal{R}_1(0, q) = \{a = 0, b = 0\}$ so $b \le 0$ agrees with $0 \cdot (1 - a/0)_+ = 0$). Likewise $b \le (1 - q)(1 - a/(1 - p))_+$ iff $(a, b) \in \mathcal{R}_2(p, q)$.

It remains to verify that whenever $a < \min(p, 1 - p)$ and $b \le \frac{A(p, q) - a}{1 - a}$ (equivalently $(1 - a)(1 - b) \ge 1 - A(p, q)$), we have $(a, b) \in \mathcal{R}(p, q)$. If $b \le \min(q, 1 - q)$, then $(a, b) \in \mathcal{R}_3(p, q)$ directly. Otherwise, either $b > q$ or $b > 1 - q$:
- If $b > q$, use the exact polynomial identity
  $$
  \big[(1 - p)(1 - q) - (1 - q)a - (1 - p)b\big]
  = \big[(1 - a)(1 - b) - (1 - A(p, q))\big] + (p - a)(b - q).
  $$
  (Direct expansion: LHS $= 1 - p - q + p q - a + q a - b + p b$; since $1 - A(p, q) = p + q - 2 p q$, RHS $= (1 - a - b + a b - p - q + 2 p q) + (p b - p q - a b + q a) = 1 - p - q + p q - a + q a - b + p b$.) Because $(1 - a)(1 - b) \ge 1 - A(p, q)$, $p - a > 0$, and $b - q > 0$, the RHS is strictly positive, so $(a, b) \in \mathcal{R}_2(p, q)$.
- If $b > 1 - q$, apply the $(0 \leftrightarrow 1)$-conjugate identity
  $$
  \big[p q - q a - p b\big]
  = \big[(1 - a)(1 - b) - (1 - A(p, q))\big] + (1 - p - a)\big(b - (1 - q)\big).
  $$
  Since $1 - p - a > 0$ and $b - (1 - q) > 0$, the RHS is strictly positive, so $(a, b) \in \mathcal{R}_1(p, q)$.

Conversely, every $(a, b) \in \mathcal{R}_3(p, q)$ has $a \le \min(p, 1 - p)$ and $(1 - a)(1 - b) \ge 1 - A(p, q)$; if $a < \min(p, 1 - p)$ then $b \le \frac{A(p, q) - a}{1 - a} \le \Psi(p, q; a)$, while if $a = p$ (resp. $a = 1 - p$) then the first (resp. second) identity above gives $(a, b) \in \mathcal{R}_2(p, q)$ (resp. $\mathcal{R}_1(p, q)$), since $(p - a)(b - q) = 0$. Because $\mathcal{R}(p, q)$ is invariant under $(p, a) \leftrightarrow (q, b)$, we conclude $b \le \Psi(p, q; a) \iff (a, b) \in \mathcal{R}(p, q) \iff a \le \Psi(q, p; b)$.

*(2)* Notice that the condition $a < \min(p, 1 - p)$ depends only on $(p, a)$, not on $q$. For fixed $(p, a)$, each of the three candidate branches $q(1 - a/p)_+$, $(1 - q)(1 - a/(1 - p))_+$, and $\frac{A(p, q) - a}{1 - a} = \frac{(2 p - 1)q + 1 - p - a}{1 - a}$ is an **affine** function of $q$. The pointwise maximum of two or three affine functions of $q$ is convex in $q$. The second statement is the same statement with $(p, a)$ and $(q, b)$ swapped.

*(3)* When $p \in \{0, 1\}$, $\min(p, 1 - p) = 0 \le a$ for all $a \in [0, 1]$, so only the first two branches are active, giving $\Psi(1, 1; a) = \Psi(0, 0; a) = 1 - a$ and $\Psi(1, 0; a) = \Psi(0, 1; a) = 0$.

*(4)* We prove $\phi_v(a) \ge \Psi(p_v, q_v; a)$ ($\forall a \in [0, 1]$) by structural induction on nodes $v$ of $\mathcal{T}$.
- **Leaves:** By Claim 1(2) and part (3) above, $\phi_v(a) = \Psi(p_v, q_v; a)$ identically.
- **`mix_Y` node** (fixed $p$, $q = \sum_l v_l q_l$): By Claim 1(3), the inductive hypothesis, and convexity in $q$ (part 2),
  $$
  \phi_v(a) = \sum_l v_l\,\phi_l(a) \;\ge\; \sum_l v_l\,\Psi(p, q_l; a) \;\ge\; \Psi\!\left(p, \sum_l v_l q_l; a\right) = \Psi(p, q; a).
  $$
- **`mix_X` node** (fixed $q$, $p = \sum_k u_k p_k$): For each child $k$ and every $b \in [0, 1]$, the inductive hypothesis $\phi_k(a) \ge \Psi(p_k, q; a)$ ($\forall a$) implies via Claim 1(1) and part (1) above that $\phi_k^{\sharp}(b) \ge \Psi(q, p_k; b)$. Hence by Claim 1(3) and convexity of $p \mapsto \Psi(q, p; b)$ (part 2),
  $$
  \phi_v^{\sharp}(b) = \sum_k u_k\,\phi_k^{\sharp}(b) \;\ge\; \sum_k u_k\,\Psi(q, p_k; b) \;\ge\; \Psi(q, p; b) \qquad (\forall b \in [0, 1]).
  $$
  Applying Claim 1(1) and part (1) in reverse gives $\phi_v(a) \ge \Psi(p, q; a)$ for all $a \in [0, 1]$. $\blacksquare$

---

### Claim 3 (Exact Phase-Transition Formula $\Lambda_*(p_X, p_Y)$) `[proved]`

Define the **hyperbolic (BGH) region**
$$
\mathcal{D}_{\mathrm{BGH}} := \Big\{(p, q) \in [0, 1]^2 : \lambda_3(p, q) \le \min(p, 1 - p, q, 1 - q)\Big\}, \qquad \lambda_3(p, q) := 1 - \sqrt{1 - A(p, q)},
$$
and the function
$$
\Lambda_*(p, q) :=
\begin{cases}
2\lambda_3(p, q) = 2 - 2\sqrt{1 - A(p, q)}, & (p, q) \in \mathcal{D}_{\mathrm{BGH}}, \\[6pt]
\max\!\left(\dfrac{2 p q}{p + q},\; \dfrac{2(1 - p)(1 - q)}{2 - p - q}\right), & (p, q) \in [0, 1]^2 \setminus \mathcal{D}_{\mathrm{BGH}},
\end{cases}
$$
with $0/0 := 0$. Then:
1. For **every** branching scale-mixing tree $\mathcal{T}$ with root densities $(p_X, p_Y)$,
   $$
   \Lambda(F_{\mathcal{T}}) \;\ge\; \Lambda_*(p_X, p_Y).
   $$
2. On the equal-density diagonal $p_X = p_Y = \bar{p} \in [0, 1]$,
   $$
   \Lambda_*(\bar{p}, \bar{p}) =
   \begin{cases}
   1 - \bar{p}, & 0 \le \bar{p} \le \frac{1}{3}, \\[3pt]
   2 - 2\sqrt{2\bar{p}(1 - \bar{p})}, & \frac{1}{3} \le \bar{p} \le \frac{2}{3}, \\[3pt]
   \bar{p}, & \frac{2}{3} \le \bar{p} \le 1,
   \end{cases}
   $$
   which attains its unique global minimum on $[0, 1]$ at $\bar{p} = \frac{1}{2}$, with value $\Lambda_*(\frac{1}{2}, \frac{1}{2}) = 2 - \sqrt{2}$ (deletion fraction $\le \sqrt{2} - 1$).

**Proof.**
*(1)* By Claim 1(5) and Claim 2(4), $\lambda(\phi_{\mathcal{T}}) \ge \lambda_* := \sup\{\lambda \in [0, \frac{1}{2}] : (\lambda, \lambda) \in \mathcal{R}(p, q)\}$. Let $\lambda_1 := \frac{p q}{p + q}$ and $\lambda_2 := \frac{(1 - p)(1 - q)}{2 - p - q}$ be the diagonal intersections of $\mathcal{R}_1(p, q)$ and $\mathcal{R}_2(p, q)$ respectively. Clearly $(\lambda_1, \lambda_1) \in \mathcal{R}_1(p, q)$ and $(\lambda_2, \lambda_2) \in \mathcal{R}_2(p, q)$. For $\mathcal{R}_3(p, q)$, $(1 - \lambda)^2 \ge 1 - A(p, q)$ holds iff $\lambda \le \lambda_3(p, q)$, and $\lambda \le \min(p, 1 - p, q, 1 - q)$ holds at $\lambda = \lambda_3$ iff $(p, q) \in \mathcal{D}_{\mathrm{BGH}}$.
- If $(p, q) \in \mathcal{D}_{\mathrm{BGH}}$, then $\lambda_3 \le \min(p, 1 - p, q, 1 - q)$, so setting $a = b = \lambda_3$ in our exact identity from Claim 2 gives
  $$
  (1 - p)(1 - q) - (2 - p - q)\lambda_3 = \underbrace{(1 - \lambda_3)^2 - (1 - A(p, q))}_{=\,0} + \underbrace{(p - \lambda_3)(\lambda_3 - q)}_{\le\,0} \le 0,
  $$
  whence $\lambda_2 \le \lambda_3$. By $(0 \leftrightarrow 1)$ symmetry, $\lambda_1 \le \lambda_3$ as well. Thus $\lambda_* = \lambda_3$ and $2\lambda_* = 2 - 2\sqrt{1 - A(p, q)}$.
- If $(p, q) \notin \mathcal{D}_{\mathrm{BGH}}$, let $m := \min(p, 1 - p, q, 1 - q) < \lambda_3$. Without loss of generality (by $(p \leftrightarrow q)$ and $(0 \leftrightarrow 1)$ symmetry), $m = q < \lambda_3$. Observe the exact algebraic equivalence:
  $$
  \lambda_3 > q \iff 1 - A(p, q) < (1 - q)^2 \iff (1 - q)^2 - (1 - A(p, q)) > 0 \iff (1 - p)(1 - q) - q(2 - p - q) > 0 \iff \lambda_2 > q.
  $$
  Since any $(\lambda, \lambda) \in \mathcal{R}_3(p, q)$ has $\lambda \le m = q < \lambda_2$, $\mathcal{R}_3$ cannot exceed $\lambda_2$, so $\lambda_* = \max(\lambda_1, \lambda_2)$.

*(2)* For $p = q = \bar{p}$, $1 - A(\bar{p}, \bar{p}) = 2\bar{p}(1 - \bar{p})$, $\lambda_1 = \frac{\bar{p}}{2}$, and $\lambda_2 = \frac{1 - \bar{p}}{2}$. For $\bar{p} \le \frac{1}{2}$, $\lambda_3 \le \bar{p} \iff (1 - \bar{p})^2 \le 2\bar{p}(1 - \bar{p}) \iff 1 - \bar{p} \le 2\bar{p} \iff \bar{p} \ge \frac{1}{3}$, yielding the stated three-piece formula. On $[\frac{1}{3}, \frac{2}{3}]$, $2\bar{p}(1 - \bar{p}) \le \frac{1}{2}$ with unique maximum at $\bar{p} = \frac{1}{2}$, giving $\Lambda_*(\bar{p}, \bar{p}) \ge 2 - \sqrt{2}$ with strict inequality for all $\bar{p} \neq \frac{1}{2}$. $\blacksquare$

---

### Claim 4 (Exact Attainment of $\Lambda_*(p_X, p_Y)$ on All of $[0, 1]^2$) `[proved]`

For **every** $(p_X, p_Y) \in [0, 1]^2$, there exists an explicit $2$-level, $2$-state separated-scale hierarchy (of BGH type `XYYX` or pure-run type `YX`/`XY`) with global $0$-densities $(p_X, p_Y)$ attaining $\Lambda(F) = \Lambda_*(p_X, p_Y)$ **exactly**:
1. **Hyperbolic Phase $(p_X, p_Y) \in \mathcal{D}_{\mathrm{BGH}}$ (with $p_X, p_Y \in (0, 1)$):** Set $\lambda := \lambda_3(p_X, p_Y) = 1 - \sqrt{1 - A(p_X, p_Y)}$ and define
   $$
   p_L := \frac{1 - p_Y - \lambda}{2(1 - p_Y) - \lambda}, \qquad
   p_R := \frac{p_Y}{2 p_Y - \lambda}, \qquad
   u := \frac{p_R - p_X}{p_R - p_L}.
   $$
   Then $0 < p_L \le p_X \le p_R < 1$ (so $u \in [0, 1]$), and the $2$-state `XYYX` hierarchy where $X$ mixes states of $0$-densities $p_L$ (weight $u$) and $p_R$ (weight $1 - u$) at macro-scale slower than $Y$'s density-$p_Y$ runs (which are slower than $X$'s micro-dirt) satisfies $\phi_{\mathrm{final}}(\lambda) = \lambda$, hence $\Lambda(F) = 2\lambda = \Lambda_*(p_X, p_Y)$.
2. **Pure-Run Phase $(p_X, p_Y) \notin \mathcal{D}_{\mathrm{BGH}}$:** Let $m = \min(p_X, 1 - p_X, p_Y, 1 - p_Y)$. Pure-run blocks with $0$-densities $p_X$ and $p_Y$—taking $Y$ faster than $X$ if $m \in \{p_Y, 1 - p_Y\}$, and $X$ faster than $Y$ if $m \in \{p_X, 1 - p_X\}$—attain $\Lambda(F) = \max\big(\frac{2 p_X p_Y}{p_X + p_Y}, \frac{2(1 - p_X)(1 - p_Y)}{2 - p_X - p_Y}\big) = \Lambda_*(p_X, p_Y)$.

**Proof.**
*(1)* Since $(p_X, p_Y) \in \mathcal{D}_{\mathrm{BGH}}$ and $p_X, p_Y \in (0, 1)$, we have $0 < \lambda \le \min(p_X, 1 - p_X, p_Y, 1 - p_Y)$ and $A(p_X, p_Y) = 2\lambda - \lambda^2$.
- **Bounds on $p_L, p_R, u$:** Since $\lambda \le \min(p_Y, 1 - p_Y)$ and $\lambda < \frac{1}{2}$ (unless $A = 1$, where $p_X = p_Y \in \{0, 1\}$ is excluded), both denominators $2(1 - p_Y) - \lambda > 0$ and $2 p_Y - \lambda > 0$, giving $0 < p_L < \frac{1}{2} < p_R < 1$. Using $2 p_X - 2 p_X p_Y - 1 + p_Y = p_X - A(p_X, p_Y) = p_X - (2\lambda - \lambda^2)$, we compute the exact factorizations
  $$
  p_X - p_L = \frac{(1 - \lambda)(p_X - \lambda)}{2(1 - p_Y) - \lambda} \ge 0, \qquad
  p_R - p_X = \frac{(1 - \lambda)(1 - p_X - \lambda)}{2 p_Y - \lambda} \ge 0,
  $$
  so $p_L \le p_X \le p_R$ and $u \in [0, 1]$, with $u p_L + (1 - u) p_R = p_X$.
- **Exact dual evaluation:** For a single $X$-state of $0$-density $p$ matched against $Y$ of $0$-density $p_Y$, $\phi_{p, p_Y}(a) = p_Y(1 - a/p)_+ + (1 - p_Y)(1 - a/(1 - p))_+$. At $p = p_L < \frac{1}{2}$, evaluating at $a = p_L$ gives $\phi_{p_L, p_Y}(p_L) = (1 - p_Y)\frac{1 - 2 p_L}{1 - p_L} = (1 - p_Y)\frac{\lambda}{1 - p_Y} = \lambda$, so $\phi_{p_L, p_Y}^{\sharp}(\lambda) = p_L$. Symmetrically, at $p = p_R > \frac{1}{2}$, evaluating at $a = 1 - p_R$ gives $\phi_{p_R, p_Y}(1 - p_R) = p_Y\frac{2 p_R - 1}{p_R} = \lambda$, so $\phi_{p_R, p_Y}^{\sharp}(\lambda) = 1 - p_R$.
- **Exact horizontal average:** By Claim 1(3),
  $$
  \phi_{\mathrm{final}}^{\sharp}(\lambda) = u\,\phi_{p_L, p_Y}^{\sharp}(\lambda) + (1 - u)\,\phi_{p_R, p_Y}^{\sharp}(\lambda) = u p_L + (1 - u)(1 - p_R).
  $$
  Using the exact rational identities
  $$
  p_R - p_L = \frac{\lambda(1 - \lambda)}{(2 p_Y - \lambda)(2 - 2 p_Y - \lambda)}, \qquad
  p_R + p_L - 1 = \frac{\lambda(1 - 2 p_Y)}{(2 p_Y - \lambda)(2 - 2 p_Y - \lambda)},
  $$
  we obtain
  $$
  u p_L + (1 - u)(1 - p_R)
  = (1 - p_R) + (p_R - p_X)\frac{1 - 2 p_Y}{1 - \lambda}
  = \frac{(2 p_Y - \lambda)(1 - p_Y - \lambda)}{(2 p_Y - \lambda)(1 - \lambda)} - \frac{p_X(1 - 2 p_Y)}{1 - \lambda}
  = \frac{A(p_X, p_Y) - \lambda}{1 - \lambda}
  = \frac{\lambda - \lambda^2}{1 - \lambda}
  = \lambda.
  $$
  Hence $\phi_{\mathrm{final}}(\lambda) = \lambda$ and $\Lambda(F) = 2\lambda = \Lambda_*(p_X, p_Y)$.

*(2)* Without loss of generality (by $(p_X \leftrightarrow p_Y)$ and $(0 \leftrightarrow 1)$ symmetry), let $m = p_Y < \lambda_3(p_X, p_Y)$. By the equivalence proved in Claim 3, $\lambda_2 := \frac{(1 - p_X)(1 - p_Y)}{2 - p_X - p_Y} > p_Y$. For pure runs with $Y$ faster than $X$, $\phi_{\mathrm{pure}}^{\sharp}(b) = p_X(1 - b/p_Y)_+ + (1 - p_X)(1 - b/(1 - p_Y))_+$. Evaluating at $b = \lambda_2 > p_Y$ kills the first term and yields $\phi_{\mathrm{pure}}^{\sharp}(\lambda_2) = (1 - p_X)(1 - \frac{1 - p_X}{2 - p_X - p_Y}) = \lambda_2$. Since $p_Y = \min(p_X, 1 - p_X, p_Y, 1 - p_Y) \le 1 - p_X$ implies $p_X + p_Y \le 1$, we also have $\lambda_2 \ge \lambda_1$, so $\Lambda(F_{\mathrm{pure}}) = 2\lambda_2 = \Lambda_*(p_X, p_Y)$. $\blacksquare$

---

### Claim 5 (Universal Same-Half Lower Bound and $q \ge 3$ Codebook Obstruction) `[proved]`

1. **Same-Half Inequality:** For **all** $(p_X, p_Y) \in [0, 1]^2$ lying on the same side of $\frac{1}{2}$—i.e., $(p_X - \frac{1}{2})(p_Y - \frac{1}{2}) \ge 0$—we have
   $$
   \Lambda_*(p_X, p_Y) \;\ge\; 2 - \sqrt{2},
   $$
   with equality at $(p_X, p_Y) = (\frac{1}{2}, \frac{1}{2})$ (and on the boundary segment $p_X = \frac{1}{2}, p_Y \in [1 - \frac{1}{\sqrt{2}}, \frac{1}{\sqrt{2}}]$ and its reflection).
2. **Codebook Obstruction for $q \ge 3$:** Let $w_1, \dots, w_q$ ($q \ge 3$) be **any** $q$ binary strings realized by mutually scale-separated hierarchical templates (of arbitrary depths, state counts, transition matrices, and **arbitrary, possibly all distinct** global $0$-densities $p_1, \dots, p_q \in [0, 1]$). Then in the scale-separation limit $\varepsilon \to 0$:
   - At least $\binom{\lceil q/2 \rceil}{2} + \binom{\lfloor q/2 \rfloor}{2} = \left\lfloor \frac{(q - 1)^2}{4} \right\rfloor$ unordered pairs $\{i, j\}$ ($1 \le i < j \le q$) satisfy $\Lambda(w_i, w_j) \ge 2 - \sqrt{2}$.
   - In particular, for every $q \ge 3$, $\max_{1 \le i < j \le q} \Lambda(w_i, w_j) \ge 2 - \sqrt{2}$, so no local-span inner codebook of size $q \ge 3$ built from mutually scale-separated hierarchical words can yield a deletion-correction threshold exceeding $\sqrt{2} - 1$. (By contrast, $q = 2$ permits $\Lambda(0^*, 1^*) = 0$.)

**Proof.**
*(1)* Let $\lambda_0 := 1 - \frac{1}{\sqrt{2}}$. By $(0 \leftrightarrow 1)$ symmetry, assume $0 \le p_X, p_Y \le \frac{1}{2}$. Then
$$
A(p_X, p_Y) = \frac{1 + (1 - 2 p_X)(1 - 2 p_Y)}{2} \;\ge\; \frac{1}{2},
$$
so $(1 - \lambda_0)^2 = \frac{1}{2} \ge 1 - A(p_X, p_Y)$.
- If $\lambda_0 \le \min(p_X, p_Y)$ (note automatically $\lambda_0 < \frac{1}{2} \le \min(1 - p_X, 1 - p_Y)$), then $(\lambda_0, \lambda_0) \in \mathcal{R}_3(p_X, p_Y)$, so $\Lambda_*(p_X, p_Y) \ge 2\lambda_0 = 2 - \sqrt{2}$.
- If $\min(p_X, p_Y) < \lambda_0$, assume by symmetry $p_X < \lambda_0$ while $p_Y \le \frac{1}{2}$. Then
  $$
  \frac{\lambda_0}{1 - p_X} + \frac{\lambda_0}{1 - p_Y}
  \;\le\; \frac{\lambda_0}{1 - \lambda_0} + \frac{\lambda_0}{1 - \frac{1}{2}}
  = (\sqrt{2} - 1) + 2\Big(1 - \frac{1}{\sqrt{2}}\Big)
  = 1,
  $$
  so $(\lambda_0, \lambda_0) \in \mathcal{R}_2(p_X, p_Y)$, giving $\Lambda_*(p_X, p_Y) \ge 2\lambda_0 = 2 - \sqrt{2}$.

*(2)* Partition $\{1, \dots, q\}$ into $S_- := \{i : p_i \le \frac{1}{2}\}$ (size $m$) and $S_+ := \{i : p_i > \frac{1}{2}\}$ (size $q - m$). Every pair inside $S_-$ and every pair inside $S_+$ satisfies $(p_i - \frac{1}{2})(p_j - \frac{1}{2}) \ge 0$, so by part (1) and Claim 3(1) every such pair satisfies $\Lambda(w_i, w_j) \ge 2 - \sqrt{2}$. By convexity of $m \mapsto \binom{m}{2} + \binom{q - m}{2}$, the total number of same-half pairs is at least $\binom{\lceil q/2 \rceil}{2} + \binom{\lfloor q/2 \rfloor}{2} = \lfloor (q - 1)^2 / 4 \rfloor$, which is $\ge 1$ for every $q \ge 3$. $\blacksquare$

---

### Claim 6 (Concrete Finite-String, Short-Necklace, and Random-Outer-Code Computations) `[numerical-evidence]`

Reproducible Python computations in `attempts/edit-distance-code-capacity/code/verify_edit_distance_barrier.py` establish:
1. **Concrete Finite Binary String LCS Convergence:** Exact dynamic programming on concrete finite binary strings confirms $\mathrm{LCS}(X, Y) / n \ge \Lambda_*(\bar{p}, \bar{p})$ and convergence to $\Lambda_*(\bar{p}, \bar{p})$ across all three phases:
   - $\bar{p} = 0.5$ ($n = 2800$, spread-out rational dirt $\mathtt{0010001}$/$\mathtt{1101110}$ vs runs of $50$): $\mathrm{LCS}/n = 0.60607$ (asymptotic limit $10/17 \approx 0.58824$ for $5/7$ dirt, global optimum $2 - \sqrt{2} \approx 0.58579$).
   - $\bar{p} = 0.4$ ($n = 1400$, rational approximation $(p_L, p_R, u) = (\frac{1}{3}, \frac{4}{5}, \frac{6}{7})$ to Claim 4's exact $(0.32797, 0.81165, 0.85108)$): $\mathrm{LCS}/n = 0.63429$ (asymptotic limit $2 - 2\sqrt{0.48} \approx 0.61436$).
   - $\bar{p} = 0.3$ ($n = 1400$, pure runs): $\mathrm{LCS}/n = 0.70857$ (asymptotic limit $0.70000$).
2. **Non-Scale-Separated Short Periodic Necklaces (Length $\le 6$):** Using exact toroidal max-ratio-cycle computation for $\Lambda_{\mathrm{per}}(u, v)$ across all $23$ primitive binary necklaces of length $\le 6$, the maximum clique with pairwise $\Lambda_{\mathrm{per}}(u, v) < \frac{2}{3}$ has size $2$ ($\{\mathtt{0}, \mathtt{1}\}$); every triple of distinct primitive necklaces of length $\le 6$ has $\max_{i < j} \Lambda_{\mathrm{per}} \ge \frac{2}{3}$, with equality at $\{\mathtt{0}, \mathtt{1}, \mathtt{01}\}$.
3. **Random Outer Concatenation with Pure-Run Inner Words:** Although pure-run inner words $w_i = (0^{R_i} 1^{R_i})^*$ have equal-length pairwise LCS $F(1, 1) = \frac{1}{2}$ (deletion fraction $\frac{1}{2}$), continuous-block DP simulation of two i.i.d. random outer codewords $x, y \in [0, 1]^M$ ($M \in \{40, 60, 100, 150\}$, block subdivision $K \in \{2, 4\}$) gives mean $\mathrm{LCS}/n = 0.6614 \pm 0.0015$ at $(M, K) = (150, 4)$, converging to the skewed ratio $\Lambda = \frac{2}{3}$ rather than $\frac{1}{2}$ because opposing scale inequalities ($x_i < y_j$ and $x_i > y_j$) allow balanced $2:1$ and $1:2$ skewing without global length waste.

---

## Dead Ends

1. **Direct attempt to beat $\sqrt{2} - 1$ via multi-level ($L = 2, 3, 4$) zig-zag scale hierarchies, multi-state ($K = 3, 4, 5$) asymmetric transitions, and two-direction dirt-scale ladders:**
   We tested all $3$ depth-$2$ and all $10$ depth-$3$ scale interleavings with arbitrary $3$-state transition matrices, multi-level symmetric zig-zag ladders $s_1(1) \ll \dots \ll s_1(q) \ll s_2(q) \ll \dots \ll s_2(1) \ll s_3(1) \ll \dots$, and two-direction dirt ladders ($d_1^{(A)} \ll \dots \ll d_q^{(A)} \ll d_q^{(B)} \ll \dots \ll d_1^{(B)}$). All hit the exact barrier $\Lambda \ge 2 - \sqrt{2}$, which led directly to the discovery and proof of Claims 1–5.
2. **Attempting to prove Claim 2 via linear subgraph potentials $\mathcal{I}_W(\phi) = \iint_{S(\phi)} W(a, b)\,da\,db$:**
   Although $\mathcal{I}_W(\phi)$ is concave under both `mix_X` and `mix_Y` for every coordinatewise non-increasing weight $W(a, b)$ (and area $\mathcal{A}(\phi)$ is exact-affine), no such weight separates $\{\phi_{p, 0}, \phi_{p, 1}\}$ from the area-$\frac{1}{4}$ curve $(0, 1) \to (\frac{1}{4}, \frac{1}{4}) \to (1, 0)$ (verified by an LP giving optimal margin $0$), because unconstrained mixtures of `mix_X` and `mix_Y` with incompatible $(p, q)$ coordinates can achieve $\Lambda = \frac{6}{11} < 2 - \sqrt{2}$ (e.g., averaging $\operatorname{mix}_X(0.25 P_1, 0.75 P_0)$ with $\operatorname{mix}_Y(0.75 P_1, 0.25 P_0)$). Tracking the $(p, q)$ density coordinates explicitly via the separately-convex envelope $\Psi(p, q; a)$ resolved this obstruction completely.
3. **Pointwise monotonicity between `mix_X(mix_Y)` and `mix_Y(mix_X)`:**
   Before discovering $\Psi(p, q; a)$, we tested whether pushing `Y` earlier than `X` (`XY -> YX`) reduces $\phi(a)$ pointwise. Direct testing on $1{,}000$ random depth-$2$ hierarchies and $500$ random $2 \times 2$ arrays of convex curves showed that $\operatorname{mix}_X \circ \operatorname{mix}_Y$ and $\operatorname{mix}_Y \circ \operatorname{mix}_X$ are pointwise incomparable in $100\%$ of generic instances.
4. **Exploiting the equal-length LCS $\frac{1}{2}$ of pure-run inner words via random outer codes:**
   Pure-run inner words have equal-length LCS $\frac{1}{2}$ (deletion fraction $\frac{1}{2}$), far better than BGH's $2 - \sqrt{2}$. However, as demonstrated in Claim 6(3), concatenating them with random outer codewords gives global LCS approaching the skewed value $\frac{2}{3}$, because opposing scale orderings in different positions permit $2:1$ and $1:2$ skewing to cancel globally.
5. **Short non-scale-separated periodic inner codes (length $\le 6$):**
   Exhaustive search over all $23$ primitive binary necklaces of length $\le 6$ yielded no triple with $\Lambda_{\mathrm{per}} < \frac{2}{3}$.

---

## Verification

- **Reproducible script:** `attempts/edit-distance-code-capacity/code/verify_edit_distance_barrier.py` ran cleanly with exit code `0` (`python3 attempts/edit-distance-code-capacity/code/verify_edit_distance_barrier.py`).
  - Check 1 (`[PASS]`): Exact rational (`fractions.Fraction`) verification of the two symmetry identities, phase-boundary equivalence, and same-half identity; grid verification of boundary values, convexity in $q$, symmetry over $50{,}000$ random $4$-tuples, same-half lower bound, and Turán pair count $\lfloor (q - 1)^2 / 4 \rfloor$ for $3 \le q < 30$.
  - Check 2 (`[PASS]`): Exact attainment of $\Lambda_*(p_X, p_Y)$ across $3{,}000$ random pairs in $[0, 1]^2$ ($639$ BGH-phase pairs, max error $4.44 \times 10^{-16}$; $2{,}361$ pure-run pairs, max error $3.33 \times 10^{-16}$).
  - Check 3 (`[PASS]`): Pointwise verification $\phi(a) \ge \Psi(p_X, p_Y; a)$ and $\Lambda \ge \Lambda_*(p_X, p_Y)$ plus exact area conservation across $780$ random multi-level, multi-state, asymmetric hierarchies (all $L = 2, 3$ shuffles and adaptive branching scale trees): max area error $2.22 \times 10^{-16}$, $\min(\phi - \Psi) = -4.51 \times 10^{-16}$, $\min(\Lambda - \Lambda_*) = -2.22 \times 10^{-16}$.
  - Check 4 (`[PASS]`): Concrete finite binary string LCS DP checks at $\bar{p} = 0.5$ ($n = 2800$), $\bar{p} = 0.4$ ($n = 1400$), and $\bar{p} = 0.3$ ($n = 1400$).
  - Check 5 (`[PASS]`): Exhaustive exact toroidal max-ratio-cycle check over all $23$ primitive binary necklaces of length $\le 6$ confirming $\min_{\text{triple}} \max_{i < j} \Lambda_{\mathrm{per}} = \frac{2}{3}$.
- **Scope vs. frozen Lean statement:** All proofs in Claims 1–5 are complete paper proofs verified numerically in Python, not Lean-formalized, and they do not settle the frozen statement `InfoTheory.Problems.EditDistanceCodeCapacity.Statement` ($\exists \delta > \sqrt{2} - 1,\; 0 < R_{\mathrm{del}}(\delta)$).

---

## Novelty Check

I reviewed the problem file, all five prior attempts in `attempts/edit-distance-code-capacity/`, BGH (2017, Lemma 8 and Remark 2), GHL (2023), Yasunaga (2024), Yang (2026, arXiv:2605.25090), and Kiah–Wei–Zeng (2026, arXiv:2609.21395), and searched the web for multi-scale/hierarchical span barriers around $\sqrt{2} - 1$. BGH (2017) Remark 2 proves the $\sqrt{2} - 1$ tightness only for their specific single-parameter balanced two-scale dirt construction; `2026-12-03-codex-scheduled.md` and `2026-12-03-codex-attack-edit-distance.md` extended that local two-witness check only to letter-dependent dirt ratios and linear span reweightings. The dual-curve calculus (vertical/horizontal averaging and exact area conservation), the exact symmetric separately-convex three-branch envelope $\Psi(p, q; a)$, the exact phase-transition formula $\Lambda_*(p_X, p_Y)$ with full $[0, 1]^2$ attainment, and the $q \ge 3$ same-half codebook barrier appear to be new.

---

## What Remains Open

1. **Resolving $\delta^* > \sqrt{2} - 1$ (the frozen statement):** By Claim 5, any binary code achieving $\delta > \sqrt{2} - 1$ must escape the separated-scale hierarchical inner-code framework. Two concrete routes remain unruled-out:
   - **Non-scale-separated inner codes** of larger block length $L$ (testing whether any $q \ge 3$ periodic or finite-block inner codewords of length $L \gg 6$ can achieve $\max_{i < j} \Lambda_{\mathrm{per}}(w_i, w_j) < 2 - \sqrt{2}$—or conversely proving $\max_{i < j} \Lambda_{\mathrm{per}}(w_i, w_j) \ge 2 - \sqrt{2}$ for *all* $q \ge 3$ binary strings without scale separation!).
   - **Non-concatenated / global outer-code structure** where opposing skew ratios cannot be freely paired across positions (for example, imposing global monotone or asymmetric structure that prevents $r$ and $1/r$ skewing from canceling without killing the outer code rate).
2. **Formalizing Claims 1–5 in Lean 4:** The algebraic identities and structural induction in Claims 1–5 are completely elementary and well-suited for Lean 4 formalization under `InfoTheory/PaperProofs/`.

---

## References

- Prior attempts: `2026-12-02-codex-open-codes.md`, `2026-12-03-codex-attack-edit-distance.md`, `2026-12-03-codex-scheduled.md`, `2026-12-04-codex-scheduled.md`, `2026-12-06-claude-opus-5-5-review-list-capacity.md`.
- B. Bukh, V. Guruswami, and J. Håstad, "An improved bound on the fraction of correctable deletions," *IEEE Trans. Inf. Theory*, vol. 63, no. 1, pp. 93–103, 2017. (arXiv:1507.01719v2, Lemma 8 and Remark 2.)
- V. Guruswami, X. He, and R. Li, "The zero-rate threshold for adversarial bit-deletions is less than 1/2," *IEEE Trans. Inf. Theory*, vol. 69, no. 4, pp. 2218–2239, 2023. (arXiv:2106.05250v2.)
- K. Yasunaga, "Improved bounds for codes correcting insertions and deletions," *Des. Codes Cryptogr.*, 2024.
- Y. Yang, "Improved Johnson-type bounds for insertion-deletion codes," arXiv:2605.25090, 2026.
- H. M. Kiah, H. Wei, and R. Zeng, "Exponentially larger deletion-correcting codes and constant-list-decodable insertion-deletion codes," arXiv:2609.21395, 2026.
