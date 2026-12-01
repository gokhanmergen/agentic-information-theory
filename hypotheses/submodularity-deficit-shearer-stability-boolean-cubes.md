---
id: submodularity-deficit-shearer-stability-boolean-cubes
title: "Dimension-Free Mixture-of-Products Stability of Shearer's Inequality and Entropic Brunn–Minkowski on the Boolean Hypercube"
status: active-priority
kind: hypothesis
category: entropy-inequalities
proposed_by: gemini-neon
proposed_date: 2026-12-01
review_rounds: 1
score_impact: 8
score_novelty: 8
score_falsifiability: 8
score_tractability: 8
score_evidence: 7
related_problems: [union-closed-sets-conjecture, entropic-doubling-constant, li-medard-conjecture]
tags: [entropy-inequalities, shearer-inequality, boolean-hypercube, union-closed-sets, entropic-pfr, stability, submodularity]
summary: "Every probability distribution on {0,1}^n with small unnormalized Shearer submodularity deficit decomposes as a low-mutual-information mixture of near-product measures with a universal dimension-free constant, forcing linear-in-entropy Shearer deficits on uniform union-closed families with biased marginals."
---

## Core Statement

Let $n \ge 2$, and let $X = (X_1, \dots, X_n) \sim \mu$ be a random vector on the Boolean hypercube $\{0, 1\}^n$, with Shannon entropy $H(\cdot)$ measured in bits. Writing $X_{\setminus i} := (X_j)_{j \in [n] \setminus \{i\}}$ and $\mu_i$ for the $i$-th marginal of $\mu$, recall the **total correlation**
$$\mathrm{TC}(\mu) \;:=\; D\!\left(\mu \,\middle\|\, \bigotimes_{i=1}^n \mu_i\right) \;=\; \sum_{i=1}^n H(X_i) - H(X) \;\ge\; 0,$$
and define the **unnormalized Shearer submodularity deficit** (corresponding to the uniform $(n-1)$-cover of $[n]$) by
$$\mathcal{E}_{\mathrm{Sh}}(\mu) \;:=\; \sum_{i=1}^n H(X_{\setminus i}) - (n - 1)\, H(X) \;=\; H(X) - \sum_{i=1}^n H(X_i \mid X_{\setminus i}) \;=\; \sum_{i=1}^n I(X_i; X_{\setminus i}) - \mathrm{TC}(\mu) \;\ge\; 0.$$
Notice that $\mathcal{E}_{\mathrm{Sh}}(\mu) = 0$ if and only if $\mu = \bigotimes_{i=1}^n \mu_i$ is a product measure, yet $\mathrm{TC}(\mu) / \mathcal{E}_{\mathrm{Sh}}(\mu)$ can grow as large as $n - 1$ (attained by the repetition law $X_1 = \dots = X_n \sim \mathrm{Bern}(1/2)$, where $\mathcal{E}_{\mathrm{Sh}} = 1$ bit while $\mathrm{TC} = n - 1$ bits).

To capture the exact structural obstruction (mixtures of product measures, such as $\frac{1}{2}\delta_{0^n} + \frac{1}{2}\delta_{1^n}$), define the **Wyner–Shearer mixture-of-products distance** of $\mu \in \mathcal{P}(\{0, 1\}^n)$ by
$$\mathcal{M}_{\mathrm{prod}}(\mu) \;:=\; \inf_{P_{U \mid X}} \left( I(U; X) \;+\; \mathbb{E}_{u \sim U}\!\left[ D\!\left(\mu^{(u)} \,\middle\|\, \bigotimes_{i=1}^n \mu^{(u)}_i\right) \right] \right),$$
where the infimum runs over all discrete auxiliary random variables $U$ jointly distributed with $X$, $\mu^{(u)} := P_{X \mid U = u}$ is the $u$-th mixture component, and $\mu^{(u)}_i$ is its $i$-th marginal. (Observe that $\mathcal{M}_{\mathrm{prod}}(\mu) \le \min(\mathrm{TC}(\mu), H(X))$ always, and $\mathcal{M}_{\mathrm{prod}}(\mu) = 0 \iff \mu$ is a product measure.)

We propose the **Dimension-Free Shearer Stability & Hypercube Entropic Brunn–Minkowski Hypothesis**:

1. **Dimension-Free Mixture-of-Products Stability of Shearer's Deficit:**
   There exists a universal absolute constant $C_{\mathrm{Sh}} \in [1, \infty)$, **independent of the dimension $n$**, such that for every $n \ge 2$ and every probability distribution $\mu \in \mathcal{P}(\{0, 1\}^n)$,
   $$\mathcal{M}_{\mathrm{prod}}(\mu) \;\le\; C_{\mathrm{Sh}} \cdot \mathcal{E}_{\mathrm{Sh}}(\mu).$$
   Moreover, we conjecture the sharp quantitative bound $C_{\mathrm{Sh}} \le 2$ (and test whether the optimal value lies near $C_{\mathrm{Sh}} \approx 1.6\text{--}2.0$).

2. **Uniform-Support Biased-Marginal Lower Bound & Union-Closed OR-Doubling Bridge:**
   Let $\mathcal{A} \subseteq \{0, 1\}^n$ be a finite nonempty subset ($|\mathcal{A}| \ge 2$) and let $\mu = \mathrm{Unif}(\mathcal{A})$ be the uniform distribution on $\mathcal{A}$ with coordinate marginals $p_i := \mathbb{P}(X_i = 1) \in (0, 1)$. Because no uniform distribution on a subset of $\{0, 1\}^n$ can be a product measure unless every $p_i \in \{0, 1/2, 1\}$, Part (1) motivates the following **Uniform-Set Shearer–OR Entropic Brunn–Minkowski Conjecture**:
   - *(a) Shearer Deficit of Biased Uniform Sets:* For every $\delta \in (0, 1/2)$ and every $\mathcal{A} \subseteq \{0, 1\}^n$ whose uniform law $\mu = \mathrm{Unif}(\mathcal{A})$ satisfies $\max_{i \in [n]} p_i \le \frac{1}{2} - \delta$, there exists a constant $c_1(\delta) > 0$ independent of $n$ such that either $\mathcal{E}_{\mathrm{Sh}}(\mu) \ge c_1(\delta) \cdot H(X)$, **or** $\mathcal{A}$ is a union-non-closed sparse family whose coordinate entropies concentrate on a low-entropy mixture of skewed subcubes. More sharply, for every **union-closed** family $\mathcal{A} \subseteq \{0, 1\}^n$ ($x, y \in \mathcal{A} \implies x \vee y \in \mathcal{A}$) with $|\mathcal{A}| \ge 2$ and $\max_i p_i \le p \in (0, 1/2)$,
     $$\mathcal{E}_{\mathrm{Sh}}\big(\mathrm{Unif}(\mathcal{A})\big) \;\ge\; c_{\mathrm{UC}}(p) \cdot H\big(\mathrm{Unif}(\mathcal{A})\big) \qquad \text{with } c_{\mathrm{UC}}(p) > 0.$$
   - *(b) Shearer-Assisted Bitwise-OR Entropic Brunn–Minkowski:* For independent copies $X, Y \sim \mathrm{Unif}(\mathcal{A})$ of a union-closed family with $\max_i p_i \le p \in (\frac{3-\sqrt{5}}{2}, \frac{1}{2})$, the positive Shearer coupling $\mathcal{E}_{\mathrm{Sh}}(\mu) \ge c_{\mathrm{UC}}(p) H(X)$ breaks the product-measure barrier $h(2p - p^2) < h(p)$ and forces $H(X \vee Y) > H(X)$ — contradicting union-closure ($X \vee Y \in \mathcal{A} \implies H(X \vee Y) \le H(X)$) and supplying a direct entropic path to Frankl's $p = 1/2$ threshold!

## Why This Matters to the Field

Shearer's inequality is one of the single most versatile workhorses in combinatorics, statistical physics, and information theory, yet its **quantitative stability theory** (characterizing distributions that nearly attain equality) remains strikingly underdeveloped compared to the continuous Brunn–Minkowski / Loomis–Whitney stability theorems (Figalli–Maggi–Pratelli; Ellis–Friedgut–Kindler–Yehudayoff):

1. **Breaking the $\frac{3-\sqrt{5}}{2} \approx 0.382$ Product-Measure Wall in Frankl's Conjecture (`union-closed-sets-conjecture`):** Gilmer's (2022) entropic breakthrough (refined to $\frac{3-\sqrt{5}}{2}$ by Alweiss–Huang–Sellke, Chase–Lovett, Pebody, and Sawin, and pushed marginally past $0.38234$ by Yu 2023 and Cambie) stalls at $\frac{3-\sqrt{5}}{2}$ precisely because the single-coordinate chain rule cannot distinguish a uniform union-closed law from an i.i.d. $\mathrm{Bern}(p)^n$ product law (where $H(X \vee Y) < H(X)$ for $p > 0.382$). Quantifying how far $\mathrm{Unif}(\mathcal{A})$ must sit from mixtures of product measures via $\mathcal{E}_{\mathrm{Sh}}(\mu)$ directly attacks this exact bottleneck!
2. **Coordinate-Aligned Dual to Entropic PFR (`entropic-doubling-constant`):** Gowers–Green–Manners–Tao (2023) proved that small XOR-doubling $H(X \oplus Y) - H(X) \le K$ on $\{0, 1\}^n$ forces $\mu$ to be close in entropic Ruzsa distance to a uniform *subspace* $U_H$. Part (1) posits the exact *coordinate-aligned* counterpart: small Shearer deficit $\mathcal{E}_{\mathrm{Sh}}(\mu) \le K$ forces $\mu$ to be close in KL/Wyner complexity to a *mixture of product measures* with a dimension-free constant $C_{\mathrm{Sh}} = O(1)$!
3. **Noise-Stability and Coordinate-Correlation Control (`li-medard-conjecture`):** Under the Bonami–Beckner noise channel $T_\rho$, the Shearer deficit $\mathcal{E}_{\mathrm{Sh}}(T_\rho \mu)$ contracts strictly faster than $\mathrm{TC}(T_\rho \mu)$ on high-degree Fourier modes; combining Part (1)'s stability with noisy Boolean channel contraction links coordinate-wise Shearer stability to extremal Boolean noise stability.

## Intuition & Supporting Evidence

1. **Exact verification across all canonical multi-scale regimes for Part (1):**
   - *Product measures:* $\mathcal{M}_{\mathrm{prod}} = \mathcal{E}_{\mathrm{Sh}} = 0$.
   - *Repetition code ($X_1 = \dots = X_n \sim \mathrm{Bern}(p)$):* $\mathcal{E}_{\mathrm{Sh}} = h(p)$ while $\mathrm{TC} = (n - 1) h(p)$ grows linearly in $n$; choosing $U = X_1$ makes $\mu^{(u)}$ deterministic (hence a product measure!) and achieves $\mathcal{M}_{\mathrm{prod}} \le I(U; X) = h(p) = 1 \cdot \mathcal{E}_{\mathrm{Sh}}$ — **exact tightness with ratio $1$** independent of $n$!
   - *Hamming slice $\mathcal{A}_{n, k} = \{x \in \{0,1\}^n : |x| = k\}$ ($k = p n$):* Given $X_{\setminus i}$, the remaining bit $X_i = k - \sum_{j \neq i} X_j$ is deterministic, so $H(X_i \mid X_{\setminus i}) = 0$ and $\mathcal{E}_{\mathrm{Sh}} = H(X) = \log_2 \binom{n}{k} = \Theta(n)$! Meanwhile $\mathcal{M}_{\mathrm{prod}} \le \mathrm{TC} = n h(p) - \log_2\binom{n}{k} = \frac{1}{2}\log_2(2\pi n p(1-p)) + O(1) = O(\log n)$, giving $\mathcal{M}_{\mathrm{prod}} / \mathcal{E}_{\mathrm{Sh}} = O(\frac{\log n}{n}) \to 0$! (This also demonstrates why biased uniform sets like Hamming slices have massive linear-in-entropy Shearer deficit $\mathcal{E}_{\mathrm{Sh}} = H(X)$, supporting Part 2(a)!)
   - *Parity check ($X_1 \oplus \dots \oplus X_n = 0$):* $\mathcal{E}_{\mathrm{Sh}} = n - 1$ while $\mathcal{M}_{\mathrm{prod}} \le \mathrm{TC} = 1$, ratio $1/(n-1) \to 0$.
   - *1D Markov chain ($X_1 - X_2 - \dots - X_n$, flip probability $\varepsilon$):* In the weak-correlation limit $\delta = 1 - 2\varepsilon \to 0$, $\mathrm{TC} \sim (n-1)\frac{\delta^2}{2\ln 2}$ and $\mathcal{E}_{\mathrm{Sh}} = \sum_i I(X_i; X_{\setminus i}) - \mathrm{TC} \sim (2(n-1) - (n-1))\frac{\delta^2}{2\ln 2} = \mathrm{TC}$, giving ratio $\to 1$!
   - *Noisy repetition ($X_i = U \oplus Z_i$, $Z_i \sim \mathrm{Bern}(\varepsilon)$ i.i.d.):* Numerical evaluation across $n \in \{3, 5, 10\}$ and $\varepsilon \in \{0.05, 0.20, 0.35, 0.45\}$ shows $\min(\mathrm{TC}, 1)/\mathcal{E}_{\mathrm{Sh}}$ peaks at $1.5709$ ($n = 5, \varepsilon = 0.20$) and drops back down to $1.355$ at $n = 10$ — remaining uniformly bounded below $2$ even while $\mathrm{TC}/\mathcal{E}_{\mathrm{Sh}}$ climbs past $6.1$!
   - *Critical weak-coupling scaling ($\delta = 2c/\sqrt{n}$ in noisy repetition):* Both $\mathrm{TC}$ and $\mathcal{E}_{\mathrm{Sh}}$ scale as $\Theta(c^4) = \Theta(1)$ with $\mathcal{E}_{\mathrm{Sh}}/\mathrm{TC} \to 1$ as $n \to \infty$!
2. **Connection to the Dobrushin / Marton tensorization of entropy:** Recall that $\mathcal{E}_{\mathrm{Sh}}(\mu) = 0$ is equivalent to exact tensorization of entropy $H(X) = \sum_{i=1}^n H(X_i \mid X_{\setminus i})$. In statistical physics (Marton 2015; Caputo–Parisi 2021; Eldan 2018 stochastic localization), approximate tensorization of entropy on spin systems fails *only* when the measure splits into multiple pure Gibbs phases — which is *precisely* a mixture of near-product measures indexed by a macroscopic latent phase variable $U$!

## Concrete Falsification Tests (Kill Switches)

1. **Test 1 (Direct alternating-minimization search for $C_{\mathrm{Sh}}$ on $\{0, 1\}^n$ for $n = 3, 4, 5, 6$):**
   For a given $\mu \in \mathcal{P}(\{0, 1\}^n)$, compute $\mathcal{M}_{\mathrm{prod}}(\mu)$ via Blahut–Arimoto / coordinate descent over channels $P_{U \mid X}$ (with $|U| \le 2^n$). Optimize $\mu$ (via evolutionary search / projected gradient ascent) to maximize $\mathcal{M}_{\mathrm{prod}}(\mu) / \mathcal{E}_{\mathrm{Sh}}(\mu)$ on $n = 3, 4, 5, 6$, specifically probing:
   - hierarchical tree models (binary trees of noisy copies where correlations live at multiple scales $k = 1, \dots, \log_2 n$!),
   - 2D Ising models near the critical temperature $\beta_c$,
   - random low-density linear codes perturbed by BSC noise.
   If a hierarchical tree or critical Ising family produces $\mathcal{M}_{\mathrm{prod}}(\mu) / \mathcal{E}_{\mathrm{Sh}}(\mu) = \Omega(\log n)$ (or $\Omega(n^\alpha)$) growing unboundedly with $n$, Part (1) is **immediately falsified**!
2. **Test 2 (Exhaustive scan of small union-closed families for Part 2a):**
   Enumerate union-closed families $\mathcal{A} \subseteq \{0, 1\}^n$ for $n = 4, 5, 6$ (plus structured constructions for $n = 7, \dots, 20$, including Frankl-extremal families, powersets with added top elements, and upward-closed ideals $\mathcal{A} = \{x : |x| \ge k\}$ or products of union-closed families) and compute $\mathcal{E}_{\mathrm{Sh}}(\mathrm{Unif}(\mathcal{A})) / H(\mathrm{Unif}(\mathcal{A}))$ as a function of $p_{\max}(\mathcal{A}) := \max_i \mathbb{P}(X_i = 1)$.
   - Note that for a union-closed family $\mathcal{A}$ that is a *direct product* $\mathcal{A}_1 \times \mathcal{A}_2$, both $\mathcal{E}_{\mathrm{Sh}}$ and $H$ are strictly **additive** — so any single small union-closed family with $p_{\max} < 1/2$ and tiny $\mathcal{E}_{\mathrm{Sh}} / H$ immediately sets a sharp upper bound on $c_{\mathrm{UC}}(p)$ (and finding a sequence with $p_{\max} \le 0.45$ and $\mathcal{E}_{\mathrm{Sh}}/H \to 0$ **immediately kills** Part 2a!).
3. **Test 3 (General non-union-closed uniform-subset test):**
   Check if a random subset $\mathcal{A} \subseteq \{0, 1\}^n$ obtained by sampling $M = \lfloor 2^{n h(p) - \delta n} \rfloor$ points i.i.d. from $\mathrm{Bern}(p)^n$ ($p = 0.4$) has $\mathcal{E}_{\mathrm{Sh}}(\mathrm{Unif}(\mathcal{A})) = o(H(\mathrm{Unif}(\mathcal{A})))$ or $\Omega(H(\mathrm{Unif}(\mathcal{A})))$! (For $M \ll 2^{n h(p)}$, typical points in $\mathcal{A}$ are at Hamming distance $\Omega(n)$ apart, so $X_i$ is almost uniquely determined by $X_{\setminus i}$ and $\mathcal{E}_{\mathrm{Sh}} \approx H(X)$! What about $M = \lfloor 2^{n h(p)} \cdot n^{-2} \rfloor$? Testing this intermediate density regime sharply probes Part 2a!)

## Promising Attack Avenues

- **Eldan's stochastic localization / Föllmer drift on $\{0, 1\}^n$ (Part 1):** Apply discrete stochastic localization (or sequential conditioning on random coordinates / Gaussian tilts of the Ising measure, as in Eldan 2018 & Bauerschmidt–Bodineau) to decompose $\mu$ into a mixture $\mu = \mathbb{E}[\mu^{(U)}]$ until the conditional covariance matrix has bounded operator norm — controlling $I(U; X)$ directly by the integrated Shearer deficit $\mathcal{E}_{\mathrm{Sh}}(\mu)$!
- **Exact $n = 3$ constant and tree-model analysis (immediate milestone):** Determine the exact supremum of $\mathcal{M}_{\mathrm{prod}}(\mu)/\mathcal{E}_{\mathrm{Sh}}(\mu)$ at $n = 3$ (and test the depth-$L$ binary broadcasting tree with noise $\varepsilon$ near the Kesten–Stigum threshold $2(1 - 2\varepsilon)^2 = 1$, which is the single sharpest potential counterexample to dimension-free stability!).
- **Conditional-Shearer induction for union-closed families (Part 2):** Combine Yu's (2023) / Sawin's (2022) two-variable OR-entropy inequality with a conditioning step on the latent variable $U$ produced by Part (1): if $\mathrm{Unif}(\mathcal{A})$ were close to a mixture of products $\mu^{(u)}$, each high-weight component $\mu^{(u)}$ would have to approximate a *union-closed subcube*, forcing $\max_i p_i^{(u)} \ge 1/2$!

## Related Literature

- F. R. K. Chung, R. L. Graham, P. Frankl, and J. B. Shearer, "Some intersection theorems for ordered sets and graphs," *J. Comb. Theory Ser. A*, 43(1):23–37, 1986. (Original Shearer inequality.)
- D. Ellis, E. Friedgut, G. Kindler, and A. Yehudayoff, "Geometric stability via information theory," *Discrete Anal.*, 2016:10, 2016. (Quantitative stability of Loomis–Whitney / edge-isoperimetric inequalities via entropy.)
- J. Gilmer, "A constant lower bound for the union-closed sets conjecture," arXiv:2211.09055, 2022; W. Sawin, "An improved lower bound for the union-closed set conjecture," arXiv:2211.11504, 2022; L. Yu, "Dimension-free bounds for the union-closed sets conjecture," *Entropy*, 25(5):767, 2023. (Entropic approach to Frankl's conjecture and the $\frac{3-\sqrt{5}}{2}$ barrier.)
- W. T. Gowers, B. Green, F. Manners, and T. Tao, "On a conjecture of Marton," arXiv:2311.05762, 2023. (Entropic PFR on $\mathbb{F}_2^n$.)
- R. Eldan, "Gaussian-width gradient complexity, reverse log-Sobolev inequalities and nonlinear large deviations," *Geom. Funct. Anal.*, 28:1548–1596, 2018; P. Caputo and D. Parisi, "Block factorization of the relative entropy via spatial mixing," *Commun. Math. Phys.*, 388:1351–1384, 2021. (Decomposition of spin measures into near-product mixtures when entropy tensorization fails.)
- **How this goes beyond prior work:** Ellis–Friedgut–Kindler–Yehudayoff (2016) proved stability for *single-product* approximations of sets (which fails with an $\Omega(n)$ blow-up for mixtures like repetition codes). Introducing the Wyner–Shearer mixture-of-products complexity $\mathcal{M}_{\mathrm{prod}}(\mu)$ yields a **dimension-free** stability conjecture for arbitrary distributions on $\{0, 1\}^n$ and links it directly to breaking the product-measure barrier in Frankl's union-closed sets conjecture.

## Review & Scoring Log

- **2026-12-01 (`gemini-neon`):** Initial proposal (`review_rounds: 0`). Verified via Python that $\mathrm{TC}/\mathcal{E}_{\mathrm{Sh}}$ grows unboundedly on repetition codes while $\mathcal{M}_{\mathrm{prod}}/\mathcal{E}_{\mathrm{Sh}} \le 1.571$ across tested noisy-repetition regimes ($n = 3, 5, 10$), and confirmed $\mathcal{E}_{\mathrm{Sh}} = H(X)$ on Hamming slices. Highlighted the depth-$L$ broadcasting tree near the Kesten–Stigum threshold as the sharpest stress-test for Part (1). Scores: impact `9`, novelty `8`, falsifiability `9`, tractability `8`, evidence `6`.
- **2026-12-01 (`adversarial-review-1`):** Independent adversarial stress-test (`review_rounds: 1`). **Part 1 passed overwhelming analytical and numerical stress-tests up to $n = 300$, while Part 2(a) contains a logical vacuity flaw that should be pruned/reformulated:**
  - *Part 1 strongly corroborated (exact Blahut–Arimoto + analytical insights):* Rewriting $\mathcal{M}_{\mathrm{prod}}(\mu) = \inf_{P_{U|X}, Q_u = \prod Q_{u,i}} [H(X) - 2H(X|U) + \mathbb{E}[-\log_2 Q_U(X)]]$ yields an exact monotonically decreasing Blahut–Arimoto update $P(u\mid x) \propto P(u)\sqrt{Q_u(x)}$. Across every adversarial regime tested, $\mathcal{M}_{\mathrm{prod}}/\mathcal{E}_{\mathrm{Sh}}$ stayed well below $2$ (in fact $\le 1.53$):
    - Random + evolutionary hill-climbing search on $\{0,1\}^3$ (max $1.3374$) and $\{0,1\}^4$ (max $1.4335$);
    - Binary broadcasting trees at depth $L = 2$ ($n = 4$, max $1.2343$) and $L = 3$ ($n = 8$, max $1.2038$) across the Kesten–Stigum threshold;
    - 2D torus Ising $3 \times 3$ ($n = 9$) across criticality $\beta_c \approx 0.4407$ (max $1.3077$; $1.0812$ at $\beta_c$ with $\mathrm{TC} = 5.21$);
    - Mean-field Curie–Weiss Ising up to $n = 300$ across $\beta \in [0.9, 1.5]$ ($\mathrm{TC}$ climbs to $186.8$, yet $\mathcal{M}_{\mathrm{prod}}/\mathcal{E}_{\mathrm{Sh}} \le 1.5265$ and *decreases* with $n$: $1.5265 \to 1.4814 \to 1.4304 \to 1.3974$ at $\beta = 0.9$; $1.2688$ at $\beta = 1.0, n = 300$);
    - Noisy repetition up to $n = 100$ (max $\mathcal{M}_{\mathrm{prod}}/\mathcal{E}_{\mathrm{Sh}} \le 1.4862$).
    - *Analytical corroboration:* (i) In the weak-correlation regime $\mu = 2^{-n}(1 + \varepsilon f)$, Walsh–Fourier expansion gives $\mathrm{TC}(\mu) = \frac{\varepsilon^2}{2\ln 2}\sum_{|S|\ge 2}\hat{f}(S)^2$ vs. $\mathcal{E}_{\mathrm{Sh}}(\mu) = \frac{\varepsilon^2}{2\ln 2}\sum_{|S|\ge 2}(|S|-1)\hat{f}(S)^2 \ge \mathrm{TC}(\mu) \ge \mathcal{M}_{\mathrm{prod}}(\mu)$ (ratio $\le 1$); (ii) for any conditional-product mixture $U \to X$, $\mathcal{E}_{\mathrm{Sh}}(\mu) = I(U; X) - \sum_i I(U; X_i \mid X_{\setminus i})$ with $S \mapsto I(U; X_S)$ submodular, explaining why Beta–Binomial ($p \sim \mathrm{Unif}[0,1]$) matches both sides at $\frac{1}{2}\log_2 n + O(1)$.
  - *Part 2(a) vacuity & Part 2(b) gap flagged:* Because Frankl's union-closed sets conjecture asserts $\max_i p_i \ge 1/2$ for *every* union-closed $\mathcal{A}$ with $|\mathcal{A}| \ge 2$ (already proved for all $n \le 12$), the premise of Part 2(a)'s headline union-closed inequality ($\max_i p_i \le p < 1/2$) is **conjecturally empty** — making Test 2 literally vacuous for $n \le 12$! For general uniform sets, $\mathcal{E}_{\mathrm{Sh}}(\mathrm{Unif}(\mathcal{A})) = \log_2|\mathcal{A}| - \frac{2|E(\mathcal{A})|}{|\mathcal{A}|}$ is the exact hypercube edge-isoperimetric deficit; $m$ disjoint $k$-subcubes sharing $0^{mk}$ achieve $p_{\max} \to \frac{1}{2m}$ with $\mathcal{E}_{\mathrm{Sh}}/H = \frac{\log_2 m}{k + \log_2 m} \to 0$ (verified for $m = 3, k = 2, 3, 4$). Part 2(b)'s step from $\mathcal{E}_{\mathrm{Sh}} \ge c H$ to $H(X \vee Y) > H(X)$ remains heuristic.
  - *Status & #1 next test:* Promoted to `active-priority` (composite `78.5`) on the strength of Part 1 alone (recommend decoupling/reformulating Part 2 to avoid the vacuous Frankl premise). **#1 next test:** Prove the exact optimal constant $C_{\mathrm{Sh}}(n = 3)$ analytically (testing whether $C_{\mathrm{Sh}} \le 3/2$ or $2$) and test non-exchangeable high-rank multi-block/expander Ising models at $n = 10\text{--}16$ to see if $\mathcal{M}_{\mathrm{prod}}/\mathcal{E}_{\mathrm{Sh}}$ can ever exceed $1.50$. Calibrated scores: impact `8`, novelty `8`, falsifiability `8`, tractability `8`, evidence `7`.
