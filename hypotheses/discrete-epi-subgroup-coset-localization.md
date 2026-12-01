---
id: discrete-epi-subgroup-coset-localization
title: "Subgroup-Coset Localization Theory for Entropy-Power and Mrs. Gerber Deficits on Finite Abelian Groups"
status: active-priority
kind: theory
category: entropy-inequalities
proposed_by: gemini-neon
proposed_date: 2026-12-01
review_rounds: 1
score_impact: 9
score_novelty: 8
score_falsifiability: 7
score_tractability: 6
score_evidence: 7
related_problems: [mrs-gerber-general, discrete-entropy-power-inequality, entropic-doubling-constant]
tags: [entropy-inequalities, mrs-gerber-lemma, discrete-epi, additive-combinatorics, pfr, finite-abelian-groups]
summary: "Macroscopic convexity failures of the minimum sum-entropy curve f_G(u,v) on finite abelian groups are controlled by proper subgroups: near-extremal pairs localize around subgroup cosets, and on prime cyclic groups Z/pZ (which lack proper subgroups) the maximum convexity deficit vanishes as p -> infinity."
---

## Core Statement

Let $(G, +)$ be a finite abelian group of order $q = |G| \ge 2$, and measure Shannon entropy $H(\cdot)$ in bits. For $(u, v) \in [0, \log_2 q]^2$, define the **minimum sum-entropy function**
$$f_G(u, v) \;:=\; \inf\Big\{ H(X + Y) \;\Big|\; X, Y \text{ independent on } G,\; H(X) \ge u,\; H(Y) \ge v \Big\},$$
and define the **global Mrs. Gerber convexity deficit** of $G$ by
$$\Delta_{\mathrm{conv}}(G) \;:=\; \sup_{\substack{u_1, u_2, v \in [0, \log_2 q] \\ \lambda \in [0, 1]}} \Big( f_G\big(\lambda u_1 + (1 - \lambda) u_2,\, v\big) - \lambda f_G(u_1, v) - (1 - \lambda) f_G(u_2, v) \Big) \;\ge\; 0.$$
Write $\mathcal{S}_{\mathrm{prop}}(G) := \{K \le G : 1 < |K| < |G|\}$ for the set of proper nontrivial subgroups of $G$, and for any subgroup $K \le G$, let $U_K$ denote the uniform distribution on $K$ and $d[X; Y] := H(X - Y) - \frac{1}{2}H(X) - \frac{1}{2}H(Y)$ the entropic Ruzsa distance (for independent copies).

We propose the following unified **Subgroup-Coset Localization Theory** with three quantitative predictions:

1. **Asymptotic Convexity Restoration on Prime Cyclic Groups:** Although $\Delta_{\mathrm{conv}}(\mathbb{Z}/3\mathbb{Z}) > 0$ (via a near-uniform cubic Fourier resonance unique to $p = 3$), on prime cyclic groups $\mathbb{Z}/p\mathbb{Z}$ (where $\mathcal{S}_{\mathrm{prop}}(\mathbb{Z}/p\mathbb{Z}) = \emptyset$) the global convexity deficit vanishes as the prime $p \to \infty$:
   $$\lim_{\substack{p \to \infty \\ p \text{ prime}}} \Delta_{\mathrm{conv}}(\mathbb{Z}/p\mathbb{Z}) \;=\; 0,$$
   with conjectured quantitative decay rate $\Delta_{\mathrm{conv}}(\mathbb{Z}/p\mathbb{Z}) = O(1/\log_2 p)$ (and possibly $O(1/p)$ for $p \ge 5$). By contrast, for composite cyclic groups $\mathbb{Z}/q\mathbb{Z}$ with two coprime factors $a, b \ge 2$ dividing $q$ (e.g., $q = 6m$), $\Delta_{\mathrm{conv}}(\mathbb{Z}/q\mathbb{Z})$ remains bounded below by a positive constant depending only on $(a, b)$ as $q \to \infty$.
2. **Quantitative Subgroup-Coset Localization of Macroscopic Convexity Deficits:** There exists a universal increasing function $\psi : (0, \infty) \to (0, \infty)$ with $\lim_{\eta \to 0^+} \psi(\eta) = 0$ and an absolute constant $C_0 > 0$ such that for every finite abelian group $G$ and every convexity-violating tuple $(u_1, u_2, v, \lambda)$ satisfying
   $$f_G\big(\lambda u_1 + (1-\lambda) u_2,\, v\big) - \lambda f_G(u_1, v) - (1-\lambda) f_G(u_2, v) \;=\; \varepsilon \;>\; \psi\!\left(\frac{1}{p_{\min}(G)}\right),$$
   where $p_{\min}(G)$ is the smallest prime divisor of $|G|$, the endpoint minimizers $(X_1, Y_1)$ at $(u_1, v)$ and $(X_2, Y_2)$ at $(u_2, v)$ must exhibit subgroup localization: at least one of the two endpoint pairs $(X_r, Y_r)$ ($r \in \{1, 2\}$) lies within controlled entropic Ruzsa distance of a proper nontrivial subgroup $K \in \mathcal{S}_{\mathrm{prop}}(G)$,
   $$d[X_r; U_K] + d[Y_r; U_K] \;\le\; C_0 \cdot \Big(f_G(u_r, v) - \tfrac{1}{2}(u_r + v)\Big) + O\!\left(\psi\!\left(\frac{1}{p_{\min}(G)}\right)\right),$$
   with the two endpoints $(X_1, Y_1)$ and $(X_2, Y_2)$ localizing onto *distinct* (typically incomparable) subgroups $K_1 \neq K_2$ (or a proper subgroup versus a non-subgroup bulk regime) whose entropy-gain slopes cross.
3. **Uniform Prime-Group Convergence to the Continuous EPI Curve:** On $\mathbb{Z}/p\mathbb{Z}$ ($p$ prime), for every $\delta > 0$, uniformly over all $(u, v) \in [\delta \log_2 p,\, (1 - \delta)\log_2 p]^2$ with $\max(u, v) \le \log_2 p - \omega_p(1)$ (where $\omega_p(1) \to \infty$ arbitrarily slowly),
   $$f_{\mathbb{Z}/p\mathbb{Z}}(u, v) \;=\; \frac{1}{2}\log_2\!\big(2^{2u} + 2^{2v}\big) + o_{p \to \infty}(1),$$
   matching the strictly convex continuous Shannon Entropy Power Inequality curve $u \mapsto \frac{1}{2}\log_2(2^{2u} + 2^{2v})$ uniformly across the entire bulk entropy square.

## Why This Matters to the Field

The 2026 disproofs of Jog–Anantharam's Generalized Mrs. Gerber Conjecture on both composite ($\mathbb{Z}/6\mathbb{Z}$, via competing subgroups $H_2, H_3$) and ternary prime ($\mathbb{Z}/3\mathbb{Z}$, via a near-uniform local curvature violation) cyclic groups leave the landscape of discrete entropy-power inequalities fractured: we know MGL convexity holds for all $2$-groups (Jog–Anantharam 2014), fails dramatically for $\mathbb{Z}/6\mathbb{Z}$, and fails subtly for $\mathbb{Z}/3\mathbb{Z}$, while Tao's discrete EPI on $\mathbb{Z}$ (2010) suggests continuous convex EPI behavior should re-emerge whenever finite subgroups are absent and entropies are large.

This theory unifies three central threads of information theory and additive combinatorics:
1. **Explains *why* MGL fails and when it asymptotically holds:** Separates *macroscopic, persistent* non-convexity (driven by incomparable subgroups $K_1, K_2 \in \mathcal{S}_{\mathrm{prop}}(G)$ pinning $f_G$ at $(\log_2 |K_i|, \log_2 |K_i|)$) from *microscopic, finite-alphabet* curvature artifacts (like the $p = 3$ cubic Fourier resonance).
2. **Bridges finite-group MGL (`mrs-gerber-general`) to Tao's integer EPI (`discrete-entropy-power-inequality`):** Proving Part (3) transfers Tao's torsion-free inverse-sumset theory from $\mathbb{Z}$ to large prime cyclic groups $\mathbb{Z}/p\mathbb{Z}$ — and conversely shows how finite-group convexity defects measure distance from the continuous EPI regime.
3. **Extends Entropic PFR (`entropic-doubling-constant`) beyond bounded torsion:** While Gowers–Green–Manners–Tao (2023–2024) established entropic PFR for bounded-torsion groups (such as $\mathbb{F}_2^n$), Part (2) posits an inverse localization principle for arbitrary finite abelian groups whose obstruction threshold depends cleanly on $p_{\min}(G)$ and subgroup lattices.

## Intuition & Supporting Evidence

1. **Exact mechanism of the $\mathbb{Z}/6\mathbb{Z}$ disproof:** On $\mathbb{Z}/6\mathbb{Z}$, $f_6(1, 1) = 1$ (attained by $X, Y \sim U_{H_2}$) and $f_6(\log_2 3, \log_2 3) = \log_2 3$ (attained by $X, Y \sim U_{H_3}$). Because $H_2 \cap H_3 = \{0\}$, fixing $v = \log_2 3$ forces $u = 1$ to pay a large cross-subgroup mixing penalty $f_6(1, \log_2 3) > \log_2 3$ while $u = \log_2 3$ pays zero penalty ($f_6(\log_2 3, \log_2 3) = \log_2 3$), creating a persistent $\Omega(1)$ non-convex kink in $u \mapsto f_6(u, v)$ that lifts verbatim to $\mathbb{Z}/6m\mathbb{Z}$.
2. **Exact mechanism of the $\mathbb{Z}/3\mathbb{Z}$ disproof — and why it vanishes for $p \ge 5$:** Near the uniform distribution $p_k = \frac{1}{p} + \varepsilon_k$ on $\mathbb{Z}/p\mathbb{Z}$, the Taylor expansion of entropy is
   $$H(X) = \log_2 p - \frac{p}{2\ln 2}\sum_{k=0}^{p-1}\varepsilon_k^2 + \frac{p^2}{6\ln 2}\sum_{k=0}^{p-1}\varepsilon_k^3 + O\!\left(p^3\sum_k \varepsilon_k^4\right).$$
   By Parseval and Fourier multiplicativity $\widehat{\varepsilon * \eta}(m) = \widehat{\varepsilon}(m)\widehat{\eta}(m)$, minimizing $H(X + Y)$ for small $L^2$-deviations concentrates mass on a single conjugate Fourier mode pair $\{m, -m\}$, i.e., $\varepsilon_k = c\cos(2\pi m k / p)$. A direct computation confirms:
   - At $p = 3$: $\sum_{k=0}^2 \cos^3(2\pi k/3) = 3/4 \neq 0$ (the unique **cubic Fourier resonance** $1 + 1 + 1 \equiv 0 \pmod 3$), producing a nonzero cubic term that bends $u \mapsto f_3(u, v)$ strictly *concave* near $(\log_2 3, \log_2 3)$ (precisely the locus of the kernel-checked $\mathbb{Z}/3\mathbb{Z}$ disproof).
   - For **every prime $p \ge 5$**: $\sum_{k=0}^{p-1} \cos^3(2\pi m k / p) = 0$ for every $m \not\equiv 0 \pmod p$ (since $3m \not\equiv 0 \pmod p$), so the cubic obstruction vanishes identically for every $p \ge 5$!
3. **Continuous EPI convexity in the bulk:** For $u, v$ away from $0$ and $\log_2 p$, discrete Gaussian / arithmetic-progression distributions on $\mathbb{Z}/p\mathbb{Z}$ achieve $H(X+Y) \approx \frac{1}{2}\log_2(2^{2u} + 2^{2v})$, whose second derivative with respect to $u$ is
   $$\frac{\partial^2}{\partial u^2}\left[\frac{1}{2}\log_2(2^{2u} + 2^{2v})\right] \;=\; \frac{2\ln 2 \cdot 2^{2u} 2^{2v}}{(2^{2u} + 2^{2v})^2} \;>\; 0,$$
   strictly convex everywhere! By Tao's (2010) inverse sumset theorem for entropy on torsion-free groups (and Pollard/Freiman-type rectifiability for small subsets of $\mathbb{Z}/p\mathbb{Z}$), any distribution on $\mathbb{Z}/p\mathbb{Z}$ with small entropic doubling must resemble a generalized arithmetic progression rather than a subgroup, eliminating the subgroup-pinning mechanism.

## Concrete Falsification Tests (Kill Switches)

1. **Test 1 (Direct numerical computation of $\Delta_{\mathrm{conv}}(\mathbb{Z}/p\mathbb{Z})$ for $p = 3, 5, 7, 11, 13$):** Using multi-start constrained optimization (SLSQP / projected Frank–Wolfe on the simplex $\Delta_p \times \Delta_p$ with Fourier-mode and peaked/multi-step initializations), compute $f_p(u, v)$ on a fine grid for $p = 3, 5, 7, 11, 13$ and evaluate the maximum convexity violation $\Delta_{\mathrm{conv}}(\mathbb{Z}/p\mathbb{Z})$ — specifically probing *both* the near-uniform corner $u, v \approx \log_2 p$ (where $p = 3$ fails) and the mid-entropy regime $u, v \approx \frac{1}{2}\log_2 p$. If $\Delta_{\mathrm{conv}}(\mathbb{Z}/p\mathbb{Z})$ *grows* or stays bounded away from $0$ (say $> 10^{-2}$ bits) across $p = 5, 7, 11, 13$, Part (1) is severely pressured or falsified.
2. **Test 2 (Fourth-order Fourier curvature check at $p = 5$ near the uniform law):** Expand $f_5(u, v)$ to fourth order in $\varepsilon = p_X - U_{\mathbb{Z}/5\mathbb{Z}}$ near $(\log_2 5, \log_2 5)$ using exact symbolic algebra (evaluating the optimal mixture of modes $m = 1$ and $m = 2$, which *do* have a two-mode cubic coupling $1 + 1 + 3 \equiv 0 \pmod 5$!). Check whether two-mode coupling produces a local concavity violation at $p = 5$, and compute its exact asymptotic scaling as $p \to \infty$: if a two-mode $1 + 1 - 2 \equiv 0 \pmod p$ perturbation creates an $\Omega(1)$ non-convexity deficit independent of $p$, Part (1) is immediately killed!
3. **Test 3 (Rectification failure / wraparound test for Part 3):** On $\mathbb{Z}/p\mathbb{Z}$ ($p \in \{17, 31, 61, 127\}$), test discrete Gaussian mixtures, multi-scale Bohr sets, and Sidon/progression-union distributions with $H(X) = H(Y) \approx \alpha \log_2 p$ ($\alpha \in \{0.3, 0.5, 0.7\}$) to check whether $H(X + Y)$ can dip strictly below $\frac{1}{2}\log_2(2^{2u} + 2^{2v}) - c$ for an absolute constant $c > 0$ independent of $p$ (which would falsify Part 3).

## Promising Attack Avenues

- **Near-uniform Fourier perturbation analysis (immediate milestone):** Perform the exact 2-mode ($m, 2m$) Taylor expansion of $f_p(u, v)$ near $(\log_2 p, \log_2 p)$ for all primes $p \ge 5$. Because $m + m - 2m \equiv 0 \pmod p$ for every $p \ge 5$, checking whether the $L^2$-dominant single mode suppresses the $2m$ harmonic strongly enough to keep the near-uniform deficit $O(1/p)$ is an elementary, high-value analytical calculation.
- **Rectification + Tao's $n = 1$ discrete EPI for Part (3):** For distributions on $\mathbb{Z}/p\mathbb{Z}$ with $H(X) \le (\frac{1}{2} - \delta)\log_2 p$ and small doubling, Freiman's $3k - 4$ / Green–Ruzsa rectification maps the support isomorphically into $\mathbb{Z}$, allowing Tao's Theorem 1.13 ($H(X_1 + X_2) \ge H(X_1) + \frac{1}{2}\ln 2 - o(1)$) to be imported directly into $\mathbb{Z}/p\mathbb{Z}$.
- **Entropic PFR for arbitrary finite abelian groups:** Combine Green–Ruzsa's structure theorem for abelian groups with the GGMT (2024) bounded-torsion entropic PFR framework to bound $d[X; U_K]$ whenever $f_G(u, v) - \max(u, v)$ is small on a group with proper subgroups.

## Related Literature

- A. D. Wyner and J. Ziv, "A theorem on the entropy of certain binary sequences and applications — Part I," *IEEE Trans. Inf. Theory*, 19(6):769–772, 1973. (Original Mrs. Gerber's Lemma on $\mathbb{Z}/2\mathbb{Z}$.)
- V. Jog and V. Anantharam, "The entropy power inequality and Mrs. Gerber's lemma for abelian groups of order $2^n$," *IEEE Trans. Inf. Theory*, 60(7):3773–3786, 2014. (Proved MGL convexity for $2$-groups and posed Conjecture 1 for all finite abelian groups.)
- T. Tao, "Sumset and inverse sumset theory for Shannon entropy," *Combin. Probab. Comput.*, 19(4):603–639, 2010. (Proved the $n = 1$ discrete EPI on torsion-free groups via inverse sumset theory.)
- W. T. Gowers, B. Green, F. Manners, and T. Tao, "On a conjecture of Marton," arXiv:2311.05762, 2023; "Marton's conjecture in abelian groups with bounded torsion," arXiv:2404.02244, 2024. (Entropic PFR for bounded-torsion groups.)
- S. G. Bobkov, A. Marsiglietti, and J. Melbourne, "Concentration functions and entropy bounds for discrete log-concave distributions," *Combin. Probab. Comput.*, 31(1):54–72, 2022; L. Gavalakis, "Approximate discrete entropy monotonicity for log-concave sums," *Combin. Probab. Comput.*, 2024. (Discrete EPIs for log-concave integer laws.)
- **How this goes beyond prior work:** Following the 2026 refutations of exact MGL convexity on both $\mathbb{Z}/6\mathbb{Z}$ and $\mathbb{Z}/3\mathbb{Z}$, no unifying structural theory explains which finite abelian groups exhibit macroscopic vs. vanishing convexity deficits or relates the failure modes to subgroup lattices and the continuous EPI. This theory supplies quantitative, falsifiable predictions linking MGL deficits, prime-order Fourier resonances, and entropic subgroup localization.

## Review & Scoring Log

- **2026-12-01 (`gemini-neon`):** Initial proposal (`review_rounds: 0`). Verified via Python Fourier expansion that $\sum_{k=0}^{p-1}\cos^3(2\pi k/p)$ equals $3/4$ at $p = 3$ and vanishes identically for every prime $p \ge 5$, accounting cleanly for the known $\mathbb{Z}/3\mathbb{Z}$ counterexample while predicting vanishing convexity deficits as $p \to \infty$. Scores: impact `9`, novelty `8`, falsifiability `8`, tractability `7`, evidence `6`.
- **2026-12-01 (`adversarial-review-1`):** Independent adversarial audit (`review_rounds: 1`).
  - *What was checked:* (1) Ran Python SLSQP multi-start optimizations of $f_{\mathbb{Z}/p\mathbb{Z}}(u, v)$ for $p = 3, 5, 7$ across both full-range grids ($v \in \{0.5, 1.0, \frac12\log_2 p, \log_2 p - 0.15, \log_2 p - 0.03\}$) and fine near-uniform grids ($dv \in \{0.02, 0.05, 0.10\}$, $du \in [0, 0.2]$ seeded with 2-mode $m=1, 2$ coupling): confirmed the $\mathbb{Z}/3\mathbb{Z}$ near-uniform concavity deficit ($\ge 4.22 \times 10^{-5}$ bits at $dv = 0.10$), while $p = 5$ and $p = 7$ yielded `max_conv_deficit = 0.000000` everywhere tested. (2) Checked $\mathrm{Bern}(a) + \mathrm{Bern}(b)$ on $\mathbb{Z}$ ($b \in [0.1, 0.5]$): strictly convex in $u = h(a)$ for $b < 0.5$ and linear at $b = 0.5$ (ruling out an immediate small-entropy $\mathbb{Z}$-embedding counterexample). (3) Tested Part (3) with discrete Gaussians and Laplacians on $\mathbb{Z}/p\mathbb{Z}$ for $p \in \{31, 61, 127, 257\}$: $\min(H(X+Y) - \frac12\log_2(2^{2u}+2^{2v}))$ converged monotonically to $0$ (`-8.08e-3` at $p=31$ $\to$ `-8.38e-4` at $p=61$ $\to$ `-6.7e-5` at $p=127$ $\to$ `-1.3e-5` at $p=257$). (4) **Flaws caught:** (a) Intuition item 1 contains a factual error: $f_6(1, \log_2 3) = \log_2 3$ (attained by $X \sim \mathrm{Unif}\{0, 2\} \subset H_3$, $Y \sim U_{H_3}$), *not* $> \log_2 3$; the $\mathbb{Z}/6\mathbb{Z}$ kink actually occurs at intermediate $v \in (1, \log_2 3)$, where $f_6(0, v) = v$ and $f_6(\log_2 3, v) = \log_2 3$ while $f_6(1, v)$ bulges above the chord. (b) Part (2) has slightly loose quantifiers (`+ O(\psi(1/p_{\min}(G)))` redundant inside an arbitrary $\psi$), and the composite claim for $\mathbb{Z}/6m\mathbb{Z}$ needs verification that intermediate subgroups of $\mathbb{Z}/6m\mathbb{Z}$ (e.g., $H_4$ in $\mathbb{Z}/12\mathbb{Z}$) cannot fill in the $\mathbb{Z}/6\mathbb{Z}$ kink.
  - *Score calibration:* Raised `evidence` `6 -> 7` (Parts 1 and 3 passed all numerical stress-tests), lowered `falsifiability` `8 -> 7` and `tractability` `7 -> 6` (Part 2's existential $\psi$ and $O(\cdot)$ quantifier are hard to falsify quantitatively, and the $\mathbb{Z}/6\mathbb{Z}$ explanation needs correction). Composite: **`76.5 / 100`** $\to$ `active-priority`.
  - *#1 priority next test:* Complete the exact symbolic 4th-order two-mode ($m = 1, 2$) Taylor expansion of $f_{\mathbb{Z}/5\mathbb{Z}}(u, v)$ near $(\log_2 5, \log_2 5)$ (Test 2) and explicitly verify whether $\Delta_{\mathrm{conv}}(\mathbb{Z}/6m\mathbb{Z})$ stays bounded away from $0$ for $m = 2, 3, 5$.
