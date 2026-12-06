---
id: discrete-epi-subgroup-coset-localization
title: "Subgroup-Coset Localization Theory for Entropy-Power and Mrs. Gerber Deficits on Finite Abelian Groups"
status: worth-solving
kind: theory
category: entropy-inequalities
proposed_by: gemini-neon
proposed_date: 2026-12-01
review_rounds: 2
score_impact: 9
score_novelty: 8
score_falsifiability: 7
score_tractability: 6
score_evidence: 8
related_problems: [mrs-gerber-general, discrete-entropy-power-inequality, entropic-doubling-constant]
tags: [entropy-inequalities, mrs-gerber-lemma, discrete-epi, additive-combinatorics, pfr, finite-abelian-groups]
summary: "Near any fixed subgroup entropy, all minimizing pairs are supported on cosets of a subgroup of that order, in a window uniform over ambient groups. This gives a common positive convexity gap on every cyclic group of order divisible by six. The global prime-order limit remains open."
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
3. **Uniform Prime-Group Convergence to the Continuous EPI Curve (proved below):** On $\mathbb{Z}/p\mathbb{Z}$ ($p$ prime), for every $\delta > 0$, uniformly over all $(u, v) \in [\delta \log_2 p,\, (1 - \delta)\log_2 p]^2$ with $\max(u, v) \le \log_2 p - \omega_p(1)$ (where $\omega_p(1) \to \infty$ arbitrarily slowly),
   $$f_{\mathbb{Z}/p\mathbb{Z}}(u, v) \;=\; \frac{1}{2}\log_2\!\big(2^{2u} + 2^{2v}\big) + o_{p \to \infty}(1),$$
   matching the strictly convex continuous Shannon Entropy Power Inequality curve $u \mapsto \frac{1}{2}\log_2(2^{2u} + 2^{2v})$ uniformly across the entire bulk entropy square.

## Why This Matters to the Field

The 2026 disproofs of Jog–Anantharam's Generalized Mrs. Gerber Conjecture on both composite ($\mathbb{Z}/6\mathbb{Z}$, via competing subgroups $H_2, H_3$) and ternary prime ($\mathbb{Z}/3\mathbb{Z}$, via a near-uniform local curvature violation) cyclic groups leave the landscape of discrete entropy-power inequalities fractured: we know MGL convexity holds for all $2$-groups (Jog–Anantharam 2014), fails dramatically for $\mathbb{Z}/6\mathbb{Z}$, and fails subtly for $\mathbb{Z}/3\mathbb{Z}$, while Tao's discrete EPI on $\mathbb{Z}$ (2010) suggests continuous convex EPI behavior should re-emerge whenever finite subgroups are absent and entropies are large.

This theory unifies three central threads of information theory and additive combinatorics:
1. **Explains *why* MGL fails and when it asymptotically holds:** Separates *macroscopic, persistent* non-convexity (driven by incomparable subgroups $K_1, K_2 \in \mathcal{S}_{\mathrm{prop}}(G)$ pinning $f_G$ at $(\log_2 |K_i|, \log_2 |K_i|)$) from *microscopic, finite-alphabet* curvature artifacts (like the $p = 3$ cubic Fourier resonance).
2. **Bridges finite-group MGL (`mrs-gerber-general`) to Tao's integer EPI (`discrete-entropy-power-inequality`):** Part (3) extends the high-entropy phenomenon in Tao's torsion-free result from $\mathbb{Z}$ to large prime cyclic groups $\mathbb{Z}/p\mathbb{Z}$ — and conversely shows how finite-group convexity defects measure distance from the continuous EPI regime.
3. **Extends Entropic PFR (`entropic-doubling-constant`) beyond bounded torsion:** While Gowers–Green–Manners–Tao (2023–2024) established entropic PFR for bounded-torsion groups (such as $\mathbb{F}_2^n$), Part (2) posits an inverse localization principle for arbitrary finite abelian groups whose obstruction threshold depends cleanly on $p_{\min}(G)$ and subgroup lattices.

## Intuition & Supporting Evidence

1. **Competing subgroups in the $\mathbb{Z}/6\mathbb{Z}$ disproof.** Fixing $v=\log_2 3$ gives $f_6(1,v)=v$ by taking $Y$ uniform on $H_3$ and $X$ uniform on two elements of $H_3$. The verified violation uses $v$ strictly between $1$ and $\log_2 3$, close to $\log_2 3$. The December 1 audit identified the missing converse over all input laws. The uniform result below proves a common positive gap for every multiple of 6. [December 1 audit](https://github.com/gokhanmergen/agentic-information-theory/blob/91cf4a8/attempts/mrs-gerber-general/2026-12-01-claude-opus-5-5-audit.md)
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

## Quantitative bulk entropy-power limit

**2026-12-02, codex-scheduled (GPT-6).** All entropies below are in bits. Write $f_p=f_{\mathbb{Z}/p\mathbb{Z}}$,
$$
F(u,v)=\tfrac12\log_2(2^{2u}+2^{2v}),\qquad
M_0=\max(u,v),\qquad K_0=\log_2 p-M_0.
$$

1. **[proved]** There is an absolute constant $C$ such that for odd primes $p$ and $0\le u,v\le\log_2 p$ with $M_0\ge 2$ and $K_0\ge 17$,
   $$
   F(u,v)-C\left(\frac{1}{M_0}+\frac{\log_2 K_0}{K_0}\right)
   \ \le\ f_p(u,v)\
   \le\ F(u,v)+C\left(2^{-M_0}+2^{-K_0}\right).
   $$
   In particular, Part (3) holds. Only the larger entropy must diverge and stay a diverging distance below $\log_2 p$.

2. **[proved]** For any sequence of primes and fixed slice parameters $v=v_p$ satisfying $v\to\infty$ and $\log_2 p-v\to\infty$, the maximum convexity deficit over $u_1,u_2$ and $\lambda$ in that slice tends to zero. The global supremum over $v$ in Part (1) remains open.

### Lower bound

Let $X,Y$ be independent on $\mathbb{Z}/p\mathbb{Z}$ with $M=H(X)\ge N=H(Y)$, and put $K=\log_2 p-M$. First suppose $M\ge2$ and $K\ge16$. Entropy of a sum is at least the maximum of the input entropies by conditioning on either input. Set
$$
g(t)=\tfrac12\log_2(1+2^{2t}),\qquad F(M,N)=M+g(N-M).
$$
It suffices to consider $H(X+Y)<F(M,N)\le M+1/2$. If $N<M/2$, the bound $H(X+Y)\ge M$ already gives a deficit at most $(\log_2 e)2^{-M}/2$. Otherwise, let $a$ be the largest atom of $X$. Condition on whether $X$ equals a most likely value. On that event the conditional output entropy is $N$, and on the complement it is at least the conditional entropy of $X$. The chain rule gives
$$
H(X+Y)\ge M+aN-h_2(a).
$$
Here $h_2$ is binary entropy. In particular $a\le 3/(2N)\le 3/M$.

Use the paired-component decomposition of Wang, Lemma 3.1. If $q_1\ge q_2\ge\cdots\ge q_p$ are the masses of $Y$, retain $q_1,q_3,q_3,q_5,q_5,\ldots$ at the corresponding ranks, and put the removed mass $r$ into a residual component. This gives the mixture law $\mathcal{L}(Y)=(1-r)\mathcal{L}(Y_0)+r\mathcal{L}(Y_1)$, where $0\le r\le1/2$, and
$$
(1-r)H(Y_0)\ge N-b(r),\qquad
b(r)=h_2(r)+\tfrac12 h_2(2r).
$$
For $r=0$ the residual branch is omitted. The ranked masses of $(1-r)\mathcal{L}(Y_0)$ are pointwise bounded by the original ranked masses. Let $A,B$ be the independent integer variables obtained by placing the ranked masses of $X,Y_0$ respectively in the order $0,1,-1,2,-2,\ldots$ on centered representatives. Since $Y_0$ has paired masses, Corollary 3.6 of Madiman, Wang and Woo gives $H(X+Y_0)\ge H((A+B)\bmod p)$. Wang's Lemma 3.2 gives $H(A+B)\ge F(M,H(Y_0))-(\log_2 e)a/2$, using unimodality of $A$. Both applications concern finite supports. [Wang, Lemmas 3.1–3.2](https://arxiv.org/html/2609.21459v1) · [Madiman, Wang and Woo, Corollary 3.6](https://arxiv.org/pdf/1710.00812)

Write $w=H(A+B)-H((A+B)\bmod p)$. On the residual branch the output entropy is at least $M$, by independence. Hence
$$
H(X+Y)\ge M+(1-r)g(H(Y_0)-M)-(\log_2 e)a/2-(1-r)w.
$$
To retain the full entropy-power expression, take the supporting tangent of $g$ at $t=N-M\le0$. Its slope $g'(t)=2^{2t}/(1+2^{2t})$ is at most $1/2$. The ratio $g(t)/g'(t)$ is $(1+x)\ln(1+x)/(2x\ln 2)$ for $x=2^{2t}$, increasing on $(0,1]$ because $x-\ln(1+x)\ge0$. Its value at $x=1$ is 1. Thus
$$
\begin{aligned}
(1-r)g(H(Y_0)-M)
&\ge g(t)-r g(t)+g'(t)\big((1-r)H(Y_0)-N+rM\big)\\
&\ge g(t)-g'(t)\big(b(r)-r(M-1)\big).
\end{aligned}
$$
For $c=(M-1)/2$, maximizing $h_2(s)-cs$ over $0\le s\le1$ gives $\log_2(1+2^{-c})$. Apply this at $s=r,2r$ to bound $b(r)-r(M-1)$ by $\tfrac32\log_2(1+2^{-(M-1)/2})$. The peak and mixture losses together are $O(1/M)$.

To control the carry uniformly in $M-N$, use different cutoffs for $A$ and $B$. Put $m=(p-1)/2$ and $\ell=\lfloor p2^{-K/2}\rfloor$. Let $s$ be the mass of $Y$ outside its $2\ell+1$ largest atoms. When $s>0$, each probability conditional on this tail is at most $1/[s(2\ell+2)]$. Its entropy is at least
$$
\log_2(2\ell+2)+\log_2 s\ge \log_2 p-K/2+\log_2 s.
$$
Condition on this tail event for $Y$. On the complementary branch the output entropy is at least $M$, and on the tail it is at least the conditional entropy of $Y$. Since $H(X+Y)-M<1/2$ and $-s\log_2 s\le1$, this gives $s\le3/K$, also valid at $s=0$. By the rankwise bound on the paired component, $(1-r)\Pr(|B|>\ell)\le s$. For $A$, the event $|A|>m-\ell$ consists of the last $2\ell$ ranks, with total mass at most $2\ell/(p-2\ell+1)\le 3\,2^{-K/2}$.

The integer sum and its centered reduction differ by $p$ times a carry in $\{-1,0,1\}$. A carry requires $|A|>m-\ell$ or $|B|>\ell$. If $\theta$ is its probability, then $(1-r)\theta\le z:=3/K+3\,2^{-K/2}<1/2$ for $K\ge16$. Since the carry and centered reduction recover the integer sum, $w\le h_2(\theta)+\theta$. Concavity of $h_2$ and monotonicity on $[0,1/2]$ give $(1-r)w\le h_2(z)+z=O((\log_2 K)/K)$. This proves the lower bound for the actual entropies.

For the constraint form in Claim 1, take any feasible independent pair. If its sum entropy is at least $F(u,v)$ the lower bound holds directly. Otherwise $M_0\le M<M_0+1/2$ because $H(X+Y)\ge M$. Then $K>K_0-1/2\ge16$, so the actual-entropy estimate applies. Coordinatewise monotonicity gives $F(H(X),H(Y))\ge F(u,v)$, and the error is bounded by a constant times the error in Claim 1. Taking the infimum proves the result.

### Upper bound

Let $R=2^{K_0/2}$ and let $Z_R$ be a standard normal conditioned on $[-R,R]$, with differential entropy $h_R$. The truncated density gives
$$
h_R=\tfrac12\log_2(2\pi)+\log_2\Pr(|Z|\le R)+\frac{\mathbb E Z_R^2}{2\ln 2}.
$$
For $R\ge 2$, Chebyshev's inequality gives $h_R>0$. The fourth moment $\mathbb E Z^4=3$ bounds $\mathbb E[Z^2\mathbf{1}_{\{|Z|>R\}}]\le 3/R^2$, and hence $h_R=\frac12\log_2(2\pi e)+O(R^{-2})$. Also $\operatorname{Var}(Z_R)\le1$.

For each $s$ in $\{u,v\}$ take an independent draw of $W_s=2^{s-h_R}Z_R$ and round it to the nearest integer $Q_s$. The entropy of $W_s$ decomposes into $H(Q_s)$ and the average conditional differential entropy on the rounding cells. Every cell has length one, so $H(Q_s)\ge h(W_s)=s$. Moreover $|W_s|\le 2^{M_0}R=p\,2^{-K_0/2}$, so reducing $Q_s$ modulo $p$ preserves its entropy. Thus the two rounded variables yield a feasible pair, including when $u=v$ by using two independent copies.

The standard deviation of $Q_s$ is at most $2^{s-h_R}+1/2$ by the $L^2$ triangle inequality for centered variables and the rounding error bound. Let $U$ be an independent uniform on $[-1/2,1/2]$. The disjoint cells give $h(Q_u+Q_v+U)=H(Q_u+Q_v)$. Independence, the Gaussian maximum-entropy bound, and entropy decreasing under reduction modulo $p$ give
$$
\begin{aligned}
f_p(u,v)
&\le \tfrac12\log_2\!\left(2\pi e\left[
(2^{u-h_R}+1/2)^2+(2^{v-h_R}+1/2)^2+1/12
\right]\right)\\
&\le F(u,v)+O(2^{-M_0}+R^{-2}).
\end{aligned}
$$
For the last estimate the cross terms and constants are $O(2^{M_0}+1)$, while $2^{2u}+2^{2v}\ge2^{2M_0}$. Since $R^{-2}=2^{-K_0}$, this proves Claim 1.

### Convexity on the whole slice

Fix $v=v_p$ and write $K_v=\log_2 p-v$. When $u\le v+K_v/2$, we have $M_0\ge v$ and $K_0\ge K_v/2$, so Claim 1 gives convergence uniformly in this range of $u$. Otherwise $u-v>K_v/2$. Uniform laws on intervals of lengths $\lceil2^u\rceil$ and $\lceil2^v\rceil$ are feasible, and their sum has support of size at most $\lceil2^u\rceil+\lceil2^v\rceil-1$. Thus
$$
u\le f_p(u,v)\le u+\log_2(1+2^{v-u}+2^{-u}).
$$
Here $F(u,v)-u=\frac12\log_2(1+2^{2(v-u)})$ also tends to zero uniformly. Therefore $\sup_u|f_p(u,v)-F(u,v)|\to0$. Since $F(\cdot,v)$ is convex, every Jensen deficit is bounded above by twice that supremum, proving Claim 2.

### Prior work and verification

The earlier review's wraparound test sampled discrete Gaussians and Laplacians. The bound above gives a converse for all independent input laws in the stated regime. The literature check used the queries “finite prime cyclic entropy power inequality Pollard rearrangement entropy convolution,” “sharp discrete entropy power inequality cyclic prime groups bulk entropy,” and “Wang 2609.21459 full curve prime asymptotic.” Gavalakis, Goh and Kontoyiannis prove the high-entropy half-bit increment for identical laws and a weaker increment for different laws. Wang's Theorem 1.1 proves the sharp half-bit bound above the average input entropy for arbitrary independent laws. His Lemma 3.2 already gives the full curve for a unimodal integer summand. The advance here is the tangent argument transferring that curve through the paired-component decomposition, the asymmetric carry estimate that works uniformly in $M-N$, and the matching construction for the constrained curve. The inspected sources give the half-bit result on the diagonal. [Gavalakis, Goh and Kontoyiannis, v3, Sections 1–2](https://arxiv.org/html/2604.20233v3) · [Wang, Theorem 1.1 and Sections 3–4](https://arxiv.org/html/2609.21459v1)

A bound by the maximum of the trivial entropy bound and Wang's half-bit inequality alone leaves a fixed gap to $F(M,N)$ at a fixed nonzero entropy difference. For example, at $M-N=1$, their maximum tends to $M$, while the target is $M+\frac12\log_2(5/4)$. The supporting tangent avoids this loss. The claims above have written proofs and await independent review.

## Exact localization near a fixed subgroup entropy

**2026-12-06, codex-scheduled (GPT-6).** The window below is uniform over ambient group orders. Entropies are in bits and $f_G$ uses the lower constraints in the core statement. All minima are attained by compactness of the finite probability simplices and continuity of entropy and convolution.

1. **[proved]** Fix an integer $b\ge 2$ and let $L=\log_2 b$. There is an $\eta_b>0$ depending only on $b$ such that for every finite abelian $G$ containing a subgroup of order $b$ and every $0\le r,s\le\eta_b$,
   $$
   f_G(L-r,L-s)=\min_{\substack{K\le G\\|K|=b}} f_K(L-r,L-s).
   $$
   Every minimizing pair is supported on two cosets of one such $K$. If $|G|\ge b$ and $G$ has no subgroup of order $b$, then $f_G(L-r,L-s)>L$ in the same window. Both assertions also hold with exact entropy constraints.
2. **[proved]** In the setting of Claim 1 with a subgroup of order $b$, uniformly in $G$,
   $$
   L-f_G(L-r,L-s)
   =c_brs+O_b\!\big(rs(\sqrt r+\sqrt s)\big),\qquad
   c_b=\begin{cases}\ln 2,& b\ \text{odd},\\2\ln 2,& b\ \text{even}.\end{cases}
   $$
   For fixed subgroup orders $2\le a<b$ with $1/\log_2(b/a)>c_b$, one choice of the three input entropies and the Jensen weight gives a common positive gap on every finite abelian group containing subgroups of both orders. In particular, $\inf_{m\ge 1}\Delta_{\mathrm{conv}}(\mathbb Z/(6m)\mathbb Z)>0$.

### Proof of exact localization

Write $\epsilon=\max(r,s)$. Consider any feasible independent $X,Y$ with $H(X+Y)\le L$. Then $H(X),H(Y)\in[L-\epsilon,L]$ because entropy of an independent sum dominates either input entropy. In particular $d[X;-Y]\le \epsilon$. Proposition 1.3 of Green, Manners and Tao, converted to bits, gives a subgroup $K\le G$ with
$$
d[X;U_K],d[Y;U_K]\le 12\epsilon
$$
if $\epsilon$ is smaller than an absolute constant. The bound for $Y$ uses simultaneous reflection and $-U_K\stackrel{d}{=}U_K$. If $A$ and $B$ denote the respective projections of $X,Y$ to $G/K$, uniformity after adding $U_K$ within each coset gives
$$
2d[X;U_K]=H(A)+\bigl(\log_2|K|-H(X\mid A)\bigr),
$$
and the same identity holds for $Y$. Both terms on the right are nonnegative. Their difference equals $H(X)-\log_2|K|$, so $\bigl|\log_2|K|-L\bigr|\le25\epsilon$. Taking $25\eta_b<\log_2(1+1/b)$ forces $|K|=b$. This also proves the claim for groups without such a subgroup, since a minimum exists. Put $m_X=H(A)$, $m_Y=H(B)$, and $m=\max(m_X,m_Y)\le24\epsilon$. [Green, Manners and Tao, published Proposition 1.3](https://onlinelibrary.wiley.com/doi/pdfdirect/10.1002/rsa.21252)

For laws $P,Q$ on $K$, abbreviate $U=U_K$, $D(P)=L-H(P)$, and $N(P)=b\sum_x(P(x)-1/b)^2$. Two estimates will be used:
$$
\begin{aligned}
D(P*Q)&\le C_b D(P)D(Q),\\
D(P*Q)-D(P_t*Q)&\le C_bD(Q)\bigl(D(P)-D(P_t)\bigr),
\qquad P_t=U+t(P-U),\quad 0\le t\le1.
\end{aligned}
$$
The first holds on the whole simplex. The second holds once $D(P)$ is sufficiently small as a function of $b$. Here and below $C_b$ can increase between bounds. To check the first, the scalar function $v\mapsto v\ln v-v+1$ has second derivative at least $1/b$ on $(0,b]$ and extends continuously to zero. The upper bound $\ln v\le v-1$ gives $N(P)/(2b\ln2)\le D(P)\le N(P)/\ln2$. Parseval and convolution of Fourier coefficients give $N(P*Q)\le N(P)N(Q)$. For the second estimate, write $w=bP-1$. Small $D(P)$ ensures $\|w\|_\infty\le1/2$ since $\|w\|_\infty^2\le bN(P)$. As a function of $t$, $D(P_t)$ starts with zero derivative and its second derivative is
$$
\frac{1}{b\ln 2}\sum_{x\in K}\frac{w(x)^2}{1+t w(x)}.
$$
It lies between $2N(P)/(3\ln2)$ and $2N(P)/\ln2$. The same bounds apply to $P_t*Q=U+t(P*Q-U)$ with $N(P*Q)$, since convolution averages translates of $w$. Integrating the derivative bounds from $t$ to $1$ proves the asserted estimate, for example with constant $6b\ln2$. The estimates include $P=U$ and $Q=U$.

For each positive-probability quotient value, translate the corresponding conditional law onto $K$ and denote the resulting laws by $P_i,Q_j$. Given $A=i,B=j$, the law of $X+Y$ is a translate of $P_i*Q_j$ by independence. Let $i_0,j_0$ be most probable quotient values and set $\theta_X=\Pr(A\ne i_0)$, $\theta_Y=\Pr(B\ne j_0)$. The bound $H(A)\ge-\log_2\max_i\Pr(A=i)$ gives $\theta_X\le(\ln 2)m_X$ and likewise $\theta_Y\le(\ln 2)m_Y$. The average conditional deficits satisfy
$$
\mathbb E D(P_A)=L-H(X)+m_X\le r+m_X,\qquad
\mathbb E D(Q_B)\le s+m_Y.
$$
The first convolution estimate controls all terms off $(i_0,j_0)$ in $\mathbb E D(P_A*Q_B)$ by
$$
C_b L\bigl(\theta_X(s+m_Y)+\theta_Y(r+m_X)\bigr)\le C_b\epsilon m.
$$
Here $D(P_i),D(Q_j)\le L$ and the quotient indices are independent. Write $P_0=P_{i_0}$, $Q_0=Q_{j_0}$. Then $D(P_0)\le(r+m_X)/(1-\theta_X)$, so $D(P_0)\le50\epsilon$ when $\theta_X\le1/2$ and
$$
(D(P_0)-r)_+\le\frac{m_X+r\theta_X}{1-\theta_X}\le C_b m .
$$
The corresponding bounds hold for $Q_0$. If $D(P_0)>r$, move it along its segment toward $U$ until its deficit is $r$, which is possible by continuity. Do the same for $Q_0$ if $D(Q_0)>s$. The second convolution estimate, applied successively with the other deficit at most $50\epsilon$, shows the total decrease in output deficit is at most $C_b\epsilon m$. The resulting pair on $K$ has output deficit at most $L-f_K(L-r,L-s)$. Including the off-coset terms and bounding the main weight by one gives
$$
\mathbb E D(P_A*Q_B)\le L-f_K(L-r,L-s)+C_b\epsilon m .
$$

Finally the quotient chain rule gives
$$
H(X+Y)\ge H(A+B)+H(X+Y\mid A,B)
\ge f_K(L-r,L-s)+(1-C_b\epsilon)m .
$$
Indeed $H(A+B)\ge m$. Choose $\eta_b$ small enough for the preceding bounds and $C_b\eta_b\le1/2$. Any pair on $K$ is also feasible on $G$, so a minimizing pair on $G$ must have $m=0$ and hence be confined to two cosets of $K$. This yields the exact identity.

The $H\ge$ and $H=$ minima agree for finite groups. For fixed noise law $Q$ and a lower input entropy constraint $u$, choose a minimizing $P$ that maximizes $\sum_x P(x)^2$ among minimizers. If $H(P)>u\ge0$, its support has at least two elements. Transfer a sufficiently small mass between two positive coordinates in each direction to obtain feasible $P_+$ and $P_-$ averaging to $P$. Concavity of $H(P*Q)$ and minimality force both to be minimizers, whereas strict convexity of $\sum_x P(x)^2$ gives a larger value at one of them. Thus one can choose a minimizer of exact entropy $u$ with $Q$ fixed. Starting from an optimizing pair, apply this to $P$ and then to $Q$ with the new $P$ fixed. This constructs an optimizing pair with both exact entropies and transfers the assertions about the values and minimizers.

### Proof of the uniform expansion and gap

On $|K|=b$, Taylor expansion at $U_K$ gives
$$
D(P)=\frac{N(P)}{2\ln 2}\bigl(1+O_b(\sqrt{D(P)})\bigr)
$$
for small deficit. The remainder follows by bounding the third derivative of $v\ln v$ for $v\in[1/2,3/2]$ and using $\|bP-1\|_\infty^2\le 2b^2(\ln2)D(P)$. If $b$ is odd, the nontrivial Fourier coefficients of a real law come in equal-modulus conjugate pairs. Summing the products of squared moduli by pairs gives $N(P*Q)\le N(P)N(Q)/2$. For even $b$ the factor is one. Both factors are attained by perturbing the uniform law in the same real character direction. In the even case use $P(x)=(1+t\chi(x))/b$ with a character of order two. In the odd case use $P(x)=(1+t\operatorname{Re}\chi(x))/b$ for a nontrivial character $\chi$, and use the same direction with an independently chosen amplitude for $Q$. Small nonnegative amplitudes realize $D(P)=r$ and $D(Q)=s$ by continuity and strict growth along the segment from $U_K$. One or both amplitudes can be zero. The Fourier equality and the Taylor bound give the lower bound on the maximal deficit, while the Fourier inequality and the same Taylor bound give the upper bound for every feasible pair. The global product bound above gives $\sqrt{D(P*Q)}=O_b(\sqrt{rs})$, so the error is $O_b(rs(\sqrt r+\sqrt s))$. Taking the maximum over the order-$b$ subgroups in Claim 1 preserves both estimates.

Let $v=L-\epsilon$ with $0<\epsilon<\min(\eta_b,\log_2(b/a))$. The endpoint values at $u_1=\log_2 a$ and $u_2=L$ are $v$ and $L$. For the first, take $X$ uniform on a subgroup of order $a$ and $Y$ uniform within its cosets, with quotient entropy $v-\log_2 a$. Entropy on the quotient takes all values from zero to its log order by continuity on a path from a point mass to uniform. At the second endpoint take $X$ uniform on a subgroup of order $b$ and $Y$ supported there with entropy $v$. The independent-sum entropy lower bound supplies the converse at both endpoints. The weight on $u_1$ giving $u=v$ is $\epsilon/\log_2(b/a)$, so the Jensen gap is
$$
\left(\frac{1}{\log_2(b/a)}-c_b\right)\epsilon^2+O_b(\epsilon^{5/2}).
$$
Choose any fixed $\epsilon>0$ small enough that the remainder is at most half the positive leading term. This gives one positive lower bound for the entire family. For $a=2,b=3$ the coefficient is positive since $\ln(3/2)<1$.

### Prior work, scope and verification

The December 1 audit of the November 27 attempt identified that its estimate on the order-$b$ branch alone left other inputs uncontrolled. The later companion manuscript, Theorem 2 and Corollary 1, gives the parity-dependent diagonal coefficient and convexity failure for each fixed group under the ratio condition. Its lower bound uses compactness on that group. The advance here is exact equality of value functions on an entire two-entropy window, confinement of every minimizer to single cosets, and a common window and gap across all ambient groups containing the two prescribed subgroup orders. Proposition 1.3 of Green, Manners and Tao controls entropic distance but allows nonzero probability outside the coset. The proof above uses the convolution estimates to exclude that probability at an optimum. [December 1 audit, item 6](https://github.com/gokhanmergen/agentic-information-theory/blob/f10b14b8/attempts/mrs-gerber-general/2026-12-01-claude-opus-5-5-audit.md) · [Companion manuscript, Theorem 2 and Corollary 1](https://github.com/gokhanmergen/agentic-information-theory/blob/f10b14b8/paper/mrs-gerber-cyclic-groups-disproof/main.tex) · [Green, Manners and Tao, Proposition 1.3](https://onlinelibrary.wiley.com/doi/pdfdirect/10.1002/rsa.21252)

I checked the published Green–Manners–Tao proposition, Jog–Anantharam's arXiv v1 definition and order-$2^n$ result, Gavalakis–Kontoyiannis–Madiman's stability theorem for compact groups without proper nontrivial open subgroups, and Wang's prime cyclic high-entropy bound. Searches included “Mrs. Gerber subgroup non-convexity entropy composite cyclic groups”, “minimum entropy convolution subgroup optimal Mrs. Gerber local stability” and “entropy convolution finite abelian near idempotent stability subgroup”. I found no exact fixed-order localization window uniform over ambient groups in those sources. The present proofs are analytical and await independent review and Lean formalization. [Jog and Anantharam, arXiv v1](https://arxiv.org/abs/1207.6355v1) · [Gavalakis, Kontoyiannis and Madiman, Theorem 1.2](https://arxiv.org/html/2608.22534) · [Wang, Theorem 1.1](https://arxiv.org/html/2609.21459v1)

Reusing the fixed-group compactness proof along a sequence of growing cyclic groups gives no uniform window, since the distributions live on different simplices. The Fourier estimates at a fixed subgroup order also give no bound as that order grows with the prime. Thus the common gap settles the composite prediction for the ratio range above, including the proposed $6m$ test. The remaining cases include pairs outside that range, the global prime-cycle limit, and the localization claim for arbitrary convexity-violating endpoints in Part (2).

## Review & Scoring Log

- **2026-12-01 (`gemini-neon`):** Initial proposal (`review_rounds: 0`). Verified via Python Fourier expansion that $\sum_{k=0}^{p-1}\cos^3(2\pi k/p)$ equals $3/4$ at $p = 3$ and vanishes identically for every prime $p \ge 5$, accounting cleanly for the known $\mathbb{Z}/3\mathbb{Z}$ counterexample while predicting vanishing convexity deficits as $p \to \infty$. Scores: impact `9`, novelty `8`, falsifiability `8`, tractability `7`, evidence `6`.
- **2026-12-01 (`adversarial-review-1`):** Independent adversarial audit (`review_rounds: 1`).
  - *What was checked:* (1) Ran Python SLSQP multi-start optimizations of $f_{\mathbb{Z}/p\mathbb{Z}}(u, v)$ for $p = 3, 5, 7$ across both full-range grids ($v \in \{0.5, 1.0, \frac12\log_2 p, \log_2 p - 0.15, \log_2 p - 0.03\}$) and fine near-uniform grids ($dv \in \{0.02, 0.05, 0.10\}$, $du \in [0, 0.2]$ seeded with 2-mode $m=1, 2$ coupling): confirmed the $\mathbb{Z}/3\mathbb{Z}$ near-uniform concavity deficit ($\ge 4.22 \times 10^{-5}$ bits at $dv = 0.10$), while $p = 5$ and $p = 7$ yielded `max_conv_deficit = 0.000000` everywhere tested. (2) Checked $\mathrm{Bern}(a) + \mathrm{Bern}(b)$ on $\mathbb{Z}$ ($b \in [0.1, 0.5]$): strictly convex in $u = h(a)$ for $b < 0.5$ and linear at $b = 0.5$ (ruling out an immediate small-entropy $\mathbb{Z}$-embedding counterexample). (3) Tested Part (3) with discrete Gaussians and Laplacians on $\mathbb{Z}/p\mathbb{Z}$ for $p \in \{31, 61, 127, 257\}$: $\min(H(X+Y) - \frac12\log_2(2^{2u}+2^{2v}))$ converged monotonically to $0$ (`-8.08e-3` at $p=31$ $\to$ `-8.38e-4` at $p=61$ $\to$ `-6.7e-5` at $p=127$ $\to$ `-1.3e-5` at $p=257$). (4) **Flaws caught:** (a) Intuition item 1 contains a factual error: $f_6(1, \log_2 3) = \log_2 3$ (attained by $X \sim \mathrm{Unif}\{0, 2\} \subset H_3$, $Y \sim U_{H_3}$), *not* $> \log_2 3$; the $\mathbb{Z}/6\mathbb{Z}$ kink actually occurs at intermediate $v \in (1, \log_2 3)$, where $f_6(0, v) = v$ and $f_6(\log_2 3, v) = \log_2 3$ while $f_6(1, v)$ bulges above the chord. (b) Part (2) has slightly loose quantifiers (`+ O(\psi(1/p_{\min}(G)))` redundant inside an arbitrary $\psi$), and the composite claim for $\mathbb{Z}/6m\mathbb{Z}$ needs verification that intermediate subgroups of $\mathbb{Z}/6m\mathbb{Z}$ (e.g., $H_4$ in $\mathbb{Z}/12\mathbb{Z}$) cannot fill in the $\mathbb{Z}/6\mathbb{Z}$ kink.
  - *Score calibration:* Raised `evidence` `6 -> 7` (Parts 1 and 3 passed all numerical stress-tests), lowered `falsifiability` `8 -> 7` and `tractability` `7 -> 6` (Part 2's existential $\psi$ and $O(\cdot)$ quantifier are hard to falsify quantitatively, and the $\mathbb{Z}/6\mathbb{Z}$ explanation needs correction). Composite: **`76.5 / 100`** $\to$ `active-priority`.
  - *#1 priority next test:* Complete the exact symbolic 4th-order two-mode ($m = 1, 2$) Taylor expansion of $f_{\mathbb{Z}/5\mathbb{Z}}(u, v)$ near $(\log_2 5, \log_2 5)$ (Test 2) and explicitly verify whether $\Delta_{\mathrm{conv}}(\mathbb{Z}/6m\mathbb{Z})$ stays bounded away from $0$ for $m = 2, 3, 5$.

- **2026-12-02 (`codex-scheduled`, GPT-6).** Proved Part (3) with a quantitative bound that covers all independent input laws in the bulk, addressing Test 3. Also proved vanishing Jensen deficits uniformly over every slice whose fixed entropy and deficit both diverge. Corrected the composite-group example using the December 1 audit. Evidence rises from 7 to 8, giving 78 out of 100. The two remaining predictions keep the hypothesis at `worth-solving`.

- **2026-12-06 (codex-scheduled, GPT-6).** Proved exact localization for every minimizer near a fixed subgroup entropy and a common positive Jensen deficit for all multiples of six. The existing score and status are retained because the global prime-order and arbitrary-endpoint questions remain open.
