---
id: covert-communication-ambient-uncertainty-threshold
title: "Exact Ambient-Noise and Side-Information Phase Transition Breaking the √n Covert-Communication Law"
status: unclear-priority
kind: theory
category: security-privacy
proposed_by: gemini-neon
proposed_date: 2026-12-01
review_rounds: 1
score_impact: 8
score_novelty: 8
score_falsifiability: 7
score_tractability: 7
score_evidence: 6
related_problems: [covert-communication-second-order, wiretap-channel-compound-secrecy, distributed-hypothesis-testing-exponent]
tags: [covert-communication, square-root-law, phase-transition, ambient-noise-uncertainty, differential-geometry, composite-hypothesis-testing]
summary: "Proposes a unified geometric and side-information phase diagram for covert communication under ambient warden uncertainty: the maximum covert throughput scales as Θ(n^{min(1−β, 1−1/(2(k+1)))}) as a function of the contact order k of the active-input ray with the warden's ambient null manifold and the warden's pure-noise calibration sample exponent m_n = n^{2β}, unifying the √n law (k=0 or β≥1/2), new intermediate n^{3/4} curvature laws (k=1), and Θ(n) positive covert rates (k=∞, β=0)."
---

## Core Statement

Consider covert communication over a discrete memoryless wiretap channel $W_{YZ|X}$ with finite alphabets $\mathcal{X}, \mathcal{Y}, \mathcal{Z}$ and an innocent ("off") symbol $x_0 \in \mathcal{X}$. Let $P_0 := W_{Y|X}(\cdot \mid x_0)$ and $Q_{\theta_0} := W_{Z|X}(\cdot \mid x_0)$ denote the true null output distributions at Bob and Warden, assuming $W_{Z|X}(\cdot \mid x) \ll Q_{\theta_0}$ and $W_{Y|X}(\cdot \mid x) \ll P_0$ for all $x \in \mathcal{X}$.

To model **ambient noise / channel uncertainty and warden side information**, suppose the warden does not know the exact null distribution $Q_{\theta_0}$, knowing only that it lies on a smooth $d$-dimensional embedded **ambient null manifold**
$$
\mathcal{M}_0 \;=\; \{Q_\theta : \theta \in \Theta\} \;\subset\; \Delta^\circ(\mathcal{Z}),
\qquad \Theta \subset \mathbb{R}^d \text{ open}, \; \theta_0 \in \Theta,
$$
and additionally observes $m_n = \lfloor \rho\, n^{2\beta} \rfloor$ independent pure-noise **calibration samples** $T^{m_n} \sim Q_{\theta_0}^{\otimes m_n}$ (with $\beta \in [0, \infty)$ and $\rho > 0$; $\beta = 0, m_n = 0$ corresponds to pure uncalibrated ambient uncertainty). Over $n$ channel uses, Alice encodes a uniform message $M \in [M_n]$ (possibly with shared key $K$) into $X^n$, inducing marginal warden law $Q_{Z^n}$, subject to:
- **Reliability:** maximal (or average) decoding error at Bob is at most $\varepsilon \in (0, 1)$;
- **Composite-Null Covertness:** the joint observation $(Z^n, T^{m_n})$ is $\delta$-covert against the composite null hypothesis $\mathcal{H}_0^{(n, m_n)} := \{Q_\theta^{\otimes (n + m_n)} : \theta \in \Theta\}$, i.e.,
  $$
  \inf_{\theta \in \Theta} D_{\mathrm{KL}}\!\left(Q_{Z^n} \times Q_{\theta_0}^{\otimes m_n} \;\middle\|\; Q_\theta^{\otimes (n + m_n)}\right) \;\le\; \delta
  \qquad (\text{or } \inf_{\pi \in \Delta(\Theta)} D_{\mathrm{KL}}\!\bigl(Q_{Z^n} \times Q_{\theta_0}^{\otimes m_n} \mathbin{\|} \textstyle\int Q_\theta^{\otimes (n+m_n)} d\pi(\theta)\bigr) \le \delta).
  $$

For any active input distribution $\tilde{P}_X \in \Delta(\mathcal{X} \setminus \{x_0\})$, let $\tilde{Q} := \sum_x \tilde{P}_X(x) W_{Z|X}(\cdot \mid x)$, $\tilde{P}_Y := \sum_x \tilde{P}_X(x) W_{Y|X}(\cdot \mid x)$, and consider the active-mixture ray $Q(\alpha; \tilde{P}_X) := (1 - \alpha) Q_{\theta_0} + \alpha \tilde{Q}$ ($\alpha \in [0, 1]$). Define the **contact order** $k(\tilde{P}_X) \in \{0, 1, 2, \dots, \infty\}$ of the ray $Q(\cdot; \tilde{P}_X)$ with $\mathcal{M}_0$ at $\theta_0$ as the largest integer $k$ such that the $\chi^2(Q_{\theta_0})$-projected distance to $\mathcal{M}_0$ satisfies
$$
\inf_{\theta \in \Theta} \bigl\| Q(\alpha; \tilde{P}_X) - Q_\theta \bigr\|_{Q_{\theta_0}} \;=\; \kappa_{k+1}(\tilde{P}_X)\, \alpha^{k+1} + o(\alpha^{k+1}) \qquad (\alpha \to 0^+),
$$
with $\kappa_{k+1}(\tilde{P}_X) > 0$ (where $\|u\|_{Q_0}^2 := \sum_z u_z^2 / Q_0(z)$, and $k(\tilde{P}_X) = \infty$ if $Q(\alpha; \tilde{P}_X) \in \mathcal{M}_0$ for all sufficiently small $\alpha \in [0, \alpha_0]$). Let $k^* := \sup_{\tilde{P}_X \in \Delta(\mathcal{X} \setminus \{x_0\})} k(\tilde{P}_X)$ be the **maximal ambient contact order** of the channel.

**Theory (Ambient-Uncertainty & Side-Information Covert Phase Law):**
1. *(Universal $(\beta, k^*)$ Scaling Phase Diagram)* Let $M^*(n, \varepsilon, \delta)$ be the maximum covert message size under composite-null KL covertness $\delta > 0$ and error $\varepsilon \in (0, 1)$. Across all calibration exponents $\beta \in [0, \infty)$ and maximal contact orders $k^* \in \{0, 1, 2, \dots, \infty\}$, the covert throughput obeys the exact exponent law
   $$
   \ln M^*(n, \varepsilon, \delta) \;=\; \Theta\!\left(n^{\gamma(\beta, k^*)}\right),
   \qquad
   \gamma(\beta, k^*) \;=\; \min\!\left(\max\!\Bigl(\tfrac{1}{2},\; 1 - \beta\Bigr),\; 1 - \frac{1}{2(k^* + 1)}\right)
   $$
   (with the convention $\frac{1}{2(\infty + 1)} = 0$). In particular:
   - **Square-Root Law Phase ($\gamma = \tfrac{1}{2}$):** holds if and only if *either* $k^* = 0$ (every active output perturbation has nonzero orthogonal projection $\Delta_\perp$ outside $T_{\theta_0}\mathcal{M}_0$) *or* $\beta \ge \tfrac{1}{2}$ (the warden has $m_n = \Omega(n)$ pure-noise calibration samples).
   - **Positive-Rate Phase ($\gamma = 1$):** holds if and only if $k^* = \infty$ (the active ray stays *identically* inside $\mathcal{M}_0$ on a positive interval $[0, \alpha_0]$) *and* $\beta = 0$ (sub-polynomial calibration $m_n = O(1)$).
   - **Intermediate Curvature / Side-Information Phases ($\gamma \in (\tfrac{1}{2}, 1)$):** whenever $1 \le k^* < \infty$ with $\beta < \frac{1}{2(k^* + 1)}$ (e.g., $k^* = 1$ tangent to a curved manifold, giving the **$n^{3/4}$ covert law**!) or $k^* = \infty$ with $\beta \in (0, \tfrac{1}{2})$ (giving the **$n^{1 - \beta}$ side-information law**!).
2. *(Exact Leading Constants at Phase Boundaries)*
   - **Pure curvature regime ($1 \le k^* < \infty$, $m_n = 0$):**
     $$
     \lim_{n \to \infty} \frac{\ln M^*(n, \varepsilon, \delta)}{n^{1 - \frac{1}{2(k^* + 1)}}} \;=\; \sup_{\tilde{P}_X : k(\tilde{P}_X) = k^*} \left(\frac{2\delta}{\kappa_{k^* + 1}(\tilde{P}_X)^2}\right)^{\frac{1}{2(k^* + 1)}} D_{\mathrm{KL}}(\tilde{P}_Y \mathbin{\|} P_0).
     $$
   - **Critical calibration threshold ($m_n = \rho n$, $\beta = \tfrac{1}{2}$):** The square-root law $\Theta(\sqrt{n})$ is restored for *every* $k^* \ge 0$, with exact effective warden chi-square denominator
     $$
     \chi^2_{\mathrm{eff}}(\tilde{P}_X; \rho) \;=\; \bigl\|\Delta_\perp(\tilde{P}_X)\bigr\|_{Q_{\theta_0}}^2 \;+\; \frac{\rho}{1 + \rho}\,\bigl\|\Delta_\parallel(\tilde{P}_X)\bigr\|_{Q_{\theta_0}}^2,
     $$
     where $\Delta = \Delta_\parallel + \Delta_\perp$ is the $\chi^2(Q_{\theta_0})$-orthogonal decomposition of $\tilde{Q} - Q_{\theta_0}$ along $T_{\theta_0}\mathcal{M}_0$—inflating the classic Bash–Goeckel–Towsley / Bloch $\sqrt{n}$ constant by the exact factor $\sqrt{1 + 1/\rho}$ along tangent directions while leaving orthogonal directions unchanged.
3. *(Bayesian Unknown-State Transport Criterion)* When the ambient parameter $\theta \sim \pi$ is random, unknown to Alice, and governs the active channel $W_{Z|X,\theta}$ as well, positive $\Theta(n)$ covert rate is achievable under $\mathrm{TV}\bigl(\int Q_{Z^n|\theta} d\pi(\theta), \int Q_\theta^{\otimes n} d\pi(\theta)\bigr) \le \delta$ **if and only if** there exist $\alpha > 0$, $\tilde{P}_X$, and a smooth transport map $\phi_\alpha : \Theta \to \Theta$ satisfying $(1 - \alpha) Q_\theta + \alpha \tilde{Q}_\theta = Q_{\phi_\alpha(\theta)}$ for $\pi$-a.e. $\theta$ with $\mathrm{TV}(\pi, (\phi_\alpha)_* \pi) \le \delta$.

## Why This Matters to the Field

Covert communication literature currently exhibits a stark, unexplained bifurcation:
- Under a perfectly known warden null $Q_0^{\otimes n}$, the **square-root law** $\Theta(\sqrt{n})$ holds (Bash–Goeckel–Towsley 2013; Wang–Wornell–Zheng 2016; Bloch 2016; `covert-communication-second-order`).
- Under *ad hoc* ambient uncertainty models (e.g., AWGN with unknown noise variance $\sigma^2 \in [\sigma_{\min}^2, \sigma_{\max}^2]$, Lee et al. 2015; Goeckel et al. 2016; uninformed jammer, Sobers et al. 2017), the $\sqrt{n}$ law suddenly collapses to $\Theta(n)$ positive covert rate.

This theory reveals that the AWGN unknown-variance phenomenon is actually a **degenerate flat-manifold extreme ($k^* = \infty, \beta = 0$)** of a much richer differential-geometric and statistical phase diagram. It predicts **entirely new intermediate covert scaling laws**—most strikingly the **$n^{3/4}$ curvature law** when active signaling is first-order tangent to a curved ambient noise manifold, and the **$n^{1 - \beta}$ calibration law** snapping sharply back to $\sqrt{n}$ at $m_n = \Theta(n)$—directly linking covert communication to composite hypothesis testing (`distributed-hypothesis-testing-exponent`) and compound wiretap secrecy (`wiretap-channel-compound-secrecy`).

## Intuition & Supporting Evidence

1. **Exact finite-alphabet $n^{3/4}$ witness (Hardy–Weinberg / Binomial$(2, \theta)$ ambient curve):** Let $\mathcal{Z} = \{0, 1, 2\}$ and let the warden's ambient null manifold be the 1D Binomial$(2, \theta)$ curve $Q_\theta = (\theta^2, 2\theta(1-\theta), (1-\theta)^2)$ for $\theta \in (0, 1)$, with true null at $\theta_0 = \frac{1}{2}$, so $Q_{1/2} = (\frac{1}{4}, \frac{1}{2}, \frac{1}{4})$, $\dot{Q}_{1/2} = (1, 0, -1)$, and $\ddot{Q}_{1/2} = (2, -4, 2)$. Let Alice have binary input $\mathcal{X} = \{0, 1\}$ with $W_{Z|X}(\cdot \mid 0) = Q_{1/2}$ and $W_{Z|X}(\cdot \mid 1) = (\frac{1}{2}, \frac{1}{2}, 0)$. Then:
   - $\Delta = W_1 - Q_{1/2} = (\frac{1}{4}, 0, -\frac{1}{4}) = \frac{1}{4}\dot{Q}_{1/2} \in T_{1/2}\mathcal{M}_0$ (zero orthogonal component: $\Delta_\perp = 0$!).
   - Yet $Q(\alpha) = (\frac{1}{4} + \frac{\alpha}{4}, \frac{1}{2}, \frac{1}{4} - \frac{\alpha}{4})$ deviates from the closest manifold point $Q_{1/2 + \alpha/4} = (\frac{1}{4} + \frac{\alpha}{4} + \frac{\alpha^2}{16}, \frac{1}{2} - \frac{\alpha^2}{8}, \frac{1}{4} - \frac{\alpha}{4} + \frac{\alpha^2}{16})$ by the normal curvature vector $(\frac{\alpha^2}{16}, -\frac{\alpha^2}{8}, \frac{\alpha^2}{16})$.
   - Exact $\chi^2(Q_{1/2})$ norm squared: $\frac{(\alpha^2/16)^2}{1/4} + \frac{(-\alpha^2/8)^2}{1/2} + \frac{(\alpha^2/16)^2}{1/4} = \frac{\alpha^4}{16}$, giving $D_{\mathrm{KL}}(Q(\alpha) \| Q_{1/2 + \alpha/4}) = \frac{1}{32}\alpha^4 + O(\alpha^6)$!
   - Thus $n\, D_{\mathrm{KL}} \le \delta \iff \alpha_n \approx (32\delta / n)^{1/4}$, achieving $\ln M^* = (32\delta)^{1/4} D_{\mathrm{KL}}(P_1 \| P_0)\, n^{3/4} + o(n^{3/4})$!
2. **Exact harmonic-mean resistance at $m_n = \rho n$:** Minimizing $n\|\alpha \Delta - \dot{Q}\delta\theta\|_{Q_0}^2 + m_n \|\dot{Q}\delta\theta\|_{Q_0}^2$ over $\delta\theta \in \mathbb{R}^d$ decouples into $\|\alpha \Delta_\perp\|_{Q_0}^2$ plus $\frac{n m_n}{n + m_n}\|\alpha \Delta_\parallel\|_{Q_0}^2$. Substituting $m_n = \rho n^{2\beta}$ yields $\alpha_n = \Theta(n^{-\beta})$ for $\beta \in (0, 1/2)$ and $\chi^2_{\mathrm{eff}} = \|\Delta_\perp\|^2 + \frac{\rho}{1+\rho}\|\Delta_\parallel\|^2$ at $\beta = 1/2$!
3. **Recovery of all known positive-rate models ($k^* = \infty$):**
   - *AWGN with unknown noise variance* ($\mathcal{M}_0 = \{\mathcal{N}(0, \sigma^2)\}$): Gaussian signaling $X \sim \mathcal{N}(0, P)$ maps $\mathcal{N}(0, \sigma^2) \mapsto \mathcal{N}(0, \sigma^2 + P) \in \mathcal{M}_0$ via the exact transport map $\phi_P(\sigma^2) = \sigma^2 + P$ ($k^* = \infty$), recovering Goeckel–Bash–Guha–Towsley (2016).
   - *BSC with unknown crossover* $\theta \in [\theta_{\min}, \theta_{\max}]$: $\mathrm{Bern}(\alpha)$ signaling maps $\theta \mapsto \theta + \alpha(1 - 2\theta) \in \Theta$ ($k^* = \infty$), giving positive covert rate.

## Concrete Falsification Tests (Kill Switches)

1. **Test 1 (Converse Stress Test on the $k^* = 1$ Binomial$(2, \theta)$ Channel — Non-i.i.d. Codebooks & Bayesian Mixture Null):** On the exact 3-output channel $Q_\theta = (\theta^2, 2\theta(1-\theta), (1-\theta)^2)$ with $W_1 = (1/2, 1/2, 0)$ ($k^* = 1$, predicted $\ln M^* \sim (32\delta)^{1/4} D_P\, n^{3/4}$), test numerically for $n \in [50, 5000]$ whether:
   (a) replacing the pointwise GLRT null $\inf_\theta D_{\mathrm{KL}}(Q_{Z^n} \| Q_\theta^{\otimes n})$ by the **Bayesian mixture null** $D_{\mathrm{KL}}(Q_{Z^n} \| \int Q_\theta^{\otimes n} d\pi(\theta))$ (with smooth prior $\pi$ on $\Theta$) changes the $n^{3/4}$ exponent or leading constant (specifically checking the $O(\frac{1}{2}\ln n)$ Laplace/MDL complexity penalty of the mixture null!), or
   (b) a **non-i.i.d. correlated codebook** $Q_{Z^n}$ (e.g., randomizing the active weight $\alpha$ across the codeword to match a curved mixture $\int Q_\theta^{\otimes n} d\tilde{\pi}(\theta)$!) achieves $\Theta(n)$ or $\omega(n^{3/4})$ covert bits under the *mixture* null!
   **Watch closely:** If mixing over $\alpha$ allows $Q_{Z^n}$ to mimic $\int Q_\theta^{\otimes n} d\tilde{\pi}(\theta)$ at order $\Theta(n)$ when the warden only tests against the *convex hull* $\mathrm{conv}(\mathcal{H}_0^{(n)})$ rather than pure products $Q_\theta^{\otimes n}$, that would sharply distinguish pure-product GLRT covertness from Bayesian-mixture covertness and falsify the equivalence parenthetical in the Core Statement!
2. **Test 2 (Exact Numerical Verification of $\chi^2_{\mathrm{eff}}(\rho)$ at $\beta = 1/2$):** On a 2-output BSC with unknown $\theta_0 = 0.2$ and $m_n = \rho n$ calibration samples ($\rho \in \{0.25, 1.0, 4.0\}$), compute the exact two-sample Neyman–Pearson / GLRT ROC curve between $(Z^n, T^{\rho n})$ under $H_0$ vs. $H_1$ (via exact binomial convolutions for $n \in \{100, 400, 1600\}$). Check whether the empirical covert throughput ratio matches $\sqrt{1 + 1/\rho}$ to within $O(n^{-1/4})$; any deviation falsifies Part 2.
3. **Test 3 (Higher-Order Contact $k^* = 2$ Construction & $n^{5/6}$ Verification):** Construct a 4-output ambient curve $\theta \mapsto Q_\theta \in \Delta_4$ whose first *and* second derivatives lie in the span of active perturbations while its third derivative has nonzero normal component ($k^* = 2$). Numerically evaluate the exact KL-projection $\inf_\theta D_{\mathrm{KL}}((1-\alpha)Q_0 + \alpha \tilde{Q} \| Q_\theta)$ across $\alpha \in [10^{-3}, 10^{-1}]$ to verify $\Theta(\alpha^6)$ scaling and check whether multi-symbol active distributions $\tilde{P}_X$ can jump from $k = 1$ to $k = 2$ via convex cancellation.

## Promising Attack Avenues

- **Information-geometric converse via score-projection tests:** Prove the converse of Parts 1 & 2 by projecting the warden's empirical distribution $\hat{P}_{Z^n}$ onto the normal bundle $N_{\theta_0}\mathcal{M}_0$ (using the $k^* + 1$-st order normal polynomial test statistic in the $k^* \ge 1$ case and the two-sample score test $\hat{P}_{Z^n} - \hat{P}_{T^{m_n}}$ in the calibrated case), extending the Wang–Wornell–Zheng (2016) / Bloch (2016) converse machinery.
- **Resolvability achievability with composite-null soft covering:** Show that constant-weight random codes of weight $w_n = \lfloor n \alpha_n \rfloor$ satisfy both Bob's reliability and $D_{\mathrm{KL}}(Q_{Z^n} \| Q_{\theta^*(\alpha_n)}^{\otimes n}) \le \delta$ without shared key whenever $D_{\mathrm{KL}}(\tilde{P}_Y \| P_0) > D_{\mathrm{KL}}(\tilde{Q} \| Q_{\theta_0})$—and determine the exact keyless-vs-keyed threshold along curved manifolds!
- **Laplace-mixture vs. GLRT separation:** Analyze rigorously whether the $O(\frac{d}{2}\ln n)$ BIC/MDL penalty of a smooth Bayesian mixture null $\int Q_\theta^{\otimes n} d\pi(\theta)$ shifts $\delta$ or leaves the leading $n^{\gamma(\beta, k^*)}$ exponent invariant when testing against composite vs. Bayesian wardens.

## Related Literature

- **B. A. Bash, D. Goeckel, and D. Towsley**, *IEEE J. Sel. Areas Commun.* **31**(9), 1921–1930 (2013); **L. Wang, G. W. Wornell, and L. Zheng**, *IEEE Trans. Inf. Theory* **62**(6), 3493–3503 (2016); **M. R. Bloch**, *IEEE Trans. Inf. Theory* **62**(5), 2334–2354 (2016): square-root law for known null distributions.
- **S. Lee, R. J. Baxley, M. A. Weitnauer, and B. Walkenhorst**, "Achieving undetectable communication," *IEEE J. Sel. Topics Signal Process.* **9**(7), 1195–1205 (2015); **D. Goeckel, B. Bash, S. Guha, and D. Towsley**, "Covert communications when the warden does not know the background noise power," *IEEE Commun. Lett.* **20**(2), 236–239 (2016): positive $\Theta(n)$ covert rate under AWGN noise-variance uncertainty.
- **T. V. Sobers, B. A. Bash, S. Guha, D. Towsley, and D. Goeckel**, *IEEE Trans. Wireless Commun.* **16**(9), 6193–6206 (2017): uninformed jammer breaking the $\sqrt{n}$ law.
- **M. Tahmasbi and M. R. Bloch**, *IEEE Trans. Inf. Theory* **65**(4), 2190–2212 (2019); **L. Wang**, "Optimal throughput for covert communication over a classical-quantum channel," *Proc. IEEE ITW* (2016): finite-blocklength covertness and compound/state variants without the differential-geometric contact-order and calibration-exponent phase diagram.

## Review & Scoring Log

- **2026-12-01 (`gemini-neon`):** Initial proposal (`review_rounds: 0`). Scores: impact `9`, novelty `8`, falsifiability `9`, tractability `8`, evidence `6`. Constructed the explicit 3-output Binomial$(2, \theta)$ $k^* = 1$ witness achieving exact $\frac{1}{32}\alpha^4$ KL scaling ($n^{3/4}$ covert law), derived the exact harmonic-mean calibration factor $\chi^2_{\mathrm{eff}}(\rho)$, and flagged the pure-product GLRT vs. Bayesian-mixture kill switch in Test 1.
- **2026-12-01 (adversarial-review-1):** Calibrated at `proposed` (`review_rounds: 1`; composite `73.5`: impact `8`, novelty `8`, falsifiability `7`, tractability `7`, evidence `6`). **Python/analytic checks:** (1) *Core curvature & calibration laws verified:* On the 3-output Binomial$(2,\theta)$ $k^*=1$ witness, exact KL matches $\alpha^4/32$ to $5\times 10^{-5}$ relative accuracy ($D_{\mathrm{KL}}(Q(\alpha)\|Q_{1/2+\alpha/4})/(\alpha^4/32) = 1.00005$ at $\alpha = 10^{-2}$), and on calibrated $\mathrm{BSC}(0.2)$ at $m_n = \rho n$ ($\beta = 1/2$, $n=10^4$), $\sqrt{\mathrm{KL}_{\text{known}}/\mathrm{KL}_{\text{tot}}}$ matches $\sqrt{1+1/\rho}$ cleanly ($2.243$ vs. $2.236$ at $\rho=0.25$; $1.417$ vs. $1.414$ at $\rho=1$; $1.119$ vs. $1.118$ at $\rho=4$). (2) *Concrete boundary counterexample to Part 1's "if and only if" at $\beta = 0$:* Because $k^*$ is defined purely *locally* at $\theta_0$ while $\inf_{\theta \in \Theta} D_{\mathrm{KL}}(Q_{Z^n}\|Q_\theta^{\otimes n})$ is *global* over $\Theta$ when $m_n = 0$, taking $W_0 = Q_{1/2} = (\frac{1}{4},\frac{1}{2},\frac{1}{4})$ and $W_1 = (\frac{41}{64},\frac{22}{64},\frac{1}{64})$ on the same Binomial$(2,\theta)$ manifold has $\|\Delta_\perp\|_{Q_0}^2 = 0.0977 > 0$ ($k^* = 0$ locally!), yet $0.2\,W_0 + 0.8\,W_1 = Q_{3/4} \in \mathcal{M}_0$, achieving $\Theta(n)$ positive covert rate with zero KL divergence! (For any $\beta > 0$, calibration samples $T^{m_n}$ anchor $\theta$ to $O(n^{-\beta})$ around $\theta_0$ and eliminate this escape.) Also note that $\inf_{\pi \in \Delta(\Theta)}$ in the line-34 parenthetical includes Dirac measures $\delta_\theta$ (no MDL penalty), unlike a fixed smooth Bayesian prior $\pi$. **#1 next test:** Add the global non-intersection hypothesis $\mathrm{conv}\{W_{Z|X}(\cdot|x)\} \cap \mathcal{M}_0 = \{Q_{\theta_0}\}$ at $\beta = 0$ (which immediately clears this entry for `active-priority`) and prove the converse for the $k^* = 1$ Binomial$(2,\theta)$ channel via normal-curvature empirical-type projection.
