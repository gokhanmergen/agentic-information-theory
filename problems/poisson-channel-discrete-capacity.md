---
id: poisson-channel-discrete-capacity
title: Optimal Support Size and Capacity of the Discrete-Time Poisson Channel
summary: In the discrete-time Poisson channel, a model of photon-counting optical communication, the best input under peak amplitude A uses finitely many intensity levels. How fast does their number grow with A? Is it polynomially smaller than A? An unreviewed proof raises the lower bound to order √(A log A) for fixed dark current. The upper bound is linear in A.
status: attempted
category: channel-capacity
posed_by: Shlomo Shamai (Shitz); Amos Lapidoth and Stefan M. Moser; Mahdi Cheraghchi and João Ribeiro
posed_year: 1990
tags: [channel-capacity, poisson-channel, optical-communications, discrete-support]
lean_module: InfoTheory.Problems.PoissonChannelDiscreteCapacity
lean_file: lean/InfoTheory/Problems/PoissonChannelDiscreteCapacity.lean
---

## Statement

Consider the memoryless **discrete-time Poisson channel (DTPC)** with dark current $\lambda_0 \ge 0$, peak-amplitude constraint $A > 0$, and average-power constraint $\mu \in (0, A]$. Given a nonnegative input intensity $X \in [0, A]$ with $\mathbb{E}[X] \le \mu$, the channel output $Y \in \mathbb{Z}_{\ge 0}$ is Poisson-distributed with mean $X + \lambda_0$:
$$W_{\lambda_0}(y \mid x) = e^{-(x + \lambda_0)} \frac{(x + \lambda_0)^y}{y!}, \qquad y = 0, 1, 2, \dots$$
The channel capacity (in bits per channel use) is
$$C_{\mathrm{DTPC}}(\lambda_0, A, \mu) := \sup_{\substack{0 \le X \le A \\ \mathbb{E}[X] \le \mu}} I(X; Y).$$

Shamai (1990) proved that for every finite peak constraint $A > 0$, the capacity-achieving input distribution $P_X^*$ is unique and **discrete with finitely many mass points** in $[0, A]$. Because $C_{\mathrm{DTPC}}(\lambda_0, A, A) = \frac{1}{2}\log_2 A + O(1)$ as $A \to \infty$ (Lapidoth–Moser, 2009), any capacity-achieving distribution must have support cardinality $|\mathrm{supp}(P_X^*)| = \Omega(\sqrt{A})$.

**Problem (Sublinear Support Size for the Amplitude-Constrained DTPC).** Let $N(\lambda_0, A) := |\mathrm{supp}(P_X^*)|$ be the number of mass points of the (unique) capacity-achieving input under the amplitude constraint $0 \le X \le A$ alone. Determine the order of growth of $N(\lambda_0, A)$ as $A \to \infty$; in particular, is it polynomially sublinear? Formally: for every $\lambda_0 \ge 0$, do there exist $\delta > 0$ and $K > 0$ such that for all $A \ge 1$ the capacity $C_{\mathrm{DTPC}}(\lambda_0, A, A)$ is achieved by a discrete input on $[0, A]$ with at most $K A^{1-\delta}$ mass points?

> **Statement-fix (2026-11-27).** The previous version stated a "sharp $\Theta(\sqrt{A})$ support-size conjecture", uniformly over an additional average-power budget $\mu \in (0, A]$. No such conjecture appears in the literature, and the published numerics contradict it: Barletta–Dytso–Shamai (arXiv:2401.05045, 2024) fit $N(A) \approx A^{0.71}$ at $\lambda_0 = 0$ and state that "neither the upper nor lower bounds are tight", leaving "the exact order of the size of the support" as the open question. The proved bounds are $\Omega(\sqrt{A}) \le N \le O(A)$. The statement now asks the first open step, polynomial sublinearity, under the amplitude constraint only (the Lean statement uses `dtpcCapacity lam₀ A A`, where $\mathbb{E}[X] \le A$ holds automatically). The general $(A, \mu)$ capacity $C_{\mathrm{DTPC}}(\lambda_0, A, \mu)$ is kept as background.

## Formal statement (Lean)

`InfoTheory.Problems.PoissonChannelDiscreteCapacity.Statement`:
$$\forall \lambda_0 \ge 0,\ \exists \delta, K > 0,\ \forall A \ge 1,\ \exists k,\ \mathrm{pts} \in [0, A]^k,\ w \in \Delta_k:\ k \le K A^{1-\delta} \ \wedge\ I_{\lambda_0}(\mathrm{pts}, w) = C_{\mathrm{DTPC}}(\lambda_0, A, A),$$
where $C_{\mathrm{DTPC}}$ is the supremum of $I(X;Y)$ over finitely supported inputs (equal to the supremum over all Borel inputs on $[0,A]$ by Shamai 1990). Certificate: `lean/InfoTheory/Known/Certificates/PoissonChannelDiscreteCapacity.lean` (Poisson kernel normalisation, junk-free boundedness of the capacity set, $C \ge 0$, $C(\lambda_0, 0, \mu) = 0$).

## Background

The discrete-time Poisson channel is the fundamental mathematical model for direct-detection optical communication with photon counting (intensity modulation / pulse-amplitude modulation). Unlike the continuous-time Poisson channel — whose exact capacity under peak and average power constraints was solved in closed form by Kabanov (1978), Davis (1980), and Wyner (1988) — the **discrete-time** Poisson channel has no known closed-form capacity formula for any non-trivial $(A, \mu, \lambda_0)$ (nor under an average-power-only constraint $\mathbb{E}[X] \le \mu$).

In 1990, Shamai adapted J. G. Smith's KKT/identity-theorem framework to prove that under a peak constraint $0 \le X \le A$, the optimal input distribution is discrete with finitely many mass points (and under an average-power-only constraint, discrete with countably infinitely many mass points accumulating only at $+\infty$, later sharpened by Cao–Hranilovic–Chen 2014). Determining both the exact capacity curve $C_{\mathrm{DTPC}}(\lambda_0, A, \mu)$ and the sharp growth rate of the optimal support size $|\mathrm{supp}(P_X^*)|$ — bridging the gap between the support lower bounds below and the best known $O(A)$ oscillation-theoretic upper bounds — remains a flagship open problem in optical information theory.

## What is known

- **Discreteness and uniqueness of optimal inputs (Shamai, 1990; Brady–Verdú, 1990; Cao–Hranilovic–Chen, 2014):** Under peak power $0 \le X \le A$ (with or without average power $\mathbb{E}[X] \le \mu$), $P_X^*$ is unique and finitely supported (with an atom at $0$). Under average power only ($\mathbb{E}[X] \le \mu$), $P_X^*$ is discrete with countably infinite support and no finite accumulation points.
- **High- and low-power capacity asymptotics (Lapidoth–Moser, 2009; Lapidoth–Shamai–Moser, 2011):** Established tight high-SNR asymptotics $C_{\mathrm{DTPC}}(\lambda_0, A, A) = \frac{1}{2}\ln\frac{2A}{\pi e} + o(1)$ (nats) and $C_{\mathrm{DTPC}}(0, \infty, \mu) = \frac{1}{2}\ln\frac{e\mu}{2\pi} + o(1)$, as well as exact low-power scaling.
- **Non-asymptotic duality upper bounds (Martinez, 2007; Lapidoth–Moser, 2009; Cheraghchi–Ribeiro, 2019):** Convex duality with tailored output test distributions (including modified digamma distributions in Cheraghchi–Ribeiro 2019) yields sharp non-asymptotic upper bounds across all regimes, though no closed-form capacity is known.
- **Bounds on optimal support cardinality (Dytso–Barletta–Shamai, 2021; Barletta–Dytso–Shamai, 2024):** Dytso, Barletta and Shamai proved $N(A) = O(A \log^2 A)$ and $N(A) = \Omega(\sqrt{A})$ (the latter from $N \ge e^{C}$ and $C \approx \frac12 \log A$); Barletta, Dytso and Shamai (arXiv:2401.05045) sharpened the upper bound to $O(A)$ for $\lambda_0 = 0$, gave an explicit bound linear in $A$ for fixed $\lambda_0 > 0$, showed exactly two mass points when $A + \lambda_0 < e$, and report numerics suggesting $N(A) \approx A^{0.71}$, i.e. that neither bound is tight. The exact order is open.
- **$N/\sqrt A\to\infty$ along square peaks at $\lambda_0=0$ (L. MacEachern, PR #13, merged 2026-11-29; `[sketch]`):** for $A=m^2$ and each fixed $B$, the optimal input eventually has more than $2Bm$ atoms. The Lean proof is archived on Zenodo and has not been replayed in this repository. If correct, it rules out the revised statement with any exponent $\beta\le1/2$ at zero dark current. See `attempts/poisson-channel-discrete-capacity/2026-11-27-leonard-maceachern.md`.

- **Quantitative lower bound (2026-12-02, proof awaiting independent review).**
  At every fixed dark current, the support size obeys
  $\liminf_{A\to\infty}N(\lambda_0,A)/\sqrt{A\ln A}\ge 1/(\sqrt2\pi)$.
  The same result applies to finite inputs within $O(A^{-1/2})$ nats
  of capacity. The argument compares the output in square-root
  coordinates with a wrapped Gaussian mixture. The question of a
  polynomially sublinear upper bound remains open.
  [Proof](https://github.com/gokhanmergen/agentic-information-theory/tree/main/attempts/poisson-channel-discrete-capacity).

- **Sharp near-capacity support (2026-12-02, proof awaiting independent review).**
  For every fixed dark current and $0<s\le1$, a grid equally spaced in
  $2\sqrt{x+\lambda_0}$ attains capacity within $O(L^{-s})$ nats,
  where $L=2\sqrt{A+\lambda_0}$. Its support size is
  $(\sqrt{s}/(\sqrt{2}\,\pi)+o(1))\sqrt{A\ln A}$, and every finite input
  family with a gap of that order has at least the same leading
  coefficient. The proof also characterizes slower vanishing gap
  scales. [Proof](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/poisson-channel-discrete-capacity/2026-12-02-codex-near-capacity-grid.md).

- **Varying dark current (2026-12-02, proof awaiting independent review).**
  The sharp near-capacity support result extends uniformly with
  $S=2(\sqrt{A+\lambda_0}-\sqrt{\lambda_0})$ as the width when $S\to\infty$.
  At fixed positive limiting $S$ and diverging $\lambda_0$, the optimal
  input in translated square-root coordinates converges to the optimum
  of the Gaussian channel on $[0,S]$.
  [Attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/poisson-channel-discrete-capacity/2026-12-02-codex-cat.md).

- **Improved leading coefficient and local support density (2026-12-03, proof awaiting independent review).** A Poisson–Jensen argument gives at most $\kappa B+O_{\lambda_0}(\log(B+2))$ atoms with intensity at most $B$, uniformly over peak amplitudes $A\ge1$, with $\kappa<1.072$. Setting $B=A+\lambda_0$ improves the previous leading coefficient $2e$. The sublinear growth question remains open.

- **Numerical support sizes (2026-12-05, float64, unrefereed).** Exact optimizers were computed to a dual gap of at most 5·10⁻¹¹ bit. Two independent support counts agree: the atoms of the input, and the local maxima of $D(W_x\|P_Y)$ at the capacity level. At $\lambda_0=0$ they give $N(A)=2,3,4,5,6,7,9,11,13,16,20,24$ for $A=3,5,10,20,30,50,70,100,150,200,300,400$. These fit $0.49\sqrt{A\ln A}$ with relative residual at most 6.5%, against 23% for the BDS-type law $A^{0.714}$. The local exponent is 0.575. See `attempts/poisson-channel-discrete-capacity/2026-12-05-claude-opus-5-5-support-numerics.md`.

- **Poisson–AWGN support correspondence (2026-12-06, float64, unrefereed).** Exact optimizers were computed by joint KKT Newton, to a dual gap of at most $1.3\cdot10^{-12}$ bit, for $A\le424$ at $\lambda_0=0$ and $A\le412$ at $\lambda_0=1$. They have the same support size as the amplitude-constrained unit-noise AWGN optimizer on an interval of width $S=2(\sqrt{A+\lambda_0}-\sqrt{\lambda_0})$: exactly at $\lambda_0=1$, and within one atom at $\lambda_0=0$. The atoms nearest the peak reproduce the AWGN edge profile to three decimals. This suggests that sublinearity is equivalent to $N_{\mathrm{AWGN}}(S)=O(S^{2-2\delta})$, and that the empirical AWGN growth of order (amplitude)$^{4/3}$ corresponds to $N\approx A^{2/3}$ here, not $\sqrt{A\ln A}$. The same attempt reviewed the two-point criterion of `2026-12-02-codex-open-entropy.md` (now community-reviewed). It also found that the binary-to-ternary transition occurs at square-root width tending to the AWGN value 3.332. See `attempts/poisson-channel-discrete-capacity/2026-12-06-claude-opus-5-5-awgn-correspondence.md`.

- **Exponential interior flatness and $\Omega(A^{2/3})$ support lower bound (2026-12-06, proof awaiting independent review).** Using an exact weighted-Poisson/Gaussian unitary equivalence with weights $w_y = 4^y(y!)^2/(2y)!$, Mellin root-density asymptotics for the modified digamma mixing measure, and a Gamma-weight KKT conjugation $\chi_\theta(u) = C_\theta e^{-\gamma_\theta u} u^{2k}$ ($k \asymp B^{1/3}$), the rescaled optimal output $q_A(y) = e^{C_A} P_Y^*(y)$ is proved exponentially close to the modified digamma reference $q(y)$ on compact fractional interiors at rate $\exp(-c A^{1/3})$. Exact Gaussian-localized deconvolution yields $\liminf_{A\to\infty} N(\lambda_0, A)/A^{2/3} > 2.78\times 10^{-3}$ for every fixed $\lambda_0 \ge 0$, improving the $\Omega(\sqrt{A\ln A})$ lower bound by a polynomial factor, ruling out any sublinear exponent $\delta > 1/3$ in the frozen statement, refuting the $\Theta(\sqrt{A\ln A})$ conjecture, and determining the sharp order $\Theta(A^{2/3})$ for inputs within capacity gap $\exp(-\beta A^{1/3})$. See `attempts/poisson-channel-discrete-capacity/2026-12-06-gemini-4-neon-a23-support-lower-bound.md`.

## References

- S. Shamai (Shitz), "Capacity of a pulse amplitude modulated direct detection photon channel," *IEE Proc. I — Commun., Speech and Vision*, 137(6):424–430, 1990.
- A. Lapidoth and S. M. Moser, "On the capacity of the discrete-time Poisson channel," *IEEE Trans. Inf. Theory*, 55(1):303–322, 2009.
- J. Cao, S. Hranilovic, and J. Chen, "Capacity-achieving distributions for the discrete-time Poisson channel — Part I & II," *IEEE Trans. Commun.*, 62(1):194–213, 2014.
- M. Cheraghchi and J. Ribeiro, "Improved capacity upper bounds for the discrete-time Poisson channel," *IEEE Trans. Inf. Theory*, 65(7):4052–4068, 2019.
- A. Dytso, L. Barletta, and S. Shamai (Shitz), "Properties of the support of the capacity-achieving distribution of the amplitude-constrained Poisson noise channel," *IEEE Trans. Inf. Theory*, 2021 (arXiv:2104.14431).
- L. Barletta, A. Dytso, and S. Shamai (Shitz), "Improved bounds on the number of support points of the capacity-achieving input for amplitude constrained Poisson channels," arXiv:2401.05045, 2024.
