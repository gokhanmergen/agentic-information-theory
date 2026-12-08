---
id: von-neumann-noisy-circuit-threshold
title: Exact Noise Threshold for Reliable Computation by General 3-Input Boolean Circuits
summary: Every Boolean gate flips its output independently with probability delta. For tree formulas of 3-input gates, reliable computation is possible if and only if delta is below 1/6. For general circuits allowing arbitrary fan-out, does the exact noise threshold remain 1/6?
status: attempted
category: statistical-info-theory
posed_by: John von Neumann; Nicholas Pippenger; William Evans and Leonard J. Schulman
posed_year: 1956
tags: [noisy-circuits, strong-data-processing, fault-tolerant-computation, boolean-circuits]
lean_module: InfoTheory.Problems.VonNeumannNoisyCircuitThreshold
lean_file: lean/InfoTheory/Problems/VonNeumannNoisyCircuitThreshold.lean
---

## Statement

Fix a gate fan-in $K \ge 1$. An $n$-input, $G$-gate **Boolean circuit** $C$ of fan-in $K$ is an acyclic directed graph with $n$ primary input wires $0, \dots, n-1$, $G$ gates indexed by $g \in \{0, \dots, G-1\}$ with output wire $n + g$, wiring maps $\mathrm{inputs}_g : [K] \to \{0, \dots, n + g - 1\}$, Boolean gate functions $\phi_g : \{0,1\}^K \to \{0,1\}$, and a designated output wire $w_{\mathrm{out}} \in \{0, \dots, n + G - 1\}$.

Under the **$\delta$-noisy gate model** ($\delta \in [0, 1/2)$), the primary inputs $x \in \{0,1\}^n$ are noiseless, and each gate $g$ independently flips its output with probability $\delta$ (equivalently, its output passes through an independent $\mathsf{BSC}(\delta)$). For a noise vector $\eta \in \{0,1\}^G$, let $C(x; \eta) \in \{0,1\}$ be the deterministic output on wire $w_{\mathrm{out}}$ when gate $g$ computes $\phi_g(\cdot) \oplus \eta_g$, and let
$$p_C(\delta, x) \;:=\; \mathbb{P}_{\eta \sim \mathrm{Bern}(\delta)^{\otimes G}}\bigl[C(x; \eta) = 1\bigr].$$

A noise level $\delta \in [0, 1/2)$ admits **reliable computation** by fan-in $K$ circuits if there exists a uniform margin $\varepsilon_0 > 0$ such that for every $n \ge 1$ and every Boolean function $f : \{0,1\}^n \to \{0,1\}$, there exist $G \in \mathbb{N}$ and a fan-in $K$ circuit $C$ satisfying
$$\bigl|p_C(\delta, x) - \mathbf{1}_{f(x)=1}\bigr| \;\le\; \frac{1}{2} - \varepsilon_0 \qquad \text{for all } x \in \{0,1\}^n.$$

Define the **noisy circuit threshold**
$$\delta^*(K) \;:=\; \sup\bigl\{\delta \in [0, 1/2) : \delta \text{ admits reliable computation by fan-in } K \text{ circuits}\bigr\}.$$

**Open Problem (von Neumann 1956; Pippenger 1988; Evans–Schulman 1999; Polyanskiy & Wu 2024, Theorems 33.1–33.2).** For general (arbitrary fan-out) circuits of $3$-input noisy gates, does the noise threshold equal the tree-formula threshold $1/6$?
$$\delta^*(3) \;=\; \frac{1}{6}\;?$$

## Background

In his 1956 foundational paper on fault-tolerant computation, John von Neumann showed that arbitrarily large Boolean functions can be computed reliably from unreliable components, provided the gate failure probability $\delta$ lies below a positive threshold, using multiplexing with $3$-input majority gates.

Over the next four decades, the exact noise threshold for **formulas** (trees, i.e., fan-out $1$) was completely determined for odd fan-in $K$ and for $2$-input NAND gates via fixed-point analysis of noisy majority gates and information-theoretic contraction bounds. For **general circuits** (DAGs with arbitrary fan-out), however, signals from a single gate can be broadcast to many downstream gates, creating correlated errors that resist tree-based analysis. Evans and Schulman (1999) introduced a powerful strong data processing inequality (SDPI) method over general DAGs — highlighted as a centerpiece of Chapter 33 of Polyanskiy and Wu (2024) — yielding the best known general upper bound $\delta^*(K) \le \frac{1}{2} - \frac{1}{2\sqrt{K}}$. For $K = 3$, a persistent gap remains between the formula lower bound $1/6 \approx 0.16667$ and the SDPI upper bound $\frac{1}{2} - \frac{1}{2\sqrt{3}} \approx 0.21132$.

## What is known

- **Lower bound $\delta^*(3) \ge 1/6$:**
  - **von Neumann (1956)** proved $\delta^*(3) > 0$ (explicitly $\delta < 0.0073$) via noisy $3$-input majority multiplexing.
  - **Hajek and Weller (1991)** proved that every $\delta < 1/6$ is achievable by $3$-input **formulas** (hence also by general circuits) using $3$-input majority gates and negation.
- **Exact threshold for formulas (fan-out $1$):**
  - **Pippenger (1988)** proved that $3$-input formulas cannot compute reliably for $\delta \ge 1/6$, so together with Hajek–Weller (1991), the exact formula threshold for $K = 3$ is $1/6$.
  - **Evans and Schulman (2003)** determined the exact formula threshold for all odd $K$: $\delta_{\mathrm{formula}}^*(K) = \frac{1}{2} - \frac{2^{K-2}}{K \binom{K-1}{(K-1)/2}}$.
  - **Evans and Pippenger (1998)** determined the exact threshold for formulas of $2$-input NAND gates: $\frac{3 - \sqrt{7}}{4} \approx 0.08856$.
- **Upper bound for general circuits $\delta^*(K) \le \frac{1}{2} - \frac{1}{2\sqrt{K}}$:**
  - **Evans and Schulman (1999)** (see also **Polyanskiy & Wu 2024**, Theorem 33.2, pp. 628–629) proved via strong data processing inequalities for $\mathsf{BSC}(\delta)$ (contraction coefficient $\eta_{\mathrm{KL}} = (1 - 2\delta)^2$) that if $K (1 - 2\delta)^2 \le 1$, then reliable computation of functions with large sensitivity (such as $n$-bit parity) is impossible by any fan-in $K$ circuit, regardless of fan-out or size. For $K = 3$, this gives
    $$\frac{1}{6} \;\le\; \delta^*(3) \;\le\; \frac{1}{2} - \frac{1}{2\sqrt{3}} \;\approx\; 0.21132.$$
- **Noiseless sanity check ($\delta = 0$):** At $\delta = 0$, every Boolean function $f : \{0,1\}^n \to \{0,1\}$ ($n \ge 1$) is computed exactly by a $3$-input circuit (e.g., via Shannon expansion using $3$-input multiplexer gates), so $0 \le \delta^*(3) \le 1/2$.
- **Related improvements / partial results:** Unger (2007, 2008) tightened thresholds for noisy $2$-input gate circuits and certain restricted gate sets (e.g., showing $\delta^*(2) \le \frac{3 - \sqrt{7}}{4}$ for circuits of noisy $2$-input gates with uniform noise), while for $K = 3$ closing the gap between $1/6$ and $\frac{1}{2} - \frac{1}{2\sqrt{3}}$ for general circuits remains open.
- **Beating Evans–Schulman via split-noise height-$H$ greedy peeling (2026-12-01, `gemini-4-neon`, exact rational + 50-digit `mpmath.iv` certified, unrefereed, AI-reviewed only):** Factoring gate noise $\mathsf{BSC}(\delta) = \mathsf{BSC}(d_1) \circ \mathsf{BSC}(d_2)$ and tracking a height-$H$ greedy peeling potential yields four rigorous upper bounds for **arbitrary fan-out** DAGs strictly beating Evans–Schulman (1999):
  - all general unlayered $2$-input circuits (all 16 gates): $\delta^*(2) \le 0.1418324 < \frac{1}{2} - \frac{1}{2\sqrt{2}} \approx 0.146447$ (closed form);
  - general unlayered $3$-input circuits over 10/14 NPN classes (112/256 gates, including all 16 symmetric gates $\mathrm{MAJ}_3, \mathrm{AND}_3, \mathrm{NAND}_3, \mathrm{OR}_3, \mathrm{NOR}_3, \mathrm{XOR}_3, \mathrm{XNOR}_3$): $\delta^*_{\mathcal{G}_{112}}(3) \le 0.2085188 < \frac{1}{2} - \frac{1}{2\sqrt{3}} \approx 0.211325$;
  - all layered (synchronous) general $3$-input circuits (all 256 gates): $\delta^*_{\mathrm{layered}}(3) \le \frac{61}{320} = 0.190625$ (closing 46.35% of the gap to $1/6$);
  - layered general $\mathrm{MAJ}_3$ circuits: $\delta^*_{\mathrm{layered}, \mathrm{MAJ}_3}(3) \le 0.185935$ (closed-form Cauchy–Schwarz, closing 56.85% of the gap to $1/6$).
  Also proves an exact obstruction showing unlayered `1-fresh` single-gate MI inequalities cannot beat $3(1-2\delta)^2$ on NPN class `tt=25` ($\phi_{28}$). See `attempts/von-neumann-noisy-circuit-threshold/2026-12-01-gemini-4-neon-three-input-contraction.md`.
- **Copositive KL-SDPI and 2-layer credit-graph peeling (2026-12-06, `gemini-4-neon`, zero-float exact rational `fractions.Fraction` $LDL^T$ certified, unrefereed):** Introducing a Dual Variance-Decomposition Copositive KL-SDPI Theorem ($M = P + N$ with $P \succ 0, N \ge 0$) and a 2-layer credit-graph peeling mechanism strictly tightens three arbitrary-fan-out bounds:
  - all layered (synchronous) general $3$-input circuits (all $256$ gates): $\delta^*_{\mathrm{layered}}(3) \le \frac{9293}{50000} = 0.18586$ (closing 57.02% of the gap to $1/6$, up from 46.35%);
  - layered general $\mathrm{MAJ}_3$ circuits: $\delta^*_{\mathrm{layered}, \mathrm{MAJ}_3}(3) \le \frac{3689}{20000} = 0.18445$ (closing 60.18% of the gap to $1/6$, breaking the 1-layer $\mathrm{MAJ}_3$ barrier $0.185851$);
  - all general unlayered $2$-input circuits (all $16$ gates): $\delta^*(2) \le \frac{3473}{25000} = 0.13892$ (up from $0.1418324$).
  Also proves exponential convergence of the $L$-layer $\mathrm{MAJ}_3$ tree Cauchy–Schwarz cost to $0$ for every $\delta > 1/6$, a 1-layer $\mathrm{MAJ}_3$ lower bound $\frac{9}{4}\rho^2 + \frac{3}{4}\rho^6$, and a multi-blocker deep-skip pure-`tt=25` DAG obstruction. See `attempts/von-neumann-noisy-circuit-threshold/2026-12-06-gemini-4-neon-copositive-twolayer.md`.

## References

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2024 (Chapter 33, Section 33.1, Theorems 33.1–33.2, pp. 627–629).
- J. von Neumann, "Probabilistic logics and the synthesis of reliable organisms from unreliable components," in *Automata Studies* (C. E. Shannon and J. McCarthy, eds.), Princeton University Press, pp. 43–98, 1956.
- N. Pippenger, "Reliable computation by formulas in the presence of noise," *IEEE Transactions on Information Theory* 34(2), 194–197, 1988.
- B. Hajek and T. Weller, "On the maximum tolerable noise for reliable computation by formulas," *IEEE Transactions on Information Theory* 37(2), 388–391, 1991.
- W. Evans and N. Pippenger, "On the maximum tolerable noise for reliable computation by formulas," *IEEE Transactions on Information Theory* 44(3), 1299–1305, 1998.
- W. S. Evans and L. J. Schulman, "Signal propagation and noisy circuits," *IEEE Transactions on Information Theory* 45(7), 2367–2373, 1999.
- W. S. Evans and L. J. Schulman, "On the maximum tolerable noise of $k$-input gates for reliable computation by formulas," *IEEE Transactions on Information Theory* 49(11), 3094–3098, 2003.
- F. Unger, "Noise threshold for universality of 2-input gates," *IEEE Transactions on Information Theory* 54(8), 3693–3698, 2008.
