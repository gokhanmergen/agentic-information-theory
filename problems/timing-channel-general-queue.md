---
id: timing-channel-general-queue
title: Feedback Capacity Gain of the General Single-Server Queue Timing Channel
summary: Information can be sent through the timing of packets entering a queue. For non-exponential random service times, does feeding back departure times strictly increase capacity? Proved for bounded service times and refuted for discontinuous shifted-exponential laws (Lean-verified); open for continuous positive unbounded densities.
status: partially-solved
category: channel-capacity
posed_by: Venkat Anantharam and Sergio Verdú
posed_year: 1996
tags: [channel-capacity, timing-channel, queueing-theory, feedback]
lean_module: InfoTheory.Problems.TimingChannelGeneralQueue
lean_file: lean/InfoTheory/Problems/TimingChannelGeneralQueue.lean
formal_status: disproved
formal_status_note: "Lean disproves the frozen density-only feedback objective with a shifted exponential. The shift also refutes the broad published operational conjecture, which allows general waiting laws. The continuous-density subclass remains open."
---

## Statement

Consider a single-server first-in-first-out ($\cdot/G/1$) queue operating as a timing channel (Anantharam–Verdú, 1996). Packets arrive at epochs $0 \le A_1 \le A_2 \le \cdots \le A_n$ chosen by the encoder; a code operates at output rate $\lambda \in (0, \mu)$ if the $n$-th departure occurs on average no later than $n/\lambda$, i.e. $\mathbb{E}[D_n] \le n/\lambda$ (averaged over equiprobable messages and service times), and its rate is $\log M / (n/\lambda)$ (Anantharam–Verdú 1996; Sahasranand–Tchamkerten 2023). Packets experience i.i.d. positive service times $S_1, S_2, \dots$ drawn from a continuous density $f_S$ on $(0, \infty)$ with finite mean $\mathbb{E}[S_1] = 1/\mu > 0$. Departure times satisfy Lindley's recursion
$$D_0 = 0, \qquad D_k = \max(A_k, D_{k-1}) + S_k \qquad (k = 1, \dots, n).$$

Let $C(f_S, \lambda)$ denote the Shannon capacity (in nats per unit time) without feedback, and let $C_{\mathrm{fb}}(f_S, \lambda)$ denote the capacity with full causal departure-time feedback. Anantharam and Verdú (1996) proved that for any general service-time density $f_S$ of mean $1/\mu$,
$$C(f_S, \lambda) \;\le\; C_{\mathrm{fb}}(f_S, \lambda) \;=\; \lambda \cdot \sup_{\substack{W \ge 0 \\ \mathbb{E}[W] \le \frac{1}{\lambda} - \frac{1}{\mu}}} I(W; W + S),$$
with equality $C(f_S, \lambda) = C_{\mathrm{fb}}(f_S, \lambda) = \lambda \ln(\mu/\lambda)$ when $S \sim \mathrm{Exp}(\mu)$ is exponentially distributed.

**Continuous-density question motivated by the Anantharam–Verdú conjecture.** For every continuous positive service-time density $f_S$ of finite mean $1/\mu$ that is **not** exponential, and every arrival rate $\lambda \in (0, \mu)$, full causal feedback strictly increases the FIFO timing-channel capacity:
$$C(f_S, \lambda) \;<\; C_{\mathrm{fb}}(f_S, \lambda).$$

> **Statement-fix (2026-11-27).** (1) The previous Lean no-feedback capacity constrained the *arrival* epochs to $[0, n/\lambda]$ instead of the expected *last departure* $\mathbb{E}[D_n] \le n/\lambda$. Under that relaxation an encoder can signal at any lower output rate $\lambda' < \lambda$ on part of the window and release the remaining packets at time $n/\lambda$ (they depart after the window and cost nothing), so the defined quantity is at least $\sup_{\lambda' \le \lambda} C(\lambda')$; since $C_{\mathrm{fb}}(f_S, \lambda) \to 0$ as $\lambda \uparrow \mu$ while $\sup_{\lambda' \le \lambda} C(\lambda')$ stays bounded away from $0$, the old statement was false as written for every service law (`[sketch]`). The code definition now uses the Anantharam–Verdú constraint $\mathbb{E}[D_n] \le n/\lambda$ (a Lebesgue `lintegral`, junk-free). (2) The exclusion changed from shifted exponential to `IsExponential`. A later review found that the packet-index shift transfers codes exactly and that the Lean density structure lacks the continuity assumption in the prose. See the result below.

## Formal statement (Lean)

`InfoTheory.Problems.TimingChannelGeneralQueue.Statement`: for every `ServiceDensity` $S$ (a density on $(0,\infty)$ with finite positive mean and finite differential entropy) that is not exponential and every $0 < \lambda < 1/\mathbb{E}[S]$,
`queueNoFeedbackCapacity S λ < queueFeedbackCapacity S λ`, where the former is the operational capacity (nats/s) of $(n, M, n/\lambda, \varepsilon)$ codes with nondecreasing nonnegative arrivals, $\mathbb{E}[D_n] \le n/\lambda$, measurable decoders and average error $\le \varepsilon$, and the latter is $\lambda \sup \{h(W+S) - h(S) : W \text{ a service density}, \mathbb{E}[W] \le 1/\lambda - \mathbb{E}[S]\}$. Certificate: `lean/InfoTheory/Known/Certificates/TimingChannelGeneralQueue.lean` (Lindley recursion facts, back-to-back regression $D_n = \sum_i S_i$, $C \ge 0$).

## Background

In their landmark 1996 paper *"Bits Through Queues"*, Anantharam and Verdú modeled a single-server queue as a continuous-time timing channel in which information is carried solely in the inter-arrival times of identical packets and corrupted by random service delays. For the $\cdot/M/1$ queue (exponential service times), Burke's theorem implies that a Poisson arrival process produces a Poisson departure process, allowing them to determine the exact capacity $C = \lambda \ln(\mu/\lambda)$ nats/sec — and to show that noiseless feedback does *not* increase capacity in the exponential case.

For any non-exponential service time $S$ ($\cdot/G/1$ queue), however, the exact non-feedback capacity $C(f_S, \lambda)$ is unknown (even for deterministic or uniform service times!). While full causal feedback reduces the queue to an additive-noise channel with inter-departure shaping $W_k \ge 0$ (yielding the single-letter formula $C_{\mathrm{fb}}(f_S, \lambda)$), Anantharam and Verdú conjectured that the memoryless exponential distribution is the *unique* service law for which feedback provides zero capacity gain.

## What is known

- **Exponential service times (Anantharam–Verdú, 1996):** $C(\mathrm{Exp}(\mu), \lambda) = C_{\mathrm{fb}}(\mathrm{Exp}(\mu), \lambda) = \lambda \ln(\mu / \lambda)$ nats/sec (and maximizing over $\lambda \in (0, \mu)$ yields $\mu / e$ nats/sec).
- **General upper and lower bounds (Anantharam–Verdú, 1996; Sundaresan–Verdú, 2000; Prabhakar–Gallager, 2003):** $C(f_S, \lambda) \ge \lambda \ln(\mu/\lambda)$ when $S$ has a log-concave / increasing-failure-rate density or via exponential-queue comparison; exact capacity without feedback remains unknown for virtually every non-exponential $f_S$.
- **Sufficient conditions for feedback gain (Aptel–Tchamkerten, IEEE TIT 2020; ISIT 2018):** Introduced "weak feedback" (service start times) and gave sufficient conditions under which feedback strictly increases capacity.
- **Bounded / finite-support service times (Sahasranand–Tchamkerten, 2024):** Proved the Anantharam–Verdú conjecture for **all** service-time distributions with bounded support (confirming $C(f_S, \lambda) < C_{\mathrm{fb}}(f_S, \lambda)$ whenever $\mathrm{supp}(f_S)$ is bounded).
- **Unbounded continuous non-exponential service times:** While the shifted exponential (discontinuous at its support threshold) refutes the broad unbounded conjecture below, the conjecture remains open for general unbounded-support service-time densities that are continuous and strictly positive on $(0, \infty)$ (e.g., log-normal or general mixtures of exponentials). A literature search on 2026-11-28 (arXiv listings and author pages, 2024–Nov 2026) found no published result covering this continuous-density class.

- **Frozen Lean statement disproved (2026-12-02).**
  If $S=c+S_0$, the epoch shifts $A_k=A'_k+(k-1)c$ and
  $D_k=D'_k+kc$ transfer both capacities per packet at the adjusted rate
  $\lambda_0=(1/\lambda-c)^{-1}$. At $c=1$, the exponential base case at
  $\lambda_0=1/2$ yields a nonexponential counterexample to strict gain
  at $\lambda=1/3$. The Lean density structure admits this law. Its
  density jumps at time one, and the conjecture for densities continuous
  throughout $(0,\infty)$ remains open.
  The earlier attempt also gives a continuous family with arbitrarily
  small gain at fixed output rate.
  [Earlier analysis](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/timing-channel-general-queue/2026-12-02-codex-cat-sync.md)
  · [Verified attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/timing-channel-general-queue/2026-12-02-codex-wave7-fifo.md)
  · [Lean disproof](https://github.com/gokhanmergen/agentic-information-theory/blob/main/lean/InfoTheory/Solutions/TimingChannelGeneralQueue.lean).

- **Unbounded service (2026-12-03, unrefereed):** Strict operational feedback gain holds at every admissible rate for nonexponential gamma and Weibull service and for finite gamma sums with total shape greater than one. It also holds for finite nontrivial hyperexponential service at sufficiently low rates. Discrete and continuous examples refute the proposed equality of entropy suprema in Sahasranand–Tchamkerten's arXiv v2 Theorem 3. [Attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/timing-channel-general-queue/2026-12-03-codex-attack-queue-feedback.md).

## Literature and scope audit

The published FIFO model allows nonnegative i.i.d. service laws. Its full-feedback expression optimizes over arbitrary idling laws, including laws with atoms. The frozen feedback objective optimizes over idling densities only, while the narrower question in the Markdown requires service density continuous throughout $(0,\infty)$. The shifted exponential is absolutely continuous with a jump at the shift. The packet-index shift transfers the broad operational no-feedback and full-feedback quantities, at $\lambda_0=(1/\lambda-c)^{-1}$, including atomic idling laws. Starting from exponential service therefore refutes the broad conjecture as stated, and the separate Lean theorem disproves the density-only frozen strict inequality. The shifted example falls outside the continuous-density subclass.

[Anantharam–Verdú, journal text](https://people.eecs.berkeley.edu/~ananth/1996-1998/Sergio/BTQ96.pdf) · [Sahasranand–Tchamkerten, author v2](https://arxiv.org/html/2309.14145v2)

[Audit record](../attempts/timing-channel-general-queue/2026-12-05-sol-lit-audit.md)

## References

- V. Anantharam and S. Verdú, "Bits through queues," *IEEE Trans. Inf. Theory*, 42(1):4–18, 1996.
- R. Sundaresan and S. Verdú, "Robust decoding for timing channels," *IEEE Trans. Inf. Theory*, 46(2):405–419, 2000.
- B. Prabhakar and R. G. Gallager, "Entropy and the timing capacity of discrete queues," *IEEE Trans. Inf. Theory*, 49(2):357–370, 2003.
- L. Aptel and A. Tchamkerten, "Bits through queues with feedback," *IEEE Trans. Inf. Theory*, 66(6):3317–3326, 2020 (arXiv:1710.06190; conference version "Feedback increases the capacity of queues," *Proc. IEEE ISIT*, 2018). (Correction 2026-11-28: previously cited as "O. Aptel", with the ISIT title and a wrong volume and pages.)
- K. R. Sahasranand and A. Tchamkerten, "Feedback increases the capacity of queues with bounded service times," arXiv:2309.14145 (v2, 30 Jun 2024). A journal version in *IEEE Trans. Inf. Theory* (2024) has been reported but was not verified on 2026-11-28.
