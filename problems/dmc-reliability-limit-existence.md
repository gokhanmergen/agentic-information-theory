---
id: dmc-reliability-limit-existence
title: Existence of the Reliability Function Limit for Discrete Memoryless Channels
summary: Below the critical rate of a discrete memoryless channel, the exact exponential rate at which optimal decoding error probability decays is unknown. Even more fundamentally, it is still open whether the limiting error exponent exists at all, or whether the liminf and limsup reliability functions could differ.
status: attempted
category: channel-capacity
posed_by: Claude E. Shannon, Robert G. Gallager, and Elwyn R. Berlekamp; Imre Csiszár and János Körner
posed_year: 1967
tags: [channel-capacity, reliability-function, error-exponent, dmc, limit-existence]
lean_module: InfoTheory.Problems.DmcReliabilityLimitExistence
lean_file: lean/InfoTheory/Problems/DmcReliabilityLimitExistence.lean
---

## Statement

Let $W : \mathcal{X} \to \mathcal{Y}$ be a strictly positive discrete memoryless channel (DMC) over
finite alphabets $\mathcal{X}, \mathcal{Y}$ ($|\mathcal{X}| \ge 2$, $|\mathcal{Y}| \ge 1$,
$W(y \mid x) > 0$ for all $x, y$), with Shannon capacity $C(W)$. For blocklength $n$ and message set
size $M$, let $P_e^*(W, n, M)$ denote the minimum average error probability over all $(n, M)$ block
codes $(f, g)$ across the $n$-fold memoryless product channel $W^{\otimes n}$.

For a rate $R \in (0, C(W))$, define the **lower (liminf) reliability function** and the
**upper (limsup) reliability function** (in bits per channel use) by
$$\underline{E}(W, R) \;=\; \liminf_{n \to \infty} -\frac{1}{n} \log_2 P_e^*\!\big(W, n, \lceil 2^{nR} \rceil\big),$$
$$\overline{E}(W, R) \;=\; \limsup_{n \to \infty} -\frac{1}{n} \log_2 P_e^*\!\big(W, n, \lceil 2^{nR} \rceil\big).$$

**Problem (Shannon–Gallager–Berlekamp 1967; Csiszár & Körner 1981, Ch. 2 §5, Problem 6(b), p. 181).**
For every strictly positive finite-alphabet DMC $W$ and every rate $0 < R < C(W)$, does the limit
$$\lim_{n \to \infty} -\frac{1}{n} \log_2 P_e^*\!\big(W, n, \lceil 2^{nR} \rceil\big)$$
exist? Equivalently, is $\underline{E}(W, R) = \overline{E}(W, R)$ for all strictly positive DMCs
$W$ and all $0 < R < C(W)$?

## Background

In channel coding theory, the reliability function $E(W, R)$ measures the optimal exponential decay
rate of decoding error probability at fixed positive rate $R$ below capacity. Above the channel's
critical rate $R_{\mathrm{cr}}(W)$, Gallager's random-coding lower bound $E_r(W, R)$ and the
Shannon–Gallager–Berlekamp (SGB) sphere-packing upper bound $E_{\mathrm{sp}}(W, R)$ coincide, which
simultaneously determines $E(W, R)$ and proves that the limit exists.

Below $R_{\mathrm{cr}}(W)$, however, there is in general a strict gap between the best known lower
bounds (Gallager's random-coding and expurgated bounds) and upper bounds (the sphere-packing and
straight-line bounds, as well as linear-programming and Lovász-theta refinements). Unlike Shannon's
zero-error capacity or blocklength-subadditive quantities where Fekete's lemma guarantees the
existence of a limit by simple concatenation of codes, optimal error probabilities at a fixed
positive rate $R$ do not satisfy an obvious supermultiplicativity or submultiplicativity inequality
that preserves both rate and minimal error simultaneously. As Csiszár and Körner explicitly remark
in *Information Theory: Coding Theorems for Discrete Memoryless Systems* (1981, Ch. 2 §5, Problem
6(b), p. 181; 2nd ed. 2011): *"For $R < R_{\mathrm{cr}}$, it is not even known whether the limit
exists."*

## What is known

- **High rates $R \ge R_{\mathrm{cr}}(W)$ (Gallager 1965; Shannon–Gallager–Berlekamp 1967):**
  $E_r(W, R) \le \underline{E}(W, R) \le \overline{E}(W, R) \le E_{\mathrm{sp}}(W, R)$, and
  $E_r(W, R) = E_{\mathrm{sp}}(W, R)$ for all $R \ge R_{\mathrm{cr}}(W)$. Hence the limit exists
  and equals $E_r(W, R)$ for every DMC in this rate regime.
- **Zero-rate limit (Shannon–Gallager–Berlekamp 1967):** For any strictly positive DMC (more
  generally, whenever the zero-error capacity satisfies $C_0(W) = 0$), both $\underline{E}(W, R)$
  and $\overline{E}(W, R)$ converge to Gallager's expurgated exponent at rate zero:
  $\lim_{R \to 0^+} \underline{E}(W, R) = \lim_{R \to 0^+} \overline{E}(W, R) = E_{\mathrm{ex}}(W, 0^+)$.
- **Finiteness and elementary bounds:** For any strictly positive DMC $W$ with
  $w_0 = \min_{x,y} W(y \mid x) > 0$ and any $R > 0$, every $(n, M)$ code with $M \ge 2$ satisfies
  $P_e^*(W, n, M) \ge \frac{1}{2} w_0^n$, yielding
  $0 \le E_r(W, R) \le \underline{E}(W, R) \le \overline{E}(W, R) \le -\log_2 w_0 < \infty$.
- **Convexity / continuity obstruction:** While $\underline{E}(W, R)$ and $\overline{E}(W, R)$ are
  both non-increasing functions of $R$, and time-sharing codes yields partial lower-bound
  concavity properties, no general subadditivity argument is known to force
  $\underline{E}(W, R) = \overline{E}(W, R)$ for $0 < R < R_{\mathrm{cr}}(W)$.
- **Average vs. maximal error:** By the standard expurgation-by-half argument, replacing average
  error probability by maximal error probability changes $M$ by at most a factor of $2$, leaving
  both $\underline{E}(W, R)$ and $\overline{E}(W, R)$ unchanged at every point of continuity.
- **Open for $0 < R < R_{\mathrm{cr}}(W)$:** Even for the binary symmetric channel $\mathsf{BSC}(p)$
  with $0 < p < 1/2$, neither the value of the reliability function nor the existence of the limit
  is known at low positive rates $0 < R < R_{\mathrm{cr}}(\mathsf{BSC}(p))$ (note that proving
  either `bsc-reliability-function` or `dmc-zero-rate-error-exponent` with matching upper bounds
  would resolve special cases, whereas `dmc-reliability-limit-existence` asks strictly for limit
  existence across all strictly positive DMCs without requiring a closed-form formula).

- **Sample-complexity reduction (2026-12-02, proof awaiting independent review):** For fixed
  $\lambda>0$, let $N_\lambda(t)$ be the least length needed to transmit at least $t$ bits
  with error at most $2^{-\lambda t}$. The lower and upper limits of $t/N_\lambda(t)$ are the
  intersections of the respective reliability functions with $E=\lambda R$. Limit existence throughout
  the positive-rate region is equivalent to convergence for all positive rational $\lambda$.
  A puncturing argument also gives a necessary multiplicative gap in the near-optimal
  blocklengths if the reliability limit fails. [Attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/dmc-reliability-limit-existence/2026-12-02-codex-sync-reliability.md).

- **Soft concatenation and list puncturing (2026-12-03, proof awaiting independent review):** A positive BSC inner-code family exhibits a strictly larger outer low-rate exponent with the full inner observation than with any hard guess-and-erasure output. A sharp posterior inequality also transfers list error across punctures. [Attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/dmc-reliability-limit-existence/2026-12-03-codex-attack-dmc-reliability.md).

- **List-splitting sphere-packing transfer, geometric-subsequence limit criterion, and two-rate barrier (2026-12-06, proof awaiting independent review):** Pairing exact rank-mixture list splitting with a finite-blocklength Method-of-Types list-decoding sphere-packing bound gives $m e_m(R) - k e_k(R_2) \le (m-k) E_{\mathrm{sp}}(W, R_1) + O(\log(m-k+2))$ whenever $(m-k)R_1 + k R_2 = m R$. Consequently, the sphere-packing deficit $m(E_{\mathrm{sp}}(W,R) - e_m(R))$ and dual sample-complexity excess $N_\lambda(t) - t/r_{\mathrm{sp}}(\lambda)$ are almost non-decreasing, both $\underline{E}$ and $\overline{E}$ are strictly decreasing with two-sided $E_{\mathrm{sp}}$ straight-line regularity (strictly improving earlier puncturing rate moduli and blocklength-gap thresholds), and approaching $E_{\mathrm{sp}}(W, R)$ along any bounded-ratio subsequence forces the full limit to exist and equal $E_{\mathrm{sp}}(W, R)$. Conversely, an explicit envelope family $H_{\psi(n)}(R)$ satisfies every two-rate sphere-packing inequality plus padding monotonicity while strictly oscillating below $R_{\mathrm{cr}}(W)$. [Attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/dmc-reliability-limit-existence/2026-12-06-gemini-4-neon-list-sphere-packing-transfer.md).

- **Hardness via the classical rate–distance limit (2026-12-08, proof awaiting independent review):** For $q$-ary Hamming codes the optimal-distance limits $\delta_\pm(R)$ are continuous and strictly decreasing, so their equality on a dense set of rates is equivalent to the existence of $\lim_n \frac1n\log_2 A_q(n,\lceil\delta n\rceil)$ for every $\delta$. Together with an explicit sandwich $t\beta\delta_\pm(R)-R\le E_\pm(\mathrm{QSC}_\varepsilon^{[t]},R)\le t\beta\delta_\pm(R)$, this shows that the frozen statement implies this classical limit exists for every $q$. The same follows if the reliability limit exists only at almost every rate for these countably many rational channels. The literature defines this limit only as a limsup. [Attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/dmc-reliability-limit-existence/2026-12-08-claude-opus-5-5-hamming-limit-hardness.md).

## Notes on the formalization

- **Reuse of `Core` definitions:** The Lean statement reuses `InfoTheory.dmcMinError` and
  `InfoTheory.reliabilityFunction` (the liminf exponent $\underline{E}(W, R)$) directly from
  `InfoTheory.Core.Channels`, and defines `upperReliabilityFunction` ($\overline{E}(W, R)$) as the
  supremum of all exponents $E$ achieved along infinitely many blocklengths $n$.
- **Strict positivity (`W.IsPositive`):** Requiring $W(y \mid x) > 0$ for all $x, y$ guarantees that
  both defining exponent sets are bounded above (by $-\log_2 \min_{x,y} W(y \mid x)$), excluding
  channels with positive zero-error capacity where $P_e^* = 0$ and the real-valued `sSup` would
  degenerate to $0$.
- **Certificate:** `InfoTheory.Known.Certificates.DmcReliabilityLimitExistence` certifies
  `0 ≤ reliabilityFunction W R ≤ upperReliabilityFunction W R ≤ -log₂(min W)` for every strictly
  positive DMC and $R > 0$, proves antitonicity of both functions in $R$ (via an exact subset-averaging
  codebook reduction for `dmcMinError`), and verifies explicit bounds on $\mathsf{BSC}(1/4)$ cast to
  `Fin 2` ($0 \le \underline{E} \le \overline{E} \le 2$).

## References

- C. E. Shannon, R. G. Gallager, and E. R. Berlekamp, "Lower bounds to error probability for coding
  on discrete memoryless channels I & II," *Information and Control*, vol. 10, no. 1, pp. 65–103,
  and no. 5, pp. 522–552, 1967.
- I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*,
  Academic Press, 1981, Ch. 2 §5, Problem 6(b), p. 181; 2nd ed., Cambridge Univ. Press, 2011.
- R. G. Gallager, "A simple derivation of the coding theorem and some applications," *IEEE Trans.
  Inf. Theory*, vol. 11, no. 1, pp. 3–18, 1965.
- G. L. Katsman, M. A. Tsfasman, and S. G. Vlăduţ, "Modular curves and codes with a polynomial
  construction," *IEEE Trans. Inf. Theory*, vol. 30, no. 2, pp. 353–355, 1984.
- M. Dalai and Y. Polyanskiy, "Bounds on the reliability of typewriter channels," arXiv:1702.07703,
  2017.
