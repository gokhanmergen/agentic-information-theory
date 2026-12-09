---
id: awgn-reliability-low-rate
title: "Reliability Function of the AWGN Channel at Low Rates: Is the Expurgated Exponent Exact?"
summary: For a power-limited Gaussian-noise channel, how fast can the error probability of the best codes fall as blocks get longer, at low rates? Gallager's expurgated bound is the best known answer and is exact at zero rate. Whether it is exact at any positive rate has been open since Shannon's 1959 paper.
status: attempted
category: channel-capacity
posed_by: Claude E. Shannon; Robert G. Gallager
posed_year: 1959
tags: [channel-capacity, error-exponent, reliability-function, awgn, expurgated-bound, spherical-codes]
lean_module: InfoTheory.Problems.AwgnReliabilityLowRate
lean_file: lean/InfoTheory/Problems/AwgnReliabilityLowRate.lean
---

## Statement

Consider the discrete-time additive white Gaussian noise (AWGN) channel $Y_i = X_i + Z_i$ with $Z_i \sim \mathcal{N}(0,1)$ i.i.d. Every codeword must satisfy the power constraint $\sum_{i=1}^n x_i(m)^2 \le nP$, where $P > 0$ is the signal-to-noise ratio (Gallager's $A = \mathcal{E}/\sigma^2$). Let $P_e^*(n, M, P)$ be the smallest average error probability over all $(n, M)$ codes with measurable decoders. The reliability function, in nats, is
$$E(R, P) = \lim_{n\to\infty} -\frac{1}{n}\ln P_e^*\big(n, \lceil e^{nR}\rceil, P\big),$$
taken in the liminf sense (see the formal statement below). The capacity is $C(P) = \tfrac12\ln(1+P)$.

Gallager's expurgated exponent for this channel (Gallager 1968, eq. (7.4.52)) is
$$E_{\mathrm{ex}}(R, P) = \frac{P}{4}\Big(1 - \sqrt{1 - e^{-2R}}\Big),$$
the active branch of the expurgated bound for
$$0 < R \le R_x(P) = \tfrac12 \ln\!\Big(\tfrac12 + \tfrac12\sqrt{1 + P^2/4}\Big) \qquad \text{(eq. (7.4.53))}.$$

**Question.** For every $P > 0$ and every $0 < R \le R_x(P)$, is
$$E(R, P) = E_{\mathrm{ex}}(R, P)\,?$$

This is the Gaussian counterpart of the low-rate conjecture for the binary symmetric channel (`bsc-reliability-function`).

## Background

Shannon (1959) bounded the error probability of optimal codes for this channel. His random-coding (upper) and sphere-packing (lower) bounds on $P_e^*$ have the same exponent for rates between a critical rate $R_{\mathrm{crit}}(P)$ and capacity. Gallager (1968, §7.4) rederived the achievability side from his general random-coding and expurgated bounds, using a Gaussian ensemble restricted to a thin shell. He chose that ensemble because "it turns out to yield a random-coding exponent which agrees over the nonstraight line portion with the exponent in a lower bound to error probability derived by Shannon (1959)" (p. 338). For low rates the expurgated bound, eqs. (7.4.41)–(7.4.53), gives the explicit exponent above.

Below $R_{\mathrm{crit}}$ the achievable exponent and the best upper bounds separate. The same gap recurs in Gallager's treatment of parallel Gaussian channels (§7.5, after Ebert 1965) and of band-limited waveform channels (§8.5). At low rates the error probability is governed by the minimum angle between codewords on the power sphere.

The formula has an exact geometric reading, checked by algebra: $E_{\mathrm{ex}}(R,P) = \tfrac{P}{2}\sin^2(\theta/2)$, where $\sin\theta = e^{-R}$. Here $\theta$ is the minimum angle that the Shannon–Chabauty–Wyner bound guarantees for spherical codes of rate $R$. So the question plays the role, for the Gaussian channel, that the Gilbert–Varshamov conjecture plays for the BSC. That analogy is heuristic: no implication between the two questions is claimed here.

## What is known

- **High rates.** For $R_{\mathrm{crit}}(P) \le R < C(P)$, the random-coding and sphere-packing exponents agree, so $E(R,P) = E_r(R,P) = E_{\mathrm{sp}}(R,P)$ (Shannon 1959; Gallager 1968, §7.4).
- **Just below the critical rate.** Barg and McGregor (2005, §5) prove that the random-coding exponent is exact on an interval of rates immediately below $R_{\mathrm{crit}}$, of noise-dependent length. That interval lies on the straight-line part of $E_r$, above $R_x(P)$.
- **Zero rate.** $E(0^+, P) = P/4 = E_{\mathrm{ex}}(0^+, P)$ (Shannon 1959).
- **Lower bound for $0 < R \le R_x(P)$.** $E(R,P) \ge E_{\mathrm{ex}}(R,P)$ (Shannon 1959; Gallager 1965, 1968). Constructions of spherical codes since then improve the Shannon–Chabauty–Wyner code size only by polynomial factors (e.g. Jenssen–Joos–Perkins 2018), so they do not change the exponent.
- **Upper bounds for $0 < R < R_{\mathrm{crit}}(P)$.** These are:
  - Shannon's sphere-packing and minimum-distance bounds (1959);
  - the Kabatiansky–Levenshtein bound on spherical codes (1978);
  - Ashikhmin, Barg and Litsyn's bound from Jacobi-polynomial asymptotics (2000);
  - Burnashev's code-spectrum bounds (2007).

  None is known to meet $E_{\mathrm{ex}}$ at any $0 < R \le R_x(P)$.
- **2026.** The August 2026 improvements of the MRRW bounds include an improvement of the Kabatiansky–Levenshtein bound on the rate of spherical codes (see the comment arXiv:2609.01860 and `gilbert-varshamov-binary`). Through the minimum-distance bound, a smaller maximal angle for a given rate tightens the low-rate upper bound on $E(R,P)$ in principle (`[heuristic]`). No paper we found states an error-exponent consequence, and the gap to $E_{\mathrm{ex}}$ remains.
- **Spherical packing reduction (2026-12-02, proof awaiting independent review).**
  At each fixed rate, the high-SNR slope of the optimal error exponent is
  one eighth of the optimal unit-sphere squared minimum distance, with matching
  liminf and limsup blocklength conventions. In particular, the conjecture
  is equivalent to sharpness of the Shannon–Chabauty–Wyner exponent for codes
  available in every sufficiently large dimension. The reduction handles
  average error and the exact message count.
  [Proof](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/awgn-reliability-low-rate/2026-12-02-codex-scheduled.md).
- **Classical gap table and a failed scaling shortcut (2026-12-05, numerical).** On $0<R\le R_x(P)$ the best classical upper bound (minimum distance with the KL angle, plus a straight line to sphere packing) exceeds $E_{\mathrm{ex}}$ by a factor of 1.03 to 1.51 for $P\in\{1,4,16\}$. Near $R=0$ the deficits from $P/4$ scale as $\sqrt{2R}$ (GV) against about $2\sqrt{R/\ln(1/R)}$ (KL). $E(R,P)/P$ is not monotone in $P$, so the conjecture cannot be moved between SNRs by scaling alone. [Attempt](../attempts/awgn-reliability-low-rate/2026-12-05-claude-opus-5-5-classical-gap-table.md).
- **Cone-conditioned pair-energy saturation and high-rate phase boundary (2026-12-06, proof awaiting independent review).** Conditioning Gaussian noise on radial and transverse norms before applying Paley–Zygmund on $S^{n-1}$ upgrades the Euclidean pair-energy penalty to $\psi_P(F,R) \ge -\tfrac12\ln(1 - \tfrac{2F(F+R)}{3F+4R})$, saturating at $F=2$ nats (exact cap disjointness for all $R,P>0$). This unconditionally certifies $G^\pm=F^\pm$ across all of $(0,R_x(P)]$ for $P\le 2.44088$ and bounds the uncertified width $R_x(P)-R_{\mathrm{cert}}(P)<\ln 2$ for every $P>0$ (versus $\tfrac12\ln\ln P\to\infty$ for linear-in-$R$ thresholds). Exact subcode averaging further proves $G^-(R,P)=G^+(R,P)=R_0(P)-R$ for all $R\ge R_{\mathrm{crit}}(P)$, establishing $R_{\mathrm{crit}}(P)$ as a sharp upper phase boundary beyond which $G^\pm < F^\pm$ strictly up to capacity, and giving slope $\le -1$ for $F^\pm$ throughout the pair-energy regime. [Attempt](../attempts/awgn-reliability-low-rate/2026-12-06-gemini-4-neon-cone-pair-energy-phase.md).
- **Lean-checked finiteness (2026-12-08).** On the frozen objects, every code with $M\ge2$ has $P_e\ge\tfrac12e^{-(4nP+2)}$, so `awgnReliability R P` $\le 4P<\top$ for all $R>0$, and it is nondecreasing in $P$ (`InfoTheory.PaperProofs.AwgnReliabilityFinite`). The bound is classical and crude; it certifies the previously uncertified finiteness. [Attempt](../attempts/awgn-reliability-low-rate/2026-12-08-claude-opus-5-5-lean-finiteness.md).
- **Related catalog entries:**
  - `bsc-reliability-function` and `dmc-zero-rate-error-exponent`: the discrete analogues;
  - `awgn-feedback-error-exponent`: the same channel with feedback, where Pinsker (1968) settled the question;
  - `kissing-number-high-dim`: spherical-code extremal problems.

## Formal statement and certificate

`InfoTheory.Problems.AwgnReliabilityLowRate` defines:

- `awgnMinError n M P : ℝ≥0∞`: the `sInf` of `awgnAvgErrorProb C 1` over `AwgnCode n M` with `C.SatisfiesPower P`;
- `awgnReliability R P : ℝ≥0∞`: the `sSup` of exponents `E ≥ 0` such that for every `ε > 0`, eventually `awgnMinError n ⌈e^{nR}⌉ P ≤ e^{-n(E-ε)}`;
- `awgnExpurgatedExponent` and `awgnExpurgatedRateLimit`: Gallager's (7.4.52) and (7.4.53).

`Statement` asserts `awgnReliability R P = ENNReal.ofReal (awgnExpurgatedExponent R P)` for all `P > 0` and `0 < R ≤ R_x(P)`. The definitions follow the `awgn-feedback-error-exponent` conventions: they are `ℝ≥0∞`-valued, so an empty or unbounded defining set gives `⊤`, never a junk `0`. The reliability function is the liminf (sup-of-achievable-exponents) form, as in `bsc-reliability-function`.

`InfoTheory.Known.Certificates.AwgnReliabilityLowRate` certifies four things:

- the formula is correctly normalized: `E_ex(0, P) = P/4`, the known zero-rate value, and `E_ex > 0` for `R > 0`;
- the rate range is a nonempty interval below capacity: `0 < R_x(P) < ½ ln(1+P)`;
- `awgnMinError ≤ 1`, so the minimum is not the junk `⊤`;
- a regression check: `awgnReliability R P = 0` for every `R > ½ ln(1+P)`, derived from `Known.GaussianChannel.awgn_code_converse`.

Not certified: the lower bound $E \ge E_{\mathrm{ex}}$, the zero-rate value of $E$ itself, and finiteness of $E$ below capacity.

## References

- C. E. Shannon, "Probability of error for optimal codes in a Gaussian channel," *Bell System Technical Journal* 38(3):611–656, 1959.
- R. G. Gallager, "A simple derivation of the coding theorem and some applications," *IEEE Trans. Inf. Theory* 11(1):3–18, 1965.
- R. G. Gallager, *Information Theory and Reliable Communication*, Wiley, 1968, §7.4 (eqs. (7.4.41)–(7.4.53), pp. 338–342), §7.5 and §8.5.
- G. A. Kabatiansky and V. I. Levenshtein, "Bounds for packings on a sphere and in space," *Problems of Information Transmission* 14(1):1–17, 1978.
- A. Ashikhmin, A. Barg and S. Litsyn, "A new upper bound on the reliability function of the Gaussian channel," *IEEE Trans. Inf. Theory* 46(6):1945–1961, 2000.
- A. Barg and A. McGregor, "Distance distribution of binary codes and the error probability of decoding," *IEEE Trans. Inf. Theory* 51(12):4237–4246, 2005.
- M. V. Burnashev, "Code spectrum and reliability function: Gaussian channel," *Problems of Information Transmission*, 2007 (arXiv:0706.0682).
- M. Jenssen, F. Joos and W. Perkins, "On kissing numbers and spherical codes in high dimensions," *Advances in Mathematics*, 2018 (arXiv:1803.02702).
- "Comments on the recent improvements of the MRRW bounds," arXiv:2609.01860, 2026.
