---
id: gaussian-erasure-channel-dispersion
title: Dispersion of the Gaussian Erasure Channel Without Peak-Power Constraints
summary: For a memoryless Gaussian channel whose outputs are independently erased with probability one-half under an average block power constraint, the capacity is known exactly. It remains open whether removing peak-amplitude constraints leaves the second-order channel dispersion equal to the constant-shell dispersion.
status: open
category: channel-capacity
posed_by: Yury Polyanskiy and Yihong Wu
posed_year: 2024
tags: [channel-capacity, finite-blocklength, channel-dispersion, gaussian-channel, fading-channel]
lean_module: InfoTheory.Problems.GaussianErasureChannelDispersion
lean_file: lean/InfoTheory/Problems/GaussianErasureChannelDispersion.lean
---

## Statement

Consider the discrete-time memoryless **Gaussian erasure channel** (equivalently, a coherent on-off fading AWGN channel with erasure probability $1/2$):

$$Y_i = H_i (X_i + Z_i), \qquad i = 1, \dots, n,$$

where $Z_1, \dots, Z_n \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0, 1)$ and $H_1, \dots, H_n \stackrel{\text{i.i.d.}}{\sim} \mathrm{Bernoulli}(1/2)$ are independent, and each codeword $x(m) \in \mathbb{R}^n$ satisfies the quadratic block power constraint

$$\sum_{i=1}^n x_i(m)^2 \le n P, \qquad P > 0.$$

(Since $X_i + Z_i$ has a continuous Gaussian law, $H_i = \mathbf{1}_{\{Y_i \ne 0\}}$ almost surely, so receiver knowledge of $H^n$ is equivalent to observing $Y^n$.)

For blocklength $n$, SNR $P > 0$, and average error probability tolerance $\varepsilon \in (0, 1/2)$, let $M^*(n, P, \varepsilon)$ be the largest integer $M \ge 1$ for which there exists an encoder $\mathrm{enc} : \{1, \dots, M\} \to \mathbb{R}^n$ satisfying $\sum_{i=1}^n \mathrm{enc}(m)_i^2 \le n P$ for all $m$ and a measurable decoder $\mathrm{dec} : \mathbb{R}^n \to \{1, \dots, M\}$ with average error probability

$$P_e(\mathrm{enc}, \mathrm{dec}) = \frac{1}{M} \sum_{m=1}^M \frac{1}{2^n} \sum_{h \in \{0, 1\}^n} \mathbb{P}_{Z^n}\!\left(\mathrm{dec}\big(h \odot (\mathrm{enc}(m) + Z^n)\big) \ne m\right) \le \varepsilon.$$

The channel capacity (in nats per channel use) is

$$C(P) = \frac{1}{4} \ln(1 + P),$$

and the **constant-shell (peak-constrained) channel dispersion** (in $\mathrm{nats}^2$ per channel use) is

$$V_{\mathrm{shell}}(P) = \frac{(\ln(1 + P))^2}{16} + \frac{P(P + 2)}{4(1 + P)^2}.$$

Let $Q^{-1}(\varepsilon) = \Phi^{-1}(1 - \varepsilon) > 0$ denote the inverse standard normal tail function for $\varepsilon \in (0, 1/2)$.

**Question (Polyanskiy & Wu 2024, Ch. 22, §22.5, p. 437).** Without peak-amplitude constraints, does the channel dispersion of the Gaussian erasure channel equal $V_{\mathrm{shell}}(P)$? That is, for every $P > 0$ and every $\varepsilon \in (0, 1/2)$, does

$$\lim_{n \to \infty} \frac{n C(P) - \ln M^*(n, P, \varepsilon)}{\sqrt{n}\, Q^{-1}(\varepsilon)} = \sqrt{V_{\mathrm{shell}}(P)}$$

hold?

## Background

In finite-blocklength channel coding (Strassen 1962; Hayashi 2009; Polyanskiy, Poor & Verdú 2010), the maximal coding rate at blocklength $n$ and error probability $\varepsilon \in (0, 1)$ admits the normal approximation

$$\ln M^*(n, P, \varepsilon) = n C(P) - \sqrt{n V(P)}\, Q^{-1}(\varepsilon) + o(\sqrt{n}),$$

where $V(P)$ is the **channel dispersion**. For the standard AWGN channel without fading, Polyanskiy, Poor, and Verdú (2010) proved that $V_{\mathrm{AWGN}}(P) = \frac{P(P + 2)}{2(1 + P)^2}$, achieved by equal-power shell codewords $\sum_{i=1}^n x_i^2 = n P$, and the matching converse holds under the block power constraint alone without any peak-amplitude restriction.

For coherent memoryless fading channels $Y_i = H_i X_i + Z_i$ (or equivalently the Gaussian erasure channel $Y_i = H_i (X_i + Z_i)$ with $H_i \sim \mathrm{Bernoulli}(1/2)$), the conditional information density $i(x; Y, H)$ at constant symbol power $x^2 = P$ has mean $C(P) = \frac{1}{4}\ln(1 + P)$ and variance

$$V_{\mathrm{shell}}(P) = \mathrm{Var}\big(\mathbb{E}[i(x; Y, H) \mid H]\big) + \mathbb{E}\big[\mathrm{Var}(i(x; Y, H) \mid H)\big] = \frac{(\ln(1 + P))^2}{16} + \frac{P(P + 2)}{4(1 + P)^2}.$$

Polyanskiy and Verdú (2011) and Collins and Polyanskiy (2019) established that $V_{\mathrm{shell}}(P)$ is indeed the exact dispersion when inputs satisfy a **peak-amplitude (or per-symbol power) constraint**, and achieves the upper bound on $\ln M^*$ via spherical/shell coding. However, unlike the non-fading AWGN channel, the converse proof for coherent fading channels relies on controlling the empirical distribution of per-symbol codeword energies $|x_i|^2$ via a peak-power bound: without peak-amplitude constraints, the block power constraint $\sum_{i=1}^n x_i^2 \le n P$ allows arbitrarily large energy spikes on small subsets of coordinates, obstructing the minimax/meta-converse reduction. Polyanskiy and Wu (2024, Ch. 22, §22.5, p. 437) highlight this exact Gaussian erasure channel $Y_i = H_i(X_i + Z_i)$ with $H_i \sim \mathrm{Bernoulli}(1/2)$ as the simplest coherent fading model for which the dispersion without peak-power constraints remains open.

## What is known

- **Exact capacity and finite-blocklength converse.** The capacity is $C(P) = \frac{1}{4}\ln(1 + P)$ nats per channel use. For every $n, M \ge 1$ and power-constrained code, the finite-blocklength converse $(1 - P_e)\ln M \le n C(P) + 1$ holds, implying $\ln M^*(n, P, \varepsilon) \le (n C(P) + 1) / (1 - \varepsilon)$ for all $\varepsilon \in (0, 1)$ (certified in `InfoTheory.Known.Certificates.GaussianErasureChannelDispersion`).
- **Achievability of $V_{\mathrm{shell}}(P)$.** Constant-amplitude / shell-constrained codes achieve
  $$\ln M^*(n, P, \varepsilon) \ge n C(P) - \sqrt{n V_{\mathrm{shell}}(P)}\, Q^{-1}(\varepsilon) + O(\ln n),$$
  so the upper limit satisfies $\limsup_{n\to\infty} \frac{n C(P) - \ln M^*(n, P, \varepsilon)}{\sqrt{n}\, Q^{-1}(\varepsilon)} \le \sqrt{V_{\mathrm{shell}}(P)}$ (Polyanskiy & Verdú 2011; Collins & Polyanskiy 2019; Polyanskiy & Wu 2024, Ch. 22).
- **Exact dispersion under peak-power constraints.** When codewords additionally satisfy a per-symbol peak constraint $|x_i(m)| \le A$ (for any fixed $A \ge \sqrt{P}$), the converse matches and the dispersion equals $V_{\mathrm{shell}}(P)$ (Collins & Polyanskiy 2019).
- **Non-fading AWGN baseline.** When erasures are absent ($H_i \equiv 1$), the dispersion $V_{\mathrm{AWGN}}(P) = \frac{P(P+2)}{2(1+P)^2}$ holds under the quadratic block power constraint alone, without peak-power constraints (Polyanskiy, Poor & Verdú 2010; Hayashi 2009).

## References

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2024, Chapter 22, Section 22.5, p. 437.
- A. Collins and Y. Polyanskiy, "Coherent multiple-antenna block-fading channels at finite blocklength," *IEEE Trans. Inf. Theory*, vol. 65, no. 1, pp. 380–405, 2019.
- Y. Polyanskiy and S. Verdú, "Scalar coherent fading channel: dispersion analysis," in *Proc. IEEE Int. Symp. Inf. Theory (ISIT)*, pp. 2959–2963, 2011.
- Y. Polyanskiy, H. V. Poor, and S. Verdú, "Channel coding rate in the finite blocklength regime," *IEEE Trans. Inf. Theory*, vol. 56, no. 5, pp. 2307–2359, 2010.
- M. Hayashi, "Information spectrum approach to second-order coding rate in channel coding," *IEEE Trans. Inf. Theory*, vol. 55, no. 11, pp. 4947–4966, 2009.
- V. Strassen, "Asymptotische Abschätzungen in Shannons Informationstheorie," in *Trans. Third Prague Conf. Inf. Theory*, pp. 689–723, 1962.
