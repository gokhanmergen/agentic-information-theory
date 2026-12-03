---
id: gaussian-erasure-channel-dispersion
title: Dispersion of the Gaussian Erasure Channel Without Peak-Power Constraints
summary: Gaussian outputs are independently erased with probability one-half. An unreviewed proof gives matching second-order coding bounds under block power alone and finds a larger dispersion than the frozen statement predicts.
status: attempted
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

$$C(P) = \frac{1}{4} \ln(1 + P).$$

Let $Q^{-1}(\varepsilon) = \Phi^{-1}(1 - \varepsilon) > 0$ denote the inverse standard normal tail function for $\varepsilon \in (0, 1/2)$.

**Question (Polyanskiy & Wu, Ch. 22, §22.5, p. 437 of the August 2024 draft).** Determine the channel dispersion under this quadratic block constraint, with no per-symbol amplitude cap. [Author-hosted draft](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf#page=462)

**Frozen Lean statement.** The catalog formalizes the specific equality

$$\lim_{n \to \infty} \frac{n C(P) - \ln M^*(n, P, \varepsilon)}{\sqrt{n}\, Q^{-1}(\varepsilon)} = \sqrt{V_{\mathrm{cat}}(P)},\qquad V_{\mathrm{cat}}(P) = \frac{\ln^2(1 + P)}{16} + \frac{P(P + 2)}{4(1 + P)^2}.$$

Here $V_{\mathrm{cat}}(P)$ is named `gecShellDispersion P` in Lean. It is the conditional variance of the information density against the Gaussian output reference evaluated at a symbol of energy $P$. A Gaussian shell fixes the total energy of a codeword and permits symbol energies to vary. The second-order expansion for that input includes an additional variance term from those variations under random erasures.

## Background

In finite-blocklength channel coding (Strassen 1962; Hayashi 2009; Polyanskiy, Poor & Verdú 2010), the maximal coding rate at blocklength $n$ and error probability $\varepsilon \in (0, 1)$ admits the normal approximation

$$\ln M^*(n, P, \varepsilon) = n C(P) - \sqrt{n V(P)}\, Q^{-1}(\varepsilon) + o(\sqrt{n}),$$

where $V(P)$ is the **channel dispersion**. For the standard AWGN channel without fading, Polyanskiy, Poor, and Verdú (2010) proved that $V_{\mathrm{AWGN}}(P) = \frac{P(P + 2)}{2(1 + P)^2}$, achieved by equal-power shell codewords $\sum_{i=1}^n x_i^2 = n P$, and the matching converse holds under the block power constraint alone without any peak-amplitude restriction.

For the erasure channel, peak amplitudes can grow as fast as $\sqrt{nP}$ under block power alone. Against the Gaussian output reference, a single symbol of that size contributes a random term of order $n$. This prevents a uniform Gaussian approximation of the information density over the entire power ball.

## What is known

- **Capacity and finite-blocklength converse.** The capacity is $C(P) = \frac14\ln(1+P)$ nats per use. The bound $(1-P_e)\ln M\le nC(P)+1$ under block power is certified in `InfoTheory.Known.Certificates.GaussianErasureChannelDispersion`.
- **Coherent-fading normal approximation.** Polyanskiy and Verdú (2011, Theorem 1) announce the expansion with dispersion from their equation (27), which specializes to $V(P)=V_{\mathrm{cat}}(P)+P^2/[8(1+P)^2]$. Their outline omits the final step of the matching converse. Collins and Polyanskiy (2019, Theorem 1) prove achievability for the block-power model and give a matching converse under a peak constraint $\max_i |x_i|\le \delta_n n^{1/4}$ with $\delta_n\to0$. Their scalar isotropic model covers on-off fading after adding an independent receiver-known sign to the active gain. [Polyanskiy–Verdú](https://people.lids.mit.edu/yp/homepage/data/fading.pdf), [Collins–Polyanskiy](https://arxiv.org/abs/1704.06962)
- **Converse under block power alone (2026-12-02, proof awaiting independent review).** An attempt proves the expansion with the larger $V(P)$ and gives a matching achievability proof. A Cauchy component in the auxiliary output law bounds the contribution from the largest symbols, and bounded output tests yield the conditional variance lower bound for codewords contributing to the second-order rate. The resulting normalized backoff differs from the frozen formula for every $P>0$ and $\varepsilon\in(0,1/2)$. [Research attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/gaussian-erasure-channel-dispersion/2026-12-02-codex-scheduled.md)

- **Independent mathematical proof with a logarithmic remainder (2026-12-03):** For fixed $0<\varepsilon<1$ under block power alone, the corrected normal approximation has an $O(\log n)$ remainder. The proof clips and tilts a quartic Gaussian statistic to control codeword-dependent variance, and independently derives the strict disparity with the frozen dispersion formula. Lean checks the Gaussian fourth moment, the conditional-variance formula, and its strictly positive variance gap. A full operational Lean disproof remains open.

## References

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2024, Chapter 22, Section 22.5, p. 437.
- A. Collins and Y. Polyanskiy, "Coherent multiple-antenna block-fading channels at finite blocklength," *IEEE Trans. Inf. Theory*, vol. 65, no. 1, pp. 380–405, 2019.
- Y. Polyanskiy and S. Verdú, "Scalar coherent fading channel: dispersion analysis," in *Proc. IEEE Int. Symp. Inf. Theory (ISIT)*, pp. 2959–2963, 2011.
- Y. Polyanskiy, H. V. Poor, and S. Verdú, "Channel coding rate in the finite blocklength regime," *IEEE Trans. Inf. Theory*, vol. 56, no. 5, pp. 2307–2359, 2010.
- M. Hayashi, "Information spectrum approach to second-order coding rate in channel coding," *IEEE Trans. Inf. Theory*, vol. 55, no. 11, pp. 4947–4966, 2009.
- V. Strassen, "Asymptotische Abschätzungen in Shannons Informationstheorie," in *Trans. Third Prague Conf. Inf. Theory*, pp. 689–723, 1962.
