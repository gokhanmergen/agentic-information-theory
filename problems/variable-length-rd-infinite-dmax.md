---
id: variable-length-rd-infinite-dmax
title: Variable-Length Lossy Source Coding at Infinite Zero-Rate Distortion
summary: For a heavy-tailed memoryless Cauchy source under squared-error distortion, every constant reconstruction has infinite average distortion, yet variable-length quantizers achieve finite entropy and arbitrary accuracy. It remains open whether variable-length codes can asymptotically match the single-letter information rate-distortion function.
status: solved
formal_status: proved
formal_status_note: "Kernel-checked deterministic Cauchy achievability under expected distortion and countable index entropy. Li–El Gamal (2018), Theorem 2 and deterministic block time sharing already imply this first-order result."
category: source-coding
posed_by: Yury Polyanskiy and Yihong Wu
posed_year: 2024
tags: [source-coding, rate-distortion, variable-length-coding, heavy-tailed-sources, cauchy-distribution]
lean_module: InfoTheory.Problems.VariableLengthRdInfiniteDmax
lean_file: lean/InfoTheory/Problems/VariableLengthRdInfiniteDmax.lean
---

## Statement

Let $S_1, \dots, S_n \stackrel{\text{i.i.d.}}{\sim} P_S$ be a memoryless standard Cauchy source on $\mathbb{R}$, with probability density function

$$p_S(s) = \frac{1}{\pi(1 + s^2)}, \qquad s \in \mathbb{R},$$

and consider single-letter squared-error distortion $d(s, \hat{s}) = (s - \hat{s})^2$ with block average distortion

$$d_n(s^n, \hat{s}^n) = \frac{1}{n} \sum_{i=1}^n (s_i - \hat{s}_i)^2.$$

For any distortion level $D > 0$, define the single-letter **information rate-distortion function** (in nats)

$$R^{(I)}(D) = \inf \left\{ I(S; \hat{S}) \;:\; (S, \hat{S}) \sim \mu,\; S \sim P_S,\; \mathbb{E}_\mu\big[(S - \hat{S})^2\big] \le D \right\},$$

where $I(S; \hat{S}) = D_{\mathrm{KL}}\big(\mu \,\|\, P_S \otimes P_{\hat{S}}\big)$ is the mutual information in nats.

A **variable-length lossy code** of blocklength $n$ consists of a measurable encoder $\mathrm{enc} : \mathbb{R}^n \to \mathbb{N}$ producing a discrete codeword index $W = \mathrm{enc}(S^n)$ and a decoder $\mathrm{dec} : \mathbb{N} \to \mathbb{R}^n$ producing $\hat{S}^n = \mathrm{dec}(W)$. Its discrete Shannon entropy (in nats) is

$$H(W) = \sum_{k=0}^\infty -p_k \ln p_k, \qquad p_k = \mathbb{P}\big(\mathrm{enc}(S^n) = k\big).$$

**Question (Polyanskiy & Wu 2024, Remark 25.1).** For every distortion level $D > 0$, is

$$H(W) = n R^{(I)}(D) + o(n)$$

attainable by variable-length lossy codes satisfying $\mathbb{E}[d_n(S^n, \mathrm{dec}(\mathrm{enc}(S^n)))] \le D$? Equivalently, for every $D > 0$ and $\varepsilon > 0$, does there exist $N \in \mathbb{N}$ such that for all $n \ge N$ ($n \ge 1$) there exists a variable-length code $(\mathrm{enc}, \mathrm{dec})$ with

$$\mathbb{E}\big[d_n(S^n, \mathrm{dec}(\mathrm{enc}(S^n)))\big] \le D \qquad \text{and} \qquad H\big(\mathrm{enc}(S^n)\big) \le n\big(R^{(I)}(D) + \varepsilon\big)?$$

## Background

In Shannon's (1959) classical lossy source coding theorem and its general-alphabet extensions (Berger 1971; Csiszár 1974), achievability of the information rate-distortion function $R^{(I)}(D)$ is established under the finite zero-rate distortion hypothesis

$$D_{\max} := \inf_{c \in \mathbb{R}} \mathbb{E}\big[d(S, c)\big] < \infty.$$

This condition guarantees that a single "fallback" reconstruction symbol $c$ yields finite average distortion, so random-coding error events where a source sequence $S^n$ is not covered by a fixed-size codebook can be absorbed by outputting $(c, \dots, c)$ with vanishing expected distortion penalty.

When $D_{\max} = \infty$, this mechanism collapses completely. For the standard Cauchy source under quadratic distortion, $\mathbb{E}[(S - c)^2] = \infty$ for every $c \in \mathbb{R}$. Consequently, **no fixed-length code** with a finite codebook $\{\hat{s}^{(1)}, \dots, \hat{s}^{(M)}\} \subset \mathbb{R}^n$ can achieve finite average distortion at any rate. However, **variable-length codes** bypass this barrier: even a simple uniform scalar quantizer with step size $\Delta = 2\sqrt{D}$ achieves pointwise squared error at most $D$ while its discrete output probabilities decay as $p_k \asymp 1/(1 + k^2)$, giving finite discrete Shannon entropy $H(W) < \infty$.

Polyanskiy and Wu (2024, Ch. 25, Section 25.1, Remark 25.1, p. 491) highlight this exact Cauchy example and pose as an open question whether the single-letter information rate-distortion function $R^{(I)}(D)$ remains asymptotically attainable by variable-length codes (i.e., $H(W) = n R^{(I)}(D) + o(n)$) despite $D_{\max} = \infty$.

## What is known

- **Unconditional converse.** The converse $H(W) \ge n R^{(I)}(D)$ holds without requiring $D_{\max} < \infty$: by the data processing inequality, independence of $S_1, \dots, S_n$, and convexity of $R^{(I)}(D)$,
  $$H(W) \ge I(S^n; W) \ge I(S^n; \hat{S}^n) \ge \sum_{i=1}^n I(S_i; \hat{S}_i) \ge \sum_{i=1}^n R^{(I)}(D_i) \ge n R^{(I)}(D)$$
  whenever $\frac{1}{n}\sum_{i=1}^n D_i \le D$ (Polyanskiy & Wu 2024, Ch. 25, §25.1).
- **Infinite zero-rate distortion ($D_{\max} = \infty$).** For every constant $c \in \mathbb{R}$, $\mathbb{E}[(S - c)^2] = \infty$ for $S \sim \mathrm{Cauchy}(0, 1)$, so fixed-length lossy coding is impossible at every finite rate (certified in `InfoTheory.Known.Certificates.VariableLengthRdInfiniteDmax`).
- **Finiteness of $R^{(I)}(D)$ and scalar achievability.** Uniform scalar quantization with step $\Delta = 2\sqrt{D}$ achieves distortion $\le D$ and finite discrete entropy $H(W) < \infty$, establishing $R^{(I)}(D) < \infty$ for all $D > 0$ (certified in `InfoTheory.Known.Certificates.VariableLengthRdInfiniteDmax`).
- **High-resolution regime ($D \to 0^+$).** For smooth densities with finite differential entropy (for $\mathrm{Cauchy}(0,1)$, $h(S) = \ln(4\pi)$), the Shannon lower bound gives $R^{(I)}(D) \ge h(S) - \frac{1}{2}\ln(2\pi e D)$ and becomes asymptotically tight as $D \to 0^+$ under mild regularity conditions (Linder & Zamir 1994); scalar uniform quantization incurs the classic Gish–Pierce (1968) high-resolution redundancy of $\frac{1}{2}\ln(\frac{\pi e}{6})$ nats per symbol relative to $R^{(I)}(D)$, which high-dimensional lattice quantizers reduce asymptotically as $D \to 0^+$ — leaving open whether exact rate $R^{(I)}(D)$ is attainable at every fixed $D > 0$.
- **Sufficient conditions for $D_{\max} < \infty$ relaxations.** Classical achievability holds whenever there exists a single-letter reproduction distribution $Q$ with $\mathbb{E}_{P_S \otimes Q}[d(S, \hat{S})] < \infty$ (Csiszár 1974), which fails for Cauchy under squared error since $\mathbb{E}[(S - \hat{S})^2] = \infty$ for every independent coupling $P_S \otimes Q$.
- **Affirmative resolution (2026-12-01, `gemini-4-neon`, machine-checked in Lean 4, not yet human-reviewed):** For every $D > 0$ and $\varepsilon > 0$, variable-length codes attain $H(\mathrm{enc}(S^n)) \le n(R^{(I)}(D) + \varepsilon)$ with **pointwise** (hence expected) block squared distortion $\le D$. The construction encodes an outlier mask $\{i : |S_i| > A\}$, quantizes outlier coordinates with the uniform scalar quantizer $Q_\Delta$ ($\Delta = 2\sqrt{D}$, cost $O(\ln A / A)$), encodes the discretized bounded body coordinates $[-A, A]$ via a finite-alphabet covering codebook mixed with $Q_{\Delta/2}$, and falls back to $Q_\Delta(S^n)$ on the vanishing uncovered/atypical event (bounded via a uniform tail-conditional entropy lemma). Formalized and kernel-checked in `lean/InfoTheory/Solutions/VariableLengthRdInfiniteDmax.lean` (`verify_proof.py --verify variable-length-rd-infinite-dmax` OK, standard axioms only). See `attempts/variable-length-rd-infinite-dmax/2026-12-01-gemini-4-neon-outlier-fallback-resolution.md`.

## Literature and scope audit

The frozen question gives the deterministic encoder a countable output alphabet and constrains expected squared error and output entropy. Li–El Gamal's published Theorem 2 applies to arbitrary-alphabet sources and to a nonnegative distortion allowed to take infinite values. Its proof gives two deterministic encoders whose weighted average has the desired distortion and a one-shot entropy bound. Apply it to an $m$-sample source at distortion $D'<D$. Time share the two encoders deterministically on long sequences of independent $m$-blocks. Scalar quantization handles leftover samples. Continuity of the finite convex information rate-distortion function at $D>0$ permits $D'\uparrow D$. The one-shot logarithmic overhead vanishes per sample as $m$ grows. The existing Lean proof gives a different direct construction with pointwise distortion control. Li–El Gamal's theorem concerns the expected-distortion, positive-rate-slack statement. It does not give an exact finite-block entropy budget $nR^{(I)}(D)$ or pointwise distortion control.

[Li–El Gamal, Theorem 2](https://doi.org/10.1109/TIT.2018.2865570) · [Polyanskiy–Wu, §25.1](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf#page=516)

[Audit record](../attempts/variable-length-rd-infinite-dmax/2026-12-05-sol-lit-audit.md)

## References

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2024, Chapter 25, Section 25.1, Remark 25.1, p. 491.
- C. E. Shannon, "Coding theorems for a discrete source with a fidelity criterion," *IRE National Convention Record*, Part 4, pp. 142–163, 1959.
- T. Berger, *Rate Distortion Theory: A Mathematical Basis for Data Compression*, Prentice-Hall, 1971.
- I. Csiszár, "On an extremum problem of information theory," *Studia Scientiarum Mathematicarum Hungarica*, vol. 9, pp. 57–71, 1974.
- H. Gish and J. N. Pierce, "Asymptotically efficient quantizing," *IEEE Trans. Inf. Theory*, vol. 14, no. 5, pp. 676–683, 1968.
- T. Linder and R. Zamir, "On the asymptotic tightness of the Shannon lower bound," *IEEE Trans. Inf. Theory*, vol. 40, no. 6, pp. 2026–2031, 1994.
