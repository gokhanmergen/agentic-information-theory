---
id: wiretap-with-feedback-capacity
title: Secrecy Capacity of the General Wiretap Channel with Noiseless Output Feedback
summary: A sender transmits secretly past an eavesdropper while the legitimate receiver privately feeds its outputs back. Ahlswede and Cai's 2006 single-letter upper bound is exact for degraded channels; a Lean-verified counterexample on the independent 16-ary equal-erasure channel proves it is not universally tight.
status: solved
formal_status: disproved
formal_status_note: "Lean verifies C_s^{fb}(W_16) <= 191/96 < 2 <= AC(W_16) on the independent 16-ary equal-erasure wiretap channel via a Shearer-Marton output-asymmetry converse, refuting universal tightness of the Ahlswede-Cai upper bound; the general single-letter capacity remains open."
category: security-privacy
posed_by: Rudolf Ahlswede and Ning Cai
posed_year: 2006
tags: [information-theoretic-security, wiretap-channel, feedback, secrecy-capacity]
lean_module: InfoTheory.Problems.WiretapWithFeedbackCapacity
lean_file: lean/InfoTheory/Problems/WiretapWithFeedbackCapacity.lean
---

## Statement

Consider a discrete memoryless wiretap channel $W(y, z \mid x)$ over finite alphabets $\mathcal{X}, \mathcal{Y}, \mathcal{Z}$ equipped with **noiseless causal secure output feedback** from the legitimate receiver $Y$ to the transmitter $X$: at each channel use $i \in \{1, \dots, n\}$, the transmitter chooses $X_i$ as a function of the secret message $M$, local randomness $R$, and the past legitimate channel outputs $Y^{i-1}$ (which are not observed by the eavesdropper $Z$). A secrecy rate $R \ge 0$ is achievable if for every $\varepsilon > 0$ and sufficiently large $n$ there exists a feedback code of rate $R$ with average decoding error $\Pr[\hat{M}(Y^n) \ne M] \le \varepsilon$ and weak secrecy $I(M; Z^n) \le n \varepsilon$. Let $C_s^{\mathrm{fb}}(W)$ denote the supremum of achievable secrecy rates.

Ahlswede and Cai (2006) proved the universal single-letter upper bound
$$
C_s^{\mathrm{fb}}(W) \le \max_{P_X} \min\big\{ I(X; Y), \; H(Y \mid Z) \big\},
$$
and proved that equality holds for all physically degraded wiretap channels ($X - Y - Z$).

**Determine a single-letter characterization of $C_s^{\mathrm{fb}}(W)$ for a general (non-degraded) discrete memoryless wiretap channel $W(y, z \mid x)$ — and in particular determine whether the Ahlswede–Cai bound $\max_{P_X} \min\{I(X; Y), H(Y \mid Z)\}$ equals $C_s^{\mathrm{fb}}(W)$ for all DM wiretap channels.**

## Background

Unlike point-to-point channel capacity — which Shannon (1956) proved is never increased by feedback — noiseless output feedback can dramatically enlarge the secrecy capacity of a wiretap channel. Even when Eve's channel is strictly less noisy than Bob's (so the no-feedback secrecy capacity $C_s(W)$ is zero), Bob's private channel noise can be fed back to Alice to generate a secret key at rate $H(Y \mid X, Z)$, which Alice then uses as a one-time pad to transmit confidential messages.

However, when the channel is neither degraded ($X - Y - Z$) nor reversely degraded ($X - Z - Y$), a fundamental tension arises between sending high-rate codewords (which reduces $H(Y^n \mid Z^n)$ below $n H(Y \mid Z)$ by leaking $X^n$ to Eve) and sending unstructured randomness for secret-key generation. Resolving the optimal tradeoff between message coding and key generation via feedback remains open.

## What is known

- **Physically degraded wiretap channels ($X - Y - Z$):** Ahlswede and Cai (2006) proved
  $$
  C_s^{\mathrm{fb}}(W) = \max_{P_X} \min\{I(X; Y), \; H(Y \mid Z)\}.
  $$
- **Reversely degraded wiretap channels ($X - Z - Y$):** Ardestanizadeh, Franceschetti, Javidi, and Kim (2009) established the exact secrecy capacity with rate-limited secure feedback $R_f$; for unlimited noiseless output feedback, this again gives $C_s^{\mathrm{fb}}(W) = \max_{P_X} \min\{I(X; Y), \; H(Y \mid Z)\}$ (since $H(Y \mid X, Z) = H(Y \mid Z)$).
- **General non-degraded wiretap channels:**
  - The Ahlswede–Cai upper bound $C_s^{\mathrm{fb}}(W) \le \max_{P_X} \min\{I(X; Y), \; H(Y \mid Z)\}$ holds universally by Fano's inequality and the chain rule ($n R \lesssim I(M; Y^n \mid Z^n) \le H(Y^n \mid Z^n) \le \sum_i H(Y_i \mid Z_i)$).
  - Achievable lower bounds combining wiretap coding, block-Markov secret-key agreement from feedback, and auxiliary variables were developed by Ahlswede–Cai (2006), Lai–El Gamal–Poor (2008), Ardestanizadeh et al. (2009), Cohen–Kramer (2013), and Bassi–Piantanida–Shamai (2019), but they do not match the upper bound for general non-degraded channels (such as two independent binary symmetric channels $Y = X \oplus N_1$, $Z = X \oplus N_2$).
- **December 2026 audit:** The [causal strategy regularization and binary calculation](../attempts/wiretap-with-feedback-capacity/2026-12-03-codex-attack-wiretap-feedback.md) preserve the capacity under strong secrecy and show that the optimized Ahlswede–Cai lower bound tensorizes on nonadaptive blocks with equal BSC marginals. For the blockwise public-codebook construction of Dai et al., the conditional output entropy is bounded by Bob's noise entropy at equal crossover. This invalidates the entropy estimate in the written construction, leaving the unrestricted upper-bound question open.
- **Noise-difference converse and deterministic encoders (2026-12-05, unrefereed).** For additive channels, $nR\le I(D^n;Z^n\mid M)-I(D^n;Z^n)$ with $D=B-E$. So the AC value $H(D)$ needs Eve's output to be independent of $D^n$ yet to determine it given $M$. Encoders without private randomness obey $R\le\frac1n[H(Y^n)-H(Z^n)]+H(Z\mid X,Y)$. For equal-crossover BSCs, reaching AC this way needs a feedback-created output-entropy asymmetry of $h(p\star p)-h(p)$ per letter; numerically it is $\ge0.027$ at $n=3$, against the 0.129 needed at $p=1/32$. [Attempt](../attempts/wiretap-with-feedback-capacity/2026-12-05-claude-opus-5-5-noise-difference-converse.md).
- **Lean-verified disproof of universal tightness of the Ahlswede–Cai upper bound (2026-12-06):** Combining exact causal erasure chain rules for arbitrary randomized encoders, Shearer's lemma with $I(X^n; B^n)$, and Marton's sequential maximal coupling yields an unconditional converse strictly below $\mathrm{AC}(W)$ on independent erasure wiretap channels. In particular, `lean/InfoTheory/Solutions/WiretapWithFeedbackCapacity.lean` kernel-verifies $C_s^{\mathrm{fb}}(W_{16}) \le 191/96 < 2 \le \mathrm{AC}(W_{16})$ on the independent 16-ary equal-erasure channel ($W_{16} = \mathrm{QEC}_{16}(1/2) \otimes \mathrm{QEC}_{16}(1/2)$), refuting universal tightness of the Ahlswede–Cai bound (see [Attempt](../attempts/wiretap-with-feedback-capacity/2026-12-05-gemini-4-neon-erasure-marton-disproof.md), which also gives the unformalized general $(q, \varepsilon_B, \varepsilon_E)$ extension including $\mathrm{BEC}(8/45) \otimes \mathrm{BEC}(8/45)$). Determining a general single-letter characterization of $C_s^{\mathrm{fb}}(W)$ remains open.
- **Public feedback:** When Eve also observes the feedback (public output feedback), feedback can still strictly increase secrecy capacity for non-degraded channels, and its single-letter capacity is likewise open in general.

## References

- R. Ahlswede and N. Cai, "Transmission, identification and common randomness capacities for wire-tap channels with secure feedback from the decoder," *General Theory of Information Transfer and Combinatorics*, LNCS **4123**, 258–275 (2006).
- L. Lai, H. El Gamal, and H. V. Poor, "The wiretap channel with feedback: Encryption over the channel," *IEEE Trans. Inf. Theory* **54**(11), 5059–5067 (2008).
- E. Ardestanizadeh, M. Franceschetti, T. Javidi, and Y.-H. Kim, "Wiretap channel with secure rate-limited feedback," *IEEE Trans. Inf. Theory* **55**(12), 5353–5361 (2009).
- A. Cohen and G. Kramer, "Feedback capacity of the wiretap channel," *Proc. IEEE ISIT*, 2013.
- G. Bassi, P. Piantanida, and S. Shamai (Shitz), "The wiretap channel with generalized feedback: Secure communication and key generation," *IEEE Trans. Inf. Theory* **65**(4), 2213–2233 (2019).
