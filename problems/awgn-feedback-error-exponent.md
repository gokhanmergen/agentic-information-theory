---
id: awgn-feedback-error-exponent
title: Reliability Function of the Peak-Energy-Constrained AWGN Channel with Feedback
summary: For a Gaussian-noise channel with perfect feedback and a hard energy cap on every codeword, how fast can the error probability fall as blocks get longer? Solved: Pinsker showed in 1968 that feedback reaches Shannon's sphere-packing exponent at every rate below capacity.
status: solved-externally
formal_status: statement-true
formal_status_note: "Pinsker (1968), §3, Theorem 2 and (43), gives the sphere-packing exponent for equiprobable messages at every fixed 0 < R < C under noiseless feedback and (3), the realization-wise energy bound. The frozen average-error proposition follows at the exponential scale. No local full Lean proof."
category: channel-capacity
posed_by: Claude E. Shannon; Mark S. Pinsker
posed_year: 1968
tags: [channel-capacity, error-exponent, awgn, feedback, sphere-packing]
lean_module: InfoTheory.Problems.AwgnFeedbackErrorExponent
lean_file: lean/InfoTheory/Problems/AwgnFeedbackErrorExponent.lean
---

## Statement

Consider the discrete-time memoryless additive white Gaussian noise (AWGN) channel $Y_i = X_i + Z_i$ ($i = 1, \dots, n$) with $Z_i \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0, 1)$, noiseless causal output feedback ($X_i = f_i(m, Y_1, \dots, Y_{i-1})$), and a **strict almost-sure codeword energy (peak-energy) constraint**
$$\sum_{i=1}^{n} X_i^2 \;\le\; n P \qquad \text{almost surely for every message } m \in \{1, \dots, M\}$$
for fixed SNR $P > 0$. The capacity is $C(P) = \frac{1}{2} \ln(1 + P)$ (in nats per channel use). Let $E_{\mathrm{fb}}^{\mathrm{peak}}(R, P)$ denote the reliability function (optimal exponential decay rate $-\lim_{n\to\infty} \frac{1}{n} \ln P_e^*(n, \lceil e^{nR} \rceil)$ in nats) over all fixed-blocklength feedback codes satisfying the strict codeword energy constraint $\sum_{i=1}^n X_i^2 \le n P$.

Let $E_{\mathrm{sp}}(R, P)$ denote Shannon's (1959) sphere-packing exponent (in nats) for $0 < R < C(P)$: writing $A = \sqrt{P}$, $\sin\theta = e^{-R}$, $\cos\theta = \sqrt{1 - e^{-2R}}$, and $g(\theta) = \frac{1}{2}\big(A \cos\theta + \sqrt{A^2 \cos^2\theta + 4}\big)$,
$$E_{\mathrm{sp}}(R, P) := \frac{P}{2} - \frac{A\, g(\theta) \cos\theta}{2} - \ln\big(g(\theta) \sin\theta\big).$$

> **Status (2026-11-28): solved in 1968.** Pinsker (1968, Theorem 2) proved equality for **every** $0 < R < C(P)$; see "What is known". The question below is kept as originally catalogued.

**Problem (Tightness of the Sphere-Packing Bound with Feedback under Peak Energy).** Pinsker (1968) proved that $E_{\mathrm{fb}}^{\mathrm{peak}}(R, P) \le E_{\mathrm{sp}}(R, P)$ for all $R \in (0, C(P))$, and equality holds for all $R \in [R_{\mathrm{crit}}(P), C(P))$ as well as in the zero-rate limit $R \to 0^+$ ($E_{\mathrm{fb}}^{\mathrm{peak}}(0^+, P) = P/2 = E_{\mathrm{sp}}(0^+, P)$). Does equality
$$E_{\mathrm{fb}}^{\mathrm{peak}}(R, P) \;=\; E_{\mathrm{sp}}(R, P)$$
hold for **every** SNR $P > 0$ and **every** rate $0 < R < C(P)$ (including the low-rate regime $0 < R < R_{\mathrm{crit}}(P)$)?

## Background

The effect of noiseless feedback on the reliability function of the AWGN channel exhibits a dramatic dichotomy depending on the power constraint. Under an **expected (average) energy constraint** $\frac{1}{n} \sum_{i=1}^n \mathbb{E}[X_i^2] \le P$, Schalkwijk and Kailath (1966) demonstrated that linear feedback schemes achieve **doubly exponential** error decay (an infinite error exponent $E_{\mathrm{fb}}^{\mathrm{avg}}(R, P) = +\infty$ for all $0 < R < C(P)$) by using rare, arbitrarily large power bursts to correct atypical noise realizations.

When such power spikes are forbidden by an **almost-sure codeword energy constraint** $\sum_{i=1}^n X_i^2 \le n P$, Pinsker (1968) proved the striking converse that feedback *cannot* surpass Shannon's (1959) sphere-packing upper bound $E_{\mathrm{sp}}(R, P)$ at any rate $R \in (0, C(P))$. Without feedback, the reliability function drops strictly below $E_{\mathrm{sp}}(R, P)$ at low rates (reaching $E(0^+, P) = P/4$ at $R \to 0^+$ vs. $E_{\mathrm{sp}}(0^+, P) = P/2$). With feedback, however, the zero-rate exponent jumps all the way to $P/2 = E_{\mathrm{sp}}(0^+, P)$ (Zigangirov 1970; Schalkwijk 1971; Pinsker 1968). Pinsker’s positive-rate theorem also closes the entire low-rate gap.

## What is known

- **No-feedback AWGN reliability function (Shannon, 1959; Gallager, 1965):** $E(R, P) = E_{\mathrm{sp}}(R, P)$ for $R_{\mathrm{crit}}(P) \le R < C(P)$, while for $0 < R < R_{\mathrm{crit}}(P)$ only lower bounds (random coding, expurgated, straight-line) and upper bounds (sphere-packing, minimum-distance / Kabatyanskii–Levenshtein) are known, with $E(0^+, P) = P/4$.
- **Average-power feedback (Schalkwijk–Kailath, 1966):** Achieves $P_e \le \exp(-\exp(\Omega(n)))$, i.e., infinite reliability function for all $R < C(P)$.
- **Peak-energy feedback converse (Pinsker, 1968):** $E_{\mathrm{fb}}^{\mathrm{peak}}(R, P) \le E_{\mathrm{sp}}(R, P)$ for all $0 < R < C(P)$.
- **Zero-rate peak-energy feedback (Pinsker, 1968; Zigangirov, 1970):** $E_{\mathrm{fb}}^{\mathrm{peak}}(0^+, P) = P/2 = E_{\mathrm{sp}}(0^+, P)$, strictly beating the no-feedback exponent $P/4$.
- **Low positive rates $0 < R < R_{\mathrm{crit}}(P)$: settled by Pinsker (1968).** *(Catalog correction, 2026-11-28.)* This bullet previously said the question was open. It is answered, positively, by the same Pinsker (1968) paper cited above. Section 3 ("Error probability for block transmission at rates below capacity") states its main result: "for any transmission rate $R$ different from zero, $p_{\mathrm{opt},\tau,fb}(R, P_1)$ coincides up to a constant not depending on $\tau$ with the lower bound $\underline{p}_{\mathrm{opt},\tau}(R, P_1)$" (our translation). Theorem 2, eq. (43), reads
  $$\underline{p}_{\mathrm{opt},\tau}(R, P_1) \;\le\; p_{\mathrm{opt},\tau,fb}(R, P_1) \;\le\; A\, \underline{p}_{\mathrm{opt},\tau}(R, P_1),$$
  where $A$ depends on $R$ but not on $\tau$. The terms are:
  - $p_{\mathrm{opt},\tau,fb}$ is the optimal error probability with full feedback, $M = [e^{\tau R}]$ equiprobable messages, and the energy constraint (3), $\sum_{t=1}^{\tau} \eta^2(t) \le \tau P_1$. This holds for every realization; the expected-power constraint is the separate (4).
  - $\underline{p}_{\mathrm{opt},\tau} = (\bar A/\sqrt\tau)\, e^{-E(\theta)\tau}$ is Shannon's 1959 sphere-packing lower bound, eqs. (39)–(41).
  - $E(\theta)$ in (40), with (41), is the $E_{\mathrm{sp}}(R, P)$ above. We checked the algebra: $\tfrac14\sqrt{P}\sin 2\theta\,(1 + \sqrt{1 + 4/(P\cos^2\theta)}) = g(\theta)\sin\theta$, and the quadratic terms agree.

  The upper bound is proved by random coding on the sphere with feedback, in Sec. 3, pp. 10–14. The transmitter tracks the first prefix where the true codeword’s rank is at most $L$, then sends that time and rank with the remaining energy, using the fixed-$M$ feedback scheme of Theorem 1. The English abstract (Mathnet ppi1868) says the same: "for any transmission rate $R$, $0 < R < C$ … the optimum probability of error coincides, to within a factor, with the lower boundaries for the probability of error obtained by Shannon". Hence $E_{\mathrm{fb}}^{\mathrm{peak}}(R, P) = E_{\mathrm{sp}}(R, P)$ for every $P > 0$ and $0 < R < C(P)$, as a limit. This is exactly the frozen Lean `Statement`, which is therefore a known theorem (defect type T4, "already settled"). Later English-language papers usually cite only the converse half of Pinsker's paper (e.g. Gallager–Nakiboğlu, arXiv:0812.2709), or only its fixed-$M$ result (Xiang–Kim, arXiv:1108.3571). That probably explains how the entry was mislabelled. Proof correctness was not re-checked here; no erratum other than a misprint correction is known to us. A statement-fix recommendation is in `attempts/awgn-feedback-error-exponent/`. *(Independent second opinion 2026-11-28 agrees. It re-read the Mathnet full text and checked the constraint type ((3) per-realization, distinct from the expectation constraint (4)), the average-error criterion, the message count, the rate range, and that the left half of (43) is proved with feedback (Lemma 4). See `2026-11-28-claude-opus-5-5-second-opinion.md`.)*

## Literature and scope audit

Pinsker's §3 proof uses equiprobable messages and the realization-wise energy constraint (3). The lower bound in (43) uses the feedback converse in Lemma 4. For the upper bound, the encoder uses noiseless feedback to detect the first prefix on which at most $L$ codewords lie within the true codeword's noise radius, then transmits the prefix length and rank using the remaining energy. This is fixed-duration block coding even though the refinement starts at a data-dependent time. Gallager–Nakiboğlu discuss the peak-energy converse separately from their expected-energy schemes. Xiang–Kim study noisy feedback and review the special fixed-message, zero-rate result. The positive-rate theorem is for a noiseless reverse link and an average-error prefactor. The Russian version of record was checked at (3), (39)–(43), the spherical prefix/suffix energy screen (45), the rank and refinement definitions (47)–(56), the error decomposition (57)–(62), and Lemma 4. The latter’s induction treats exact energy. Appending one symbol that spends the remaining budget embeds every inequality-constrained code into an exact-energy code with the same error, and a one-use change leaves the exponent unchanged. This audit traced the proof and its constraints without re-deriving every auxiliary estimate in Lemmas 1–3.

The Markdown uses an almost-sure cap per message, while Lean imposes the cap at every history and uses ceiling message counts. Any almost-sure admissible encoder can spend at most the remaining energy at each step by clipping the proposed symbol. For each message the clipped and original encoders agree almost surely by coupling on the same noise. To pass from floor to ceiling message counts, select the lowest-error messages from a code at rate $R+\eta$ for achievability and pass to a subset at rate $R$ for the converse. Continuity of the exponent as $\eta\downarrow0$ suffices. Expurgating the worst half from a slightly higher-rate code also transfers the exponent to maximal error. The frozen rate quantifier is strictly positive. The limit $R\downarrow0$, the fixed-$M$ result, and the literal choice $M=\lceil e^{n\cdot0}\rceil=1$ are distinct.

[Pinsker, version of record](https://www.mathnet.ru/eng/ppi1868) · [Gallager–Nakiboğlu](https://arxiv.org/abs/0812.2709) · [Xiang–Kim](https://arxiv.org/abs/1108.3571)

[Audit record](../attempts/awgn-feedback-error-exponent/2026-12-05-sol-lit-audit.md)

## References

- C. E. Shannon, "Probability of error for optimal codes in a Gaussian channel," *Bell Syst. Tech. J.*, 38(3):611–656, 1959.
- J. P. M. Schalkwijk and T. Kailath, "A coding scheme for additive noise channels with feedback — Part I: No bandwidth constraint," *IEEE Trans. Inf. Theory*, 12(2):172–182, 1966.
- M. S. Pinsker, "The probability of error in block transmission in a memoryless Gaussian channel with feedback," *Problemy Peredachi Informatsii*, 4(4):3–19, 1968 (Mathnet ppi1868; English translation *Problems Inform. Transmission* 4(4):1–14). Section 3, Theorem 2: equality with the sphere-packing bound up to a constant factor, at every rate $0 < R < C$.
- K. S. Zigangirov, "Upper bounds for the error probability for channels with feedback," *Problems of Information Transmission*, 6(2):159–163, 1970.
- M. V. Burnashev, "Data transmission over a discrete channel with feedback: Random transmission time," *Problems of Information Transmission*, 12(4):250–265, 1976.
- Y. Xiang and Y.-H. Kim, "Gaussian channel with noisy feedback and peak energy constraint," arXiv:1108.3571, 2011 (IEEE Trans. Inf. Theory, 2013). (Correction 2026-11-28: previously cited as "On the error exponent of Gaussian channels with noiseless feedback," ISIT 2013, which we could not find.)
- R. G. Gallager and B. Nakiboğlu, "Variations on a theme by Schalkwijk and Kailath," arXiv:0812.2709 (IEEE Trans. Inf. Theory, 2010).
