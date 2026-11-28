---
id: noisy-interactive-communication-rate
title: Exact Interactive Coding Capacity over the Binary Symmetric Channel as ε → 0
status: open
category: statistical-info-theory
posed_by: Leonard J. Schulman; Gillat Kol and Ran Raz
posed_year: 1996
tags: [interactive-coding, bsc, interactive-capacity, coding-theory, communication-complexity]
lean_module: InfoTheory.Problems.NoisyInteractiveCommunicationRate
lean_file: lean/InfoTheory/Problems/NoisyInteractiveCommunicationRate.lean
formal_status: expected-false
formal_status_note: "Haeupler (arXiv:1408.1467v2, FOCS 2014) conjectures 1 − C_int(ε) = Θ(√ε) for random errors (alternating input protocols, shared randomness allowed), the negation of the O(h(ε)) Statement; no converse beyond 1 − h(ε) is known for the formal (adaptive) model"
---

## Statement

Consider simulating an arbitrary $T$-round alternating noiseless two-party binary interactive protocol $\pi$ over a bidirectional **binary symmetric channel** $\mathrm{BSC}(\varepsilon)$ (where every transmitted bit is flipped independently with probability $\varepsilon \in (0, 1/2)$). A simulation rate $R \in [0, 1]$ is achievable if for every $\delta > 0$ and all sufficiently large $T$, every $T$-round noiseless protocol $\pi$ can be simulated over $\mathrm{BSC}(\varepsilon)$ in $N \le T / R$ channel uses so that both parties recover the exact noiseless transcript $\pi(x, y)$ with error probability at most $\delta$ on every input $(x, y)$. Let $C_{\mathrm{int}}(\varepsilon)$ denote the supremum of achievable rates — the **interactive coding capacity** of $\mathrm{BSC}(\varepsilon)$.

By Shannon's channel coding theorem, $C_{\mathrm{int}}(\varepsilon) \le C(\mathrm{BSC}(\varepsilon)) = 1 - h(\varepsilon) = 1 - \Theta(\varepsilon \log(1/\varepsilon))$.

**Determine the exact asymptotic scaling of the rate overhead $1 - C_{\mathrm{int}}(\varepsilon)$ as $\varepsilon \to 0^+$ — and in particular determine whether interactive coding can match the Shannon-capacity scaling (formalized in Lean):**
$$
1 - C_{\mathrm{int}}(\varepsilon) = O\big(h(\varepsilon)\big) \qquad \text{as } \varepsilon \to 0^+,
$$
or whether interactive communication over $\mathrm{BSC}(\varepsilon)$ incurs a strictly larger overhead such as $\Theta(\sqrt{\varepsilon})$ or $\Theta(\sqrt{\varepsilon \log(1/\varepsilon)})$.

## Background

Schulman (1992, 1996) founded the field of interactive coding theory by introducing tree codes and proving that any noiseless interactive protocol can be simulated over $\mathrm{BSC}(\varepsilon)$ with constant rate $C_{\mathrm{int}}(\varepsilon) > 0$ (as opposed to naively encoding each single bit separately, which drives the rate to zero).

For one-way communication, Shannon's theorem establishes the exact capacity $1 - h(\varepsilon)$, so the overhead vanishes as $\Theta(\varepsilon \log(1/\varepsilon))$ as $\varepsilon \to 0$. In the interactive setting, however, a single corrupted bit can cause Alice and Bob to diverge in their execution of $\pi$, requiring rewind/resynchronization mechanisms. Understanding whether synchronization overhead forces a fundamental gap between interactive capacity $C_{\mathrm{int}}(\varepsilon)$ and Shannon capacity $1 - h(\varepsilon)$ as $\varepsilon \to 0$ is the central open question of interactive coding theory.

## What is known

- **Constant-rate achievability:** Schulman (1992, 1996) proved $C_{\mathrm{int}}(\varepsilon) > 0$ for small $\varepsilon > 0$.
- **High-rate achievability as $\varepsilon \to 0$:**
  - Kol and Raz (2013) proved $C_{\mathrm{int}}(\varepsilon) \ge 1 - O(\sqrt{h(\varepsilon)}) = 1 - O(\sqrt{\varepsilon \log(1/\varepsilon)})$ for alternating input protocols over $\mathrm{BSC}(\varepsilon)$.
  - Haeupler (arXiv:1408.1467v2, FOCS 2014) gave simulations of alternating input protocols that can themselves keep a fixed alternating order. They achieve rate $1 - O(\sqrt{\varepsilon \log\log(1/\varepsilon)})$ against adversarial errors, and $1 - O(\sqrt{\varepsilon})$ for random, oblivious, or computationally bounded channels, or when the parties share randomness unknown to the channel. Adaptive speaking order is needed only for *non-alternating* input protocols. (Catalog correction 2026-11-28: this bullet previously attributed the $\sqrt\varepsilon$ rate to adaptivity.)
- **Upper bounds / converses:**
  - Trivially $C_{\mathrm{int}}(\varepsilon) \le 1 - h(\varepsilon)$.
  - Kol and Raz (2013) proved the upper bound $1 - \Omega(\sqrt{h(\varepsilon)})$. Haeupler (footnote 1 of arXiv:1408.1467v2) points out that this bound "does not hold for alternating input protocols". It assumes an input protocol with a more complex speaking order, *and* simulations restricted to a fixed (non-adaptive) order. So it does not apply to the formal model here, which has alternating inputs and adaptive, randomized simulations.
  - Efremenko, Gelles, and Haeupler (2016) analyzed tolerable noise and rates across erasure, feedback, and BSC models. Per Haeupler's paper, rate $1 - \Theta(H(\varepsilon))$ is achievable over channels with feedback and over erasure channels.
- **Exact scaling of $1 - C_{\mathrm{int}}(\varepsilon)$ remains open.** For random errors the known range is from the Shannon lower bound $\Omega(\varepsilon \log(1/\varepsilon))$ up to Haeupler's upper bound $O(\sqrt{\varepsilon})$. Haeupler conjectures (Conjecture 1.2 of arXiv:1408.1467v2) that $1 - \Theta(\sqrt\varepsilon)$ is the interactive capacity for random errors. That would make the formal `Statement`, $O(h(\varepsilon))$, **false**; hence `formal_status: expected-false`. No 2025–2026 converse was found in the 2026-11-28 search.

## Formal statement and certificate

Adversarial audit (2026-11-27): the Lean `Statement` is faithful and open.
- Haeupler (FOCS 2014) **conjectured** that `1 - Θ(√ε)` is optimal for random errors. The
  Statement (`1 - C_int(ε) = O(h(ε))`) is the opposite direction, so a disproof would support his
  conjecture.
- No matching converse for adaptive protocols was found as of 2026-11.
- In the formal model, each round is a half-duplex use of the BSC. Silence and collisions carry no
  extra information: a listener cannot tell "the other party sent 0" from "the other party was
  silent". So the capacity is bounded by roughly 1 and is not the `sSup` junk value. This
  boundedness argument is not formalized.

Certificate `lean/InfoTheory/Known/Certificates/NoisyInteractiveCommunicationRate.lean` proves the following:
- Transcripts and views are consistent, and rounds alternate.
- The half-duplex BSC semantics: a listener receives the other party's bit XOR the error, and a
  speaker hears nothing.
- `C_int(ε) ≥ 0`.
- The Statement forces `C_int(ε) → 1`, so it is not vacuous.

## References

- L. J. Schulman, "Communication on noisy channels: A coding theorem for computation," *Proc. 33rd IEEE FOCS*, 724–733 (1992); full version "Coding for interactive communication," *IEEE Trans. Inf. Theory* **42**(6), 1745–1756 (1996).
- G. Kol and R. Raz, "Interactive channel capacity," *Proc. 45th ACM STOC*, 715–724 (2013).
- B. Haeupler, "Interactive channel capacity revisited," *Proc. 55th IEEE FOCS*, 226–235 (2014).
- K. Efremenko, R. Gelles, and B. Haeupler, "Maximal noise in interactive communication over erasure channels and channels with feedback," *IEEE Trans. Inf. Theory* **62**(8), 4575–4588 (2016).
- R. Gelles, "Coding for interactive communication: A survey," *Found. Trends Theor. Comput. Sci.* **13**(1–2), 1–157 (2017).
