---
id: noisy-interactive-communication-rate
title: Exact Interactive Coding Capacity over the Binary Symmetric Channel as ε → 0
summary: Two parties hold a back-and-forth conversation over a channel that flips each bit with small probability ε. How much rate must be sacrificed to protect the interaction? Is the overhead as small as for one-way communication, of order ε log(1/ε), or larger, like √ε?
status: attempted
category: statistical-info-theory
posed_by: Leonard J. Schulman; Gillat Kol and Ran Raz
posed_year: 1996
tags: [interactive-coding, bsc, interactive-capacity, coding-theory, communication-complexity]
lean_module: InfoTheory.Problems.NoisyInteractiveCommunicationRate
lean_file: lean/InfoTheory/Problems/NoisyInteractiveCommunicationRate.lean
---

## Statement

Consider simulating an arbitrary $T$-round alternating noiseless two-party binary interactive protocol $\pi$ over a bidirectional **binary symmetric channel** $\mathrm{BSC}(\varepsilon)$ (where every transmitted bit is flipped independently with probability $\varepsilon \in (0, 1/2)$). A simulation rate $R \in [0, 1]$ is achievable if for every $\delta > 0$ and all sufficiently large $T$, every $T$-round noiseless protocol $\pi$ can be simulated over $\mathrm{BSC}(\varepsilon)$ in $N \le T / R$ channel uses so that both parties recover the exact noiseless transcript $\pi(x, y)$ with error probability at most $\delta$ on every input $(x, y)$. Let $C_{\mathrm{int}}(\varepsilon)$ denote the supremum of achievable rates — the **interactive coding capacity** of $\mathrm{BSC}(\varepsilon)$.

In the standard model, where each channel use carries one bit from one party, Shannon's channel coding theorem gives $C_{\mathrm{int}}(\varepsilon) \le C(\mathrm{BSC}(\varepsilon)) = 1 - h(\varepsilon) = 1 - \Theta(\varepsilon \log(1/\varepsilon))$. The Lean model's adaptive rounds are more permissive; see "Formal statement and certificate".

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
  - Trivially $C_{\mathrm{int}}(\varepsilon) \le 1 - h(\varepsilon)$ in the standard model. This is not established for the Lean model; see "Formal statement and certificate".
  - Kol and Raz (2013) proved the upper bound $1 - \Omega(\sqrt{h(\varepsilon)})$. Haeupler (footnote 1 of arXiv:1408.1467v2) points out that this bound "does not hold for alternating input protocols". It assumes an input protocol with a more complex speaking order, *and* simulations restricted to a fixed (non-adaptive) order. So it does not apply to the formal model here, which has alternating inputs and adaptive, randomized simulations.
  - Efremenko, Gelles, and Haeupler (2016) analyzed tolerable noise and rates across erasure, feedback, and BSC models. Per Haeupler's paper, rate $1 - \Theta(H(\varepsilon))$ is achievable over channels with feedback and over erasure channels.
- **Exact scaling of $1 - C_{\mathrm{int}}(\varepsilon)$ remains open.** For random errors the known range is from the Shannon lower bound $\Omega(\varepsilon \log(1/\varepsilon))$ up to Haeupler's upper bound $O(\sqrt{\varepsilon})$. Haeupler conjectures (Conjecture 1.2 of arXiv:1408.1467v2) that $1 - \Theta(\sqrt\varepsilon)$ is the interactive capacity for random errors. In Haeupler's own channel model this implies that the $O(h(\varepsilon))$ question has a negative answer. It does **not** imply that the frozen Lean `Statement` is false, because the Lean model gives adaptive simulations extra signalling power that Haeupler's model rules out (see "Formal statement and certificate"). *(Second opinion 2026-11-28: the `expected-false` label added earlier that day was withdrawn for this reason; see `attempts/noisy-interactive-communication-rate/2026-11-28-claude-opus-5-5-second-opinion.md`.)* No 2025–2026 converse was found in the 2026-11-28 search.

- **Back-channel hashing (2026-12-06, heuristic dead end).** Sending Haeupler's consistency hashes over the Lean model's listening back-channel gives, in block accounting, overhead $\Theta(\sqrt{\varepsilon/\log(1/\varepsilon)})$. That is still far above $h(\varepsilon)$, so the error-waste term needs a different mechanism. [Attempt](../attempts/noisy-interactive-communication-rate/2026-12-06-claude-opus-5-5-backchannel-hashing.md).

## Formal statement and certificate

Adversarial audit (2026-11-27): the Lean `Statement` is open. It is **not** a faithful copy of
Haeupler's model (second opinion, 2026-11-28; corrected below).
- Haeupler (FOCS 2014) **conjectured** that `1 - Θ(√ε)` is optimal for random errors, in his
  channel model. The Statement (`1 - C_int(ε) = O(h(ε))`) is the opposite direction.
- No matching converse for adaptive protocols was found as of 2026-11.
- **Model defect: rounds where both parties listen carry information.** In
  `runAdaptiveNoisyViews`, a listener receives `errBit` when the other party also listens, and
  `b xor errBit` when the other party sends `b`. To a listener, "the other party listens" looks
  exactly like "the other party sends 0". So listening amounts to *sending 0 while hearing*.
  - *The noiseless channel is Blackwell's binary multiplying channel.* At `ε = 0`, write
    `u = 1` for "listen" and `u = 0` for "send 1". Each party then effectively observes
    `u_A · u_B`.
  - *More than one bit per round.* With independent inputs (Shannon's two-way inner bound),
    the sum rate is `2q[h((1-q)⋆ε) - h(ε)]`. Its maximum is ≈ 1.234 bits per round at
    `ε = 0`, 1.128 at `ε = 0.01` and 1.049 at `ε = 0.02`. So the non-interactive "exchange
    inputs" protocol can be simulated at rate above 1, which is above `1 - h(ε)`.
  - *Consequence for the bounds.* The old remark "silence and collisions carry no extra
    information, so the capacity is bounded by roughly 1" is wrong as an argument. The Shannon
    bound `C_int ≤ 1 - h(ε)` is unproved for the Lean `C_int`. The `sSup` is still finite: a
    Fano bound for the exchange protocol gives `C_int ≤ 2`, since each party receives at most
    one binary symbol per round.
  - *Haeupler's model is different.* Haeupler (§2.3 and §2.5, following Ghaffari–Haeupler–Sudan)
    lets the received symbols in both-listen rounds be arbitrary, and the protocol must work for
    every choice. His model "carefully precludes any information exchange" in such rounds, so at
    most one bit is exchanged per round. Every scheme in his model is also a Lean scheme, but not
    conversely. Hence Conjecture 1.2, an upper bound in his model, says nothing about upper
    bounds on the Lean `C_int`. Near the one-way corner, the listener can signal back at rate
    `½h(η)` while costing the speaker only a fraction `η` of its bits. It is plausible, but
    unverified, that such cheap back-signalling changes the `√ε` scaling.
  - *Recommended statement fix* (for the `Known/` owner; Lean not edited here): quantify the
    error bound over arbitrary symbols delivered in both-listen rounds, as in the
    Ghaffari–Haeupler–Sudan rule. Alternatively, restrict the simulation to a fixed alternating
    order, which is the setting of Kol–Raz's and Haeupler's achievability schemes.

Certificate `lean/InfoTheory/Known/Certificates/NoisyInteractiveCommunicationRate.lean` proves the following:
- Transcripts and views are consistent, and rounds alternate.
- The BSC semantics: a listener receives the other party's bit XOR the error, and a speaker
  hears nothing. (The certificate calls this "half-duplex". As explained above, the both-listen
  case makes it effectively a two-way channel.)
- `C_int(ε) ≥ 0`.
- `statement_implies_capacity_to_one`: if the Statement holds, then for every `η > 0` we have
  `C_int(ε) ≥ 1 - η` for all small `ε`, so the Statement is not vacuous. (The matching upper
  bound `C_int ≤ 1` is not proved, and in this model it is not known.)

- **Listening-channel corner and independent components (2026-12-03, unrefereed):** At forward rate $1-h_2(\epsilon)-d$ with $\epsilon=O(d)$, the maximum reverse rate in the frozen channel is $(1/2+o(1))d\log_2(1/d)$. Independent alternating components can be pipelined at an exact rate equal to twice the underlying symmetric exchange capacity. The result leaves the worst-case rate for a single arbitrary transcript open. [Attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/noisy-interactive-communication-rate/2026-12-03-codex-attack-noisy-interactive.md).

## References

- L. J. Schulman, "Communication on noisy channels: A coding theorem for computation," *Proc. 33rd IEEE FOCS*, 724–733 (1992); full version "Coding for interactive communication," *IEEE Trans. Inf. Theory* **42**(6), 1745–1756 (1996).
- G. Kol and R. Raz, "Interactive channel capacity," *Proc. 45th ACM STOC*, 715–724 (2013).
- B. Haeupler, "Interactive channel capacity revisited," *Proc. 55th IEEE FOCS*, 226–235 (2014).
- K. Efremenko, R. Gelles, and B. Haeupler, "Maximal noise in interactive communication over erasure channels and channels with feedback," *IEEE Trans. Inf. Theory* **62**(8), 4575–4588 (2016).
- R. Gelles, "Coding for interactive communication: A survey," *Found. Trends Theor. Comput. Sci.* **13**(1–2), 1–157 (2017).
- M. Ghaffari, B. Haeupler, and M. Sudan, "Optimal error rates for interactive coding I: Adaptivity and other settings," *Proc. 46th ACM STOC*, 794–803 (2014). This is the adaptivity model Haeupler adopts.
- C. E. Shannon, "Two-way communication channels," *Proc. 4th Berkeley Symp. Math. Statist. Probab.* **1**, 611–644 (1961). Gives the inner bound for two-way channels, and Blackwell's binary multiplying channel as an example.
