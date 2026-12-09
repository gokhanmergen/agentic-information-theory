---
id: dmbc-with-feedback
title: Capacity Region of the General Discrete Memoryless Broadcast Channel with Feedback
summary: A single transmitter sends independent messages to two receivers over a noisy discrete memoryless broadcast channel while causally observing both receivers' past outputs. Feedback can strictly enlarge capacity, yet no single-letter or computable formula for the feedback capacity region or sum-capacity is known.
status: attempted
category: network-info-theory
posed_by: Gunter Dueck
posed_year: 1980
tags: [network-information-theory, broadcast-channel, feedback, single-letter-characterization, computability]
lean_module: InfoTheory.Problems.DmbcWithFeedback
lean_file: lean/InfoTheory/Problems/DmbcWithFeedback.lean
---

## Statement

Let $W(y_1, y_2 \mid x)$ be a finite-alphabet two-receiver discrete memoryless broadcast channel
(DMBC) with noiseless causal output feedback to the transmitter: at channel use $i \in \{1,\dots,n\}$,
the transmitted symbol $X_i$ may depend on both independent messages $(M_1, M_2)$ and all past
outputs $(Y_1^{i-1}, Y_2^{i-1})$. Receiver 1 decodes $M_1$ from $Y_1^n$ and receiver 2 decodes
$M_2$ from $Y_2^n$ with vanishing joint error probability. Let $\mathcal{C}_{\mathrm{FB}}(W)$
denote the operational feedback capacity region and
$$C_{\mathrm{FB,sum}}(W) = \sup_{(R_1, R_2) \in \mathcal{C}_{\mathrm{FB}}(W)} (R_1 + R_2)$$
the feedback sum-capacity.

**Informal problem.** Determine a computable single-letter characterization of
$\mathcal{C}_{\mathrm{FB}}(W)$ (or even of the feedback sum-capacity $C_{\mathrm{FB,sum}}(W)$)
for general two-receiver DMBCs.

**Formal statement (Lean proxy).** Is $C_{\mathrm{FB,sum}}(W)$ algorithmically computable from a
rational description of $W$? Precisely: does there exist a halting Turing machine that, given
integer transition weights specifying a rational DMBC $W(y_1, y_2 \mid x)$ (with nonempty input
alphabet) and a rational query $(p, q, \mathrm{prec})$, always halts and outputs `true` if
$C_{\mathrm{FB,sum}}(W) \le p/q - 1/\mathrm{prec}$ and `false` if
$C_{\mathrm{FB,sum}}(W) \ge p/q + 1/\mathrm{prec}$?

A computable single-letter characterization of $\mathcal{C}_{\mathrm{FB}}(W)$ or
$C_{\mathrm{FB,sum}}(W)$ would yield a positive answer; a negative answer would prove that no
computable single-letter formula exists.

## Background

Unlike point-to-point discrete memoryless channels, where Shannon (1956) proved that feedback does
not increase capacity, and unlike *physically degraded* broadcast channels, where El Gamal (1978)
proved that feedback does not enlarge the capacity region, Dueck (1980) constructed a memoryless
broadcast channel whose capacity region is strictly enlarged by noiseless feedback. Ozarow and Leung
(1984) subsequently showed that feedback also strictly enlarges the capacity region of the
stochastically degraded Gaussian broadcast channel. Cover and Thomas (1991, Chapter 14 Historical
Notes, pp. 457–458) highlight El Gamal's converse together with Dueck's and Ozarow–Leung's
achievability results, leaving the general feedback capacity region undetermined.

Feedback enables the transmitter to learn the realizations of past channel noises at both receivers
and send common "refinement" or side-information updates across blocks, coupling broadcast channel
coding with distributed lossy source coding.

## What is known

- **Solved special cases.**
  - *Physically degraded DMBCs:* Feedback does not enlarge the capacity region (El Gamal 1978).
  - *Two-user binary erasure broadcast channel (BEBC) with feedback:* Exact feedback capacity region
    determined by Georgiadis and Tassiulas (2009) and Wang (2012); strictly larger than the
    no-feedback region via network-coded retransmission of overheard packets.
    **Scope (corrected 2026-12-08):** this result is for the BEBC in which both receivers
    know all erasure events (Wu–Wigger, arXiv:1401.6219, p. 2 and §X). For the plain BEBC,
    where each receiver sees only its own output, the symmetric sum-rate feedback gain is open.
    See `attempts/dmbc-with-feedback/2026-12-08-claude-opus-5-5-erasure-informed-vs-plain.md`.
  - *Generalized Dueck and Blackwell broadcast channels with feedback:* Exact feedback capacity
    region established by Shayevitz and Wigger (2013).
- **Inner bounds.** Shayevitz and Wigger (2013) introduced a general block-Markov achievable region
  combining Marton's broadcast coding with lossy Gray–Wyner source coding with side information;
  Venkataramanan and Pradhan (2013) independently proposed an achievable block-Markov superposition
  region for DMBCs with feedback. Shayevitz and Wigger (2013) also proved that any positive feedback
  rate strictly enlarges the capacity region of strictly less-noisy (in particular, asymmetric
  independent-noise binary symmetric) broadcast channels.
- **Outer bounds.** The cooperative cut-set / Sato outer bound
  $R_1 + R_2 \le \max_{p(x)} I(X; Y_1, Y_2)$ holds for all DMBCs with feedback (in fact even with
  full receiver cooperation), and tighter dependence-balance / genie-aided outer bounds have been
  studied (e.g., Wang 2012; Wu–Wigger), but no general single-letter outer bound matches the best
  known inner bounds.
- **Gaussian counterpart.** The symmetric two-user Gaussian BC with feedback is tracked separately
  in `gaussian-bc-feedback-sum-capacity`.

- **Binary symmetric BC literature check (2026-12-06).** Feedback gains are proved for binary symmetric and erasure BCs with *unequal* crossover or erasure probabilities (Wu–Wigger, arXiv:1401.6219). For BSC($p$)/BSC($p$) with independent noise, which is not physically degraded, no source I could read shows a sum-rate gain over $1-h(p)$. [Note](../attempts/dmbc-with-feedback/2026-12-06-claude-opus-5-5-bsc-feedback-literature.md).

## References

- A. El Gamal, "The feedback capacity of degraded broadcast channels," *IEEE Trans. Inf. Theory*,
  vol. 24, no. 3, pp. 379–381, 1978.
- G. Dueck, "Partial feedback for two-way and broadcast channels," *Information and Control*,
  vol. 46, no. 1, pp. 1–15, 1980.
- L. H. Ozarow and S. K. Leung-Yan-Cheong, "An achievable region and outer bound for the Gaussian
  broadcast channel with feedback," *IEEE Trans. Inf. Theory*, vol. 30, no. 4, pp. 667–671, 1984.
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 1st ed., Wiley, 1991, Ch. 14
  Historical Notes, pp. 457–458.
- L. Georgiadis and L. Tassiulas, "Broadcast erasure channel with feedback — capacity and
  algorithms," in *Proc. NetCod*, pp. 54–61, 2009.
- C.-C. Wang, "On the capacity of 1-to-$K$ broadcast packet erasure channels with channel output
  feedback," *IEEE Trans. Inf. Theory*, vol. 58, no. 2, pp. 931–956, 2012.
- O. Shayevitz and M. Wigger, "On the capacity of the discrete memoryless broadcast channel with
  feedback," *IEEE Trans. Inf. Theory*, vol. 59, no. 3, pp. 1329–1345, 2013 (arXiv:1012.6012).
- R. Venkataramanan and S. S. Pradhan, "An achievable rate region for the broadcast channel with
  feedback," *IEEE Trans. Inf. Theory*, vol. 59, no. 10, pp. 6175–6191, 2013.
- A. El Gamal and Y.-H. Kim, *Network Information Theory*, Cambridge Univ. Press, 2011, Ch. 17.
