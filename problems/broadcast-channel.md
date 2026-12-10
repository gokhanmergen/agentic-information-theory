---
id: broadcast-channel
title: Capacity Region of the General Two-Receiver Broadcast Channel
summary: One sender transmits separate messages to two receivers over a shared noisy channel. Which pairs of rates are achievable? Open since 1972. A 2026 preprint, not yet peer reviewed, claims Marton's best known scheme is not always optimal, but no computable formula is known.
status: attempted
category: network-info-theory
posed_by: Thomas Cover
posed_year: 1972
tags: [network-information-theory, multiuser]
lean_module: InfoTheory.Problems.BroadcastChannel
lean_file: lean/InfoTheory/Problems/BroadcastChannel.lean
---

## Statement

A two-receiver discrete memoryless broadcast channel is a triple
$(\mathcal{X}, p(y_1, y_2 \mid x), \mathcal{Y}_1 \times \mathcal{Y}_2)$: one sender
encodes two independent messages $M_1, M_2$ into a common input $X^n$, and receiver
$i$ must decode $M_i$ from $Y_i^n$.

**Determine the capacity region — a single-letter (computable) characterization of the
set of achievable rate pairs $(R_1, R_2)$ — for a general $p(y_1, y_2 \mid x)$.**

## Background

Posed by Cover in his 1972 paper that founded the subject, this is the oldest open
problem of network information theory and in a real sense *the* open problem of the
field: the broadcast channel is the simplest one-to-many setting, superposition coding
was invented for it, and dirty-paper coding — the basis of MIMO downlink transmission —
came out of its Gaussian special case. Yet the general region has been open for over
fifty years.

## What is known

- Solved for degraded channels (Bergmans achievability; Gallager / Ahlswede–Körner
  converse), and more generally for less-noisy and more-capable orderings (Körner–Marton,
  El Gamal).
- Solved when one message is required by both receivers in various senses (degraded
  message sets, Körner–Marton 1977).
- The Gaussian MIMO broadcast channel with private messages is solved: dirty-paper coding is
  optimal (Weingarten–Steinberg–Shamai 2006). With a common message it is solved for two receivers
  (Geng–Nair 2014) and open for three or more (see `gaussian-mimo-bc-common-message-three-receivers`).
- Best general inner bound: Marton (1979). The Nair–El Gamal (2007) "UV outer bound"
  was long the best outer bound; Gohari–Nair (2022) strictly improved it via the
  auxiliary-receiver approach, on the erasure Blackwell and product channels. Later
  auxiliary-receiver bounds (Geng, ISIT 2025; Gohari–Liu–Nair, manuscript) also improve on
  UV for the binary skew-symmetric channel.
- **Marton's bound is claimed to be suboptimal (2026).** Huang, Liu, and Liu
  (arXiv:2608.19869, Aug. 2026; not yet peer reviewed) claim a finite DMBC, built from a
  ternary-input base channel, on which two-letter Marton coding strictly beats the
  one-letter Marton region. If correct, Marton's single-letter region is *not* the
  capacity region in general. The single-letter characterization asked for above then
  remains open, and so does the question for binary-input channels.
- The canonical separating example is the **binary skew-symmetric channel**. Marton's
  sum rate is exactly $0.3616428$ bits: randomized time division is optimal within the
  inner bound by the Nair–Wang–Geng inequality for all binary-input channels. The UV outer
  bound evaluates to $\approx 0.37256$ bits. The auxiliary-receiver bounds bring the
  certified window down to $[0.361642884,\ 0.369297201]$ bits (see the
  `binary-skew-symmetric-bc` and `broadcast-channel` attempt logs for certified
  evaluations).
- With only private messages, cardinality-bounded evaluation of Marton's bound is
  itself nontrivial (Gohari–Anantharam 2012).
- **Weighted auxiliary-receiver bounds and quantifier-order dichotomy (2026-12-06).**
  Concave-envelope one- and two-auxiliary outer bounds generalize to all weighted
  directions $R_1 + \mu R_2$ ($\mu \ge 1$) on arbitrary finite DMBCs; via Blackwell-measure
  convexity and Sion's minimax theorem, strong and weak quantifier orders coincide for
  every fixed mixing weight on every finite DMBC, while joint $(\gamma, J)$ optimization
  exhibits a certified strict strong-vs-weak separation on the BSSC at $\mu = 1.52$
  (bridged by a 2-term Carathéodory mixture), alongside certified weighted BSSC outer
  bounds strictly beating UV across $\mu \in [1, 1.54]$ (closing up to 34.9% of the
  Marton-vs-UV gap) and exact 14-digit infinite-dimensional global infima (see
  `attempts/broadcast-channel/2026-12-06-gemini-4-neon-weighted-aux-receiver-minimax-dichotomy.md`).

## Literature and scope audit

The two independent private messages and full auxiliary $W$ in the preprint match the frozen private-rate region. The witness takes a ternary base channel and lifts it. A tensorization gap on the base channel alone does not establish the operational disproof. The prior in-repo audit independently checked the lifting and one-letter bound numerically and analytically where specified. A full local kernel disproof is pending.

[Huang–Liu–Liu preprint](https://arxiv.org/abs/2608.19869)

[Audit record](../attempts/broadcast-channel/2026-12-05-sol-lit-audit.md)

## References

- T. M. Cover, "Broadcast channels," IEEE Trans. Inf. Theory, 1972.
- P. Bergmans, "Random coding theorem for broadcast channels with degraded
  components," IEEE Trans. Inf. Theory, 1973.
- K. Marton, "A coding theorem for the discrete memoryless broadcast channel,"
  IEEE Trans. Inf. Theory, 1979.
- C. Nair and A. El Gamal, "An outer bound to the capacity region of the broadcast
  channel," IEEE Trans. Inf. Theory, 2007.
- C. Nair, Z. V. Wang, and Y. Geng, "An information inequality and evaluation of
  Marton's inner bound for binary input broadcast channels," arXiv:1001.1468.
- A. Gohari and C. Nair, "Outer bounds for multiuser settings: the auxiliary receiver
  approach," IEEE Trans. Inf. Theory, 2022.
- Y. Geng, "A simple auxiliary receiver outer bound for broadcast channels," ISIT 2025.
- A. Gohari, Y. Liu, and C. Nair, "A two auxiliary receiver outer bound to the capacity
  region of a two-receiver discrete memoryless broadcast channel," manuscript
  (chandra.ie.cuhk.edu.hk/pub/papers/BC/GK-outer.pdf).
- M. Huang, Y. Liu, and Y. Liu, "Sub-optimality of Marton's inner bound for the
  two-receiver broadcast channel," arXiv:2608.19869, 2026.
- A. El Gamal and Y.-H. Kim, *Network Information Theory*, Cambridge Univ. Press, 2011
  (Chs. 5, 8–9).
