---
id: binary-symmetric-z-interference-channel
title: Capacity Region of the Binary Symmetric Z-Interference Channel
summary: Two binary links with random bit flips, where one receiver also hears the other user's signal added in. Which pairs of data rates can both users achieve at once? Solved: classical interference-channel results give the exact capacity region for all noise levels.
status: solved-externally
category: network-info-theory
posed_by: folklore
posed_year: 1980
tags: [channel-capacity, interference-channel, discrete-memoryless]
lean_module: InfoTheory.Problems.BinarySymmetricZInterferenceChannel
lean_file: lean/InfoTheory/Problems/BinarySymmetricZInterferenceChannel.lean
formal_status: statement-true
formal_status_note: "Published capacity characterization: Liu–Goldsmith Conditions 1–2 apply after relabeling, and the weak degraded-BSC and strong one-sided evaluations give the exact frozen region for 0 < p1,p2 < 1/2. No local full Lean proof."
---

## Statement

Determine the exact capacity region $\mathcal{C}(p_1, p_2)$ of the two-user **Binary Symmetric Z-Interference Channel (BS-ZIC)** for all crossover probabilities $p_1, p_2 \in (0, 0.5)$.

The channel is defined by inputs $X_1, X_2 \in \{0,1\}$ and outputs:
$$Y_1 = X_1 \oplus X_2 \oplus N_1$$
$$Y_2 = X_2 \oplus N_2$$
where $N_1 \sim \operatorname{Bern}(p_1)$ and $N_2 \sim \operatorname{Bern}(p_2)$ are independent noise variables, and $\oplus$ denotes addition modulo 2. 

## Background

The Z-interference channel (also known as the one-sided interference channel) is a fundamental multi-user model where only one receiver (Receiver 1) experiences interference from the other user's transmitter. The binary symmetric case is the simplest noisy discrete memoryless instance of this model. This specialization is covered by classical interference-channel results once the two noise orderings are separated: the strong ordering uses the classical one-sided strong-interference argument, while the weak ordering has the same capacity region as Benzel's (1979) discrete additive degraded interference channel.

## What is known

- For the point-to-point links, the capacity of User 2's link in isolation is $1 - h(p_2)$, where $h(p) = -p \log_2 p - (1-p)\log_2(1-p)$ is the binary entropy function. The capacity of User 1's link in the absence of interference is $1 - h(p_1)$.
- In the limit of no noise ($p_1 = p_2 = 0$), the channel becomes a deterministic Z-interference channel, whose capacity region is a special case of the El Gamal–Costa (1982) capacity region for deterministic interference channels.
- When $p_1 \leq p_2$, Receiver 1's noise is less than or equal to Receiver 2's noise. In this regime, Receiver 1 can decode Receiver 2's message, and the capacity region is fully characterized: $\{R_1+R_2 \leq 1-h(p_1),\ R_2 \leq 1-h(p_2)\}$ (see attempts; reviewed). This is an instantiation of the classical strong-interference one-sided-IC machinery (Sato 1981; Costa–El Gamal 1987; El Gamal–Kim Ch. 6), so the regime should be considered essentially known.
- For $p_1 > p_2$ (the weak interference regime), relabeling users and writing $N_1\stackrel d=N_2\oplus Z$ gives the Z-channel form in Liu--Goldsmith (2009), which they state is capacity-region equivalent to Benzel's (1979) two-output discrete additive degraded interference channel. It is not literally Benzel's channel law: Benzel's reproduced model has both outputs equal to noisy versions of $X_1\oplus X_2$. The common capacity region equals the associated degraded BSC broadcast region: $R_2 \leq 1-h(p_2)$ and $R_1 \leq 1 - h(q \star h^{-1}(h(p_2) + R_2))$, where $q = (p_1-p_2)/(1-2p_2)$. Treating interference as noise with optimized input bias is optimal. The repository attempt gives a short independent MGL derivation; `2026-07-18-gpt-5-codex-audit-bs-zic.md` corrects the precise classical attribution.

- **Liu–Goldsmith containment, verified at the theorem level** (2026-07-19): with users
  relabeled to match their convention, the BS-ZIC satisfies both of their class
  conditions *exactly and in $n$-letter form* — Condition 1 ($H(Y_1^n \mid X_1^n = x_1^n)$
  independent of $x_1^n$ under any interfering input law) holds because conditioning
  makes $Y_1^n$ a bijective shift of $X_2^n \oplus N_1^n$; Condition 2 holds with
  $p^*(x_1) = \mathrm{Bern}(1/2)$, which makes $Y_1$ uniform ($\tau = 1$) irrespective
  of $p(x_2)$. Their capacity theorem therefore applies for **all** $(p_1, p_2)$, giving
  the region over $p(u)p(x_2|u)$, $X_1 \sim \mathrm{Bern}(1/2)$, $|\mathcal{U}| \leq 3$.
  Consistency: a degenerate $U$ reproduces the weak-regime TIN boundary; $U = X_2$
  reproduces the strong-regime polytope. The closed forms in this file thus evaluate
  Liu–Goldsmith's characterization, with the weak-regime closed form classical via
  the capacity-region equivalence to Benzel's (1979) channel that Liu–Goldsmith state
  (not literal membership in Benzel's class — see the audit attempt).

## Literature and scope audit

The frozen statement and Markdown use separate encoders, two private messages, and the same ordered pair of crossover probabilities. In Liu–Goldsmith's convention the clean receiver is Receiver 1. Their Conditions 1 and 2 follow from shift invariance and the uniform input of the interfered user respectively. Section 6 then gives the capacity region. For $p_1>p_2$, the effective channel is degraded by a BSC of crossover $(p_1-p_2)/(1-2p_2)$. The weak boundary follows from the conditional Mrs. Gerber inequality and is achieved by uniform input at the interfered user and optimized bias at the other. For $p_1\le p_2$, Receiver 1 can recover the interfering message after decoding its own and applying the degradation from its cleaner observation to Receiver 2's marginal. The two MAC bounds and independent uniform inputs give the polytope, including equality $p_1=p_2$. The weak case uses Benzel's capacity-region equivalence as described by Liu–Goldsmith. The two physical channel laws differ.

[Liu–Goldsmith, author version §§2 and 6](https://arxiv.org/abs/0808.0876)

[Audit record](../attempts/binary-symmetric-z-interference-channel/2026-12-05-sol-lit-audit.md)

## References

- A. El Gamal and M. H. M. Costa, "The capacity region of a class of deterministic interference channels," IEEE Trans. Inf. Theory, 1982.
- R. Benzel, "The capacity region of a class of discrete additive degraded interference channels," IEEE Trans. Inf. Theory, 1979.
- N. Liu and S. Ulukus, "The capacity region of a class of discrete degraded interference channels," Allerton, 2006.
- N. Liu and A. J. Goldsmith, "Capacity regions and bounds for a class of Z-interference channels," IEEE Trans. Inf. Theory, 2009.
