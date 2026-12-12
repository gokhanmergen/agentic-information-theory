---
id: gaussian-mimo-bc-common-message-three-receivers
title: Capacity Region of the Three-Receiver Gaussian MIMO Broadcast Channel with Common and Private Messages
summary: A multi-antenna transmitter sends one message to all three receivers and a private message to each. Without the shared message the answer is known (dirty-paper coding), and with two receivers it is known too. With three receivers and a shared message the region is open. Lean 4 verifies that the natural one-cloud Gaussian scheme is not optimal, because receivers can usefully decode messages meant for others.
status: partially-solved
category: network-info-theory
posed_by: Hanan Weingarten, Yossef Steinberg and Shlomo Shamai; Yanlin Geng and Chandra Nair
posed_year: 2006
tags: [network-information-theory, broadcast-channel, gaussian-channel, mimo, common-message, dirty-paper-coding, three-receivers]
lean_module: InfoTheory.Problems.GaussianMimoBcCommonMessage
lean_file: lean/InfoTheory/Problems/GaussianMimoBcCommonMessage.lean
formal_status: disproved
formal_status_note: "Kernel-checked Lean 4 disproof of the frozen candidate region R_G. Two antennas per receiver, a separable two-code scheme in which one receiver decodes and strips another's private codeword, reaches a rate vector outside R_G. This is a catalog scope error: the candidate omits Gaussian layers decoded by receiver subsets. The true three-receiver capacity region remains open, and a statement fix has been requested."
---

## Statement

The three-receiver Gaussian MIMO (vector) broadcast channel has $t$ transmit antennas and
receivers with $r$ antennas each:
$$
Y_k = H_k X + Z_k, \qquad k = 1, 2, 3,
$$
where $H_k \in \mathbb{R}^{r \times t}$ and $Z_k \sim \mathcal{N}(0, I_r)$ is i.i.d. over time.
Every codeword satisfies $\sum_{i=1}^n \|x_i\|^2 \le nP$. Allowing different antenna counts per
receiver changes nothing, since zero rows of $H_k$ add pure-noise outputs. The sender has a
**common message** $M_0$ (rate $R_0$), which all three receivers must decode, and **private
messages** $M_1, M_2, M_3$ (rates $R_1, R_2, R_3$), where $M_k$ is decoded by receiver $k$.

**Candidate region.** Write $\phi_k(A) = \tfrac12 \log_2 \det(I + H_k A H_k^{\mathsf T})$. Fix
an encoding order $\pi$ of the three receivers, positive semidefinite $K_0, Q_1, Q_2, Q_3$ with
$\operatorname{tr}(K_0 + Q_1 + Q_2 + Q_3) \le P$, and let $L_k$ be the sum of the $Q_j$ for the
receivers $j$ encoded after $k$. A Gaussian cloud of covariance $K_0$ carries $M_0$ together
with a part $a_k \ge 0$ of each private message. Every receiver decodes the cloud and removes
it. The rest of $M_k$ is carried by a dirty-paper-coded layer of covariance $Q_k$. This reaches
every $(R_0, R_1, R_2, R_3) \ge 0$ with $a_k \le R_k$ and
$$
R_k - a_k \le \phi_k(Q_k + L_k) - \phi_k(L_k), \qquad
R_0 + a_1 + a_2 + a_3 \le \min_{k} \bigl[\phi_k(K_0 + Q) - \phi_k(Q)\bigr],
\quad Q := Q_1 + Q_2 + Q_3 .
$$
Let $\mathcal{R}_{\mathrm{G}}(H, P)$ be the closed convex hull of these rate vectors over all
orders and covariances.

**Question.** Is the capacity region of the three-receiver Gaussian MIMO broadcast channel with
common and private messages equal to $\mathcal{R}_{\mathrm{G}}(H, P)$ for every $t, r$,
$H_1, H_2, H_3$ and $P > 0$? More broadly: determine this capacity region.

A proof needs a three-receiver converse: an outer bound that is tight for this channel together
with a proof that Gaussian inputs optimize it. A disproof needs a scheme that beats every
Gaussian superposition and dirty-paper scheme. Candidates are non-Gaussian or structured codes,
or indirect decoding of the cloud.

## Background

The scalar Gaussian broadcast channel is degraded, so superposition coding gives its capacity
region for any number of receivers, with or without a common message (Cover 1972; Bergmans
1974). With several transmit antennas the channel is no longer degraded. For **private messages
only**, Weingarten, Steinberg and Shamai (2006) proved that dirty-paper coding achieves the
capacity region for any number of receivers. The proof introduced the enhanced-channel argument.
The sum capacity had been settled earlier through uplink–downlink duality (Caire–Shamai 2003;
Vishwanath–Jindal–Goldsmith 2003; Viswanath–Tse 2003; Yu–Cioffi 2004).

**A common message** breaks the enhancement argument. Weingarten, Steinberg and Shamai (ISIT 2006)
studied the two-user channel with common messages. Geng and Nair (2014) settled the two-receiver
case. Their new proof that Gaussian inputs are optimal shows that the UVW outer bound meets
Marton's inner bound with a common message. Gaussian signalling, with a cloud and dirty-paper
private layers, attains both. For two receivers, the analogue of $\mathcal{R}_{\mathrm{G}}$ is
therefore the capacity region. The paper does not treat more than two receivers. Asadi, Ong and
Johnson (2016) summarize the state of the art. The two-receiver region with common and private
messages is known, and so is the region for any number of receivers with private messages only.
For more than two receivers with both kinds of message, the region "has resisted solution".

Three receivers are harder for a structural reason. For discrete memoryless broadcast channels
with three receivers and degraded message sets, Nair and El Gamal (2009) showed that
superposition coding with indirect decoding beats plain superposition coding. The matching
discrete question is still open (see `degraded-message-sets-bc-three-receivers`). No three-receiver
analogue of the UVW outer bound is known to meet Marton's inner bound. The Gaussian MIMO problem
asks whether Gaussian structure saves the day, as it did for two receivers.

## What is known

- **Private messages only, any number of receivers:** the dirty-paper coding region is the
  capacity region (Weingarten–Steinberg–Shamai 2006). The $R_0 = 0$ face of
  $\mathcal{R}_{\mathrm{G}}$ contains this region (take $K_0 = 0$, $a_k = 0$). It is also
  achievable, so it equals this region, and the Statement holds on that face.
- **Common message only:** the channel is a compound Gaussian MIMO channel. Its capacity is
  $\max_{\operatorname{tr}K \le P} \min_k \phi_k(K)$, which is the $R_1 = R_2 = R_3 = 0$ face of
  $\mathcal{R}_{\mathrm{G}}$ (take $Q = 0$).
- **Two receivers with common and private messages:** solved by Geng–Nair (2014), with Gaussian
  signalling optimal. Jiao, Geng, So, Chu and Yang (2025) give a Gaussian Arimoto–Blahut algorithm
  that computes this two-receiver region.
- **Scalar channels ($t = r = 1$):** degraded, so superposition coding is optimal for every
  message set (Cover 1972; Bergmans 1974).
- **More than two receivers with common and private messages:** open; the region "has resisted
  solution" (Asadi–Ong–Johnson 2016). We found no paper that determines the region, or that
  states $\mathcal{R}_{\mathrm{G}}$ as a conjecture. The Statement formalizes the natural
  extension of the two-receiver answer. A literature search in December 2026 covered: three or
  more receivers with a common message; MIMO broadcast with general message sets; extensions of
  Geng–Nair.
- **Secrecy variants with two users** are solved: common and confidential messages
  (Ekrem–Ulukus 2012), and common, private and confidential messages (Goldfeld–Permuter 2019).
  These do not address three receivers.
- **The candidate $\mathcal{R}_{\mathrm{G}}$ is refuted on paper (December 2026; no Lean proof
  yet).** Take $t=r=2$, $P=3$, $H_1=I$, $H_2=\mathrm{diag}(1,0)$ and
  $H_3=\begin{psmallmatrix}1&1\\0&1\end{psmallmatrix}$. The rate vector
  $(\tfrac12\log_2 3,\tfrac12,0,0)$ is achievable: two independent AWGN codes, and receiver 3
  decodes receiver 1's private codeword and cancels it. The vector lies strictly outside
  $\mathcal{R}_{\mathrm{G}}$ (gap about $0.031$ bit in the direction $R_0+\tfrac23R_1$). The
  frozen `Statement` is therefore false. A repaired candidate must allow layers decoded by subsets
  of receivers. See
  `attempts/gaussian-mimo-bc-common-message-three-receivers/2026-12-11-claude-opus-5-5-pairwise-layer-disproof.md`.
- **Product special case.** Gohary and Davidson (2013) treat a product of two unmatched degraded
  Gaussian broadcast channels with a common message and three private messages, under
  per-subchannel power constraints. They prove that superposition coding with Gaussian
  signalling, which uses layers decoded by subsets of receivers, achieves the capacity region.
- **Machine-checked sanity facts.** Lean certificates show that the zero rate vector is
  operationally achievable and lies in $\mathcal{R}_{\mathrm{G}}$
  (`InfoTheory.Known.Certificates.GaussianMimoBcCommonMessage`).

## References

- T. M. Cover, "Broadcast channels," IEEE Trans. Inf. Theory, vol. 18, no. 1, pp. 2–14, 1972.
- P. P. Bergmans, "A simple converse for broadcast channels with additive white Gaussian noise,"
  IEEE Trans. Inf. Theory, vol. 20, no. 2, pp. 279–280, 1974.
- G. Caire and S. Shamai, "On the achievable throughput of a multiantenna Gaussian broadcast
  channel," IEEE Trans. Inf. Theory, vol. 49, no. 7, pp. 1691–1706, 2003.
- S. Vishwanath, N. Jindal, and A. Goldsmith, "Duality, achievable rates, and sum-rate capacity
  of Gaussian MIMO broadcast channels," IEEE Trans. Inf. Theory, vol. 49, no. 10,
  pp. 2658–2668, 2003.
- P. Viswanath and D. N. C. Tse, "Sum capacity of the vector Gaussian broadcast channel and
  uplink–downlink duality," IEEE Trans. Inf. Theory, vol. 49, no. 8, pp. 1912–1921, 2003.
- W. Yu and J. M. Cioffi, "Sum capacity of Gaussian vector broadcast channels," IEEE Trans. Inf.
  Theory, vol. 50, no. 9, pp. 1875–1892, 2004.
- H. Weingarten, Y. Steinberg, and S. Shamai, "The capacity region of the Gaussian
  multiple-input multiple-output broadcast channel," IEEE Trans. Inf. Theory, vol. 52, no. 9,
  pp. 3936–3964, 2006.
- H. Weingarten, Y. Steinberg, and S. Shamai, "On the capacity region of the multi-antenna
  broadcast channel with common messages," Proc. IEEE ISIT, 2006.
- C. Nair and A. El Gamal, "The capacity region of a class of three-receiver broadcast channels
  with degraded message sets," IEEE Trans. Inf. Theory, vol. 55, no. 10, pp. 4479–4493, 2009.
- E. Ekrem and S. Ulukus, "Capacity region of Gaussian MIMO broadcast channels with common and
  confidential messages," IEEE Trans. Inf. Theory, vol. 58, 2012 (DOI 10.1109/TIT.2012.2204529).
- Y. Geng and C. Nair, "The capacity region of the two-receiver Gaussian vector broadcast
  channel with private and common messages," IEEE Trans. Inf. Theory, vol. 60, no. 4,
  pp. 2087–2104, 2014; [arXiv:1202.0097](https://arxiv.org/abs/1202.0097).
- R. H. Gohary and T. N. Davidson, "The capacity region of a product of two unmatched Gaussian
  broadcast channels with three particular messages and a common message," IEEE Trans. Inf.
  Theory, vol. 59, no. 1, pp. 76–103, 2013; [arXiv:0911.0660](https://arxiv.org/abs/0911.0660).
- B. Asadi, L. Ong, and S. J. Johnson, "The DoF region of the three-receiver MIMO broadcast
  channel with side information and its relation to index coding capacity,"
  [arXiv:1608.03377](https://arxiv.org/abs/1608.03377), 2016 (Sec. I).
- Z. Goldfeld and H. H. Permuter, "MIMO Gaussian broadcast channels with common, private and
  confidential messages," [arXiv:1608.06057](https://arxiv.org/abs/1608.06057), v5, 2019.
- Jiao, Geng, So, Chu, and Yang, "Gaussian Arimoto–Blahut algorithm for
  capacity region calculation of Gaussian vector broadcast channels,"
  [arXiv:2503.16919](https://arxiv.org/abs/2503.16919), 2025.
- A. El Gamal and Y.-H. Kim, *Network Information Theory*, Cambridge Univ. Press, 2011 (Ch. 5, 8, 9).
