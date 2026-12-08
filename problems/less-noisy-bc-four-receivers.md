---
id: less-noisy-bc-four-receivers
title: Capacity Region of the Four-Receiver Less-Noisy Broadcast Channel
summary: A single transmitter sends four independent private messages over a discrete memoryless broadcast channel whose four receivers form a less-noisy chain. Layered superposition coding achieves capacity for two and three less-noisy receivers, yet whether four-level superposition coding achieves the full capacity region remains open.
status: attempted
category: network-info-theory
posed_by: Abbas El Gamal and Young-Han Kim; Chandra Nair and Zizhou Vincent Wang
posed_year: 2010
tags: [network-information-theory, broadcast-channel, less-noisy, four-receivers, superposition-coding, single-letter-characterization]
lean_module: InfoTheory.Problems.LessNoisyBcFourReceivers
lean_file: lean/InfoTheory/Problems/LessNoisyBcFourReceivers.lean
---

## Statement

Let $W(y_1, y_2, y_3, y_4 \mid x)$ be a finite-alphabet four-receiver discrete memoryless broadcast
channel (4-DMBC) with marginal channels $W_j(y_j \mid x)$ for $j \in \{1, 2, 3, 4\}$. Recall that
receiver $Y_a$ is *less noisy* than receiver $Y_b$ (written $Y_a \succeq Y_b$) in the sense of
Körner and Marton (1975) if
$$I(U; Y_b) \le I(U; Y_a)$$
for every finite auxiliary random variable $U$ forming a Markov chain $U - X - (Y_a, Y_b)$. Suppose
$W$ satisfies the four-receiver less-noisy chain condition
$$Y_1 \succeq Y_2 \succeq Y_3 \succeq Y_4.$$

The transmitter sends four independent private messages $M_j \in \{1, \dots, \lfloor 2^{n R_j} \rfloor\}$
($j = 1, 2, 3, 4$) over $n$ channel uses, and receiver $j$ decodes $M_j$ from $Y_j^n$ with vanishing
average joint error probability. Let $\mathcal{C}(W) \subseteq \mathbb{R}_{\ge 0}^4$ denote the
operational capacity region (topological closure of achievable rate tuples).

The four-level superposition coding achievable region $\mathcal{R}_{\mathrm{sup}}(W)$ is the
closure of the set of nonnegative tuples $(R_1, R_2, R_3, R_4)$ satisfying
$$\begin{aligned}
R_4 &\le I(U_4; Y_4 \mid Q), \\
R_3 &\le I(U_3; Y_3 \mid Q, U_4), \\
R_2 &\le I(U_2; Y_2 \mid Q, U_4, U_3), \\
R_1 &\le I(X; Y_1 \mid Q, U_4, U_3, U_2),
\end{aligned}$$
for some joint distribution $p(q, u_4, u_3, u_2, x)$ (equivalently, with Markov chain
$U'_4 - U'_3 - U'_2 - X$ given $Q$ under the substitution $U'_4 = U_4$, $U'_3 = (U_4, U_3)$,
$U'_2 = (U_4, U_3, U_2)$).

**Open problem (El Gamal & Kim 2010, Lecture 5, pp. 5–47–5–48, Open Problem #1).** Does the
four-level superposition coding region $\mathcal{R}_{\mathrm{sup}}(W)$ equal the capacity region
$\mathcal{C}(W)$ for every finite-alphabet four-receiver less-noisy broadcast channel
$Y_1 \succeq Y_2 \succeq Y_3 \succeq Y_4$?

## Background

For broadcast channels ordered by receiver quality, the hierarchy of channel comparisons is
$$\text{degraded} \implies \text{less noisy} \implies \text{more capable}.$$
For *degraded* broadcast channels with any number $K$ of receivers, Bergmans (1973) and Gallager
(1974) proved that $K$-level superposition coding achieves the full private-message capacity region.
For *two-receiver less-noisy* broadcast channels ($Y_1 \succeq Y_2$), Körner and Marton (1975, 1977)
established that two-level superposition coding achieves the capacity region (including a common
message), using the Csiszár sum identity to single-letterize the converse without requiring
degradedness.

Extending the converse to $K \ge 3$ less-noisy receivers proved surprisingly subtle: the standard
two-receiver auxiliary identification $U_i = (M_2, Y_1^{i-1}, Y_2^{i+1:n})$ does not immediately
chain across three or more receivers. Nair and Wang (2011) resolved the *three-receiver* less-noisy
case ($Y_1 \succeq Y_2 \succeq Y_3$) by introducing a carefully matched pair of past/future
auxiliaries and establishing that three-level superposition coding is optimal for private messages
(and with a common message). However, their converse argument breaks down at $K = 4$ receivers,
leaving the optimality of four-level superposition coding open as highlighted in El Gamal and Kim's
*Lecture Notes on Network Information Theory* (`arXiv:1001.3404v1`, Jan 2010, Lecture 5,
pp. 5–47–5–48, Open Problem #1) and *Network Information Theory* (2011, Ch. 5).

## What is known

- **Solved cases of less-noisy broadcast channels:**
  - *Two receivers ($K = 2$):* Two-level superposition coding achieves the capacity region
    (Körner–Marton 1975, 1977).
  - *Three receivers ($K = 3$):* Three-level superposition coding achieves the capacity region for
    both private messages and degraded/common message sets (Nair–Wang 2011).
  - *Arbitrary $K$ receivers, degraded channels:* $K$-level superposition coding achieves capacity
    (Bergmans 1973; Gallager 1974).
  - *Correction (2026-12-01): degraded message sets are not solved for $K \ge 4$.* This entry
    used to say that $K$-level superposition is optimal for arbitrary $K$ with nested messages
    ($M_K$ to all receivers, …, $M_1$ to receiver 1). No source proves that.
    - Wang–Nair (arXiv:1001.1799) prove $K = 3$ and an "interleavable" class only.
    - For a less-noisy chain, the private-message capacity region **equals** the nested-message
      region. The converse $nR_l \le I(M_l; Y_l^n \mid M_{l+1}^K)$ holds for private codes, and
      multi-letter superposition achieves it with receiver $l$ also decoding $M_{l+1}, \dots, M_K$.
      So the nested case for $K = 4$ is exactly as open as this problem.
    - See `attempts/less-noisy-bc-four-receivers/2026-12-01-claude-opus-5-5-reductions-and-two-letter-test.md`.
    - That attempt also reduces the problem to weight vectors $0 < \lambda_1 < \lambda_2 < \lambda_3 < \lambda_4$,
      and lists explicit 4-receiver sufficient conditions from Wang–Nair's Theorem 2.
- **Comparison with more-capable channels:** For the weaker *more-capable* ordering, El Gamal (1979)
  proved superposition coding is optimal for $K = 2$, whereas Nair and Xia (2012) showed that
  superposition coding is *strictly suboptimal* for $K = 3$ more-capable receivers (see
  `more-capable-bc-three-receivers`). Whether a similar breakdown occurs at $K = 4$ under the
  stronger less-noisy ordering, or whether a sharper converse establishes optimality of
  $\mathcal{R}_{\mathrm{sup}}(W)$, remains open.
- **Obstruction in the converse:** For $K = 3$ less-noisy receivers, Nair and Wang (2011) bound
  weighted sums $\mu_1 R_1 + \mu_2 R_2 + \mu_3 R_3$ via Csiszár's sum identity and the nonnegativity
  of $I(A; Y_j \mid B) - I(A; Y_{j+1} \mid B)$; with $K = 4$, the cross-terms between the middle
  two receivers $(Y_2, Y_3)$ do not cancel with any single choice of past/future conditioning.

- **Reach of the proportional-profile certificate (2026-12-06).** For binary-input symmetric receivers, profiles determine a Hausdorff moment measure. The codex zero-oscillation certificate holds in a direction iff the weighted measures dominate. A BSC is never less noisy than a non-trivial BEC. So the only open BEC/BSC chain is BEC ⪰ BSC ⪰ BSC ⪰ BSC with a non-degraded first link, and the certificate provably cannot settle it. LP gap bounds are given. [Attempt](../attempts/less-noisy-bc-four-receivers/2026-12-06-claude-opus-5-5-bms-certificate-limits.md).

- **Correction and explicit open instances (2026-12-08).** The chain BEC ⪰ BSC ⪰ BSC ⪰ BSC named in the previous bullet is already solved: its middle pair is degraded, so it is Wang–Nair interleavable. So every BEC/BSC less-noisy 4-chain is solved. Two BMS chains are certified, in exact arithmetic and in Lean (`InfoTheory.PaperProofs.LessNoisyFourChainE`), to lie outside both interleavability and every exact profile-cone certificate, in every unsettled weight direction: (EBSC(7/20,1/3), BEC(7/20), BSC(1/10), BSC(21/200)) and (EBSC(16/25,12/25), BEC(16/25), BSC(1/5), BSC(119/500)). Here EBSC(e,r) is a BEC(e) whose erasures are replaced by BSC(r) outputs. Known stability bounds limit any capacity gain over superposition for them to about 6·10⁻⁵ and 3·10⁻³ in the sampled directions. [Attempt](../attempts/less-noisy-bc-four-receivers/2026-12-08-claude-opus-5-5-open-bms-instance.md).

## Notes on the formalization

- **Nested conditioning enforces the Markov chain.** In `supCoding4Region`, an arbitrary joint
  distribution $p(q, u_4, u_3, u_2, x)$ is quantified over finite alphabets, and the conditional
  mutual informations use nested conditioning tuples $(Q)$, $(Q, U_4)$, $(Q, U_4, U_3)$, and
  $(Q, U_4, U_3, U_2)$. Defining $U'_4 = U_4$, $U'_3 = (U_4, U_3)$, $U'_2 = (U_4, U_3, U_2)$
  guarantees the Markov chain $U'_4 - U'_3 - U'_2 - X$ given $Q$ automatically, and conversely any
  distribution satisfying that Markov chain yields identical mutual informations under this form.
- **Time-sharing variable $Q$.** Including $Q$ ensures convexity explicitly (and by $I(U_4; Y_4 \mid Q)
  \le I(Q, U_4; Y_4)$ does not change the region).
- **Certificate.** `InfoTheory.Known.Certificates.LessNoisyBcFourReceivers` proves non-emptiness of
  both regions (`(0, 0, 0, 0)` belongs to both `bc4CapacityRegion W` and `supCoding4Region W`) and
  the elementary counting converse $R_1 + R_2 + R_3 + R_4 \le \log_2(|Y_1||Y_2||Y_3||Y_4|)$ on
  `bc4CapacityRegion W`.

- **Proportional end pairs (2026-12-03, unrefereed):** Superposition achieves capacity when the strongest pair or the weakest pair has proportional mutual information as a function of the input law. This includes the whole ordered BEC/BEC/BSC/BSC family and both previously certified non-interleavable examples. A weighted converse also bounds the possible gain over superposition for general chains. [Attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/less-noisy-bc-four-receivers/2026-12-03-codex-attack-less-noisy-four.md).

## References

- A. El Gamal and Y.-H. Kim, *Lecture Notes on Network Information Theory*, arXiv:1001.3404v1,
  Jan. 2010, Lecture 5, pp. 5–47–5–48 (Open Problem #1).
- A. El Gamal and Y.-H. Kim, *Network Information Theory*, Cambridge Univ. Press, 2011, Ch. 5.
- C. Nair and Z. V. Wang, "The capacity region of the three receiver less noisy broadcast channel,"
  *IEEE Trans. Inf. Theory*, vol. 57, no. 7, pp. 4058–4062, 2011 (arXiv:1001.1799; the ID 0909.2610 given here before is a different paper).
- J. Körner and K. Marton, "Comparison of two noisy channels," in *Topics in Information Theory*
  (Keszthely, 1975), Colloq. Math. Soc. János Bolyai, vol. 16, pp. 411–423, North-Holland, 1977.
- P. P. Bergmans, "Random coding theorem for broadcast channels with degraded components,"
  *IEEE Trans. Inf. Theory*, vol. 19, no. 2, pp. 197–207, 1973.
- R. G. Gallager, "Capacity and coding for degraded broadcast channels," *Probl. Peredachi Inf.*,
  vol. 10, no. 3, pp. 3–14, 1974.
- A. El Gamal, "The capacity of a class of broadcast channels," *IEEE Trans. Inf. Theory*, vol. 25,
  no. 2, pp. 166–169, 1979.
- C. Nair and L. Xia, "On three-receiver more capable channels," in *Proc. IEEE ISIT*,
  pp. 378–382, 2012.
