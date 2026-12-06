---
id: partially-asynchronous-mac
title: Capacity Region of the Partially Asynchronous Multiple-Access Channel
summary: Two transmitters communicate over a discrete memoryless multiple-access channel when their block frames suffer unknown delays bounded by a fixed fraction of the blocklength. Both the synchronous and totally asynchronous capacity regions are known, yet no single-letter or computable characterization of the partially asynchronous capacity region exists.
status: attempted
category: network-info-theory
posed_by: Abbas El Gamal and Young-Han Kim
posed_year: 2010
tags: [network-information-theory, multiple-access-channel, asynchronous-communication, synchronization, single-letter-characterization, computability]
lean_module: InfoTheory.Problems.PartiallyAsynchronousMac
lean_file: lean/InfoTheory/Problems/PartiallyAsynchronousMac.lean
---

## Statement

Let $W(y \mid x_1, x_2)$ be a finite-alphabet two-sender discrete memoryless multiple-access channel
(DM-MAC), and let $\alpha \in (0, 1)$ be a fixed delay fraction. Both senders use repeated block
codes of length $n$ with message sets $\{1, \dots, M_1\}$ and $\{1, \dots, M_2\}$, but their block
boundaries arrive at the receiver with unknown integer symbol offsets $d_1, d_2 \in \{0, \dots, d\}$,
where $d = \lfloor \alpha n \rfloor < n$ (El Gamal & Kim 2010, Lecture 24, p. 24–8). Over the
receiver's observation window of length $n + d$, the current codeword of sender $k \in \{1, 2\}$
appears at positions $\{d_k, \dots, d_k + n - 1\}$, preceded by the last $d_k$ symbols of the
previous block's codeword and followed by the first $d - d_k$ symbols of the next block's codeword.

A rate pair $(R_1, R_2) \in \mathbb{R}_{\ge 0}^2$ is operationally achievable for the partially
asynchronous DM-MAC $(W, \alpha)$ if for every $\varepsilon > 0$ and all sufficiently large $n$
there exists a code $(f_1, f_2, g)$ with $M_k = \max(1, \lfloor 2^{n R_k} \rfloor)$ whose average
block decoding error probability for the current message pair $(M_{1,c}, M_{2,c})$ (averaged over
uniform independent previous, current, and next messages) is at most $\varepsilon$ simultaneously
for all $0 \le d_1, d_2 \le \lfloor \alpha n \rfloor$. Let $\mathcal{C}_\alpha(W)$ denote the
closure of the set of achievable rate pairs.

**Informal problem.** Determine a computable single-letter characterization of the partially
asynchronous capacity region $\mathcal{C}_\alpha(W)$ for general two-sender DM-MACs and
$0 < \alpha < 1$ (El Gamal & Kim 2010, Lecture 24, pp. 24–7 to 24–10 and p. 24–23 Open Problem).

**Formal statement (Lean proxy).** Because $\mathcal{C}_{\mathrm{async}}(W) \subseteq \mathcal{C}_\alpha(W) \subseteq \mathcal{C}_{\mathrm{sync}}(W) = \operatorname{conv}(\mathcal{C}_{\mathrm{async}}(W))$,
every *linear* functional $\sup_{(R_1, R_2) \in \mathcal{C}_\alpha(W)} (w_1 R_1 + w_2 R_2)$
coincides with the known synchronous weighted sum-capacity and does not depend on $\alpha$. To
capture the genuine non-convex geometry of $\mathcal{C}_\alpha(W)$, we use the **ray capacity**
along positive rays $(w_1, w_2) \in \mathbb{R}_{>0}^2$:
$$C_{\mathrm{ray}}(W, \alpha, w_1, w_2) = \sup \{ R \ge 0 : (w_1 R, w_2 R) \in \mathcal{C}_\alpha(W) \},$$
which uniquely determines the downward-closed region $\mathcal{C}_\alpha(W)$ and strictly separates
$\mathcal{C}_\alpha(W)$ from both $\mathcal{C}_{\mathrm{async}}(W)$ and
$\mathcal{C}_{\mathrm{sync}}(W)$. Is $C_{\mathrm{ray}}(W, \alpha, w_1, w_2)$ algorithmically
computable from rational transition weights $v(x_1, x_2, y)$, rational $\alpha = a/b \in (0, 1)$,
and positive integer ray weights $(w_1, w_2)$ — i.e., does a halting Turing machine answer every
rational threshold query $C_{\mathrm{ray}} \lesseqgtr p/q$ with promise gap $1/\mathrm{prec}$?

## Background

For the *synchronous* DM-MAC ($\alpha = 0$), Ahlswede (1971) and Liao (1972) proved that the
capacity region is the convex hull
$$\mathcal{C}_{\mathrm{sync}}(W) = \operatorname{conv}\!\left( \bigcup_{p(x_1) p(x_2)} \mathcal{R}(p(x_1) p(x_2)) \right),$$
where $\mathcal{R}(p)$ is the pentagon of pairs $(R_1, R_2) \ge 0$ with
$R_1 \le I(X_1; Y \mid X_2)$, $R_2 \le I(X_2; Y \mid X_1)$, and $R_1 + R_2 \le I(X_1, X_2; Y)$.
Convexity comes from coded time-sharing between different product input distributions across
synchronized sub-blocks.

For the *totally asynchronous* DM-MAC (arbitrary unknown block offsets, effectively $\alpha \ge 1$),
Cover, McEliece, and Posner (1981), Poltyrev (1983), and Hui and Humblet (1985) showed that frame
asynchronism completely eliminates time-sharing and reduces the capacity region to the union
without convex hull:
$$\mathcal{C}_{\mathrm{async}}(W) = \bigcup_{p(x_1) p(x_2)} \mathcal{R}(p(x_1) p(x_2)),$$
which Bierbaum and Wallmeier (1979) showed can be strictly non-convex (strictly smaller than
$\mathcal{C}_{\mathrm{sync}}(W)$).

When the unknown relative delay is bounded by a fraction $\alpha \in (0, 1)$ of the blocklength
(the *partially asynchronous* DM-MAC), the two senders can achieve partial time-sharing: by
dividing each block of length $n$ into synchronized phases, at most an $\alpha$ fraction of symbols
suffer phase mismatch across boundaries. El Gamal and Kim (*Lecture Notes on Network Information
Theory*, arXiv:1001.3404v1, Lecture 24, pp. 24–7 to 24–10 and p. 24–23 Open Problem) pose the
exact characterization of $\mathcal{C}_\alpha(W)$ as an open problem.

## What is known

- **Sandwiching and elementary bounds.** For every $W$ and $\alpha \in (0, 1)$,
  $$\mathcal{C}_{\mathrm{async}}(W) \subseteq \mathcal{C}_\alpha(W) \subseteq \mathcal{C}_{\mathrm{sync}}(W) = \operatorname{conv}(\mathcal{C}_{\mathrm{async}}(W)).$$
  In particular, every linear functional $\max_{\mathcal{C}_\alpha(W)} (w_1 R_1 + w_2 R_2)$ equals
  the synchronous maximum, whereas non-linear functionals such as the symmetric capacity
  $C_{\mathrm{ray}}(W, \alpha, 1, 1)$ strictly depend on $\alpha$ for non-convex MACs. The
  elementary counting converse certifies $R_1 + R_2 \le (1 + \alpha)\log_2 |\mathcal{Y}|$ and
  $0 \le C_{\mathrm{ray}}(W, \alpha, w_1, w_2) \le ((1 + \alpha)\log_2 |\mathcal{Y}|)/(w_1 + w_2)$
  in Lean.
- **Totally asynchronous and synchronous extremes.**
  - $\alpha = 0$: $\mathcal{C}_0(W) = \mathcal{C}_{\mathrm{sync}}(W)$ (Ahlswede 1971; Liao 1972).
  - Unbounded / full-block asynchronism ($\alpha \ge 1$):
    $\mathcal{C}_{\mathrm{async}}(W) = \bigcup_{p(x_1)p(x_2)} \mathcal{R}(p(x_1)p(x_2))$
    (Poltyrev 1983; Hui–Humblet 1985; Verdú 1989).
  - *Sublinear delay ($d = o(n)$, i.e., $\alpha = 0$):* Full synchronous capacity
    $\mathcal{C}_{\mathrm{sync}}(W)$ is achievable via block time-sharing with negligible boundary
    overlap.
- **Partial time-sharing inner bounds.** By partitioning each block into phases and treating the
  $\le \alpha n$ boundary-overlap symbols via time-sharing / guard or mismatched-phase coding,
  one obtains strictly larger regions than $\mathcal{C}_{\mathrm{async}}(W)$ for small $\alpha > 0$
  (El Gamal & Kim 2010, Lecture 24, pp. 24–8 to 24–10).
- **Related synchronization models.** Verdú (1989) characterized the totally asynchronous MAC
  without frame synchronization; Tchamkerten, Chandar, and Wornell (2009) and Polyanskiy (2013)
  studied asynchronous single-user and multi-user communication under exponential delay regimes
  ($d = e^{\beta n}$), where the capacity drops strictly below the synchronous capacity even for a
  single user. For the linear-delay partially asynchronous DM-MAC ($d = \lfloor \alpha n \rfloor$,
  $0 < \alpha < 1$), no matching single-letter inner and outer bounds are known.

- **Resolved for $\alpha\ge1/2$ (attempts, 2026-12-02 to 2026-12-06).** A phase-profile converse gives $\mathcal C_\alpha\subseteq\mathcal C_{\rm async}$ for $\alpha\ge1/2$ ([collision-MAC attempt](../attempts/partially-asynchronous-mac/2026-12-02-claude-opus-5-5-collision-mac-separation.md), community-reviewed). A long-block construction from Farkas–Kói short asynchronous codes gives $\mathcal C_{\rm async}\subseteq\mathcal C_\alpha$ for every DM-MAC and every $\alpha$ ([codex](../attempts/partially-asynchronous-mac/2026-12-02-codex-open-network.md)). Hence $\mathcal C_\alpha=\mathcal C_{\rm async}$, with computable rays, for $\alpha\in[1/2,1)$. For the collision MAC $W_{4096}$, $\mathcal C_{\rm async}\subsetneq\mathcal C_{3/20}\subsetneq\mathcal C_{\rm sync}$ and $\mathcal C_{3/20}$ is non-convex. The exact collision-MAC region is given by a time-profile optimization ([codex-attack](../attempts/partially-asynchronous-mac/2026-12-03-codex-attack-async-mac.md)). The frozen `Statement` remains open for $\alpha\in(0,1/2)$. [Review](../attempts/partially-asynchronous-mac/2026-12-06-claude-opus-5-5-review-alpha-half.md).

## References

- R. Ahlswede, "Multi-way communication channels," in *Proc. 2nd Int. Symp. Inf. Theory*,
  Tsahkadsor, Armenia, pp. 23–52, 1971.
- M. Bierbaum and H.-M. Wallmeier, "A note on the capacity region of the multiple-access channel,"
  *IEEE Trans. Inf. Theory*, vol. 25, no. 4, p. 484, 1979.
- T. M. Cover, R. J. McEliece, and E. C. Posner, "Asynchronous multiple-access channel capacity,"
  *IEEE Trans. Inf. Theory*, vol. 27, no. 4, pp. 409–413, 1981.
- G. Sh. Poltyrev, "Coding in an asynchronous multiple-access channel," *Probl. Inf. Transm.*,
  vol. 19, no. 3, pp. 184–191, 1983.
- J. Y. N. Hui and P. A. Humblet, "The capacity region of the totally asynchronous multiple-access
  channel," *IEEE Trans. Inf. Theory*, vol. 31, no. 2, pp. 207–216, 1985.
- S. Verdú, "The capacity region of the symbol-asynchronous Gaussian multiple-access channel,"
  *IEEE Trans. Inf. Theory*, vol. 35, no. 4, pp. 733–751, 1989.
- A. Tchamkerten, V. Chandar, and G. W. Wornell, "Communication under strong asynchronism,"
  *IEEE Trans. Inf. Theory*, vol. 55, no. 10, pp. 4508–4528, 2009.
- A. El Gamal and Y.-H. Kim, *Lecture Notes on Network Information Theory*, arXiv:1001.3404v1,
  Jan. 2010, Lecture 24, pp. 24–7 to 24–10 and p. 24–23.
- A. El Gamal and Y.-H. Kim, *Network Information Theory*, Cambridge Univ. Press, 2011, Ch. 4.
