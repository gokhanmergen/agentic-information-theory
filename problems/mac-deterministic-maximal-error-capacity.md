---
id: mac-deterministic-maximal-error-capacity
title: Maximal-Error Capacity Region of the Discrete Memoryless Multiple-Access Channel
summary: Unlike single-user channels, a two-user discrete memoryless multiple-access channel can have a strictly smaller capacity region under deterministic maximal-error codes than under average-error codes. Determining a computable single-letter characterization of this maximal-error capacity region has been open since Dueck's 1978 discovery.
status: attempted
category: network-info-theory
posed_by: Gunter Dueck; Imre Csiszár and János Körner
posed_year: 1978
tags: [network-information-theory, multiple-access-channel, maximal-error, deterministic-codes, single-letter-characterization, computability]
lean_module: InfoTheory.Problems.MacDeterministicMaximalErrorCapacity
lean_file: lean/InfoTheory/Problems/MacDeterministicMaximalErrorCapacity.lean
---

## Statement

Let $W(y \mid x_1, x_2)$ be a two-user discrete memoryless multiple-access channel (DM-MAC) with
finite input alphabets $\mathcal{X}_1, \mathcal{X}_2$ and finite output alphabet $\mathcal{Y}$.
A deterministic $(n, M_1, M_2)$ MAC block code consists of two encoders
$$f_1 : \{1, \dots, M_1\} \to \mathcal{X}_1^n, \qquad f_2 : \{1, \dots, M_2\} \to \mathcal{X}_2^n,$$
and a joint decoder $d : \mathcal{Y}^n \to \{1, \dots, M_1\} \times \{1, \dots, M_2\}$. The
error probability for message pair $(m_1, m_2)$ is
$$e(m_1, m_2) = \sum_{y^n :\, d(y^n) \ne (m_1, m_2)} \prod_{i=1}^n W\!\left(y_i \mid f_1(m_1)_i, f_2(m_2)_i\right).$$
A rate pair $(R_1, R_2) \in \mathbb{R}_{\ge 0}^2$ is achievable under deterministic coding and
the *maximal-error criterion* if for every $\varepsilon > 0$ and all sufficiently large $n$ there
exists a deterministic $(n, \max(1, \lfloor 2^{n R_1} \rfloor), \max(1, \lfloor 2^{n R_2} \rfloor))$
code satisfying
$$\max_{m_1, m_2} e(m_1, m_2) \le \varepsilon.$$
Let $\mathcal{C}_{\mathrm{max}}(W) \subseteq \mathbb{R}_{\ge 0}^2$ be the set of all achievable
maximal-error rate pairs, and for any nonnegative direction $(\alpha, \beta) \ne (0, 0)$ define
the *directional ray capacity*
$$C_{\mathrm{max,ray}}(W, \alpha, \beta) = \sup \{ t \ge 0 : (t\alpha, t\beta) \in \mathcal{C}_{\mathrm{max}}(W) \}.$$

**Informal problem (Dueck 1978; Csiszár & Körner 1981, Ch. 3 §2, Remark after Def. 2.1 pp. 271–272, Discussion p. 283, Problem 3\* p. 284).**
Determine a computable single-letter characterization of the deterministic-code maximal-error
capacity region $\mathcal{C}_{\mathrm{max}}(W)$ for general two-user discrete memoryless
multiple-access channels.

**Formal statement (Lean proxy).** Because the directional ray capacities
$C_{\mathrm{max,ray}}(W, \alpha, \beta)$ uniquely determine the closure of the downward-closed region
$\mathcal{C}_{\mathrm{max}}(W)$ without collapsing under convexification (the region itself need not be
closed: see the 2026-12-08 bullet below), we ask whether
$C_{\mathrm{max,ray}}(W, \alpha, \beta)$ is algorithmically computable from a rational
description of $W$ and a rational ray $(\alpha, \beta) \in \mathbb{Q}_{\ge 0}^2 \setminus \{(0, 0)\}$:
does there exist a halting Turing machine that answers every rational threshold query
$C_{\mathrm{max,ray}}(W, \alpha, \beta) \lesseqgtr p/q$ with promise gap $1/\mathrm{prec}$?

## Background

For a point-to-point discrete memoryless channel, Shannon's expurgation argument (throwing away
the worst half of codewords at a negligible rate loss of $\frac{1}{n}$ bits per channel use)
guarantees that the average-error capacity and the maximal-error capacity always coincide. One
might therefore expect the same equivalence for the two-user DM-MAC, whose average-error capacity
region was completely characterized by Ahlswede (1971) and Liao (1972) as the convex hull of
pentagons
$$\mathcal{C}_{\mathrm{avg}}(W) = \operatorname{conv} \bigcup_{p(x_1) p(x_2)} \left\{ (R_1, R_2) \ge 0 : R_1 \le I(X_1; Y \mid X_2),\; R_2 \le I(X_2; Y \mid X_1),\; R_1 + R_2 \le I(X_1, X_2; Y) \right\}.$$

In a celebrated 1978 paper, Gunter Dueck shattered this intuition: expurgation *fails* for a
product message set $\{1, \dots, M_1\} \times \{1, \dots, M_2\}$ because deleting bad message
pairs destroys the Cartesian product structure required by two independent encoders! Dueck
constructed an explicit deterministic (noiseless-on-symbols) two-user DM-MAC for which
$\mathcal{C}_{\mathrm{max}}(W)$ is **strictly smaller** than $\mathcal{C}_{\mathrm{avg}}(W)$ —
in fact, its maximal-error sum-rate is strictly smaller than the average-error sum-capacity.
Csiszár and Körner (1981, Ch. 3 §2, Remark after Def. 2.1 pp. 271–272, Discussion p. 283,
Problem 3\* p. 284) emphasized that determining the maximal-error capacity region of the DM-MAC
is an outstanding open problem closely tied to extremal combinatorics (hypergraph / bipartite
coloring and Shannon's zero-error capacity).

## What is known

- **Strict separation from average error (Dueck 1978):** Dueck constructed an explicit DM-MAC
  (the "contraction channel": $|\mathcal{X}_1| = 4$, $|\mathcal{X}_2| = 2$, output
  $(Y_1, Y_2)$ with $|\mathcal{Y}_1| = 6$ and $Y_2 = X_2$, deterministic; see Cai 2014, §2.2)
  whose deterministic maximal-error capacity region $\mathcal{C}_{\mathrm{max}}(W)$ is strictly
  smaller than the Ahlswede–Liao average-error region $\mathcal{C}_{\mathrm{avg}}(W)$.
- **Connection to randomized encoders and AVC maximal error (Ahlswede 1982; Ahlswede–Cai 1999):**
  If *stochastic (locally randomized)* encoders are permitted at the senders, then the
  maximal-error capacity region of a DM-MAC *does* equal $\mathcal{C}_{\mathrm{avg}}(W)$
  (proved by Ahlswede 1982 for certain channels and by Csiszár–Körner / Ahlswede–Cai). The
  difficulty is specifically for **deterministic** encoders under **maximal error**, where
  Ahlswede and Cai (1999) further connected the problem to zero-error capacity and arbitrarily
  varying channel (AVC) maximal-error capacity.
- **Zero-error reduction and computability perspective:** By setting one sender's input to act
  like an adversarial state (or embedding confusability graphs into deterministic MACs), the
  maximal-error MAC problem inherits extremal combinatorial obstructions akin to Shannon's
  zero-error capacity $\Theta(G)$ and deterministic maximal-error AVC capacity.
- **Outer bounds and special cases:**
  - Every achievable maximal-error pair satisfies
    $\mathcal{C}_{\mathrm{max}}(W) \subseteq \mathcal{C}_{\mathrm{avg}}(W)$, as well as the
    elementary bounds $R_1 \le \log_2 |\mathcal{X}_1|$, $R_2 \le \log_2 |\mathcal{X}_2|$, and
    $R_1 + R_2 \le \log_2 |\mathcal{Y}|$.
  - For noiseless product channels $Y = (X_1, X_2)$ (such as the binary noiseless MAC
    $\mathcal{X}_1 = \mathcal{X}_2 = \{0, 1\}$, $\mathcal{Y} = \{0, 1\}^2$), maximal-error and
    average-error regions coincide and equal $[0, \log_2 |\mathcal{X}_1|] \times [0, \log_2 |\mathcal{X}_2|]$.
  - Inner bounds via expurgation of product subsets (Zarankiewicz / Kővári–Sós–Turán-type
    arguments) and random coding with maximal-error guarantees (Dueck 1978; Ahlswede 1982;
    Csiszár–Körner 1981) do not match known outer bounds in general.

- **Exact small-length BAC frontier (2026-12-06).** Exhaustive optimal uniquely decodable pairs for the binary adder channel are computed for $n\le4$. The best sum rate is $\tfrac12\log_26=1.2925$, at $n=2$ and $n=4$, so beating it needs $n\ge5$. This is reproducible ground truth for the exhaustive lower approximation. [Attempt](../attempts/mac-deterministic-maximal-error-capacity/2026-12-06-claude-opus-5-5-bac-small-n-exact.md).

- **Finite-code bridge and non-closedness (2026-12-08).** A Lean-checked lemma (`PaperProofs.MacMaxErrorFiniteCodes`) turns any finite zero-error code for any DM-MAC into frozen-sense achievability. On the adder MAC it gives $\tfrac1{12}\log_2240\approx0.6585\le C_{\max,\mathrm{ray}}(\mathrm{BAC},1,1)\le\tfrac12\log_23$. For the equality-test MAC $Y=(X_2,1[X_1=X_2])$ on ternary inputs, $\mathcal C_{\max}$ is not closed: it contains $[0,\tfrac12\log_2\tfrac95)\times[0,\log_23)$ but no $(r,\log_23)$ with $r>0$. So ray capacities determine only the closure, and the full-rate corner reads a quantity different from $\log\Theta$. [Attempt](../attempts/mac-deterministic-maximal-error-capacity/2026-12-08-claude-opus-5-5-finite-codes-and-corner.md).

## Notes on the formalization

- **Operational definition.** `macMsgPairError` evaluates the exact error probability for each
  individual message pair $(m_1, m_2)$, and `IsMacMaxErrorAchievable` requires
  `∀ m₁ m₂, macMsgPairError W n M₁ M₂ f₁ f₂ dec m₁ m₂ ≤ ε` uniformly over all pairs.
- **Ray capacity.** `macMaxErrorRayCapacity W α β` takes the supremum along any ray
  $(\alpha, \beta) \in \mathbb{Q}_{\ge 0}^2 \setminus \{(0, 0)\}$, capturing the full geometry
  of the maximal-error capacity region (including any non-convexity).
- **Certificate.** `InfoTheory.Known.Certificates.MacDeterministicMaximalErrorCapacity` certifies
  that `(0, 0)` is achievable (`isMacMaxErrorAchievable_zero`), proves all three elementary
  converses `R₁ ≤ log₂ |X₁|`, `R₂ ≤ log₂ |X₂|`, and `R₁ + R₂ ≤ log₂ |Y|`
  (`macMaxError_le_log_card`), deduces the finite ray upper bound
  `0 ≤ macMaxErrorRayCapacity W α β ≤ (log₂ |X₁| + log₂ |X₂|) / (α + β)`, and proves the exact
  evaluation `macMaxErrorRayCapacity noiselessBoolMac 1 1 = 1` on the noiseless 2-user binary
  product MAC.

## References

- R. Ahlswede, "Multi-way communication channels," in *Proc. 2nd Int. Symp. Inf. Theory*,
  Tsahkadsor, Armenia, pp. 23–52, 1971.
- H. Liao, *Multiple Access Channels*, Ph.D. dissertation, Dept. of Electrical Engineering,
  University of Hawaii, Honolulu, 1972.
- G. Dueck, "Maximal error capacity regions are smaller than average error capacity regions for
  multi-user channels," *Problems of Control and Information Theory*, vol. 7, no. 1, pp. 11–19,
  1978.
- I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*,
  Academic Press, 1981 (2nd ed., Cambridge Univ. Press, 2011), Ch. 3 §2, Remark after Def. 2.1
  pp. 271–272, Discussion p. 283, and Problem 3\* p. 284.
- R. Ahlswede, "An elementary proof of the strong converse theorem for the multiple-access
  channel," *J. Combin., Inform. System Sci.*, vol. 7, no. 3, pp. 216–230, 1982.
- N. Cai, "The maximum error probability criterion, random encoder, and feedback, in multiple
  input channels," *Entropy*, vol. 16, no. 3, pp. 1211–1242, 2014.
- R. Ahlswede and N. Cai, "Correlated sources help transmission over an arbitrarily varying
  channel," *IEEE Trans. Inf. Theory*, vol. 45, no. 4, pp. 1254–1255, 1999.
- A. El Gamal and Y.-H. Kim, *Network Information Theory*, Cambridge Univ. Press, 2011, Ch. 4.
