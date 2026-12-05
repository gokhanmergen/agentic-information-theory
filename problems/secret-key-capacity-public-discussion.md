---
id: secret-key-capacity-public-discussion
title: Single-Letter Characterization of Secret Key Capacity with Unlimited Public Discussion
summary: Alice and Bob observe correlated random data that an eavesdropper partly sees, and may talk freely over a public channel. How fast can they generate a shared secret key? Lean verifies a counterexample to the Gohari–Anantharam entropy-penalty equality. The general single-letter characterization remains open.
status: partially-solved
category: security-privacy
posed_by: Ueli M. Maurer; Rudolf Ahlswede and Imre Csiszár
posed_year: 1993
tags: [information-theoretic-security, secret-key-agreement, public-discussion, single-letterization]
lean_module: InfoTheory.Problems.SecretKeyCapacityPublicDiscussion
lean_file: lean/InfoTheory/Problems/SecretKeyCapacityPublicDiscussion.lean
formal_status: disproved
formal_status_note: "Lean quantifies the Pauwels–Gisin–Renner external witness: zero two-way key rate and frozen entropy-penalty bound ≥1/(58320 ln 2). Ribeiro’s zero-set theorem already gives the qualitative separation. General capacity remains open."
---

## Statement

Alice, Bob, and Eve observe $n$ i.i.d. draws $(X^n, Y^n, Z^n)$ from a discrete memoryless source $P_{XYZ}$ over finite alphabets $\mathcal{X} \times \mathcal{Y} \times \mathcal{Z}$. Alice and Bob communicate interactively over an authenticated, noiseless, unlimited-rate public channel visible to Eve, producing a public transcript $T$ and local keys $K_A = K_A(X^n, T, R_A)$, $K_B = K_B(Y^n, T, R_B)$ over an alphabet $\mathcal{K}$. A secret key rate $R \ge 0$ is achievable if for every $\varepsilon > 0$ and sufficiently large $n$ there exists a protocol with $\frac{1}{n} \log_2 |\mathcal{K}| \ge R - \varepsilon$, agreement error $\Pr[K_A \ne K_B] \le \varepsilon$, and secrecy/uniformity $\log_2 |\mathcal{K}| - H(K_A \mid Z^n, T) \le n \varepsilon$. The supremum of achievable rates is the **secret key capacity** $S(X; Y \mathbin{\|} Z)$.

**Determine a single-letter (computable) characterization of $S(X; Y \mathbin{\|} Z)$ for a general discrete memoryless source $P_{XYZ}$.**

In particular, the accompanying Lean statement asks whether the Gohari–Anantharam (2010) entropy-penalty upper bound, a sharpening of Renner–Wolf's reduced intrinsic information,
$$
U_{\mathrm{GA}}(X; Y \mathbin{\|} Z) := \inf_{P_{U \mid XYZ}} \big[ I(X; Y \downarrow Z U) + I(U; X, Y \mid Z) \big],
$$
equals $S(X; Y \mathbin{\|} Z)$ for all finite-alphabet sources $P_{XYZ}$.

## Background

Introduced independently by Maurer (1993) and Ahlswede and Csiszár (1993), secret key agreement from correlated randomness over a public channel is the foundational model of information-theoretic key generation. Unlike one-way communication (where Ahlswede and Csiszár gave an exact single-letter formula), allowing two-way interactive public discussion fundamentally changes the problem: Maurer's advantage distillation protocol achieves positive secret key rates even when Eve's channel is strictly less noisy than Bob's and the one-way capacity is zero.

Despite more than thirty years of intensive work, no single-letter characterization of $S(X; Y \mathbin{\|} Z)$ is known — not even for the elementary "satellite" binary source where $X, Y, Z$ are independent noisy observations of a common uniform bit through binary symmetric channels.

## What is known

- **One-way and bounded-round capacities:** Ahlswede and Csiszár (1993) characterized the one-way secret key capacity $S_{\to}(X; Y \mathbin{\|} Z) = \max_{U - V - X - YZ} [I(V; Y \mid U) - I(V; Z \mid U)]$. Multi-letter ($r$-round) interactive formulas with $r$ auxiliary random variables are known for every fixed round count $r$ (Gohari–Anantharam 2010), and $S_1 < S_2$ can be strict (Maurer 1993).
- **Solved special classes:**
  - When $Z = \emptyset$ (no eavesdropper), $S(X; Y) = I(X; Y)$ (Ahlswede–Csiszár 1993).
  - When $X - Y - Z$ or $Y - X - Z$ forms a Markov chain (degraded source), $S(X; Y \mathbin{\|} Z) = I(X; Y \mid Z)$.
  - Certain binary erasure and structured sources admit exact evaluations (Csiszár–Narayan 2004; Gohari–Anantharam 2010).
- **General upper bounds:**
  - **Intrinsic information** (Maurer–Wolf 1999): $S(X; Y \mathbin{\|} Z) \le I(X; Y \downarrow Z) := \inf_{P_{\bar{Z}|Z}} I(X; Y \mid \bar{Z})$, shown strictly loose in general by Renner and Wolf (2003).
  - **Reduced intrinsic information** (Renner–Wolf 2003): $S(X; Y \mathbin{\|} Z) \le I(X; Y \downarrow\downarrow Z) := \inf_{P_{U|XYZ}} [I(X; Y \downarrow ZU) + H(U)]$, classical analogue of squashed entanglement.
  - **Gohari–Anantharam upper bound** (2010): $S(X; Y \mathbin{\|} Z) \le \inf_{P_{U|XYZ}} [I(X; Y \downarrow ZU) + I(U; X, Y \mid Z)]$, which sharpens $I(X;Y\downarrow\downarrow Z)$.
  - **Counterexample to the entropy-penalty equality.** Lean verifies that on the Pauwels–Gisin–Renner source the operational key rate is zero and the displayed entropy-penalty bound is at least $1/(58320\ln 2)$ bits. The lower bound is uniform over the sizes of both auxiliaries. Ribeiro’s Theorem 4.19 gives the qualitative route using the equivalent one-auxiliary expression $\inf_J[I(X;Y\mid J)+I(XY;J\mid Z)]$. [Lean disproof](https://github.com/gokhanmergen/agentic-information-theory/blob/main/lean/InfoTheory/Solutions/SecretKeyCapacityPublicDiscussion.lean), [Ribeiro thesis](https://jmlribeiro.github.io/msc-thesis-eth.pdf#page=83), [Pauwels–Gisin–Renner](https://arxiv.org/html/2607.25838v2).
  - **Stronger bound.** Gohari–Anantharam also give an upper bound with the one-way secret-key rate $S_{\to}(XY;J\|Z)$ in place of $I(XY;J\mid Z)$. The one-way penalty vanishes when $Z$ dominates $J$ in the less-noisy order. This distinction accounts for the comparison in the Pauwels–Gisin–Renner outlook. The general single-letter characterization remains open.

- **Exact positivity threshold for symmetric latent sources (2026-12-03):** For the flip-symmetric binary latent law with honest marginal coefficients $m,b$ and honest correlation $c>0$, and a symmetric Eve channel on the latent sign $L$, the key rate is positive exactly when $\mathbb E[\mathbb E[L\mid Z]^2]<c/(mb)$. A parity test gives achievability. The less-noisy order gives the converse and a quadratic rate upper bound near the threshold. For the Pauwels–Gisin–Renner erasure family this gives the full transition at $\epsilon=4\delta(1-\delta)$. The positive capacity values remain open.

## Literature and scope audit

The frozen entropy-penalty bound flattens to $\inf_{P_{J|XYZ}}[I(X;Y|J)+I(J;XY|Z)]$. The flattening follows by conditional data processing and, in the reverse direction, taking the outer auxiliary equal to $J$. Ribeiro's Theorem 4.19 identifies its zero set with that of intrinsic information. Pauwels–Gisin–Renner, v2 Theorem 1, give the external source with zero two-way secret-key capacity and positive intrinsic information. Their result plus Ribeiro already gives the qualitative strict gap. The Lean contribution is the explicit bound in the badge for that source and its checked disproof of the frozen equality. Gohari–Anantharam's 2010 Theorem 5 instead uses a one-way key-rate penalty, a stronger bound. The entropy-penalty comparison and the general two-way capacity question have different scopes.

[Pauwels–Gisin–Renner v2](https://arxiv.org/html/2607.25838v2) · [Ribeiro, Theorem 4.19](https://jmlribeiro.github.io/msc-thesis-eth.pdf#page=83) · [Gohari–Anantharam, journal record](https://doi.org/10.1109/TIT.2010.2050832)

[Audit record](../attempts/secret-key-capacity-public-discussion/2026-12-05-sol-lit-audit.md)

## References

- U. M. Maurer, "Secret key agreement by public discussion from common information," *IEEE Trans. Inf. Theory* **39**(3), 733–742 (1993).
- R. Ahlswede and I. Csiszár, "Common randomness in information theory and cryptography—Part I: Secret sharing," *IEEE Trans. Inf. Theory* **39**(4), 1121–1132 (1993).
- U. M. Maurer and S. Wolf, "Unconditionally secure key agreement and the intrinsic conditional information," *IEEE Trans. Inf. Theory* **45**(2), 499–514 (1999).
- R. Renner and S. Wolf, "New bounds in secret-key agreement: The gap between formation and secrecy extraction," *EUROCRYPT 2003*, LNCS **2656**, 562–577 (2003).
- I. Csiszár and P. Narayan, "Secrecy capacities for multiple terminals," *IEEE Trans. Inf. Theory* **50**(12), 3047–3061 (2004).
- A. A. Gohari and V. Anantharam, "Information-theoretic key agreement of multiple terminals—Part I," *IEEE Trans. Inf. Theory* **56**(8), 3973–3996 (2010).
