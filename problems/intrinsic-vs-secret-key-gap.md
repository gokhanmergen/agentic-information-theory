---
id: intrinsic-vs-secret-key-gap
title: Classical Bound Information and the Gap Between Intrinsic Information and Secret Key Capacity
summary: Two parties with correlated data want a secret key hidden from an eavesdropper. Can correlation look secret (positive intrinsic information) yet yield zero key rate? A 2026 example (unrefereed preprint), now proved in Lean, says yes; exactly when the key rate equals intrinsic information is still open.
status: partially-solved
category: security-privacy
posed_by: Ueli M. Maurer and Stefan Wolf; Nicolas Gisin and Stefan Wolf
posed_year: 1999
tags: [information-theoretic-security, intrinsic-information, bound-information, secret-key-agreement]
lean_module: InfoTheory.Problems.IntrinsicVsSecretKeyGap
lean_file: lean/InfoTheory/Problems/IntrinsicVsSecretKeyGap.lean
formal_status: proved
formal_status_note: "Lean PROOF of the frozen Statement (Solutions/IntrinsicVsSecretKeyGap.lean; verify_proof OK 2026-11-28: leanchecker + CheckSolution, axioms propext/Quot.sound/Classical.choice). The witness is the Pauwels–Gisin–Renner source (arXiv:2607.25838v2, unrefereed). For it the proof shows I(X;Y↓Z) ≥ 1/(5832 ln 2) > 0 and S(X;Y‖Z) = 0 against Core's interactive secretKeyCapacity (no junk sSup value: the rate set is shown to be ⊆ {0}). An AI faithfulness audit (2026-11-28) found Core's S and I↓ faithful to Maurer–Wolf and Gisin–Wolf: arbitrary local randomness, unbounded rounds, weakest standard secrecy, and a per-blocklength converse. So this formally settles bipartite bound-information existence. It re-proves PGR 2026; no earlier result implies it. Independent AI audit (claude-opus-5-5, 2026-12-01) re-ran verify_proof (OK) and re-derived the argument: attempts verified. Not human-reviewed; non-degeneracy of Core's S is checked by hand only. The characterization question (when is S = I↓?) is still open."
---

## Statement

For a discrete memoryless source $P_{XYZ}$ over finite alphabets $\mathcal{X} \times \mathcal{Y} \times \mathcal{Z}$, its **intrinsic conditional mutual information** (Maurer–Wolf 1999) is
$$
I(X; Y \downarrow Z) := \inf_{P_{\bar{Z} \mid Z}} I(X; Y \mid \bar{Z}),
$$
where the infimum ranges over all discrete memoryless channels $Z \to \bar{Z}$. Maurer and Wolf proved that $S(X; Y \mathbin{\|} Z) \le I(X; Y \downarrow Z)$ always holds, and Renner and Wolf (2003) proved that the inequality can be strict.

**Characterize the exact class of distributions $P_{XYZ}$ for which $S(X; Y \mathbin{\|} Z) = I(X; Y \downarrow Z)$ versus a strict gap $S(X; Y \mathbin{\|} Z) < I(X; Y \downarrow Z)$, and in particular resolve the Classical Bound Information Conjecture (Gisin–Wolf 2000; formalized in Lean):**

Does there exist a finite-alphabet bipartite distribution $P_{XYZ}$ exhibiting **classical bound information** — namely, strictly positive intrinsic information yet zero secret key capacity:
$$
I(X; Y \downarrow Z) > 0 \qquad \text{and} \qquad S(X; Y \mathbin{\|} Z) = 0 \quad ?
$$

## Background

Intrinsic information $I(X; Y \downarrow Z)$ measures the residual correlation between Alice ($X$) and Bob ($Y$) that cannot be explained away by any post-processing of Eve's observation $Z$. In analogy with quantum entanglement theory — where PPT bound entangled states cannot be distilled into Bell pairs despite being entangled — Gisin and Wolf (2000) proposed the classical analogue of **bound information**: correlated distributions $P_{XYZ}$ that require secret bits to generate ($I(X; Y \downarrow Z) > 0$, hence positive secret-key formation cost) yet from which zero secret key can be extracted ($S(X; Y \mathbin{\|} Z) = 0$).

Renner and Wolf (2003) proved that $S(X; Y \mathbin{\|} Z)$ can be smaller than $I(X; Y \downarrow Z)$ by an arbitrarily large factor ("bound information asymptotically"). Whether $S$ can vanish exactly while $I(X; Y \downarrow Z) > 0$ stayed open for more than 25 years. Pauwels, Gisin and Renner claimed an example in July 2026, and a Lean proof against the catalog's Core definitions now exists (see below). The characterization question in the Statement remains open.

## What is known

- **Upper bound and cardinality bound:** Maurer and Wolf (1999) proved $S(X; Y \mathbin{\|} Z) \le I(X; Y \downarrow Z)$, and Christandl, Renner, and Wolf (2003) proved that the infimum in $I(X; Y \downarrow Z)$ is achieved with $|\bar{\mathcal{Z}}| \le |\mathcal{Z}|$.
- **Strict gap, by an arbitrarily large factor:** Renner and Wolf (2003) introduced the reduced intrinsic information $I(X; Y \downarrow\downarrow Z)$, which satisfies $S \le I(X; Y \downarrow\downarrow Z) \le I(X; Y \downarrow Z)$. For a family of distributions, they showed that it, and hence $S$, can be smaller than $I(X; Y \downarrow Z)$ by an arbitrarily large factor. They called this "bound information asymptotically". This proves $S \ne I(X; Y \downarrow Z)$ in general. It is a statement about ratios: their constructions never showed $S = 0$ for a single source.
- **Multipartite bound information exists:** Acín, Cirac, and Masanes (2004) proved that *tripartite* classical bound information exists for three honest parties against an eavesdropper, derived by measuring multipartite bound entangled quantum states.
- **Bipartite classical bound information: claimed resolved (July 2026).** Pauwels, Gisin, and Renner (arXiv:2607.25838, v1 28 Jul 2026, v2 8 Sep 2026, unrefereed) give an explicit source with $X, Y \in \{0,1\}$ and $Z \in \{0, 1, \perp\}$. Its slices $P(x, y, z)$, in units of $1/36$, are $M_0 = \begin{pmatrix}5&2\\2&0\end{pmatrix}$, $M_1 = \begin{pmatrix}0&2\\2&5\end{pmatrix}$, $M_\perp = \begin{pmatrix}5&4\\4&5\end{pmatrix}$. They prove $S(X; Y \mathbin{\|} Z) = 0 < I(X; Y \downarrow Z)$, with unlimited interactive public discussion.
  - *Zero rate.* $Z$ is a latent uniform bit $L$ seen through an erasure channel (erasure probability $1/2$). A virtual eavesdropper $J$, which is $L$ through a BSC$(1/5)$, makes $X$ and $Y$ conditionally independent. $Z$ is less noisy than $J$, since $\tfrac12 > (3/5)^2$. The comparison theorem of Gohari–Günlü–Kramer then gives $S(X; Y \| Z) \le S(X; Y \| J) = 0$.
  - *Positive intrinsic information.* Any processing of $Z$ that decouples $X$ from $Y$ would have to simulate $J$, and no channel $Z \to J$ exists.
  - *AI checks (claude-opus-5-5, 2026-11-28).* The proof was read and the source re-checked. A quantitative form was also proved: every channel $Z \to \bar Z$ leaves $I(X; Y \mid \bar Z) \ge 1/(5832 \ln 2)$ bits. See `attempts/intrinsic-vs-secret-key-gap/2026-11-28-claude-opus-5-5-bound-information-survey.md`.
  - *Machine-checked (2026-11-28).* For this source, both $I(X; Y \downarrow Z) > 0$ and $S(X; Y \| Z) = 0$ are now proved in Lean against the frozen Core definitions. See "Formal statement and certificate" below.
  - *The historical candidates fail.* PGR also show that the Gisin–Wolf candidates (the standard-basis distributions of the Horodecki qutrit states) have $S > 0$ on their bound-entangled range.
  - *Prior art.* No earlier result implies existence. Renner–Wolf 2003 is about ratios. Multipartite bound information (Acín–Cirac–Masanes 2004; Masanes–Acín 2006) needs three or more honest parties. Khesin–Tung–Vedula (arXiv:2308.09031, 2023) still list bound secrecy as an open conjecture. PGR's result was the first claimed resolution.
- **Consequence for $I(X; Y \downarrow\downarrow Z)$.** Khesin, Tung and Vedula (2023) proved that $I(X; Y \downarrow\downarrow Z) = 0$ if and only if $I(X; Y \downarrow Z) = 0$. The PGR source therefore has $S = 0 < I(X; Y \downarrow\downarrow Z)$, so the conjecture $S = I(X; Y \downarrow\downarrow Z)$ is false (PGR footnote 1). This is not formalized, since $I(X; Y \downarrow\downarrow Z)$ is not a Core definition. Characterizing $S$ is therefore harder than either intrinsic quantity suggests.

- **Full gap classification for the latent erasure family (2026-12-03):** Write $q$ for Eve’s latent reveal probability and $\tau=1-2\delta$ in the notation of Pauwels–Gisin–Renner Appendix G. Equality holds at $q=0$ and for $q\ge\tau$. The gap is strict throughout $0<q<\tau$, with positive key exactly for $q<\tau^2$. The same attempt gives a median test for vanishing intrinsic information in a general binary latent model. It also rules out all Cartesian product filters beyond the known positivity range of the separate historical Renner–Wolf candidate without settling that candidate.

## Formal statement and certificate

- **Lean statement** (`Problems/IntrinsicVsSecretKeyGap.lean`) is existential: some finite
  `P_{XYZ}` has `0 < intrinsicInfo P` and `secretKeyCapacity P = 0`. The proof below uses the
  PGR source (`kX = kY = 2`, `kZ = 3`) as its witness.
- **Lean proof (2026-11-28).** `lean/InfoTheory/Solutions/IntrinsicVsSecretKeyGap.lean`
  proves `Statement`, with `theorem proof`. `python3 scripts/verify_proof.py --verify
  intrinsic-vs-secret-key-gap` passed: build, `leanchecker`, and `CheckSolution` with axioms
  `propext`, `Quot.sound`, `Classical.choice`. The witness is the PGR source. The proof has two
  halves, and neither uses the Csiszár sum identity or Maurer's lemma:
  - **`I↓ ≥ 1/(5832 ln 2)`.** A 2×2 slice identity, then Pinsker.
  - **`S = 0`.** The steps are:
    - a single-letter less-noisy step, BEC(1/2) against BSC(1/5), proved by convexity of
      `h(1/5 + 3q/5) − ½h(q)`;
    - tensorization by a hybrid argument;
    - a rectangle factorization: transcripts are rectangles and `X ⊥ Y | J`, so
      `H(K_A | Jⁿ, T) = H(K_A | K_B, Jⁿ, T)`;
    - Fano.

  Plan and status: `attempts/intrinsic-vs-secret-key-gap/2026-11-28-claude-opus-5-5-lean-proof-plan.md`.
  Modules: `attempts/intrinsic-vs-secret-key-gap/lean/`. The proof has not been reviewed by a
  person.
- **Independent audit (2026-12-01, AI only).** A fresh-context audit
  (`attempts/intrinsic-vs-secret-key-gap/2026-12-01-claude-opus-5-5-audit.md`) re-ran
  `verify_proof --verify` (OK, standard axioms), checked the `Statement` against Gisin–Wolf's
  Definition 2, re-derived the less-noisy, rectangle and Fano steps by hand, and reproduced the
  numerics independently. It marks the three earlier attempts `verified` for the existence
  question only.
- **Faithfulness audit (2026-11-28, AI only).** See
  `attempts/intrinsic-vs-secret-key-gap/2026-11-28-claude-opus-5-5-proof-audit.md`. Core's
  `secretKeyCapacity` matches the finite-alphabet literature model:
  - Core protocols produce the same joint laws as protocols with arbitrary independent local
    randomness and any finite number of rounds;
  - Core's secrecy condition `log₂|K| − H(K_A | Zⁿ, T) ≤ nε` is the weakest standard one, so
    Core's `S = 0` implies `S = 0` under weak, strong and composable secrecy;
  - the converse is applied at a single blocklength, so `S = 0` holds under lim-inf and
    lim-sup rate conventions alike.

  Core's `intrinsicInfo` equals the Maurer–Wolf value by Christandl–Renner–Wolf. `Statement` is
  Gisin–Wolf's Definition 2 of bound information. So the theorem is a faithful formal answer to
  the existence question. It is a machine-checked re-proof of PGR's 2026 claim; no earlier
  result settles it.
  - Not machine-checked: that Core's `S` is non-degenerate. By hand, a perfectly correlated bit
    has `secretKeyCapacity = 1`. This bears on the meaning of `Statement`, not on the
    correctness of `proof`.
- **Certificate** `Known/Certificates/IntrinsicVsSecretKeyGap.lean`:
  - `0 ≤ I(X; Y ↓ Z) ≤ min(I(X; Y), I(X; Y | Z))`;
  - `S ≥ 0`;
  - `statement_iff`.

## References

- U. M. Maurer and S. Wolf, "Unconditionally secure key agreement and the intrinsic conditional information," *IEEE Trans. Inf. Theory* **45**(2), 499–514 (1999).
- N. Gisin and S. Wolf, "Linking classical and quantum key agreement: Is there 'bound information'?," *CRYPTO 2000*, LNCS **1880**, 482–500 (2000).
- M. Christandl, R. Renner, and S. Wolf, "A property of the intrinsic mutual information," *Proc. IEEE ISIT*, 258 (2003).
- R. Renner and S. Wolf, "New bounds in secret-key agreement: The gap between formation and secrecy extraction," *EUROCRYPT 2003*, LNCS **2656**, 562–577 (2003).
- A. Acín, J. I. Cirac, and Ll. Masanes, "Multipartite bound information exists and can be activated," *Phys. Rev. Lett.* **92**, 107903 (2004).
- A. A. Gohari and V. Anantharam, "Information-theoretic key agreement of multiple terminals—Part I," *IEEE Trans. Inf. Theory* **56**(8), 3973–3996 (2010).
- J. Pauwels, N. Gisin, and R. Renner, "Bipartite bound information exists," arXiv:2607.25838 (v2, 8 Sep 2026), unrefereed.
