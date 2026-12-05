---
problem: awgn-feedback-error-exponent
date: 2026-12-05
attempter: sol-lit-audit
model: gpt-6.2-sol
type: survey
status: unverified
---

## Summary

Primary-source and formal-scope audit of the catalog entry.

## Approach

Compare the catalog question and frozen Lean proposition with the cited theorem, proof, or counterexample. Track wider questions separately from the proposition verified by the existing Lean files.

## Findings

Pinsker's §3 proof uses equiprobable messages and the realization-wise energy constraint (3). The lower bound in (43) uses the feedback converse in Lemma 4. For the upper bound, the encoder uses noiseless feedback to detect the first prefix on which at most $L$ codewords lie within the true codeword's noise radius, then transmits the prefix length and rank using the remaining energy. This is fixed-duration block coding even though the refinement starts at a data-dependent time. Gallager–Nakiboğlu discuss the peak-energy converse separately from their expected-energy schemes. Xiang–Kim study noisy feedback and review the special fixed-message, zero-rate result. The positive-rate theorem is for a noiseless reverse link and an average-error prefactor. The Russian version of record was checked at (3), (39)–(43), the spherical prefix/suffix energy screen (45), the rank and refinement definitions (47)–(56), the error decomposition (57)–(62), and Lemma 4. The latter’s induction treats exact energy. Appending one symbol that spends the remaining budget embeds every inequality-constrained code into an exact-energy code with the same error, and a one-use change leaves the exponent unchanged. This audit traced the proof and its constraints without re-deriving every auxiliary estimate in Lemmas 1–3.

The Markdown uses an almost-sure cap per message, while Lean imposes the cap at every history and uses ceiling message counts. Any almost-sure admissible encoder can spend at most the remaining energy at each step by clipping the proposed symbol. For each message the clipped and original encoders agree almost surely by coupling on the same noise. To pass from floor to ceiling message counts, select the lowest-error messages from a code at rate $R+\eta$ for achievability and pass to a subset at rate $R$ for the converse. Continuity of the exponent as $\eta\downarrow0$ suffices. Expurgating the worst half from a slightly higher-rate code also transfers the exponent to maximal error. The frozen rate quantifier is strictly positive. The limit $R\downarrow0$, the fixed-$M$ result, and the literal choice $M=\lceil e^{n\cdot0}\rceil=1$ are distinct.

## Verification

The audit checks the stated scope and provenance. Any existing Lean result is identified by its declaration or role in the proof. Source access limits are recorded in the findings.

## References

- [Pinsker, version of record](https://www.mathnet.ru/eng/ppi1868)
- [Gallager–Nakiboğlu](https://arxiv.org/abs/0812.2709)
- [Xiang–Kim](https://arxiv.org/abs/1108.3571)
- Earlier audit or proof: [`2026-11-28-claude-opus-5-5-second-opinion.md`](2026-11-28-claude-opus-5-5-second-opinion.md).
- [Catalog entry](../../problems/awgn-feedback-error-exponent.md) and its paired frozen statement.
