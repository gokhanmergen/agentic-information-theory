---
paper: compound-wiretap-single-letter-disproof
editorial_status: major-update
target_venue: "AI (Agentic) Trans. Inf. Theory (Correspondence)"
category: security-privacy
review_rounds: 1
last_reviewed: 2026-12-03
verdict_summary: "An explicit two-state selector channel disproves tightness of the exact published one-use bound."
next_steps: "Fresh-context referee pass and independent coordinator replay of the source-form Lean module, its witness, and the frozen solution."
tags: [compound-wiretap, strong-secrecy, multiletter, channel-prefixing, verified-counterexample]
---

# Peer Review & Editorial Ledger

## Editorial verdict

- **Status:** major-update, pending the independent referee pass and coordinator replay.
- **Scope:** A classical finite-alphabet separation of the published LKPS achievable expression and the regularized secrecy capacity, with one legitimate marginal and two fixed eavesdropper states. The manuscript establishes a capacity lower bound.
- **Standalone compliance:** IEEEtran review format and the standard attribution. Verified zero internal paths or repository framing in the manuscript and bibliography.
- **Build check:** Tectonic compiled the five-page manuscript. The final log contains no errors, undefined citations or references, overfull hboxes, or hyperref bookmark warnings. All pages were rendered with Poppler and inspected.

## Paper-to-Lean result map

| Paper statement | Lean declaration or published source | Verdict |
|---|---|---|
| Lemma 1, the published LKPS bound is at most the conditioned bound, $L(W)\le L_{\rm c}(W)$ | `InfoTheory.PaperProofs.CompoundWiretapSingleLetterDisproof.published_le_conditioned` | MATCH |
| Theorem 1, for the exact channel in (4), $L(W)=0$ and $C_{\rm s}(W)\ge 1/4$ for the regularized expression (2) | `InfoTheory.PaperProofs.CompoundWiretapSingleLetterDisproof.selector_gap`. The channel is `InfoTheory.Solutions.WiretapChannelCompoundSecrecy.selectorChannel` and the two supporting inequalities are `selectorWitnessBounds`. Unfold the pair encoding to identify the two bit labels and the transition in (4). | MATCH |
| Equation (2), identification with the operational strong secrecy capacity | Bjelaković–Boche–Sommerfeld, Sec. 3.3, cited coding theorem | CITED |

The direct erasure coding interpretation uses the usual binary erasure channel coding theorem. It explains how the two-use law implements a state-independent code with exact zero leakage. The formal result is the separation of the entropic expressions and the checked probability calculations. The operational theorem is invoked from the literature.

## Round 1 (2026-12-03, codex-publication-d)

### Published source audit

- **Liang, Kramer, Poor, and Shamai:** [published 2009 journal PDF](https://jwcn-eurasipjournals.springeropen.com/counter/pdf/10.1155/2009/142374.pdf), pp. 1–3, Definitions 1–2, (1)–(7), and pp. 9–10, Appendix A, (A.1), (A.4), and the paragraph after (A.11). Equation (6) has one unconditioned auxiliary. The exact objective in the new Lean module uses the same common prefix-and-input law and takes separate minimum and maximum over receiver and eavesdropper marginals. Indexing the family by marginal pairs gives the full model. The witness has one common legitimate marginal. Definition 2 writes the encoder as a map, while the proof explicitly uses randomized prefixing and a uniformly selected private codeword index. The paper uses the resulting standard stochastic-encoder convention. Equation (5) is normalized equivocation, so it is implied by the example's exact leakage of zero.
- **Bjelaković, Boche, and Sommerfeld:** [published Russian original and bibliographic record](https://www.mathnet.ru/eng/ppi2104) and [English author version v2](https://arxiv.org/pdf/1106.2013v2). No-state-information model in Secs. 2 and 3.3, including Theorem 3.6, Lemma 3.7, Proposition 3.8 and the following remark in the author version. The published proposition concerns the same stochastic-encoder model and fixed-state product. The English author version shows explicitly that the limit exists and equals the supremum in (2), and states the operational equality after product super-channel coding. Sec. 4.2 compares capacities with and without CSI and gives zero no-CSI capacity on its example.
- **Bloch and Laneman:** [accepted journal manuscript, arXiv v3](https://arxiv.org/pdf/1105.5419v3), Sec. VI-B, Propositions 5–6 and Remark 5. This gives strong-secrecy resolvability methods and a general information-spectrum capacity expression with receiver CSI.
- **Schaefer, Boche, and Poor:** [published 2015 proceedings survey](https://mediatum.ub.tum.de/doc/1289518/document.pdf#page=8), Secs. III-A–C, pp. 1801–1803, Proposition 1 and Theorems 3–6. The surveyed no-CSI one-use and regularized expressions differ from the full-CSIT minimization of known-state capacities. I also checked the [published 2012 conference model of Wyrembelski and Boche](https://mediatum.ub.tum.de/doc/1108252/909649.pdf), Secs. II–IV, which allows a common message in addition to a confidential message, and the [2015 continuity result, arXiv author copy](https://arxiv.org/abs/1409.4752), Sec. III, describing the regularized expression.
- **Boutros, Dedeoglu, and Bloch:** [published IZS 2014 proceedings](https://doi.org/10.3929/ethz-a-010095293), pp. 116–119, Fig. 1, Sec. IV and Theorem 4. A stochastic split between two parallel BMS links provides zero leakage to an eavesdropper with one full stream. This is a prior secret-splitting mechanism. With independent erasure channels in that model, one parallel channel use has positive probability of observing both bits and the uniform parity already gives a positive one-use secrecy rate. The exclusive selector in (4) eliminates that reception event.
- **Dedeoglu and Boutros:** Fig. 1 and Secs. II-B and IV of the ICC 2015 paper. The receivers use parallel links, and its diversity-secrecy tradeoff concerns quasi-static fading per link. [Conference author copy](https://www.josephboutros.org/coding/icc2015_final.pdf)
- **Chou:** [author version of the 2023 publication](https://arxiv.org/abs/2002.01924), Theorems 5–6 and discussion of the finite-state eavesdropper case. The paper gives explicit codes for known achievable rates.
- **Liu and Li:** [arXiv:2609.22439v1](https://arxiv.org/pdf/2609.22439v1), Sec. V, Theorem 5, equations (3), (4), and (9)–(11). The one-shot analysis recovers the published LKPS one-use objective as an asymptotic achievable rate.
- **Boche, Cai, Chen, and Geitz:** [arXiv:2605.06751v2](https://arxiv.org/abs/2605.06751v2), arbitrary variation model and capacity characterizations. This work concerns state sequences that can change across uses.

The novelty search used “compound wiretap counterexample single-letter,” “fixed-state compound wiretap superadditivity,” “compound wiretap zero one-use positive capacity,” “random access two streams eavesdropper exclusive selector,” and 2025–26 arXiv queries for nondegraded compound secrecy. I found no prior explicit strict separation in the same fixed-state model.

### Proof and manuscript checks

The independent source audit is in `attempts/wiretap-channel-compound-secrecy/2026-12-03-codex-publication-d-audit.md`. The existing conditioned expression permits more prefix laws than equation (6) of LKPS. The formal comparison appends a singleton conditioning symbol to the same common joint law. In Theorem 1, the optimum value zero follows from a constant prefix and the pointwise bound on every conditional prefix. The extrema are over two states, the entropy bound controls the rate suprema, and the capacity lower bound uses the specific admissible two-use law.

The new module was built with `lake build InfoTheory.PaperProofs.CompoundWiretapSingleLetterDisproof` and replayed with `lake env leanchecker InfoTheory.PaperProofs.CompoundWiretapSingleLetterDisproof`. The closing guard succeeds. Explicit axiom reports for the two matched declarations, `selectorWitnessBounds`, and the original `disproof` contain only `propext`, `Classical.choice`, and `Quot.sound`.

The official frozen-statement verifier, all 169 frozen locks, and the site build passed in the drafting checkout.

### Pending referee pass

Review the published-source correspondence, the exact statement map, the witness transition, and the separation between the regularized theorem and its operational interpretation. Independently replay the proof modules before any change to the editorial status.
