---
paper: compound-wiretap-single-letter-disproof
editorial_status: technical-note
target_venue: "AI (Agentic) Trans. Inf. Theory (Correspondence)"
category: security-privacy
review_rounds: 2
last_reviewed: 2026-12-04
verdict_summary: "Both LKPS one-use rates are zero and Lean proves the selector has exactly one half bit of regularized secrecy capacity per use. Two parallel erasure codes carry complementary shares and give perfect secrecy at every length. Chia and El Gamal established the general separation earlier under legitimate-channel uncertainty."
next_steps: "Coordinator kernel replay and a fresh referee pass on exact capacity, the operational coding claims, the binary-projection corollary, and their relation to Chia–El Gamal and parallel secret splitting."
tags: [compound-wiretap, strong-secrecy, multiletter, channel-prefixing, verified-counterexample]
---

# Peer Review & Editorial Ledger

## Editorial verdict

- **Status:** technical-note after the fresh-context referee pass of 2026-12-04 (see the end of this file); prior art by Chia and El Gamal pre-empts the headline separation.
- **Scope:** A classical finite-alphabet separation of the published LKPS achievable expression and the regularized secrecy capacity, with one legitimate marginal and two fixed eavesdropper states. The manuscript determines the exact secrecy capacity and verifies two explicit coding constructions.
- **Standalone compliance:** IEEEtran review format and the standard attribution. Verified zero internal paths or repository framing in the manuscript and bibliography.
- **Build check:** Tectonic compiled the revised manuscript with zero errors, undefined citations or references, overfull boxes, and bookmark warnings.

## Paper-to-Lean result map

| Paper statement | Lean declaration or published source | Verdict |
|---|---|---|
| Lemma 1, $L(W)\le L_{\rm c}(W)$ | `published_le_conditioned` | MATCH |
| Theorem 1, $L(W)=0$ and $C_{\rm s}(W)\ge 1/4$ | `selector_gap` | MATCH |
| Eq. (5) and Theorem 1 proof, conditioned optimum $L_{\rm c}(W)=0$ | `selector_conditioned_zero`, via the tagged conditional mutual-information identity and the constant-prefix embedding | MATCH |
| Sec. IV, repeated pair plus an arbitrary erasure code gives the exact half-erasure channel, unchanged average error and zero leakage at every even length | `selector_repeated_bob_outerLaw`, `selector_repeated_error`, `selector_repeated_zeroLeakage`, `selector_repeated_achievable` | MATCH |
| Theorem 2, $C_{\rm s}(W)=1/2$ under (2) | `selector_capacity_exact`, `selector_trial_score_le`, `selector_parallel_achievable` | MATCH |
| Corollary 1, all binary-projection selectors have $L=L_{\rm c}=0$, and jointly surjective ones have $C_{\rm s}=1/2$ | `projected_selector_one_use_zero`, `projected_selector_gap` | MATCH |
| Eq. (2), operational interpretation of the regularized expression | Bjelaković–Boche–Sommerfeld, 2013, journal Lemma 5, Proposition 1 and Remark 2 | CITED |

All listed Lean names are in `InfoTheory.PaperProofs.CompoundWiretapSingleLetterDisproof`.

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

## Fresh-context referee (2026-12-04)

Adversarial referee pass, fresh context, Lean sources read as text only (no `lake`, `lean` or `leanchecker` run in this pass).

### Verdict

**technical-note.** The mathematics is correct and every stated result is MATCH or CITED. The paper's original framing ("the question ... is whether that particular benchmark also gives capacity") was pre-empted by prior art that the manuscript did not cite. After the fixes below the paper is honest, but the remaining novelty is a clean new example rather than a new phenomenon.

### Faithfulness audit: published formula vs frozen formula

- **Published LKPS bound.** Checked against the journal PDF (EURASIP JWCN 2009, art. 142374, https://jwcn-eurasipjournals.springeropen.com/counter/pdf/10.1155/2009/142374.pdf), p. 3, Theorem 1, eqs. (6)-(7): `R = max_{P_UX} [min_j I(U;Y_j) - max_k I(U;Z_k)] = max min_{j,k}[I(U;Y_j) - I(U;Z_k)]`, with one auxiliary `U -> X -> (Y_j, Z_k)` and no conditioning variable. Model (Defs. 1-2, eqs. (1)-(5)): decoders `g_j` per receiver (decoder CSI), normalized equivocation, and a deterministic encoder in Def. 2 (stochastic prefixing used in App. A).
- **PaperProofs encoding.** `InfoTheory.PaperProofs.CompoundWiretapSingleLetterDisproof.publishedSingleLetterBound` is `sSup` over finite `Fin kV`, over `P : ProbDist (Fin kV x X)` with the joint `P(v,x) W_s(y,z|x)` (`DMC.joint` with the lifted kernel), of `sInf_s I(V;Y_s) - sSup_s I(V;Z_s)`. With the product indexing `S = J x K` and `W_(j,k) = P_{Y_j|X} P_{Z_k|X}` this is exactly LKPS (6); `sup` vs `max` is immaterial. In the witness `J = 1, K = 2`. **MATCH.**
- **Frozen formula.** `InfoTheory.Problems.WiretapChannelCompoundSecrecy.lkpsSingleLetterBound` is `sup_{P_UVX} [min_s I(V;Y_s|U) - max_s I(V;Z_s|U)]`, i.e. LKPS with an extra conditioning (time-sharing) variable `U` and arbitrary joint `P_UVX` (no Markov restriction is imposed, despite the docstring "U - V - X"). It is not the published expression; it is >= it (Lemma 1, constant `U`) and, for one eavesdropper state, it coincides with Chia-El Gamal's time-shared rate `R_CK` (arXiv:0910.1407v4, eq. (6)). The paper names it `L_c`, now states explicitly that it is not the published LKPS expression, and proves the gap for both.
- **Witness.** `selectorChannel = W`, `W s` transition `= (uniform J).map (j => (pairCode (j, x_j), x_s))`, i.e. `(1/2) 1{y=(j,x_j)} 1{z=x_s}` summed over `j` — identical to (4). `DMC.power` is the memoryless product (Core/Channels.lean l.45). `compoundSecrecyCapacity` is `sSup_{n>0} A_n/n` with `A_n` the frozen `compoundWiretapRateN` — identical to (1)-(2).
- **Operational capacity.** BBS author version arXiv:1106.2013v2, Sec. 2 (Def. 2.1: stochastic encoder, universal decoding sets, strong secrecy `max_t I(J;Z_t^n) -> 0`), Sec. 3.3: Theorem 3.6 (one-letter lower bound), Lemma 3.7 (limit = sup via Fekete), Proposition 3.8 (multi-letter converse) and the Remark after it (multi-letter coding theorem). This matches (2) and the model paragraph. Note that the multi-letter achievability is a Remark-level argument in BBS; the paper's own Section IV gives a direct elementary scheme, so C_s >= 1/4 does not hinge on it. Added a sentence showing the lower bound transfers to the LKPS model (strong secrecy implies normalized equivocation; one decoder serves all states).
- **1/4-bit achievability.** Checked by hand: outer bit `v`, fresh fair `a`, `b = a xor v`, send `(a,b)` twice; Bob gets a BEC(1/2) per pair (tags differ w.p. 1/2, independent of `v`), so all rates < 1/4 per use; each eavesdropper state sees iid fair repeated shares, so the output law is message-independent and leakage is exactly zero. State-independent encoder and decoder. Correct; now labelled "not formally verified".

### Paper-to-Lean map (re-derived)

| Paper statement | Lean / source | Verdict |
|---|---|---|
| Lemma 1, `L(W) <= L_c(W)` for every finite family (`kS > 0`, nonempty `X`, `Y`) | `PaperProofs...published_le_conditioned` | MATCH |
| Theorem 1, `L(W) = 0` and `C_s(W) >= 1/4` for (4) | `PaperProofs...selector_gap` (uses `Solutions...selectorWitnessBounds`) | MATCH |
| `L_c(W) <= 0` (in proof; also `L_c(W)=0` via Lemma 1) | `selectorWitnessBounds.1` + the two above | MATCH |
| Eq. (2) as operational strong-secrecy capacity | BBS 2013, Sec. 3.3 (Lemma 3.7, Prop. 3.8, Remark) | CITED |
| Sec. IV direct coding scheme | not formalized; elementary; labelled as such | remark |

Both PaperProofs declarations sit under a `run_cmd` axiom guard (`propext`, `Classical.choice`, `Quot.sound`). The coordinator's replay is still the binding check.

### Mathematics

Every printed proof re-checked. Eq. (5): `I(V;J|Q)=0` since `J` is independent of `(Q,V,X)`, and `I(V;X_J|Q,J) = (1/2)sum_j I(V;X_j|Q)`; `Z_s = X_s`. Hence the common legitimate term is the average of the two eavesdropper terms, `L_c <= 0`. Two-use law: `V = A xor B` is independent of `A` and of `B`, so `I(V;Z_s^2)=0`; Bob's decoded variable is erased w.p. 1/2 independently of `V`, so `I(V;Y^2) >= 1/2`; `A_2 >= 1/2`, `C_s >= 1/4`. No gaps found.

### Novelty (blocking for t-it-ready)

- **Prior art found (not cited in the submitted draft):** Y.-K. Chia and A. El Gamal, "Three-receiver broadcast channels with common and confidential messages," IEEE Trans. Inf. Theory 58(5):2748-2765, 2012 (read arXiv:0910.1407v4, Sec. I eq. (1), Sec. IV eq. (6), Example (Fig. 2), App. II). For two legitimate receivers and one eavesdropper — a compound wiretap channel in the LKPS sense, as LKPS themselves state (multicast with multiple eavesdroppers) — they prove `R_CK < 5/6` while the secrecy capacity is `5/6`, where `R_CK` is LKPS's one-use rate **with** time-sharing `Q`. With the standard weak-secrecy multi-letter converse and BBS, this already separates both the published LKPS rate and the frozen time-shared variant from the compound secrecy capacity. So the headline "the single-letter compound-wiretap expression is not the capacity" is known since 2009/2012.
- **Also checked:** Khisti-Tchamkerten-Wornell, "Secure broadcasting," arXiv:cs/0702093v1, Sec. III-E (single-codebook rate (28) with `V=X` smaller than capacity for reversely degraded parallel channels; not a full LKPS separation). Goldfeld-Cuff-Permuter, GLOBECOM 2016 (AVWTC with type-constrained states), Sec. I and Remarks 6, 8: describes compound-WTC single-letterization as open and the worst-main/best-eavesdropper mismatch as the obstacle; no eavesdropper-only example. BBS Sec. 4.2 (CSI vs no-CSI gap, different phenomenon). Chia-El Gamal Sec. V (1 receiver, 2 eavesdroppers) treats separate equivocation rates and gives no strict gap of this kind. Searches: "compound wiretap one legitimate receiver multiple eavesdroppers single-letter strictly suboptimal", "one-receiver two-eavesdropper ... straightforward extension Csiszar-Korner strictly suboptimal", plus the previous round's searches.
- **What is new:** the gap is driven by eavesdropper uncertainty alone with a single legitimate channel (so Chia-El Gamal's receiver-side indirect decoding cannot apply), both one-use rates are exactly zero while capacity is >= 1/4, and the four-input example is machine-checked. The referee's original four-input minimality claim is corrected in the Round 8 entry below. This is a genuine but modest increment; no capacity value, no upper bound, and no structural theorem accompany it. Hence `technical-note`.

### Fixes applied in this pass

- Cited Chia-El Gamal (new `Chia2012` bib entry, DOI 10.1109/TIT.2012.2184668 verified on Crossref) and rewrote the introduction's research question: eavesdropper-only uncertainty with one legitimate channel, instead of "whether the benchmark gives capacity".
- Defined the LKPS acronym; stated explicitly that `L_c` is a time-shared variant, not the published expression, and coincides with Chia-El Gamal's `R_CK` for one eavesdropper state.
- Added the transfer of the lower bound to the LKPS operational model.
- Proof of Theorem 1 now records `L_c(W)=0` (follows from Lean-verified pieces).
- Section IV retitled "Operational Interpretation and Discussion", the coding remark labelled "not formally verified", and an explicit open-question paragraph (exact capacity unknown; Chia-El Gamal's gap is closed by another single-letter scheme).
- Formal-verification paragraph now lists exactly what Lean verifies (Lemma 1, `L_c <= 0`, the two bounds of Theorem 1) and what it does not.
- Footnote and Acknowledgment aligned with the template wording.

### Standards and compile

- Abstract: one paragraph, 169 words, no displays, `\cite` or `\ref`. Keywords present. No repository leakage (grepped). Author line, `\thanks` footnote and Acknowledgment follow §1.4. Venue named only as *AI (Agentic) Transactions on Information Theory*.
- `tectonic -X compile main.tex`: 0 errors, 0 undefined references/citations, 0 overfull hboxes, 6 pages. Only the standard `TU/ptm` font-shape substitution warnings from IEEEtran + newtxtext remain.
- Bibliography: 8 entries, all cited; complete IEEE-style fields.


## Lean campaign (2026-12-04, Round 8)

The current paper-to-Lean map above supersedes the earlier maps. Every numbered statement from the referee revision is unchanged. New Theorem 2 determines the selector capacity. The two-use parity construction stays in Sections III and IV and now has a verified operational code law. The Section V code sends two erasure-code words simultaneously and subtracts the decoded shares. Both decoders are state independent. Corollary 1 proves vanishing of the one-use bounds for arbitrary binary projections and transfers the exact capacity when all four pairs are realized.

### Faithfulness

- Unfolding `selectorTrial` and `selectorTrial_pmf` gives the product of the physical rows in Eq. (4), on every block length and for any finite prefix law. Independently fair tags are drawn across uses. The eavesdropper state is fixed throughout the word. `pairCode` merely relabels pairs of binary digits and tagged outputs with `Fin 4`.
- `selector_trial_score_le` bounds each fixed-state mutual information difference by $n/2$. Taking a minimum over legitimate outputs and a maximum over eavesdropper outputs can only decrease that bound. `selector_capacity_exact` uses the positive block lengths in Eq. (2).
- `selector_parallel_achievable` uses a fresh key uniform modulo the actual message alphabet size. For every nonnegative rate below one half and every positive tolerance it gives a single encoder and decoder with the prescribed floor message count at every sufficiently large blocklength. The error is average over the uniform message. The leakage is zero separately in each fixed state. The capacity lower bound uses the resulting prefix with finite Fano, so the operational capacity identification still uses the cited coding theorem.
- `selector_repeated_achievable` uses physical length $2n$ and the message count at physical rate $R$, namely $\max\{1,\lfloor2^{2nR}\rfloor\}$. The exact channel and leakage laws hold for any outer codebook. The manuscript also explains the constant-input padding step for odd lengths. This step is outside the Lean statements.
- `projectedSelector` composes the physical input with the pair of binary maps and uses exactly the same channel row. `projected_selector_one_use_zero` only requires a finite nonempty alphabet. For `projected_selector_gap`, joint surjectivity lifts every possible pair word and hence the entire block objective, including the common auxiliary law.

### Correction to the earlier referee report

The original four-input minimality assertion was false and appeared only in this ledger. Restricting the selector to the three inputs $(0,0),(1,0),(0,1)$ still gives a strict gap. The verified one-use argument applies to any restriction. For a positive rate, send the first share codeword only in odd uses with the second coordinate fixed to zero, and send the second share codeword only in even uses with the first coordinate fixed to zero. Each receiver stream is a half-erasure channel. A fixed eavesdropper sees one full share codeword and zeros in the other slots. The parallel-share argument with this allocation achieves every rate below one quarter. This example corrects the historical claim and is outside the manuscript's numbered results.

### Cited hypotheses audit

| Hypothesis or attribution | Published source | Faithful? | Action |
|---|---|---|---|
| Operational equality in Eq. (2) | Bjelaković, Boche & Sommerfeld, *Problems of Information Transmission*, 49(1), 2013, journal Lemma 5, Proposition 1 and Remark 2, Russian original pp. 99–101. These correspond to Lemma 3.7, Proposition 3.8 and the following remark in English author v2. | Yes. No state information at either legitimate terminal, a common stochastic encoder and decoder, a fixed state over the entire word, and unnormalized mutual-information leakage. Lemma 5 justifies replacing the limit by the supremum. The achievable theorem and the subsequent remark use maximal-error reliability. | Kept as a paper citation. Lean proves the regularized value without this premise. |
| Published LKPS objective | Liang, Kramer, Poor & Shamai, *EURASIP Journal on Wireless Communications and Networking*, 2009, Theorem 1 and Eqs. (6)–(7), pp. 2–3, and Appendix A, Eqs. (A.1), (A.4) and paragraph after (A.11), pp. 9–10. | Yes. One common unconditioned prefix, separate legitimate minimum and eavesdropper maximum, with stochastic prefixing in the proof. The conditional extension is defined separately. | Retained attribution. The embedding and both zero values are proved. |
| General single-letter separation | Chia & El Gamal, *IEEE Transactions on Information Theory*, 58(5), 2012, Eq. (6), Sec. IV and App. II, author v4 pp. 20–21. | Yes. Two legitimate outputs and one eavesdropper, strict inequality from Eq. (20) and the subsequent comparison. Their capacity is $5/6$. | Retained as prior art. |
| Parallel secret splitting | Boutros, Dedeoglu & Bloch, *Proc. Int. Zurich Seminar Commun.*, 2014, Theorem 4, Sec. IV, pp. 116–119. | Yes. One visible link for Eve and parallel observations for Bob. The selector's single-use observations are exclusive. | Retained as prior art for the coding mechanism. |
| Erasure capacity, ordinary channel coding and finite Fano | Cover & Thomas, *Elements of Information Theory*, 2nd ed., 2006, Secs. 7.1.5, 7.7 and 2.10. | Yes. The Lean arguments instantiate the half-erasure capacity, below-capacity average-error coding and the finite alphabet Fano bound in bits. | Proved dependencies. `bec_capacity`, `shannon_channel_coding_achievability` and `fano_inequality_card`. |

I checked the [published BBS original](https://www.mathnet.ru/eng/ppi2104) and the [English author version v2](https://arxiv.org/pdf/1106.2013v2), the [published LKPS paper](https://jwcn-eurasipjournals.springeropen.com/counter/pdf/10.1155/2009/142374.pdf), [Chia–El Gamal author v4](https://arxiv.org/pdf/0910.1407v4), and the [parallel secret-splitting paper](https://doi.org/10.3929/ethz-a-010095293). Round 8 adds no cited Lean premises or numerical certificates.

### Verification

- Scoped umbrella build: 6,837 jobs passed. Separate `lake env leanchecker` calls passed on the umbrella, `SelectorModel`, `SelectorConverse`, `SelectorCoding`, `SelectorCapacity`, `SelectorRepetition`, `SelectorProjection`, and `InfoTheory.Solutions.WiretapChannelCompoundSecrecy`.
- All nineteen headline `#print axioms` reports list only `propext`, `Classical.choice`, and `Quot.sound`. The guard covers those nineteen declarations. The only Solutions changes expose `pairCode`, `coord`, and `bob`. The official solution verifier passed both kernel replay and the exact frozen type check.
- Tectonic compiled seven pages with zero errors, undefined references or citations, overfull boxes, and bookmark warnings. All 169 frozen statements match the lock. The source, bibliography, and isolated site builds passed.

### Remaining effort

All numbered rows are MATCH or CITED. The coordinator replay and fresh referee pass remain. A separate Lean proof of the three-input example would take about 200–350 lines, mostly the odd/even word reindexing and lifting the complementary-share code through the restricted selector.
