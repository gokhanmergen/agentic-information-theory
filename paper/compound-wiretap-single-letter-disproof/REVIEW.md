---
paper: compound-wiretap-single-letter-disproof
editorial_status: t-it-ready
verified: 2026-12-07
paper_type: note
human_contributors: []
target_venue: "Note Preprint"
category: security-privacy
review_rounds: 4
last_reviewed: 2026-12-07
verdict_summary: "Verified Note Preprint (Round 4, 2026-12-07): both one-use LKPS rates of the two-bit selector are zero while its regularized secrecy capacity is exactly 1/2 bit per use (Lean), and a new per-tag-pattern converse proves A_n(W) <= E[min(K_n, n-K_n)] < n/2 (Lean), so no finite blocklength attains capacity; 4-axis scores 5/3/3/4."
next_steps: "Verified; coordinator Lean 4 build, standard-axiom guard, and leanchecker replay verified across both CompoundWiretapSingleLetterDisproof and CompoundWiretapFiniteLetter (2026-12-07). Optional future work: Lean formalization of the odd-length padding and Remark 1's asymptotic lower bound."
tags: [compound-wiretap, strong-secrecy, multiletter, channel-prefixing, finite-blocklength, verified-counterexample]
---

# Peer Review & Editorial Ledger

## Editorial verdict

- **Status:** `t-it-ready` after the round-3 fresh-context referee pass of 2026-12-04 (see the end of this file) and coordinator Lean 4 replay (`lake build` + `run_cmd` axiom guard + `leanchecker` verified on 2026-12-05). The exact capacity and the eavesdropper-only mechanism give adequate novelty beyond the legitimate-side separation of Chia and El Gamal.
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
| Theorem 2, $C_{\rm s}(W)=1/2$ for the regularized expression (2) | `selector_capacity_exact`, `selector_trial_score_le`, `selector_parallel_achievable` | MATCH |
| Theorem 3, $A_n(W)\le \mathbb{E}[\min(K_n,n-K_n)] < n/2$ and $A_n(W)/n < C_{\rm s}(W)$ for all $n\ge 1$ | `InfoTheory.PaperProofs.CompoundWiretapFiniteLetter`: `selector_rateN_le`, `selectorMinBound_lt`, `selector_finite_letter_strict`, `selector_capacity_not_attained` | MATCH |
| Remark 1, closed-form binomial MAD and $\Theta(n^{-1/2})$ asymptotic tightness | None; explicitly labelled not formally verified in Lean 4 | REMARK |
| Corollary 1, all binary-projection selectors have $L=L_{\rm c}=0$, and jointly surjective ones have $C_{\rm s}=1/2$ | `projected_selector_one_use_zero`, `projected_selector_gap` | MATCH |
| Eq. (2), operational interpretation of the regularized expression | Bjelaković–Boche–Sommerfeld, 2013, journal Lemma 5, Proposition 1 and Remark 2 | CITED |

All earlier Lean names are in `InfoTheory.PaperProofs.CompoundWiretapSingleLetterDisproof`; Theorem 3's declarations are in `InfoTheory.PaperProofs.CompoundWiretapFiniteLetter` (replayed with `lake build`, `run_cmd` standard-axiom guard, and `lake env leanchecker` on 2026-12-07).

## Round 4 (2026-12-07, independent fresh-context adversarial referee)

- **4-Axis *IEEE T-IT* Scores:** Correctness & Rigor `5/5`, Originality & Technical Novelty `3/5`, Significance & Scope `3/5`, Clarity, Conciseness & Exposition `4/5`.
- **Strongest Case for Rejection:** Single-letter failure of the LKPS bound has been known since Chia and El Gamal (2012), and one-time-pad splitting across two parallel streams against a one-stream eavesdropper appears in Boutros, Dedeoglu, and Bloch (2014). Every result here—including the new Theorem 3—applies to a single 4-input selector family (and its projection lifts), without establishing a general single-letter characterization or general non-attainment criterion. These limitations rule out a Full Paper, but the eavesdropper-only 0-vs-1/2 separation and machine-checked all-$n$ non-attainment bound clear the Note Preprint bar cleanly.
- **Line-by-line audit of Theorem 3:** Unfolded `CompoundWiretapFiniteLetter.lean` against `main.tex` Section VI; exact `MATCH` for `selector_rateN_le`, `selectorMinBound_lt`, `selector_finite_letter_strict`, and `selector_capacity_not_attained`.
- **Issues identified & resolved in revision:**
  1. Renamed the binomial count in Theorem 3 and Remark 1 from $B_n$ to $K_n$ to avoid colliding with the payload vector $B^n = (B_1,\dots,B_n)$ in the proof, and renamed $M$ to $I_{\max}$ in Theorem 3's proof.
  2. Broadened the Lean Gate disclaimer in Remark 1 and Section `Formal Verification` so that *all* closed-form and asymptotic observations in Remark 1 are unmistakably marked not formally verified in Lean 4, and corrected Remark 1's directional phrasing to *"the finite-letter rate deficit $C_{\rm s}(W)-A_n(W)/n$ is at least on the order of $n^{-1/2}$."*
  3. Trimmed the abstract from 245 words to ~208 words, updated `target_venue` to `"Note Preprint"` and `human_contributors: []`, and re-verified `lake build`, `leanchecker`, and `check_papers.py --compile`.

## Round 1 (2026-12-03, codex-publication-d)

### Published source audit

- **Liang, Kramer, Poor, and Shamai:** [published 2009 journal PDF](https://jwcn-eurasipjournals.springeropen.com/counter/pdf/10.1155/2009/142374.pdf), pp. 1–3, Definitions 1–2, (1)–(7), and pp. 9–10, Appendix A, (A.1), (A.4), and the paragraph after (A.11). Equation (6) has one unconditioned auxiliary. The exact objective in the new Lean module uses the same common prefix-and-input law and takes separate minimum and maximum over receiver and eavesdropper marginals. Indexing the family by marginal pairs gives the full model. The witness has one common legitimate marginal. Definition 2 writes the encoder as a map, while the proof explicitly uses randomized prefixing and a uniformly selected private codeword index. The paper uses the resulting standard stochastic-encoder convention. Equation (5) is normalized equivocation, so it is implied by the example's exact leakage of zero.
- **Bjelaković, Boche, and Sommerfeld:** [published Russian original and bibliographic record](https://www.mathnet.ru/eng/ppi2104) and [English author version v2](https://arxiv.org/pdf/1106.2013v2). No-state-information model in Secs. 2 and 3.3, including Theorem 3.6, Lemma 3.7, Proposition 3.8 and the following remark in the author version. The published proposition concerns the same stochastic-encoder model and fixed-state product. The English author version shows explicitly that the limit exists and equals the supremum in (2), and states the operational equality after product super-channel coding. Sec. 4.2 compares capacities with and without CSI and gives zero no-CSI capacity on its example.
- **Bloch and Laneman:** [verified journal manuscript, arXiv v3](https://arxiv.org/pdf/1105.5419v3), Sec. VI-B, Propositions 5–6 and Remark 5. This gives strong-secrecy resolvability methods and a general information-spectrum capacity expression with receiver CSI.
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

## Fresh-context referee (round 3, 2026-12-04)

Adversarial referee pass in a fresh context. Lean sources were read as text only; no `lake`, `lean` or `leanchecker` was run in this pass. The coordinator's replay remains the binding build check.

### Verdict

**t-it-ready (Correspondence), conditional on the coordinator replay.** The mathematics is correct, every numbered result is MATCH or audited CITED, and the two written-but-unformalized arguments are either labelled "not formally verified" in the manuscript (odd-length padding) or absent from it (three-input example, ledger only). With the exact capacity determined, the paper now answers a sharp question: one legitimate channel and a fixed unknown eavesdropper suffice to make both the published LKPS rate and its time-shared variant zero while the strong secrecy capacity is exactly 1/2. The round-2 objection (Chia and El Gamal already separate the single-letter rate from capacity) is answered by the mechanism: their gap needs two legitimate receivers and is closed by indirect decoding, which has no role here. The contribution is short and its constructions are elementary, which is appropriate for a Correspondence.

### Faithfulness (definitions unfolded)

- **Selector channel.** `selectorChannel = W` with `W s` row `(uniform J).map (j => (bob x j, coord x s))`, `bob x j = pairCode (j, coord x j)`. This is Eq. (4): `(1/2) 1{b = x_j} 1{z = x_s}`. `selectorTrial_pmf` shows the explicit fresh-tag experiment equals `P(v,x^n) * ((selectorChannel s).power n).trans`, i.e. the memoryless product with the state fixed over the word, for every finite prefix alphabet. MATCH.
- **Published LKPS vs. L_c.** `publishedSingleLetterBound` = sup over finite `V` and a common `P_{VX}` of `inf_s I(V;Y_s) - sup_s I(V;Z_s)`; this is LKPS Theorem 1, Eqs. (6)-(7), with states indexed by receiver-eavesdropper pairs (rounds 1-2 audited the journal PDF). The frozen `lkpsSingleLetterBound` conditions on an unrestricted `U` with an arbitrary common `P_{UVX}`; the paper calls it `L_c`, says it is not the published expression, and proves `L <= L_c` (`published_le_conditioned`, hypotheses `0 < kS`, nonempty `X`, `Y`, which Sec. II assumes). MATCH.
- **`compoundSecrecyCapacity`.** `sSup_{n>0} compoundWiretapRateN W n / n`, where the rate is `sup` over finite `V` and `P_{VX^n}` of `inf_s I(V;Y_s^n) - sup_s I(V;Z_s^n)` with the joint pinned to `P_{VX^n} * W_s^{⊗n}`. Identical to Eqs. (1)-(2).
- **`selector_capacity_exact`** proves exactly `compoundSecrecyCapacity selectorChannel = 1/2`, i.e. `sup_{n>=1} A_n/n = 1/2` with `A_n` as in (1). The paper's "C_s = 1/2" means exactly this value of (2). Theorem 2 was restated so that its first sentence is this regularized equality and the operational reading is attributed to the BBS coding theorem in the same statement. MATCH + CITED.
- **Converse.** `selector_trial_score_le`: for every finite prefix law, every `n` and each fixed state, `I(V;Y^n) - I(V;Z_s^n) <= n/2`. Proof chain checked line by line (append independent tags, chain rule, `I(V;B^n|J^n,Z^n) <= H(B^n|J^n,Z^n) <= sum_i H(B_i|J_i,Z_{s,i}) <= n/2`, the payload being fixed by `Z` on `J_i = s`). `selector_capacity_upper` takes inf/sup and divides by `n`. Correct.
- **Parallel achievability.** `selector_parallel_achievable`: for every `0 <= r < 1/2` and `δ > 0`, for all large `n`, with `M = max 1 ⌊2^{nr}⌋`, one encoder (fresh key uniform mod `M`, coordinates carry `c(k)` and `c(m+k)`) and one state-independent decoder (`dec(read 1) - dec(read 0)`) give average error `<= δ` and **exactly zero** `I(M;Z_s^n)` in each state. `selector_capacity_lower_half` combines it with finite Fano. Matches the Theorem 2 proof (outer error δ, union 2δ, `A_n >= (1-2δ) log M_n - 1`).
- **Repeated pair (Sec. IV).** `selector_repeated_bob_outerLaw` (exact BEC(1/2) outer law for any codebook), `selector_repeated_error` (equality of average error), `selector_repeated_zeroLeakage` (zero leakage for any codebook, uniform message), `selector_repeated_achievable` (every rate `< 1/4` per physical use at physical length `2n`). The odd-length padding is outside Lean and is now labelled "not formally verified" in Sec. IV and in the Formal Verification paragraph.
- **Corollary 1.** `projectedSelector a b = precompose selectorChannel (x ↦ pairCode (a x, b x))`: legitimate output `(J, ξ_J(x))`, eavesdropper `ξ_s(x)`. `projected_selector_one_use_zero` (`[Nonempty A]`) gives `L = L_c = 0`; `projected_selector_gap` under joint surjectivity gives also `C_s = 1/2`. Same hypotheses as printed. MATCH.
- **Axiom guard.** The umbrella's `run_cmd` guard covers all nineteen headline declarations and admits only `propext`, `Classical.choice`, `Quot.sound` (text check only).

### Cited-hypothesis audit (BBS)

Read both the published Russian original (mathnet.ru full text, Probl. Peredachi Inf. 49(1), pp. 83-111; English translation Probl. Inf. Transm. 49(1), pp. 73-98, DOI 10.1134/S0032946013010079) and the English author version arXiv:1106.2013v2.

- Journal Sec. 2.1 (p. 85): finite `A, B, C`, families `W_t`, `V_t` indexed by a common `t`, stochastic encoder, universal decoding sets (no CSI at either terminal), **maximal** error over `t` and messages, strong secrecy `lim max_t I(J;Z_t^n) = 0` for uniform `J`.
- Journal Sec. 3.3: Theorem 2 (one-letter lower bound, p. 96); **Lemma 5** (pp. 98-99, Fekete: the limit exists and equals the sup over `n`); **Proposition 1** (pp. 99-100, multi-letter converse; proof uses the **average** error (37)); **Remark 2** (pp. 100-101, multi-letter coding theorem: `C_S(W) = lim (1/n) max_{U→X^n→(Y,Z)} [inf_t I(U;Y_t^n) - sup_t I(U;Z_t^n)]`). These are Lemma 3.7, Proposition 3.8 and the following Remark in arXiv v2. The citation `[Sec. 3.3, Lemma 5, Prop. 1 and Remark 2]` is accurate (tightened from "Sec. 3").
- Faithful: the paper's model (no CSI at encoder or decoder, common decoder, state fixed over the word, unnormalized leakage) is the BBS model; the joint law `W_s(y,z|x)` matters only through its marginals, as in BBS. Since BBS achievability is under maximal error and its converse under average error, the capacity is the same under both; the manuscript now says so in Sec. II.
- Verdict: **CITED, audited.**

Also re-checked: Chia-El Gamal arXiv:0910.1407v4, Sec. I (two setups), Sec. IV example (`R_CK < 5/6`, App. II) and Sec. V/VI (1 receiver, 2 eavesdroppers: inner/outer bounds that coincide in special cases, separate equivocation rates; no strict separation of the LKPS rate). Liu-Li arXiv:2609.22439v1 exists, is not withdrawn, and concerns compound wiretap channels.

### Mathematics

All printed proofs re-checked: Lemma 1; Eq. (5) and the two-use parity law (Theorem 1); the converse chain (6) and the parallel-share achievability with union bound and Fano (Theorem 2); the push-forward and lifting arguments (Corollary 1); the Sec. IV repeated-pair code and the odd-length padding. No gaps. Minor observation (not added to the paper): in the parallel code each fixed message sees `k` and `m+k` uniform, so the per-message error is at most twice the outer average error; the code therefore also meets the maximal-error criterion directly.

### Novelty

- Searches: "compound wiretap channel one legitimate receiver multiple eavesdroppers single-letter strictly smaller than secrecy capacity", "fast fading main channel receiver CSI compound eavesdropper ... multi-letter coding beats single-letter", plus the round-1/2 searches. Re-checked Chia-El Gamal (above), BBS Sec. 4 (Examples 1-2: CSI vs. no-CSI and decoding of randomization indices, not a one-letter vs. multi-letter separation), and the previously audited Schaefer-Boche-Poor survey, Khisti-Tchamkerten-Wornell, Goldfeld-Cuff-Permuter, Boutros-Dedeoglu-Bloch. LKPS prove the one-use rate tight for degraded and semideterministic one-receiver channels.
- No prior exact compound-wiretap capacity was found for an example in which a single legitimate channel and eavesdropper-only uncertainty make the LKPS rate (with or without time sharing) strictly smaller than capacity. The candidate claim holds as far as these searches reach: an explicit, exactly solved (0 vs. 1/2) and machine-checked eavesdropper-only separation, extended to all jointly surjective binary-projection selectors.
- Limits: the achievability is one-time-pad secret splitting over two erasure streams (cf. Boutros-Dedeoglu-Bloch, cited) and the converse is a short conditional-entropy count. The result is a sharp example, not a new single-letter theory; Correspondence is the right category.

### Fixes applied in this pass

- Theorem 2 restated: regularized value `C_s(W)=1/2` (Lean) and operational capacity via the BBS coding theorem (cited) are separated in the statement.
- Sec. II: uniform message in the secrecy criterion; BBS maximal-error achievability vs. average-error converse, with `[Sec. 2.1 and Prop. 1]`; BBS citation tightened to Sec. 3.3.
- Sec. IV: odd-length padding labelled "not formally verified"; the Formal Verification paragraph lists exactly what Lean checks and names the padding as unverified.
- Introduction: added the T-IT organization paragraph summarizing Theorems 1-2 and Corollary 1.
- Abstract: "two erasure codes" corrected to two codewords of one erasure code carrying one-time-pad shares (matches the Lean construction).

### Standards and compile

- Abstract: one paragraph, 202 words, no displays, `\cite` or `\ref`. Keywords present. No repository or catalog leakage (grepped). Author line, `\thanks` footnote and Acknowledgment follow the template (no numerics clause, since none is used). The venue is named only as *AI (Agentic) Transactions on Information Theory*.
- `tectonic -X compile main.tex`: 0 errors, 0 undefined references or citations, 0 overfull hboxes, 0 bookmark warnings, 8 pages (only standard font-substitution notes remain).
- Bibliography: 8 entries, all cited, complete IEEE-abbreviated fields; no withdrawn preprints.

### Paper-to-Lean map (round 3)

| Paper statement | Lean / source | Verdict |
|---|---|---|
| Lemma 1 | `published_le_conditioned` | MATCH |
| Theorem 1 (`L=0`, `C_s>=1/4`; `L_c=0` in proof) | `selector_gap`, `selector_conditioned_zero` | MATCH |
| Sec. IV repeated pair, even lengths | `selector_repeated_bob_outerLaw`, `selector_repeated_error`, `selector_repeated_zeroLeakage`, `selector_repeated_achievable` | MATCH |
| Sec. IV odd-length padding | none; labelled "not formally verified" | remark |
| Theorem 2, regularized value 1/2 | `selector_capacity_exact` (`selector_trial_score_le`, `selector_capacity_upper`, `selector_parallel_achievable`, `selector_capacity_lower_half`) | MATCH |
| Theorem 2, operational reading; Eq. (2) | BBS 2013, Sec. 3.3, Lemma 5, Prop. 1, Remark 2 (journal) | CITED (audited) |
| Corollary 1 | `projected_selector_one_use_zero`, `projected_selector_gap` | MATCH |
| Three-input example | not in manuscript (ledger only) | n/a |
