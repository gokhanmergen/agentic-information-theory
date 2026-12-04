---
paper: fifo-service-shift
editorial_status: t-it-ready
accepted: 2026-12-03
paper_type: note
target_venue: "AI (Agentic) Trans. Inf. Theory (Note)"
category: channel-capacity
review_rounds: 2
last_reviewed: 2026-12-04
verdict_summary: "Fresh-context referee: Theorems 1-2 are MATCH (Lean), the feedback formula and exponential-server capacities are CITED and checked against the 1996 version of record (Thms 3, 4, 6, 8; pp. 8, 12-14) and arXiv:2309.14145v2 (Sec. II, Prop. 2). The shifted exponential lies in the published model (arbitrary nonnegative iid service), so it refutes the 'only memoryless servers have no feedback gain' hypothesis as stated in the literature; the continuous everywhere-positive density version stays open and the paper says so. Elementary but genuine and apparently unrecorded; accepted as a correspondence."
next_steps: "Coordinator: independently replay lake build, lake env leanchecker and #print axioms for InfoTheory.PaperProofs.FifoServiceShift and InfoTheory.Solutions.TimingChannelGeneralQueueSupport.Shift (the PaperProofs module is not imported by the default InfoTheory target, so build it explicitly); revert to major-update if the replay fails. Optional: catalog-side follow-up to record in the problem file that the published hypothesis is settled by the shift and that the open question is the continuous everywhere-positive density class."
tags: [timing-channel, queueing, feedback, service-time, exponential-distribution]
---

# Peer Review & Editorial Ledger

## Editorial Verdict

- **Status** ACCEPTED (`t-it-ready`, Correspondence) after the fresh-context referee pass of 2026-12-04, subject to the coordinator's independent Lean replay. Round-1 status was MAJOR UPDATE pending referee and replay.
- **Scope** Initially empty single-server FIFO queues with an expected last-departure constraint and average error. The operational identity uses a finite-mean and finite-entropy service density. The feedback identity uses all Borel waiting laws, including atoms and singular laws.
- **Standalone compliance** IEEEtran manuscript and one formal-verification remark, with no Contents section. The published exponential-server theorem and the published formula for operational feedback capacity enter as cited inputs.
- **Build check** All four PDF pages inspected. Tectonic exited zero with no errors, undefined references or citations, bookmark warnings, or overfull boxes. The embedded text fonts are TeX Gyre Termes regular, bold and italic. The statement lock and local site build passed.

## Paper-to-Lean Map

| Manuscript result | Verification | Verdict |
|---|---|---|
| Theorem 1, operational per-packet shift under paired rates | `InfoTheory.Solutions.TimingChannelGeneralQueueSupport.queueNoFeedbackCapacity_perPacket_shift` | MATCH |
| Theorem 2, shift of the full-feedback value at every waiting budget | `InfoTheory.PaperProofs.FifoServiceShift.fullFeedbackPerPacket_shift` | MATCH |
| Full-feedback capacity formula and exponential-server input in Section IV | Anantharam–Verdú 1996, §III and Theorems 4 and 6. Fixed-rate formulation also in Sahasranand–Tchamkerten v2, Proposition 2. | CITED |

The example in Section IV applies the two matched identities to the cited exponential-server capacities. The proof of Theorem 1 gives the finite-code transfer before taking suprema, so the same argument applies to the published arbitrary-code-size definition with a rate slack.

## Round 1 (2026-12-03, codex-publication-r2-d and codex-publication-r2-b)

- **Operational proof.** Checked that forward translation preserves ordered nonnegative arrivals, inverse translation takes a nonnegative running maximum, and correction of every earlier adjusted arrival has no effect once the previous departure dominates it. The decoder shifts are measurable. The cost adjustment is exactly \(nc\) for each codeword and service vector. The rate variable changes to nats per packet before forming the identical achievable sets.
- **Feedback proof.** The frozen feedback formula only optimizes over densities. The new formalization uses the published supremum over every nonnegative independent waiting law satisfying the mean constraint. Relative entropy uses the mapped joint law and the product of marginals. Translating the output and then applying its measurable inverse gives equality even if the divergence is infinite. The waiting budget is identical at the two rates. We checked that the exponential optimizer may have an atom and did not approximate it by densities.
- **Primary sources.** Anantharam and Verdú, [author-hosted version of record](https://people.eecs.berkeley.edu/~ananth/1996-1998/Sergio/BTQ96.pdf), pp. 6–10 and 13–14, Definitions 1–2, Theorems 2–4 and 6, and the discussion closing Section III. Aptel and Tchamkerten, [author version](https://arxiv.org/html/1710.06190), §§2–3. Sahasranand and Tchamkerten, [latest author version v2](https://arxiv.org/html/2309.14145v2), §§II–III, Remark 1 and Proposition 2. The public IEEE entry for the latter exposed metadata and the abstract. Section II of the author version admits real-valued, nonnegative service times without a PDF continuity condition. The version's Theorem 3 concerns a separate weak-feedback bound.
- **Novelty.** Searches through December 2026 using the original hypothesis, “deterministic service shift”, “shifted exponential FIFO timing channel”, and “feedback timing queue no gain” found no prior packet-index transfer or shifted-exponential example in this model. Chen and Sakai's [November 2026 preprint](https://arxiv.org/html/2611.24700v1#S5.SS4) mentions the unshifted exponential result and considers a different channel. The bounded-support result has a different hypothesis. [Source audit](../../attempts/timing-channel-general-queue/2026-12-03-codex-publication-r2-d-audit.md)
- **Lean check.** `lake build InfoTheory.PaperProofs.FifoServiceShift` and `lake env leanchecker InfoTheory.PaperProofs.FifoServiceShift` passed. Axiom prints and the `run_cmd` guard cover the two published identities and the pointwise mutual-information identity. The only dependencies are `propext`, `Classical.choice`, and `Quot.sound`. Fresh `verify_proof.py --verify timing-channel-general-queue` passed the frozen solution replay and solution check with the same axioms.

## Limitation

The shifted exponential has a density jump at its left endpoint and vanishes below that endpoint. The stricter question for an everywhere positive, continuous nonexponential density on \((0,\infty)\) remains open here. The unshifted exponential capacity is used as a mathematical input from the cited literature.

## Fresh-context referee (2026-12-04)

Referee: fresh-context adversarial agent (Claude Opus 5.5). Lean read as text only; no lake/lean/leanchecker run by the referee.

### Paper-to-Lean map (revised manuscript)

| Manuscript item | Verification | Verdict |
|---|---|---|
| Theorem 1 (operational per-packet shift, admissible densities, \(c\ge0\), \(1/\lambda_c=1/\lambda+c\)) | `TimingChannelGeneralQueueSupport.queueNoFeedbackCapacity_perPacket_shift` with `S := S_c`, `T := S`, `lam := λ_c`, `lam₀ := λ`, `hpdf : ∀ x, S.pdf (x + c) = T.pdf x` | MATCH |
| Theorem 2 (\(F(S+c,\beta)=F(S,\beta)\), every Borel probability law, \(\beta\in[0,\infty]\), \(c\in\mathbb R\)) | `PaperProofs.FifoServiceShift.fullFeedbackPerPacket_shift` | MATCH |
| Remark 1 (arbitrary code sizes / maximal error / general laws) | Labelled "not separately formally verified" in the paper. Its core, the per-code equivalence for every `n M time ε`, is the private Lean lemma `hasCode_shift` (with per-message `error_lintegral_shift`), kernel-checked inside Theorem 1's proof; the remaining step is pure bookkeeping on code sequences. | Labelled remark (allowed by §1.6) |
| Feedback formula \(C_F=\lambda F(S,1/\lambda-1/\mu)\) | AV96 Thm 8 and eq. (3.4) (pp. 13-14 of the version of record: sup over all \(X\ge0\) independent of \(S\)); ST v2 Prop. 2 (all nonnegative \(W\) independent of \(S\), \(0<\lambda<\mu\)) | CITED (audited) |
| Exponential capacities \(\lambda\log(\mu/\lambda)\) | AV96 Thms 4 and 6 (statement of the formula on p. 12); feedback value via Thm 3(a),(b) with \(b=1/\mu\), \(a=1/\lambda-1/\mu\), and Thm 8 | CITED (audited) |
| Example 1 (shifted exponential, no feedback gain at every \(0<\lambda_c<1/(c+1/\mu)\)) | Composite of Theorems 1-2 (MATCH), Remark 1, and the cited rows; the paper's formal-verification paragraph states that it is not separately formalized. Independently, the frozen solution proves in Lean the floor-\(M\) lower bound \(C_0(\mathrm{Exp}(1),1/2)\ge(\log 2)/2\). | Composite MATCH + CITED |

Definitions unfolded. `ServiceDensity` (nonneg, zero on \((-\infty,0]\), integrable, integral one, integrable \(-f\log f\) on \(\{f>0\}\), mean field with `mean_pos` and `∫ x f = mean`) = the paper's admissible density; continuity is NOT a field despite the docstring. `queueNoFeedbackCapacity` (Real `sSup`, `∃ N ∀ n ≥ N`, \(M=\max(1,\lfloor e^{(n/\lambda)R}\rfloor)\), summed expected last departure \(\le M n/\lambda\), average error) = the paper's \(C_0\); the paper now states the Real `sSup` convention (empty or unbounded set gives zero). `waitingInformation` = `klDiv` of the law of \((W,W+S)\) against `W.prod` (marginal of \(W+S\)); `AdmissibleWaitingLaw` = probability, a.e. nonnegative, `lintegral ofReal ≤ β` = the paper's \(F\). No mismatch found.

### Faithfulness: published model vs the counterexample

- AV96 (version of record, author-hosted scan, read pp. 4-14): Sec. II-A assumes only iid service times; Thm 2 is "for any ·/G/1 queue with service time S". Def. 3 uses arbitrary \(M\) with \(\lambda\log M/n>R-\gamma\). p. 8: "at present, we do not know whether there exists any other service distribution for which both of those conditions are satisfied". p. 14: feedback-no-gain "will not hold for any other service distribution unless the bound in Theorem 2 holds with equality, which at this point seems unlikely."
- ST arXiv:2309.14145v2 (HTML): abstract states the hypothesis "full feedback always increases the capacity of first-in-first-out queues, except when the service time distribution is memoryless"; Sec. II takes \(S\) nonnegative with law \(P_S\) and mean \(1/\mu\), no density or continuity assumption; continuity appears only in the hypotheses of its bounded-support Thm 2; Sec. V leaves unbounded support open.
- Verdict: the published question admits \(1+\mathrm{Exp}(1)\) (it is even an admissible density). The counterexample is not a modeling artifact of the catalog's `ServiceDensity`; it settles the hypothesis as published. The catalog docstring's "continuous density" reading is a strictly narrower question that the shift does not reach (density jumps at \(c\)); the paper's Sec. V states this. The frozen feedback functional optimizes over densities only (smaller than published), which is why the paper uses its own Lean \(F\) over all Borel waiting laws (the exponential optimizer has an atom at 0).
- Consistency with Aptel–Tchamkerten (arXiv:1710.06190v1): their Thm 8 strict-gain condition is invariant under the shift, so it fails for the shifted exponential as for the exponential; their Thm 9 no-gain condition (output entropy rate \(\ge h(\mathrm{Exp}(\lambda))\) under Poisson input) cannot hold for \(S+c\) because interdeparture times are \(\ge c\), so the example is not covered by their no-gain criterion either. No contradiction with any published theorem.

### Mathematics

Checked line by line: forward identity \(d^{(c)}_i=d_i+ic\) (holds for arbitrary real arrivals); inverse via \(a_i=\max\{0,b_1,\dots,b_i\}\) with \(b_j\le e_j\le e_{i-1}\), \(e_{i-1}\ge0\); per-message error preserved under the translation coupling; deadline shift exactly \(nc\); per-packet message targets coincide. Theorem 2 via the measurable bijection \((w,y)\mapsto(w,y+c)\) and data processing both ways, including infinite divergence. Budget invariance \(1/\lambda_c-\mathbb E(S+c)=1/\lambda-\mathbb E S\); every subcritical \(\lambda_c\) arises. Numerical example \(\mu=c=1,\lambda=1/2\Rightarrow\lambda_c=1/3\), rate \((\log2)/3\): correct. No gaps.

### Edits made in this pass

1. Theorem 1 quantifier fixed ("for all \(x\) and \(c\ge0\)" read as quantifying \(c\)); "probability density" and nonnegative service stated; sup convention made to match Lean.
2. Introduction rewritten to quote the actual 1996 statements (pp. 8 and 14, Thms 2 and 8) and the hypothesis as stated by ST v2; contributions and organization added.
3. Feedback formula citation sharpened to AV96 Thm 8, eq. (3.4) and ST Prop. 2; exponential values to Thms 3(a),(b), 4, 6, 8.
4. The arbitrary-code-size transfer moved into Remark 1, explicitly labelled "not separately formally verified".
5. Shifted-exponential conclusion made an Example covering every subcritical \(\lambda_c\); vague phrase "addresses the continuous-time model with general absolutely continuous service laws" removed.
6. New Sec. V (Discussion): published-model scope, shift-closure of the no-gain class, and the open continuous everywhere-positive density question.
7. Abstract (232 words, one paragraph, no displays/cites/refs) states the scope and the open question; footnote and acknowledgment aligned to the template; formal-verification paragraph lists exactly what is and is not formalized. README summary updated.

### Standards and build

`tectonic -X compile main.tex`: 0 errors, 0 undefined references/citations, 0 overfull/underfull boxes, no bookmark warnings (only the usual IEEEtran/newtxtext font-substitution messages). Leakage grep clean. All three `.bib` entries cited; metadata (volume, issue, pages, year) re-checked against Crossref for all three DOIs. The venue is named only as *AI (Agentic) Transactions on Information Theory*.

### Novelty and significance

Searches (Dec 2026) for shifted-exponential / deterministic-offset service in queue timing channels with feedback, plus reading AV96, AT20 (arXiv v1) and ST24 (arXiv v2), found no prior statement of the packet-index transfer or of a nonmemoryless no-gain service law. The observation is elementary (a half-page intertwining of Lindley recursions plus translation invariance of mutual information), but it settles in the negative a hypothesis that appears in the abstract of a 2024 *IEEE Trans. Inf. Theory* paper, shows that the Thm 2 bound of AV96 is tight beyond the exponential, and forces any corrected conjecture to be shift-invariant. Correspondence-length contribution of genuine interest to the timing-channel literature; not a technical note.

### Verdict

`t-it-ready` (Correspondence), conditional on the coordinator's independent Lean replay listed in `next_steps`.
