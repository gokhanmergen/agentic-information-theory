---
paper: fifo-feedback-heavy-traffic-slope
editorial_status: t-it-ready
verified: 2026-12-11
paper_type: note
human_contributors: []
target_venue: "Note Preprint"
category: channel-capacity
review_rounds: 2
last_reviewed: 2026-12-11
verdict_summary: "Fresh-context referee (Round 2): every numbered result (Lemmas 1-2, Theorems 1-2) is a Lean MATCH, rebuilt and kernel-replayed with leanchecker; proofs re-derived line by line; AV96 citations (Thms 2, 3, 7, 8; eqs. (2.7), (3.4)) checked against the journal scan. The bound kappa(f) >= mu(1+D(f||Exp(mu))) on the heavy-traffic feedback slope appears new and has a non-obvious averaging proof, but it bounds an explicit functional, is loose away from the exponential law, and says nothing about the no-feedback slope; Novelty and Significance are borderline 3/5. Verified as a Note (5/3/3/4) after minor referee wording fixes."
next_steps: "Verified as a Note. Coordinator: run the site build (python3 build.py), which neither the drafting nor the referee session ran. Optional for a later revision: formalize Remark 2 (exact loss) so that strictness of the bound becomes a theorem; relax the positivity and continuity hypotheses (the bound also holds for shifted exponential laws, where it reads r >= 1 + log r with r = mu'/mu); weaken the hypothesis of Theorem 1 to finiteness of the averaged divergence; seek the optimal coefficient of D."
tags: [timing-channel, queueing, feedback, heavy-traffic, capacity-per-unit-cost, relative-entropy, exponential-distribution]
---

# Peer Review & Editorial Ledger: `fifo-feedback-heavy-traffic-slope`

## Editorial Verdict

- **Status:** **Verified Note Preprint** (`t-it-ready`, `paper_type: note`) after the Round 2 fresh-context referee pass. The drafting-pass text below is kept for the record. The referee's scores, objections and fixes are in Round 2.
- **Referee scores (Round 2, binding):** Correctness `5/5`, Novelty `3/5`, Significance `3/5`, Exposition `4/5`.
- **Preprint category (proposed): Note Preprint.** The paper contributes one focused inequality and its strict, sharp-at-the-exponential corollary, on the feedback side of the Anantharam–Verdú problem. It neither resolves the conjecture nor develops reusable theory beyond a single averaging trick, so it is a Note by contribution depth.
- **Why a new Note rather than an extension of `fifo-service-shift`.** That verified Note proves a deterministic-shift invariance with a code-transfer argument and a shifted-exponential counterexample. This paper concerns the heavy-traffic derivative of the feedback capacity and uses a relative-entropy averaging argument. The results, techniques and Lean modules do not overlap; the only shared material is the cited model and feedback formula. Folding this into the verified paper would change a validated manuscript for unrelated content. The two papers are cross-linked through the same catalog problem in `build.py`.
- **4-Axis *IEEE T-IT* self-scores (drafting agent; the fresh referee must rescore):**
  - **Correctness & Rigor:** `5/5`, provisional. Every numbered result is a Lean MATCH (map below). Unverified content is confined to labelled remarks (operational form, exact-loss identity, heuristic input reading), Appendix A (marked not formally verified, and the result is a published theorem), and the floating-point Table II, which no proof uses.
  - **Originality & Technical Novelty:** `3/5`. The inequality κ(f) ≥ μ(1+D(f‖q_μ)) and its strict form appear to be new; see the search record below. The proof is short and elementary: identity, averaging over Exp(μ), pointwise Gibbs, and the uniform-survival identity. The per-unit-cost identification is classical.
  - **Significance & Scope:** `3/5`. It is the first quantitative statement that the exponential server is the *strict*, unique minimizer of the heavy-traffic feedback slope among continuous positive densities, with no tail assumptions. It covers cases where both endpoint mechanisms (f(0+) and the tail rate) fail to exceed μ. But it is feedback-only, it does not show a feedback gain, and the bound is loose away from the exponential law (Gamma(2,2): 1.116 versus κ = 2).
  - **Clarity, Conciseness & Exposition:** `4/5`. Roadmap before the proof, prior-art table, honest scope paragraph, and ten single-column pages. Integrability mechanics stay inside a single proof. No Lean-mirroring.
- **Standalone compliance:** No repository, catalog, Lean-path or agent references in `main.tex`/`references.bib`. One formal-verification paragraph states the exact verified scope.
- **Build check:** `python3 scripts/check_papers.py --compile fifo-feedback-heavy-traffic-slope` reports 0 errors and 0 warnings: no undefined references or citations, and no overfull boxes, including first-pass boxes. `python3 scripts/stamp_paper_dates.py --check` passes. All 10 PDF pages were inspected. The site build script could not be run in the drafting session, because a local privacy guard blocks executing it. The slug is registered in `PAPER_PROBLEMS`, and the coordinator should run the site build.

## Strongest Case for Rejection (Mandatory Adversarial Check)

1. **It is a functional inequality, not a capacity theorem.** Through Verdú's formula, the feedback heavy-traffic slope is the explicit functional κ(f) = sup_w D(f(·−w)‖f)/w. The paper proves an inequality about that functional for a density. The genuinely open, operational question is whether the *no-feedback* capacity has a smaller slope. The paper does not touch it.
2. **The proof is short.** Once one averages over W ∼ Exp(μ), the argument is Fubini, Gibbs and E log F̄(S) = −1. An expert might regard it as a routine exercise.
3. **The bound is not tight** for any nonexponential law we evaluated, and the optimal coefficient of D is unknown.
4. **Possible folklore.** Statements that the exponential law uniquely minimizes the feedback capacity exist in AV96 (Corollary after Thm. 8, via saddle-point uniqueness, for the maximum over λ). An expert could argue that strictness in heavy traffic is "morally known".

**Why the objection is not fatal at Note level.** (i) Strictness of the heavy-traffic slope does not follow from AV96. Thm. 3(c) gives Φ(m) ≥ log(1+μm), and even strict inequality at every m > 0 would not separate the derivatives at 0. Thm. 3(d)'s upper bound has an additive constant and carries no slope information. The AV96 Corollary concerns max_λ C_F, the opposite end of the load range, and is argued only in one sentence. (ii) The endpoint mechanisms κ ≥ f(0+) and κ ≥ the tail decay rate cannot give strictness in general. The paper gives an explicit continuous positive mixture with f(0+) = 0.8 < 1 and tail rate exactly 1, so a uniform argument is necessary. (iii) The constant is explicit, and the only assumptions are the natural ones for the question. A Full Paper would need the no-feedback heavy-traffic slope, or the optimal constant and the aging term formalized. The objection is therefore decisive against Full Paper and not against Note. The referee should weigh objection 2 seriously: if the referee judges Novelty ≤ 2, the correct disposition is `archive-or-delete`.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

Module: `lean/InfoTheory/PaperProofs/QueueFeedbackSlope.lean` (namespace `InfoTheory.PaperProofs.QueueFeedbackSlope`, Mathlib imports only, ends with a `run_cmd` guard over all nine exported theorems against `[propext, Classical.choice, Quot.sound]`). It was added in commit `66d30e6d`. The attempt author reported a successful `lake build` and a `lake env leanchecker` exit code of 0. The drafting agent did **not** re-run Lean (memory budget); it grep-checked that the file has no `sorry`, `admit` or `axiom`. The coordinator must re-run the checks.

Definitions unfolded: `IsServiceDensity f μ` has the fields `mu_pos`, `zero_of_nonpos`, `pos` and `cont` on `Ioi 0`, `integrable`, `integral_one` (over ℝ), `mean_integrable`, `mean_eq : ∫ x * f x = 1/μ` and `entropy_integrable`. These are exactly the four conditions of Section II. `survival f t = ∫_{Ioi t} f`. `shiftDivergence f w = ∫_{Ioi 0} f t * log (f t / f (t+w))`. `expDivergence f μ = ∫_{Ioi 0} f t * log (f t / expDensity μ t)`. `SlopeBound f K` is `∀ w > 0, IntegrableOn (f t * log (f t / f (t+w))) (Ioi 0) ∧ shiftDivergence f w ≤ K * w`. This is Definition 1 ("slope majorant"), because finiteness of D_w is equivalent to integrability, as the paper notes.

| Stated result in `main.tex` | Backing Lean declaration | Verdict |
|---|---|---|
| Lemma 1 (survival identity) | `IsServiceDensity.integral_mul_log_survival` | MATCH |
| Lemma 2 (Gibbs, nonstrict and strict) | `expDivergence_nonneg`, `expDivergence_pos` | MATCH |
| Theorem 1 (averaged shift divergence, with integrability) | `averaged_shift_divergence_ge` | MATCH |
| Theorem 2(a) | `slope_ge` | MATCH |
| Theorem 2(b) | `slope_gt` | MATCH |
| Theorem 2(c) | `shiftDivergence_expDensity` (D_w = μw), `expDivergence_expDensity` (D = 0), `slopeBound_expDensity` (μ is a slope majorant) | MATCH* |
| κ-form restatement after Theorem 2 | prose: κ, when finite, is itself a slope majorant | logical restatement, no new content |
| Eq. (4), Φ'(0+) = κ(f) | Verdú 1990 (cited) + Appendix A (self-contained, labelled not formally verified) | CITED |
| Eq. (1), feedback formula; Eq. (2), sandwich; concavity of Φ | AV96 Thm. 8 / eq. (3.4); Thm. 3(c),(d); eq. (2.7) | CITED |
| Remark 1 (operational form) | composite of Thm. 2 (MATCH) with eqs. (1), (5) (CITED) | labelled remark |
| Remark 2 (exact loss identity) | none | NONE (remark, labelled not formally verified) |
| Remark 3 (worst-case input reading) | none | NONE (remark, labelled heuristic) |
| Table II | `code/slope_examples.py` (floating point) | illustration only, not used in any proof |

\*Lean's `expDensity μ x = μ e^{-μx}` is defined on all of ℝ, and does not vanish for x ≤ 0. Every quantity in Theorem 2(c) integrates over `Ioi 0` and evaluates the density only at positive arguments (t > 0, t + w > 0 for w > 0). The Lean statements therefore coincide with those for the service density μe^{-μx}·1{x>0}. Lean also proves D_w = μw for every real w, which is stronger than the paper's statement for w > 0.

The Gamma(2,2) closed forms in Section IV, D_w = 2w − E log(1+w/S), κ = 2 and D = log 2 − γ, are elementary computations in the prose of the Discussion. They are not numbered results.

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected | URL or local file | Items checked |
|---|---|---|---|
| Anantharam–Verdú 1996 | Journal version of record (author-hosted scan, IEEE T-IT 42(1) pp. 4–18), pages rendered to images and read | https://people.eecs.berkeley.edu/~ananth/1996-1998/Sergio/BTQ96.pdf | p. 7: Thm. 2 proof, eqs. (2.5)–(2.9), concave monotone c(a) eq. (2.7). p. 8: Thm. 3(a)–(d) statements and proof of (a)–(c), including the X̄ mixture (P[X̄=0] = b/(a+b), exponential with mean a+b). p. 9: end of the proof of Thm. 3(d), Thm. 4, Thm. 5 eqs. (2.15)–(2.16). p. 12: Thm. 7 eq. (2.26). p. 13: Sec. III, eq. (3.1). p. 14: Defs. 4–5, Thm. 8 eqs. (3.2)–(3.4), and the Corollary on C_F ≥ e^{-1}/E[S] with equality iff exponential. |
| Verdú 1990, "On channel capacity per unit cost" | **Not accessible** (closed access; OpenAlex reports no OA copy; Princeton reprint URLs return 404). Content checked via the IEEE abstract and restatements: Sethuraman–Hajek, IEEE T-IT 51(9) 2005, author copy (https://hajek.ece.illinois.edu/Papers/SethuramanHajek05.pdf), Sec. II, states that Verdú's results "apply to memoryless channels with general alphabets and general cost functions" and that the divergence formula is "analogous to [1, Theorem 2]"; Bouette et al. arXiv:2608.01433v1, App. A, cites "[Ver90, Corollary of Theorem 2]". | — | The manuscript cites Verdú 1990 **without a theorem number** and derives the needed identity Φ'(0+) = κ(f) self-containedly in Appendix A. Non-blocking: confirm the theorem number against the journal text if it becomes accessible. |
| Verdú 1996, "The exponential distribution in information theory" | Abstract and bibliographic record only (Math-Net.Ru record ppi324; the full-text link returned "document unavailable") | https://www.mathnet.ru/eng/ppi324 | Cited only for "the saddle-point property" of mutual information for a random variable plus an exponential one, which the abstract states. No theorem numbers are cited. English translation pages 86–95 (Probl. Inf. Transm. 32(1)), per the record. |
| Sundaresan–Verdú 2000, "Robust decoding for timing channels" | Journal version (author reprint) | https://ece.iisc.ac.in/~rajeshs/reprints/200003TIT_SunVer.pdf | Abstract and Sec. I: the exponential-server ML decoder achieves the exponential-server capacity on any stationary ergodic server; the same holds with feedback. DOI 10.1109/18.825800 checked via Crossref. |
| Sundaresan–Verdú 2006, "Capacity of queues via point-process channels" | Journal version (author reprint) | https://ece.iisc.ac.in/~rajeshs/reprints/200606TIT_SunVer.pdf | Abstract and Sec. I: exponential-server and point-process results only, with nothing on general-server heavy-traffic slopes. Not cited. |
| Bouette–Pearson–Con–Ribeiro 2026 | arXiv:2608.01433v1 | https://arxiv.org/abs/2608.01433 | Sec. 1 (no zero-cost symbol, so Verdú's formula does not apply), Thm. 1.6 (Cap(N) ≥ Cap(Geom_μ) for every noise of mean μ), Lemma 2.1, App. A. |
| Aptel–Tchamkerten 2020; Sahasranand–Tchamkerten 2024 | As audited in the verified `fifo-service-shift` ledger (author arXiv versions 1710.06190 and 2309.14145v2) | — | Cited only for the status of the feedback-gain question, with no theorem numbers. |

**Novelty search (2026-12-11).** Web searches: "timing channel queue feedback capacity heavy traffic slope capacity per unit cost exponential server relative entropy lower bound"; "additive noise nonnegative input mean constraint low SNR slope exponential noise worst case capacity per unit cost divergence shift". Also checked: AV96 in full for slope statements, SV00/SV06 abstracts and introductions, Bouette et al., and the additive-exponential-noise channel literature surfaced by the searches (Martinez, arXiv:1111.6414 and related). None states a lower bound on sup_w D(f(·−w)‖f)/w beyond μ, or any heavy-traffic slope comparison with a relative-entropy margin.

## Round-by-Round Review Log

### Round 1 (2026-12-11, drafting agent, Claude Opus 5.5)

- **Mathematical correctness.** All of the following were re-derived by hand: identity (5) (using log q_μ(t+w) = log q_μ(t) − μw), the Tonelli bound |φ_w| ≤ φ_w + 2f(·+w), the w-first Gibbs step with c = e^{μt}F̄(t) and q_μ(w)r(w)/c = f(t+w)/F̄(t), the normalization ∫_0^∞ f(t+w)dw = F̄(t), and Lemma 1's FTC argument (H(0+) = −1, H(∞) = 0). Also checked the heavy-traffic normalization C_F(λ)/(μ−λ) = Φ(m)/(μm) with m = (μ−λ)/(λμ). Appendix A checks: the upper bound uses the golden formula only when E D(K_W‖K_0) < ∞, and the lower bound uses lower semicontinuity under TV convergence, so it also covers D_w = ∞. Remark 3's contraction reading was checked against AV96 Thm. 3(d): I(X̄;X̄+S) = log(1+μm) + D − D(X̄+S‖X̄+N̄).
- **Scope corrections made while drafting.**
  - The attempt file cites Verdú 1990 "Thm. 3". This could not be verified, so the paper cites no theorem number.
  - "The bound is attained only by the exponential law" was weakened. Lemma 2 gives only K > μ for nonexponential laws. Strictness of the bound μ(1+D) itself needs Remark 2's positive aging term, so it is stated in prose as conditional on that unverified remark.
  - The abstract was trimmed to 244 words.
- **Numerics.** `code/slope_examples.py` produced Table II (runtime about 12 s). The E_W D_W column reproduces the attempt's residual-decomposition column (1.2275/1.2273, 1.0140/1.0141, 1.6697/1.6698), which corroborates Remark 2 numerically. The grid κ for Gamma(2,2) is 1.9270 at w = 60, below the exact supremum 2. The paper prints the exact value and labels the others "(grid)".
- **Standalone check.** No forbidden strings in `main.tex` or `references.bib`. All seven bib entries are cited.
- **Issues for the fresh referee to scrutinize.**
  1. Is the κ-form restatement after Theorem 2, given in prose and not as a numbered result, acceptable under §1.6?
  2. Is citing Verdú 1990 without inspecting the journal text acceptable? Appendix A makes the paper independent of the exact statement.
  3. Novelty ≥ 3: is the averaging argument folklore in the additive-exponential-noise literature?
  4. Remark 1 states the main operational consequence. It is a composite of a MATCH theorem with cited results, in the same way as Example 1 in `fifo-service-shift`.

### Round 2 (2026-12-11, fresh-context adversarial referee, Claude Opus 5.5)

The referee had no prior involvement with the manuscript, the attempt or the Lean module.

**Lean re-check.** `lake build InfoTheory.PaperProofs.QueueFeedbackSlope` succeeded (5799 jobs, exit 0; the module was replayed from the cached build, and its `run_cmd` axiom guard over all nine exported theorems is part of that build). `lake env leanchecker InfoTheory.PaperProofs.QueueFeedbackSlope` exited 0. The referee read the Lean statements themselves, not their docstrings.
- `IsServiceDensity f μ` encodes exactly conditions 1–4 of Section II: `f = 0` on `x ≤ 0`, `f` positive and continuous on `Ioi 0`, integrable with `∫ f = 1` over ℝ, `x f(x)` integrable with integral `1/μ`, `f log f` integrable, and `μ > 0`. Nothing is vacuous: the exponential density restricted to `(0,∞)` satisfies every field.
- `SlopeBound f K` requires integrability on `Ioi 0` of `f t log(f t / f(t+w))` and `shiftDivergence f w ≤ K w` for every `w > 0`. Integrability is imposed explicitly, so the Bochner convention (non-integrable gives 0) cannot make the hypothesis vacuous. This is Definition 1.
- `averaged_shift_divergence_ge` gives integrability of `w ↦ q_μ(w) D_w` and `1 + D(f‖q_μ) ≤ ∫ q_μ D_w`, which is Theorem 1. `slope_ge` and `slope_gt` give Theorem 2(a),(b), with `hne : ∃ x > 0, f x ≠ μ e^{-μx}`. `integral_mul_log_survival` gives Lemma 1, including integrability. `expDivergence_nonneg` and `expDivergence_pos` give Lemma 2. The three exponential-case lemmas give Theorem 2(c). The logarithms of ratios are only evaluated where both densities are positive, so `Real.log 0 = 0` never enters.
- Verdict: all MATCH; the map in the Round 1 ledger is accurate.

**Proof audit (line by line).** Re-derived identity (5); the Tonelli bound (|φ_w| ≤ φ_w + 2f(·+w), so ∫|φ_w| ≤ Kw + 2); the w-first Gibbs bound with c = e^{μt}F̄(t) (q_μ(w) r(w)/c = f(t+w)/F̄(t), and ∫ over w gives f(t) log c); Lemma 1 (H = F̄ log F̄ − F̄, H(0+) = −1, H(∞) = 0); Lemma 2 (continuity of ψ gives an open set of positivity); Theorem 2. Appendix A: the upper bound uses the golden formula only when E D(K_W‖K_0) < ∞, and the lower bound uses I ≥ ε D(K_w‖P_ε) and joint lower semicontinuity, which also covers D_w = ∞. Normalization C_F(λ)/(μ−λ) = Φ(m)/(μm) checked. Gamma(2,2) closed forms checked (D_w = 2w − E log(1+w/S); κ = 2, not attained; D = log 2 − γ). Remark 3's description of the exponential-optimal input checked by Laplace transforms. No mathematical error found in any numbered result.

**Primary sources re-read (this round).** Anantharam–Verdú, IEEE T-IT 42(1), 1996, journal scan from the author-hosted copy (people.eecs.berkeley.edu/~ananth/1996-1998/Sergio/BTQ96.pdf), journal pp. 7, 8, 12, 14 rendered and read. Confirmed: eq. (2.7) defines the concave monotone c(a) = sup_{E X ≤ a} I(X; X+S); Thm. 2's bound uses it; Thm. 3(a)–(d) as cited (3(d) is an identity, from which the upper bound in (2) follows by dropping a nonnegative term, as the paper says); Thm. 7, eq. (2.26), C(λ) ≥ λ log(μ/λ); Thm. 8, eq. (3.4), C_F(λ) = λ sup_{E X ≤ 1/λ − 1/μ} I(X; X+S), plus the Corollary on max_λ C_F. All five DOIs in `references.bib` were checked against Crossref (title, authors, volume, issue, pages, year all agree). arXiv:2608.01433v1 (Bouette, Pearson, Con, Ribeiro; ITW 2026 extended version) confirmed on the arXiv abstract page. Verdú 1990 remains closed access to this referee as well; the paper cites it without a theorem number and proves the needed identity (4) in Appendix A, so this is not blocking.

**Novelty search (this round).** Web searches on: capacity per unit cost and queue timing channels with general service and heavy traffic; additive nonnegative-noise channels with a mean-constrained input at low cost; molecular timing channels (Farsad–Murin–Eckford–Goldsmith, arXiv:1602.07757, 1604.06409) and capacity per unit cost; "timing channel" with "heavy traffic". Results surfaced Aptel–Tchamkerten (arXiv:1710.06190), Sellke–Shroff–Wang on uniform and Gaussian servers, Tsai–Mehta on bounded service, Mukherjee–Ulukus on covert bits through queues, and the molecular-timing literature. None states a lower bound on sup_w D(S+w‖S)/w beyond the exponential value, or the averaged inequality E_{W∼Exp(μ)} D(S+W‖S) ≥ 1 + D(S‖Exp(μ)). The referee also tested whether the main inequality is an immediate corollary of AV96 Thm. 3(d) with W ∼ Exp(μ) as input. That route reduces to exactly the paper's key step, E log(f/q_μ)(S+W) ≤ 0, so it gives no shortcut. The referee judges the result new, but the search was web-based and not exhaustive.

**Sanity check outside the class.** For a shifted exponential law (f = 0 on (0,d), rate μ' > μ beyond d), D_w = μ'w, so κ = μ' and D(f‖q_μ) = log(μ'/μ). The bound reads μ'/μ ≥ 1 + log(μ'/μ), which holds and is strict. This suggests that the positivity hypothesis is a convenience, not essential (optional extension; not in the paper).

**Numerics.** `code/slope_examples.py` was re-run (about 18 s); it reproduces every entry of Table II.

**Fixes made by the referee in `main.tex` (minor; no change to any numbered statement or proof).**
1. *Abstract.* "the feedback capacity vanishes linearly in the gap … with a slope given by a capacity per unit cost" was false for members of the class with κ(f) = ∞. An example is Gamma(1/2) service, where f(0+) = ∞ and D_w ≍ √w. The abstract now says that the ratio to the gap converges to a capacity per unit cost, possibly infinite.
2. *Introduction, open problem.* "It is open for general service laws with unbounded support" overstated the open case. Shifted exponential laws are nonexponential with unbounded support, and they have no feedback gain (deterministic-shift invariance of both capacities). The sentence now restricts the open question to continuous, everywhere positive densities, which is the class of the paper.
3. *Discussion.* "the heavy-traffic slope of the capacity without feedback is unknown for every nonexponential service law with unbounded support" was false for the same reason. It now says that no such slope is known for a nonexponential law with a continuous, everywhere positive density.
4. *Main contributions, item 1.* The hypothesis κ(f) < ∞ was missing, though Theorem 1 and its Lean backing require it. It has been added.
5. *Scope paragraph.* A garbled sentence ("how far above … must fall short") was replaced by the precise threshold statement: a no-feedback heavy-traffic slope below 1 + D(f‖q_μ) implies a feedback gain near μ. This is the argument already given in Section IV.
6. *Mixture example.* "Theorem 2 gives κ ≥ 1.027 (floating point)" presented an uncertified number as a theorem output. It now gives κ > 1 by Theorem 2(b), and the floating-point value of μ(1+D) separately.

**Scores.**
- **Correctness 5/5.** All numbered results are Lean MATCH, rebuilt and kernel-replayed. Unverified content is confined to labelled remarks, Appendix A (labelled; a cited classical result) and a floating-point table used in no proof. The abstract overstatement (fix 1) and the two factual overstatements about the open problem (fixes 2–3) concerned prose, not theorems, and have been corrected.
- **Novelty 3/5.** The inequality, and the averaging argument (an Exp(μ)-averaged shift divergence, pointwise Gibbs at each age, and uniformity of F̄(S)), are new as far as the referee could find. But the argument is one page, and the per-unit-cost reduction is classical.
- **Significance 3/5 (borderline).** The result is the first strict, tail-free, quantitative statement that the exponential server uniquely minimizes the heavy-traffic feedback slope. It complements AV96's max-over-λ corollary at the other end of the load range, and it supplies a universal threshold for the feedback-gain question. Against it: κ(f) is an explicit, numerically computable functional, so the bound matters only as a universal comparison; it is loose (Gamma(2,2): 1.116 versus 2); and it says nothing about the no-feedback capacity, where the open problem lives.
- **Exposition 4/5.** Clear barrier, ingredient and roadmap; a quantitative prior-art table; honest scope; Lean mechanics stay out of the text. Slightly long for its content (Remarks 2–3 and Table II could be tighter).

**Strongest Case for Rejection (referee).** Through Verdú's classical formula, the heavy-traffic feedback slope is the explicit functional κ(f) = sup_w D(S+w‖S)/(μw). The paper proves a one-page lower bound on that functional which is far from tight away from the exponential law. Its only qualitative consequence is strictness κ > μ, and it says nothing about the capacity without feedback, which is where the open problem lies. A T-IT referee could call this a neat exercise rather than an advance. *Why it does not reach archive:* strictness does not follow from AV96. Thm. 3(c) gives Φ(m) ≥ log(1+μm), and strict inequality at each m would not separate the derivatives at 0. The endpoint mechanisms (f(0+) and the tail rate) provably fail for the paper's mixture example. The bound holds without tail or shape assumptions, and the averaged identity behind it (Remark 2) has independent structural content. That is enough for a focused Note, not for a Full Paper.

**Disposition.** Verified Note Preprint (`t-it-ready`, `paper_type: note`). There are no remaining blocking items for the paper. The coordinator site build is listed in `next_steps`.

## Known Limitations / Fatal Weaknesses (if any)

- Feedback side only; no statement about the capacity without feedback.
- The bound is not tight for any nonexponential law evaluated, and the optimal constant is unknown.
- Remark 2 (exact loss) and the operational Remark 1 are not formalized.

## Concrete Next Steps

1. Done (Round 2): fresh-context adversarial referee pass, which verified the paper as a Note.
2. Done (Round 2): re-verification of `InfoTheory.PaperProofs.QueueFeedbackSlope` (`lake build`, `lake env leanchecker`, axiom guard).
3. Coordinator: rebuild the site with `python3 build.py`.
4. Optional strengthening for a later revision: formalize Remark 2, which the attempt author estimates at about 150 Lean lines, to make strictness of the bound a theorem.
