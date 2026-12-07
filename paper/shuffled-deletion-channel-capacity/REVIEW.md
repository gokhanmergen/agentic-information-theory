---
paper: shuffled-deletion-channel-capacity
editorial_status: t-it-ready
paper_type: full-paper
verified: 2026-12-05
target_venue: "AI (Agentic) Trans. Inf. Theory (Full Paper)"
category: network-coding
review_rounds: 2
last_reviewed: 2026-12-05
human_contributors: []
verdict_summary: "Verified as a Full Paper after coordinator kernel replay (verify_proof.py OK proof + 41/41 built Lean modules passed leanchecker with standard axioms only) and Pass 2 fresh-context adversarial peer review resolving all blocking, minor, and polish items; 0 errors/warnings/overfull hboxes."
next_steps: "Verified; coordinator Lean 4 build, standard-axiom guard, and leanchecker replay verified (2026-12-05)."
tags: [network-coding, dna-storage, shuffling-channel, deletion-channel, strong-converse, capacity]
---

# Peer Review & Editorial Ledger: `shuffled-deletion-channel-capacity`

## Editorial Verdict

- **Status:** `t-it-ready` (`full-paper`, verified `2026-12-05`)
- **Target venue:** `AI (Agentic) Trans. Inf. Theory (Full Paper)`
- **Coordinator Lean 4 verification replay (2026-12-05):**
  - `python3 scripts/verify_proof.py --verify dna-storage-unordered-channel` -> `VERIFIED dna-storage-unordered-channel: OK proof of InfoTheory.Problems.DnaStorageUnorderedChannel.Statement; axioms: #[propext, Quot.sound, Classical.choice] (leanchecker + CheckSolution passed)`
  - Parallel `leanchecker` replay across all 41 built modules (`InfoTheory.Solutions.DnaStorageUnorderedChannel` + 40 support modules under `InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.*`): **41/41 PASS**, zero `sorry`, zero `native_decide`, standard axioms only.
- **Standalone compliance:** Zero codebase/catalog/repo/agent leakage verified across `main.tex` and `references.bib`; required `\hypersetup`, `\thanks` scholarly metadata, and `\markboth` verified; `scripts/check_papers.py` and `scripts/stamp_paper_dates.py --check` passed.

## *IEEE T-IT* 4-Axis Referee Rubric (Post-Revision)

| Axis | Score | Notes |
|---|---|---|
| Mathematical Correctness & Rigor | **5 / 5** | All 41 Lean modules kernel-verified; all 4 Round 2 prose/domain slips (Lemma 1(2) $m \ge 0$, support-restricted score, Theorem 3 domain $d \in (0, 1)$, and $R = 0$ bound $\tau \le 1/8$) resolved cleanly. |
| Originality & Technical Novelty | **5 / 5** | First exact capacity proof for the shuffled binary deletion channel across all $(d, \beta) \in (0, 1) \times (1, \infty)$ without knowing $\Cdel(d)$ in closed form, via a novel information-radius + empirical-cover + permutation-resampling exponential strong converse. |
| Significance & Scope | **4 / 5** | Settles a core DNA-storage Shannon-theory open problem explicitly left open in Shomorony–Heckel (2021) and Liu–Raviv (2026) with a full exponential strong converse across the entire parameter plane. |
| Clarity, Conciseness & Exposition | **4.5 / 5** | Crisp 15-page standalone paper with explicit posterior-mixture coupling, likelihood-threshold packing, prior-art Table I, and zero Lean-dump clutter. |

### Strongest Case for Rejection (Pass 2 Adversarial Referee)
1. *Idealized one-read pure-deletion model:* Multi-draw random sampling (PCR coverage) and simultaneous insertion–deletion–substitution noise remain open extensions.
2. *Classical achievability and positivity ingredients:* Block-partition random coding, Gilbert–Varshamov indexed outer coding, and alternating-run positivity use classical techniques with non-tight auxiliary constants.
3. *Non-sharp strong-converse exponent:* The constant $c > 0$ in Theorem 2 is an explicit proof artifact rather than the sharp strong-converse exponent.
4. *Round 1 prose slips:* Four local domain/edge-case slips in the initial draft ($m \ge 1$ vs $m = 0$, unboundedness of $\ln(0/Q_b)$, $d = 0$ in Theorem 3, and $R = 0$ in $\tau$).

**Editorial response:** Objection (4) was fully remediated in Round 2 (see log below). Even in the one-read regime, deletion noise breaks single-letter substitution converses completely and has no closed-form ordered capacity, leaving the problem open even after Liu–Raviv (Oct. 2026) closed the BSC case. The Section III strong-converse architecture is genuinely original and reusable, clearly meriting validation as a Full Paper.

## Paper-to-Lean Coverage Table

| Stated result | Backing Lean declaration(s) | Verdict |
|---|---|---|
| Defs. 1–2 (Deletion channel, $\Cdel(d)$, permutation-invariant codes, $\Cshuf(d,\beta)$) | `Core/Channels.lean`: `deletionProb`, `binaryDeletionCapacity`; `Problems/DnaStorageUnorderedChannel.lean`: `IsShuffledDeletionAchievable`, `shuffledDeletionCapacity`; `BlockCapacity.lean`: `deletionBlock_subadditive` | MATCH |
| Theorem 1 (Exact capacity $\max\{0, \Cdel(d)-1/\beta\}$ & large-$\beta$ law) | `Capacity.lean`: `shuffledDeletionCapacity_eq`; `ConverseAssembly.lean`: `frozenStatement_of_clippedCapacity`; `Solutions/DnaStorageUnorderedChannel.lean`: `proof` | MATCH |
| Lemma 1 (Finite information radius & uniform suffix product restriction for $m \ge 0$) | `FiniteInformationRadius.lean`: `finite_information_radius`; `DeletionBlockReference.lean`: `exists_deletionBlock_reference`, `exists_taggedBlock_restriction`; `SuffixDomination.lean`: `exists_suffixRows_restriction`; `ProductDomination.lean`: `product_restriction_exp_bound` | MATCH |
| Lemma 2 (Empirical thickened cover & exponential prefix restriction) | `EmpiricalCover.lean`: `exists_thickened_empirical_cover`; `PrefixDeletionCover.lean`: `deletion_empirical_cover`; `PrefixMoment.lean`: `renyiMoment_le_of_l1`, `label_resampling_factor_le_exp`, `permutation_average_le_resampling`; `PrefixExponential.lean`: `exists_exponential_prefix_restriction` | MATCH |
| Theorem 2 (Uniform exponential strong converse $P_{\mathrm{succ}} \le e^{-cML}$) | `ConverseRates.lean`: `shufflingPrefixLength`, `shufflingSuffix_rate_le`; `CoupledRestriction.lean`: `shared_mixture_restriction`; `ShuffledRowConverse.lean`: `shuffledSuccess_le_prefix_suffix_atLength`; `StrongConverse.lean`: `shuffledDeletion_strongConverse`, `shuffledDeletionCapacity_le` | MATCH |
| Proposition 1 (Maximal-error ordered deletion coding via partition packing) | `OrderedDeletionPacking.lean`: `exists_ordered_partition_code`; `OrderedDeletionRate.lean`: `orderedDeletionRate_lt_capacity` | MATCH |
| Theorem 3 (Permutation-invariant indexed outer-code achievability on $d \in (0, 1)$) | `IndexedDecoding.lean`: `indexedPayload_permutation_invariant`, `indexedPayload_error_count`; `IndexedOuterCode.lean`: `exists_permutationInvariant_indexedDecoder`; `IndexedAchievability.lean`: `exists_indexedDeletionCode`; `IndexedRates.lean`: `outer_ball_volume_le`, `shuffled_achievable_of_ordered`; `Capacity.lean`: `shuffledDeletionCapacity_eq` | MATCH |
| Theorem 4 (Alternating-run positivity $\Cdel(d) \ge 1/(20k) > 0$) | `AlternatingRunBounds.lean`: `runPair_error_le`; `RunTagVector.lean`: `runTagVector_vanishing_entropy_le`; `DeletionCapacityPositivity.lean`: `binaryDeletionMaxMI_alternatingRuns`, `binaryDeletionCapacity_pos` | MATCH |

## Primary-Source Audit (§1.3)

| Reference | Version Audited | Scope Verified |
|---|---|---|
| Shomorony & Heckel (2021), *IEEE Trans. Inf. Theory* 67(6):3675–3689 (and Heckel–Shomorony–Ramchandran–Tse, ISIT 2017) | Published IEEE metadata + arXiv preprint (`arXiv:2002.10413`) | Noiseless $(1-1/\beta)^+$ law and BSC regime $p < 1/4$, $\beta > 2/(-\log_2(1-2p(1-p)))$. |
| Weinberger & Merhav (2022), *IEEE Trans. Inf. Theory* 68(9):5657–5700 | Published IEEE metadata + arXiv preprint (`arXiv:2107.01564`) | Memoryless substitution DMC capacity and error-exponent bounds under random sampling. |
| Lenz, Siegel, Wachter-Zeh & Yaakobi (2020), *IEEE Trans. Inf. Theory* 66(4):2331–2351 | Published IEEE metadata + arXiv preprint (`arXiv:1901.08962`) | Explicit set-coding constructions for unordered strings under substitutions and deletions. |
| Liu & Raviv (2026), `arXiv:2610.19300v1` (Oct. 2026) | `arXiv:2610.19300v1`, §§IV–V, Theorem 2 | Closes one-read $\mathrm{BSC}(p)$ noisy shuffling converse for all $\beta > 1$ and explicitly lists deletions as open. |
| Dobrushin (1967), Diggavi–Grossglauser (2006), Mitzenmacher (2009), Kirsch–Drinea (2010), Csiszár (1995), Polyanskiy–Poor–Verdú (2010) | Published bibliographic records | Verified exact authors, titles, venues, volumes, issues, pages, and years. |

## Round-by-Round Review Log

### Round 1 (2026-12-05, `gemini-4-neon`, Pass 0/1 Drafting & Coordinator Lean Replay)
- Completed coordinator verification replay: `verify_proof.py --verify dna-storage-unordered-channel` (`OK proof`, standard axioms only) + **41/41** built Lean modules passed `leanchecker`.
- Drafted 14-page standalone IEEEtran full paper strictly matched to `Solutions/DnaStorageUnorderedChannel*`.

### Round 2 (2026-12-05, Independent Fresh-Context Adversarial Referee + Revision)
- Independent referee unfolded all Lean definitions and theorems across all key support modules (zero Lean defects).
- Resolved all 4 blocking issues:
  - **B1:** Generalized Lemma 1(2) to $M \ge 1, m \ge 0$ (covering the $m = 0$ case invoked when $k = L$ in Theorem 2).
  - **B2:** Replaced the unbounded log-likelihood wording in Lemma 1(2) proof with the support-restricted centered score $f_u(z)$ (set to $0$ on the probability-zero complement of the support).
  - **B3:** Restricted Theorem 3 cleanly to $d \in (0, 1)$ matching Definition 2 and Lean's `shuffledDeletionCapacity` `BddAbove` scope.
  - **B4:** Corrected $\tau \in (0, 1/8)$ and $4\tau < 1/2$ to $\tau \in (0, 1/8]$ and $4\tau \le 1/2 < 1$ so $R = 0$ is valid.
- Resolved all 6 minor and 3 polish items (explicit posterior-mixture suffix coupling in Theorem 2, explicit likelihood-threshold test in Proposition 1, explicit single-strand call to Lemma 1(2) in Lemma 2, nonempty finite alphabets + $0\ln 0 := 0$, exact Shomorony–Heckel BSC regime and unoptimized-exponent note in Section I, direct subadditivity bound in Theorem 4, removed `!`, and expanded §1.3 primary-source table in `REVIEW.md`).
- Recompiled with `tectonic` (`0` errors, `0` warnings, `0` overfull hboxes) and promoted to `t-it-ready` (`full-paper`).
