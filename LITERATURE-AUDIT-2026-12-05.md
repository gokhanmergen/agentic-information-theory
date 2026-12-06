# Primary-source literature and scope audit

December 5, 2026 · sol-lit-audit

The audit covers the seven initially external-solved entries, every entry initially marked solved here or claimed resolved, and the named Agent Board items. There are 50 distinct catalog entries in the tables below.

For this review, `solved-externally` records entries settled in external literature or carrying corroborated external Lean formalizations (after the initial Dec 5 pass, commit `66d832bf` restored six external-resolution entries to `solved-externally` and cleared `claimed-resolved` on eight entries pending local formalization, and four entries subsequently landed verified local Lean `Solutions/` proofs; the tables below reflect current catalog frontmatter). A checked local theorem can still settle a frozen proposition when the corresponding broad research question stays open. Published prior art is credited even where a distinct local Lean proof exists.

The important access gaps are Padakandla–Pradhan’s 2018 journal UM constraints, Jog–Anantharam’s 2014 journal rendering of the preprint conjecture, the full Braess–Sauer journal text, the full Cambridge chapter text where cited via the author version, and the independent replay of the external Courtade–Kumar and SIC developments. The problem notes identify the evidence used in those cases.

## Checks

- `python3 scripts/verify_proof.py --check-lock`
- `python3 scripts/verify_proof.py --check-catalog`
- `python3 build.py`
- `git diff --check`
- Kernel replay of `InfoTheory.PaperProofs.MrsGerberCyclicGroups` and `InfoTheory.PaperProofs.Dms3PublishedRegion` against the identical Lean sources in the existing build checkout

## Batch 1 · External resolutions

| Problem | Catalog status | Formal status | Scope or attribution update |
|---|---|---|---|
| [`awgn-feedback-error-exponent`](problems/awgn-feedback-error-exponent.md) | solved-externally | statement-true | Pinsker’s peak-energy, average-error, positive-rate scope. Ceiling and all-history bridges. Zero rate and noisy feedback distinguished. [Audit](attempts/awgn-feedback-error-exponent/2026-12-05-sol-lit-audit.md) |
| [`binary-symmetric-z-interference-channel`](problems/binary-symmetric-z-interference-channel.md) | solved-externally | — → statement-true | Published weak and strong region evaluations match the frozen open interval and noise-ordering boundary. [Audit](attempts/binary-symmetric-z-interference-channel/2026-12-05-sol-lit-audit.md) |
| [`courtade-kumar`](problems/courtade-kumar.md) | solved-externally | — | Full external preprint claims and checked target bridge; external Lean proof exists, local replay pending. [Audit](attempts/courtade-kumar/2026-12-05-sol-lit-audit.md) |
| [`gaussian-optimality-mutual-information`](problems/gaussian-optimality-mutual-information.md) | solved-externally | statement-true | Gaussian attainment transfers by centering and rescaling the author-version Corollary 16 objective. [Audit](attempts/gaussian-optimality-mutual-information/2026-12-05-sol-lit-audit.md) |
| [`mmse-dimension-single-crossing`](problems/mmse-dimension-single-crossing.md) | solved-externally → partially-solved | statement-true | Published matrix implication, local scalar Cantor disproof, and open general singular-law characterization. [Audit](attempts/mmse-dimension-single-crossing/2026-12-05-sol-lit-audit.md) |
| [`renyi-entropy-power-sharp`](problems/renyi-entropy-power-sharp.md) | solved-externally | statement-true | Published dimension-free inequality and matching large-dimension ball limit. Sharp fixed-dimension constant remains open in general. [Audit](attempts/renyi-entropy-power-sharp/2026-12-05-sol-lit-audit.md) |
| [`sic-povm-zauner`](problems/sic-povm-zauner.md) | solved-externally | — | Full external all-dimensional existence claim and two external Lean formalizations; local replay pending. [Audit](attempts/sic-povm-zauner/2026-12-05-sol-lit-audit.md) |

## Batch 2 · Published question and frozen scope

| Problem | Catalog status | Formal status | Scope or attribution update |
|---|---|---|---|
| [`nonparametric-holder-kl-risk-log-gap`](problems/nonparametric-holder-kl-risk-log-gap.md) | solved → partially-solved | proved | Unit-Lipschitz frozen proof. Separate analytic histogram bound for every fixed Lipschitz radius. General Hölder question and Lean retarget distinguished. [Audit](attempts/nonparametric-holder-kl-risk-log-gap/2026-12-05-sol-lit-audit.md) |
| [`mrs-gerber-general`](problems/mrs-gerber-general.md) | solved | disproved | Frozen cyclic H≥ disproof and separate Lean H= disproof of arXiv v1 Conjecture 1. [Audit](attempts/mrs-gerber-general/2026-12-05-sol-lit-audit.md) |
| [`channel-simulation-permutation-invariant`](problems/channel-simulation-permutation-invariant.md) | solved | proved | Cuff plus Carathéodory yields strict-rate achievability. Exact mutual-information budget can fail. [Audit](attempts/channel-simulation-permutation-invariant/2026-12-05-sol-lit-audit.md) |
| [`variable-length-rd-infinite-dmax`](problems/variable-length-rd-infinite-dmax.md) | solved | proved | Li–El Gamal plus deterministic block time sharing proves expected-distortion achievability. Local pointwise control is stronger. [Audit](attempts/variable-length-rd-infinite-dmax/2026-12-05-sol-lit-audit.md) |
| [`undirected-network-coding-li-li`](problems/undirected-network-coding-li-li.md) | solved | disproved | Braverman–He provenance. The verified common-rate diagonal witness refutes the published all-rate-vectors statement. [Audit](attempts/undirected-network-coding-li-li/2026-12-05-sol-lit-audit.md) |
| [`trace-reconstruction-average-case`](problems/trace-reconstruction-average-case.md) | solved | disproved | Upstream hard pair and local uniform-input transfer. Exact sample complexity remains open. [Audit](attempts/trace-reconstruction-average-case/2026-12-05-sol-lit-audit.md) |
| [`trace-reconstruction-worst-case`](problems/trace-reconstruction-worst-case.md) | solved | disproved | Upstream stronger complete-reconstruction bound. Frozen pairwise success 2/3 corresponds to TV 1/3. [Audit](attempts/trace-reconstruction-worst-case/2026-12-05-sol-lit-audit.md) |
| [`zero-error-feedback-variable-length`](problems/zero-error-feedback-variable-length.md) | solved | proved | PPV’s VLF and termination regimes distinguished. No earlier general ordinary-VLF constant-overhead statement located. [Audit](attempts/zero-error-feedback-variable-length/2026-12-05-sol-lit-audit.md) |

## Batch 3 · Resolution claims

| Problem | Catalog status | Formal status | Scope or attribution update |
|---|---|---|---|
| [`broadcast-channel`](problems/broadcast-channel.md) | attempted | — | External full-auxiliary Marton counterexample for private messages (unverified preprint). [Audit](attempts/broadcast-channel/2026-12-05-sol-lit-audit.md) |
| [`cascade-rate-distortion-side-info`](problems/cascade-rate-distortion-side-info.md) | partially-solved | disproved | In-repo binary-erasure counterexample and exact erasure corner (subsequently Lean-verified in `Solutions/CascadeRateDistortionSideInfo.lean`). [Audit](attempts/cascade-rate-distortion-side-info/2026-12-05-sol-lit-audit.md) |
| [`cognitive-interference-channel`](problems/cognitive-interference-channel.md) | attempted | — | External classical broadcast witness, local singleton-noncognitive-input transfer to RTD. [Audit](attempts/cognitive-interference-channel/2026-12-05-sol-lit-audit.md) |
| [`deletion-channel-high-d-limit`](problems/deletion-channel-high-d-limit.md) | solved-externally | — | External quarter benchmark for the frozen limit inequality. Exact limit remains open. [Audit](attempts/deletion-channel-high-d-limit/2026-12-05-sol-lit-audit.md) |
| [`discrete-entropy-power-inequality`](problems/discrete-entropy-power-inequality.md) | attempted | — | External finite-support fixed-order claim plus local countable-support truncation. [Audit](attempts/discrete-entropy-power-inequality/2026-12-05-sol-lit-audit.md) |
| [`distributed-hypothesis-testing-exponent`](problems/distributed-hypothesis-testing-exponent.md) | attempted | — | External positive binary Stein theorem. No general larger-alphabet characterization. [Audit](attempts/distributed-hypothesis-testing-exponent/2026-12-05-sol-lit-audit.md) |
| [`dna-storage-unordered-channel`](problems/dna-storage-unordered-channel.md) | partially-solved | proved | In-repo one-read deletion theorem (subsequently Lean-verified in `Solutions/DnaStorageUnorderedChannel.lean`). External BSC shuffling result is distinct. [Audit](attempts/dna-storage-unordered-channel/2026-12-05-sol-lit-audit.md) |
| [`gaussian-relay-channel-capacity`](problems/gaussian-relay-channel-capacity.md) | partially-solved | disproved | In-repo strict unit-gain energy gap (subsequently Lean-verified in `Solutions/GaussianRelayChannelCapacity.lean`). Exact energy and general capacity remain open. [Audit](attempts/gaussian-relay-channel-capacity/2026-12-05-sol-lit-audit.md) |
| [`li-medard-conjecture`](problems/li-medard-conjecture.md) | attempted | — | External balanced conjecture claim conditional on a separate Hellinger manuscript. Endpoint by Parseval. [Audit](attempts/li-medard-conjecture/2026-12-05-sol-lit-audit.md) |
| [`mac-with-feedback`](problems/mac-with-feedback.md) | partially-solved | disproved | In-repo all-horizon non-stabilization witness (subsequently Lean-verified in `Solutions/MacWithFeedback.lean`). [Audit](attempts/mac-with-feedback/2026-12-05-sol-lit-audit.md) |
| [`marton-inner-bound-tightness`](problems/marton-inner-bound-tightness.md) | solved-externally | — | External private sum-rate gap transfers to the zero-common-rate face. [Audit](attempts/marton-inner-bound-tightness/2026-12-05-sol-lit-audit.md) |
| [`npt-bound-entanglement`](problems/npt-bound-entanglement.md) | solved-externally | — | External Werner all-copy witness. Conditional local indexing bridge. Exact threshold remains separate. [Audit](attempts/npt-bound-entanglement/2026-12-05-sol-lit-audit.md) |
| [`polar-code-scaling-exponent`](problems/polar-code-scaling-exponent.md) | partially-solved | claimed-resolved | In-repo fixed-kernel BSC claim. Finite likelihood identities checked locally. [Audit](attempts/polar-code-scaling-exponent/2026-12-05-sol-lit-audit.md) |
| [`quantum-broadcast-capacity`](problems/quantum-broadcast-capacity.md) | attempted | — | External diagonal embedding plus in-repo noncommuting extension claim. [Audit](attempts/quantum-broadcast-capacity/2026-12-05-sol-lit-audit.md) |
| [`quantum-entropy-power-sharp`](problems/quantum-entropy-power-sharp.md) | solved-externally | — | External finite-energy EPnI covers frozen finite-cutoff inputs. Operator and entropy bridge pending. [Audit](attempts/quantum-entropy-power-sharp/2026-12-05-sol-lit-audit.md) |
| [`quantum-reverse-shannon-non-catalytic`](problems/quantum-reverse-shannon-non-catalytic.md) | attempted | — | External all-qubit parallel cost claim. Conditional Choi bridge. [Audit](attempts/quantum-reverse-shannon-non-catalytic/2026-12-05-sol-lit-audit.md) |
| [`sbm-multi-community-threshold`](problems/sbm-multi-community-threshold.md) | attempted | — | External four-state Potts result and tree-to-graph transfer. General q≥5 thresholds remain open. [Audit](attempts/sbm-multi-community-threshold/2026-12-05-sol-lit-audit.md) |

## Batch 4 · Board attribution and source-form corrections

| Problem | Catalog status | Formal status | Scope or attribution update |
|---|---|---|---|
| [`minimax-kl-large-alphabet`](problems/minimax-kl-large-alphabet.md) | partially-solved | disproved | Two-offset extrapolation separated from the Braess–Sauer family and unrestricted limit. [Audit](attempts/minimax-kl-large-alphabet/2026-12-05-sol-lit-audit.md) |
| [`degraded-message-sets-bc-three-receivers`](problems/degraded-message-sets-bc-three-receivers.md) | partially-solved | disproved | Preprint (14) compared with published (18). Separate Lean witnesses cover both. [Audit](attempts/degraded-message-sets-bc-three-receivers/2026-12-05-sol-lit-audit.md) |
| [`broadcast-channel-three-receivers`](problems/broadcast-channel-three-receivers.md) | partially-solved | disproved | Certified v6 counterexample. Published UM comparison pending version-of-record access. [Audit](attempts/broadcast-channel-three-receivers/2026-12-05-sol-lit-audit.md) |
| [`wiretap-channel-compound-secrecy`](problems/wiretap-channel-compound-secrecy.md) | partially-solved | disproved | Published unconditioned prefix is a special case of the refuted conditioned expression. [Audit](attempts/wiretap-channel-compound-secrecy/2026-12-05-sol-lit-audit.md) |
| [`secret-key-capacity-public-discussion`](problems/secret-key-capacity-public-discussion.md) | partially-solved | disproved | Pauwels–Gisin–Renner and Ribeiro yield the qualitative gap. Local certificate quantifies it. [Audit](attempts/secret-key-capacity-public-discussion/2026-12-05-sol-lit-audit.md) |
| [`essential-average-mutual-information`](problems/essential-average-mutual-information.md) | partially-solved | disproved | Refuted formula is a catalog extrapolation. The estimate contributes to the original problem. [Audit](attempts/essential-average-mutual-information/2026-12-05-sol-lit-audit.md) |
| [`timing-channel-general-queue`](problems/timing-channel-general-queue.md) | attempted → partially-solved | — → disproved | Shifted exponential refutes the broad operational conjecture and the frozen density-only objective. Continuous-density subclass remains open. [Audit](attempts/timing-channel-general-queue/2026-12-05-sol-lit-audit.md) |
| [`entropy-region`](problems/entropy-region.md) | partially-solved | disproved | Upstream Yohsuke Takahashi and Left to Solve theorem, local model bridge. [Audit](attempts/entropy-region/2026-12-05-sol-lit-audit.md) |
| [`index-coding-linear-nonlinear-gap`](problems/index-coding-linear-nonlinear-gap.md) | solved | proved | FOCS 2011 attribution and all-field vector-linear unicast scope. [Audit](attempts/index-coding-linear-nonlinear-gap/2026-12-05-sol-lit-audit.md) |
| [`linear-network-coding-gap`](problems/linear-network-coding-gap.md) | solved | proved | FOCS 2011 attribution and directed-network exponent scope. [Audit](attempts/linear-network-coding-gap/2026-12-05-sol-lit-audit.md) |

## Additional solved entries and adjacent board flags

| Problem | Catalog status | Formal status | Scope or attribution update |
|---|---|---|---|
| [`bayes-predictive-kl-consistency`](problems/bayes-predictive-kl-consistency.md) | solved | disproved | Barron’s one-step expected KL matched by counterexample. Cesàro convergence distinguished. [Audit](attempts/bayes-predictive-kl-consistency/2026-12-05-sol-lit-audit.md) |
| [`finite-state-channel-capacity`](problems/finite-state-channel-capacity.md) | solved | disproved | Universal finite-order attainment refuted. Named instance capacities remain open. [Audit](attempts/finite-state-channel-capacity/2026-12-05-sol-lit-audit.md) |
| [`gaussian-multiple-descriptions-3`](problems/gaussian-multiple-descriptions-3.md) | solved | disproved | Exact TMD converse tightness refuted. General symmetric rate function remains open. [Audit](attempts/gaussian-multiple-descriptions-3/2026-12-05-sol-lit-audit.md) |
| [`graph-entropy-subadditivity`](problems/graph-entropy-subadditivity.md) | solved | disproved | Complementary graph entropy union inequality distinguished from graph products and equality classification. [Audit](attempts/graph-entropy-subadditivity/2026-12-05-sol-lit-audit.md) |
| [`quantum-squashed-entanglement-faithfulness`](problems/quantum-squashed-entanglement-faithfulness.md) | solved | proved | Verified inverse minimum dimension bound plus previously known antisymmetric obstruction. [Audit](attempts/quantum-squashed-entanglement-faithfulness/2026-12-05-sol-lit-audit.md) |
| [`two-way-channel-capacity`](problems/two-way-channel-capacity.md) | solved | disproved | Finite exact attainment refuted with the pipeline precedent credited. [Audit](attempts/two-way-channel-capacity/2026-12-05-sol-lit-audit.md) |
| [`perfect-hashing-four-capacity`](problems/perfect-hashing-four-capacity.md) | partially-solved | proved | `Solutions/` kernel theorem proves $R_4 \le 0.314$; `PaperProofs/PerfectHashingFourCapacity.lean` separately proves $R_4 < 0.309838$ and $R_4 > 0.05090812$ unconditionally and $R_4 \le 0.309011$ conditional on `MRRW1Bound4`. [Audit](attempts/perfect-hashing-four-capacity/2026-12-05-sol-lit-audit.md) |
| [`pir-coded-collusion-capacity`](problems/pir-coded-collusion-capacity.md) | partially-solved | proved | One-round fixed-download many-file theorem. Sun–Jafar credit for the finite 8/13 bound. [Audit](attempts/pir-coded-collusion-capacity/2026-12-05-sol-lit-audit.md) |
