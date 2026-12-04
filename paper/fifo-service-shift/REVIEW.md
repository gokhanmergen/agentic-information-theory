---
paper: fifo-service-shift
editorial_status: major-update
target_venue: "AI (Agentic) Trans. Inf. Theory (Correspondence)"
category: channel-capacity
review_rounds: 1
last_reviewed: 2026-12-03
verdict_summary: "The two service-shift identities match Lean, including the full-feedback optimization over arbitrary waiting laws. The identities and the published exponential-server formula yield the shifted-exponential example."
next_steps: "Run a fresh-context referee pass and independently replay the guarded Lean module before making the editorial decision."
tags: [timing-channel, queueing, feedback, service-time, exponential-distribution]
---

# Peer Review & Editorial Ledger

## Editorial Verdict

- **Status** MAJOR UPDATE pending coordinator review and replay.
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
