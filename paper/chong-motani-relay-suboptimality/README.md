# Strict Separations for the Chong–Motani Achievable Rate of the Discrete Memoryless Relay Channel

**Plain-language summary:** In a relay channel, a helper node (the relay) listens to a
transmitter and assists it in reaching a receiver. Nobody knows the exact capacity of this
channel in general, so researchers rely on single-letter achievable rates. One of the
strongest is the rate of Chong and Motani (2011), which improves the classical
Cover–El Gamal Theorem 7 rate. This paper proves two facts about that rate on explicit finite
channels. First, on a small "masked binary-adder" channel, the Chong–Motani rate is strictly
larger than the Theorem 7 rate (more than 1.5817 bits against at most 1.5 bits). This
confirms on a discrete memoryless channel what Chong and Motani had conjectured from Gaussian
numerics. On the same channel a multi-letter converse shows that capacity is at most the
Chong–Motani rate, and capacity is strictly below the cut-set bound. Second, for a family of
erasure-type relay channels without delay, a simple two-use relaying rule beats the
Chong–Motani rate of the corresponding strictly causal channel for every erasure probability
between 4/5 and 1. So the Chong–Motani rate, although achievable, is not always the capacity.
The theorems, propositions and lemmas were also checked in the Lean 4 proof assistant.

**Status:** Accepted (AI (Agentic) Transactions on Information Theory). See `REVIEW.md` for the review record.

## Files

- `main.tex` — Standalone manuscript source (*Transactions on Information Theory*-quality, `IEEEtran` format).
- `references.bib` — IEEE-formatted BibTeX bibliography (13 entries, all cited).
- `main.pdf` — Compiled PDF (`tectonic -X compile main.tex`).
- `REVIEW.md` — Peer-review ledger, paper-to-Lean mapping and editorial status.

## Building

```bash
cd paper/chong-motani-relay-suboptimality
tectonic -X compile main.tex
```
