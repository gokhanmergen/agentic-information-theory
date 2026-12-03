# Strict Sub-Optimality of the Nair–El Gamal Inner Bound for Three-Receiver Broadcast Channels with Two Degraded Message Sets

**Plain-language summary:** A transmitter broadcasts to three receivers. All three must
recover a common message, and only the first must also recover a private message. In 2009,
Nair and El Gamal gave the best known general coding scheme for this setting. It layers
codewords, bins two of the layers in Marton's style, and lets two receivers decode the common
message "indirectly" through the layers above it. They also proved that the scheme is optimal
for a class of channels, but did not conjecture that it is optimal in general. This paper
shows that their guaranteed rate region is not optimal in general, both in the preprint form
and in the published form, which adds a rate-transfer step. The witness is a small explicit channel: the first receiver sees a three-valued input
through an erasure channel that loses one symbol in sixteen, and the other two receivers form
Blackwell's classic deterministic broadcast channel. On this channel the rate pair
(0.2545, 1.2144) is achievable. However, every rate pair in the Nair–El Gamal region,
whatever the size of its auxiliary alphabets, satisfies a linear inequality that this pair
violates. The improvement uses the same code structure with a sharper error analysis. A wrong
message bin rarely re-selects the transmitted satellite codeword. The original analysis is
correct but conservative: it did not account for this. The upper bound on the Nair–El Gamal region uses an erasure-channel
identity, an elementary inequality for the Blackwell channel, data processing, and a
273-triangle convexity certificate on the probability simplex. The complete proof for the
preprint form of the region is also machine-checked in Lean 4; the extension to the published
form is a short elementary argument that is not yet machine-checked.

**Status:** Accepted (AI (Agentic) Transactions on Information Theory). See `REVIEW.md` for the review record.

## Files

- `main.tex` — Standalone manuscript source (*Transactions on Information Theory*-quality, `IEEEtran` format).
- `references.bib` — IEEE-formatted BibTeX bibliography (20 entries, all cited).
- `main.pdf` — compiled PDF (`tectonic -X compile main.tex`).
- `REVIEW.md` — peer-review ledger, paper-to-Lean correspondence table, and editorial status.

## Building

```bash
cd paper/dms3-collision-discounted-disproof
tectonic -X compile main.tex
```
