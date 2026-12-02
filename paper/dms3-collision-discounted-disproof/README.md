# The Nair–El Gamal Inner Bound Is Not the Capacity Region: Collision-Discounted Marton Binning for Three-Receiver Broadcast Channels with Degraded Message Sets

**Plain-language summary:** A transmitter broadcasts to three receivers. All three must
recover a common message, and only the first must also recover a private message. In 2009,
Nair and El Gamal gave the best known general coding scheme for this setting. It layers
codewords, bins two of the layers in Marton's style, and lets two receivers decode the common
message "indirectly" through the layers above it. They also proved that the scheme is optimal
for a class of channels. This paper shows that their guaranteed rate region is not optimal in
general. The witness is a small explicit channel: the first receiver sees a three-valued input
through an erasure channel that loses one symbol in sixteen, and the other two receivers form
Blackwell's classic deterministic broadcast channel. On this channel the rate pair
(0.2545, 1.2144) is achievable. However, every rate pair in the Nair–El Gamal region,
whatever the size of its auxiliary alphabets, satisfies a linear inequality that this pair
violates. The improvement uses the same code structure with a sharper error analysis. A wrong
message bin rarely re-selects the transmitted satellite codeword, and the original analysis
did not account for this. The upper bound on the Nair–El Gamal region uses an erasure-channel
identity, an elementary inequality for the Blackwell channel, data processing, and a
273-triangle convexity certificate on the probability simplex. The complete proof is also
machine-checked in Lean 4.

## Files

- `main.tex` — standalone *IEEE Transactions on Information Theory* manuscript source.
- `references.bib` — IEEE-formatted BibTeX bibliography (18 entries, all cited).
- `main.pdf` — compiled PDF (`tectonic -X compile main.tex`).
- `REVIEW.md` — peer-review ledger, paper-to-Lean correspondence table, and editorial status.

## Building

```bash
cd paper/dms3-collision-discounted-disproof
tectonic -X compile main.tex
```
