# Square-Root Zero-Rate Behavior of the Undetected-Error Exponent of Discrete Memoryless Channels

**Plain-language summary:** A decoder that is allowed to say "I don't know" (an erasure) can make its undetected mistakes extremely rare. The undetected-error exponent measures how fast these mistakes can be made to vanish while erasures still become rare. Telatar showed in 1992 that, as the rate goes to zero, this exponent tends to an explicit limit: the largest average divergence between pairs of channel rows. This paper shows how fast that limit is approached. For every discrete memoryless channel with strictly positive transition probabilities and two distinct rows, the shortfall at a small rate R is between two constant multiples of the square root of R. Earlier closed-form converse bounds gave a shortfall only proportional to R, or, for the binary symmetric channel, lost a logarithmic factor because they relied on minimum-distance bounds. The new converse looks at the channel noise rather than at the code. An elementary exponential-weights argument, a one-sided analogue of Talagrand's minoration for Bernoulli processes, shows that, among exponentially many well-separated competitors, some competitor always looks unusually likely, by an amount of order the blocklength times the square root of the rate. A weighted Gilbert–Varshamov code shows that this square-root order cannot be improved. Every numbered result is formally verified in Lean 4. A sharper constant window for the binary symmetric channel is recorded as a remark that is not formally verified.

## Files

- `main.tex` — standalone LaTeX manuscript (`IEEEtran`, 12pt single-column).
- `references.bib` — BibTeX bibliography.
- `main.pdf` — compiled PDF (`tectonic -X compile main.tex`).
- `REVIEW.md` — editorial review, Lean 4 coverage ledger, and primary-source verification record.

The slug `bsc-undetected-zero-rate-sqrt` is kept from the earlier binary-symmetric-channel Note, which this manuscript generalizes and supersedes.
