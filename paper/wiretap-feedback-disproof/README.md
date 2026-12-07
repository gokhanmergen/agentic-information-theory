# Strict Suboptimality of the Ahlswede–Cai Upper Bound for Wiretap Channels with Secure Output Feedback

**Plain-language summary:** When a legitimate receiver securely feeds back its noisy channel outputs to a transmitter, the two parties can turn channel noise into a shared secret key and communicate privately past an eavesdropper. In 2006, Ahlswede and Cai proved a clean single-letter upper bound on the secrecy capacity with secure output feedback and showed that it is exact for degraded channels, leaving open whether it holds for all wiretap channels. This paper disproves universal tightness: on a 16-symbol wiretap channel where both receiver and eavesdropper experience independent fair erasures of probability one half, the Ahlswede–Cai bound is at least 2 bits per channel use, whereas no causal feedback coding strategy (even with arbitrary private randomness) can exceed 191/96 bits per channel use. The proof combines causal erasure chain rules, Shearer's lemma, and Marton's sequential maximal coupling to bound how much output-entropy asymmetry feedback can create between the receiver and the eavesdropper.

## Files

- `main.tex` — standalone `IEEEtran` manuscript source.
- `references.bib` — complete IEEE-formatted bibliography.
- `main.pdf` — compiled manuscript PDF.
- `REVIEW.md` — multi-round peer-review log, primary-source verification record, and paper-to-Lean 4 correspondence map.
