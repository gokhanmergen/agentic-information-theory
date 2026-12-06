# Exact Capacity and Exponential Strong Converse for the Shuffled Binary Deletion Channel

**Plain-language summary:** In DNA-based data storage, information is written across $M$ short binary strands of length $L = \lfloor \beta \log_2 M \rfloor$ that arrive in completely random order after suffering independent symbol deletions. Although the capacity of the ordinary ordered binary deletion channel $C_{\mathrm{del}}(d)$ has no known closed form, we determine the exact capacity of the one-read shuffled binary deletion channel for every deletion probability $d \in (0, 1)$ and every length scaling $\beta > 1$: $C_{\mathrm{shuf}}(d, \beta) = \max\{0,\, C_{\mathrm{del}}(d) - 1/\beta\}$, accompanied by a uniform exponential strong converse bounding decoding success by $\exp(-c M L)$ above capacity and an elementary alternating-run proof that $C_{\mathrm{del}}(d) > 0$.

## Files

- `main.tex` — Standalone IEEEtran manuscript (12pt single-column).
- `references.bib` — Complete IEEEtran BibTeX bibliography (11 verified references, 0 uncited).
- `main.pdf` — Compiled PDF (`tectonic -X compile main.tex`).
- `REVIEW.md` — Peer-review and editorial verification ledger.
