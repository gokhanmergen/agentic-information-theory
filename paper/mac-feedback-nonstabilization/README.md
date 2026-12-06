# All-Horizon Non-Stabilization of the Cover–Leung Strategy Hierarchy for Multiple-Access Channels with Feedback

**Plain-language summary:** When two senders communicate to a single receiver over a noisy multiple-access channel with noiseless output feedback, Cover and Leung's classic coding scheme can be generalized to $k$-step causal feedback strategies, forming a hierarchy of achievable rate regions whose limit equals the true feedback capacity region. Whether this hierarchy always reaches capacity at some finite strategy horizon $k$ has been an open problem in network information theory. We prove that it does not: for the half-erasure binary random-selector channel (two binary inputs and a ternary output), we show that every $k$-step Cover–Leung region falls short of the asymptotic sum rate by at least $2^{-k}/(2000 k)$ bits for every finite $k \ge 1$, without needing to compute the channel's exact feedback capacity. Combining exact erasure-mask factorization, a Hahn–Banach dual-weight separation, a strategy-level genie outer bound, a kernel-verified four-witness two-use separation, and an algebraic superchannel bypass disproves universal finite-horizon stabilization of the Cover–Leung hierarchy.

## Files

- `main.tex` — Standalone IEEEtran manuscript (12pt single-column).
- `references.bib` — Complete IEEEtran BibTeX bibliography (14 verified references, 0 uncited).
- `main.pdf` — Compiled PDF (`tectonic -X compile main.tex`).
- `REVIEW.md` — Peer-review and editorial verification ledger.
