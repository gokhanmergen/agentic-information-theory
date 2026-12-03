# Exact Initial Slope and Suboptimality of Compress-and-Forward for the Symmetric Binary Primitive Relay Channel

**Plain-language summary:** In a symmetric binary primitive relay channel, a source transmits
bits through two identical binary symmetric channels to a destination and a helper relay, and
the relay can forward compressed side information to the destination over a noiseless link of
rate $R_0$. It has long been open whether time-shared single-letter compress-and-forward (CF)
achieves the channel capacity, especially since CF starts at $R_0 = 0$ with initial slope
$s_p = (1 - 2p)^2 / (1 + (1 - 2p)^2) < 1$ while all known capacity upper bounds have slope $1$.
This paper resolves the dichotomy completely: we prove that time-shared single-letter CF never
exceeds slope $s_p$ for any $p \in (0, 1/2)$, whereas the true operational capacity has exact
initial slope $1$ for every $p \in (0, 1/2)$ via random-codebook opportunistic decode-and-forward,
proving that time-shared CF is universally suboptimal. We also give an explicit second-order
small-$R_0$ rate bound, ultra-minimal finite-blocklength counterexamples (including a
zero-binning $3$-repetition majority scheme at $p = 19/40$, $R_0 = 1/3$ formally verified in
Lean 4 and a $2$-letter tie-broken majority witness at $p = 2/5$), and an exact product-input
tensorization theorem showing that coded input correlation is both necessary and sufficient to
beat time-shared single-letter CF.

## Files

- `main.tex` — Standalone manuscript source (*Transactions on Information Theory*-quality, `IEEEtran` format).
- `references.bib` — Complete IEEE-formatted BibTeX bibliography.
- `main.pdf` — Compiled PDF (`tectonic -X compile main.tex`).
- `REVIEW.md` — Peer-review ledger and editorial readiness status.

## Building

```bash
cd paper/primitive-bsc-relay-disproof
tectonic -X compile main.tex
```
