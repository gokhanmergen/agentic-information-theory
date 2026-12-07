# Deterministic Zero-Error Variable-Length Feedback Coding With Constant Overhead via a Unified Lyapunov Potential

**Plain-language summary:** When a transmitter can see past channel outputs instantaneously through noiseless feedback and stop transmission whenever the receiver is certain of the message, zero-error communication is possible if and only if some output letter can be produced by one input and never by another. Prior general zero-error bounds without a special termination symbol incurred a sublinear penalty growing like $\sqrt{\ell\log\ell}$ in the expected blocklength $\ell$. This note proves an explicit constant-overhead achievability theorem for every finite discrete memoryless channel meeting this unequal-support condition: for any $M \ge 2$ messages, there exists a deterministic zero-error variable-length feedback code (needing neither common randomness nor a termination symbol) whose average stopping time is at most $(\log_2 M + B)/C + 4/p$, where $C$ is Shannon capacity, $B$ bounds the one-use information density, and $p$ is the distinguishing transition probability. The proof introduces a single nonnegative Foster–Lyapunov potential whose one-step drift is at most $-1$ across both likelihood-ratio data steps and two-slot alternating confirmation steps, then uses Tychonoff compactness on the infinite codebook space to extract one deterministic codebook. All numbered results are kernel-verified in Lean 4.

## Files

- `main.tex` — Standalone IEEEtran manuscript source.
- `references.bib` — Complete BibTeX bibliography.
- `main.pdf` — Compiled PDF.
- `REVIEW.md` — Peer-review ledger and Paper-to-Lean verification map.
