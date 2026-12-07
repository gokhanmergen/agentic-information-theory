# Sharp Large-Alphabet Mutual-Information Loss for Fixed-Size Quantizer Reductions

**Plain-language summary:** Suppose you observe a discrete signal taking $N$ possible values and must compress it deterministically into $N - r$ bins while preserving as much mutual information as possible with an arbitrary unknown target variable. A classic question of Abu-Mostafa (1987) asks for the worst-case fraction of mutual information that can always be kept. Previously, the best universal guarantee showed that the relative loss is at most $(r+1)/N$. This note determines the exact leading constant for every fixed reduction $r \ge 1$: the worst-case relative mutual-information loss scales as $c_r / N$ with $c_r = r(r+1)\ln(1 + 1/r)$ (for instance, $2\ln 2 \approx 1.3863$ for merging a single pair of letters). We prove that a single-cell merge of $r+1$ letters always achieves loss at most $(c_r + C_r N^{-1/3})/N$ for every finite target alphabet, and construct an explicit family with a uniform observation distribution whose loss is at least $c_r / (N + r((2r+1)^2 - 1))$ under every $(N-r)$-cell quantizer. All theorems and limits are completely formalized and kernel-verified in Lean 4.

## Files

- `main.tex` — standalone `IEEEtran` manuscript source.
- `references.bib` — complete IEEE-formatted bibliography.
- `main.pdf` — compiled manuscript PDF.
- `REVIEW.md` — multi-round peer-review log, primary-source verification record, and paper-to-Lean 4 correspondence map.
