---
problem: conditional-entropy-power-conjecture
date: 2026-11-28
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

Two findings.

1. Provenance. Courtade's paper is the source the catalog cites. In it he declines to
   conjecture the unconstrained inequality, and writes that he suspects it is false.
2. A small numerical search in `d = 1` found no counterexample. The search covered Gaussian
   mixtures and structured bimodal and uniform triples. It is weak evidence, recorded so the
   search is not repeated blindly.

## Claims

1. **[proved]** arXiv:1602.03033 (Courtade, "Strengthening the entropy power inequality"; the
   preprint of IEEE TIT 64(4), 2018) contains the following sentence after Theorem 2: "It is
   tempting to conjecture that (6) holds when the distribution of W is unconstrained, however we
   suspect this is not true (but no counterexample was immediately apparent)." Here (6) is the
   conditional strong EPI. Its `V = X + Z + W` instance is the catalog inequality (Theorem 4,
   eq. (13)). The catalog's question is therefore posed as an open question, and its proposer
   leans towards "false".
2. **[heuristic]** For `d = 1` there is no counterexample among the following families:
   - 2-component Gaussian mixtures for each of `X, Y, W`, minimized with Nelder–Mead from 12
     random starts (`sepi_mixture_search.py 1 2 12`). Every run converges to the Gaussian
     equality case, with relative gap down to about `1e-14`.
   - 3,250 structured triples (`sepi_structured_scan.py`). Here `W` is a bimodal mixture or a
     uniform, and `X, Y` are Gaussian, bimodal or uniform with variances in
     `{0.05, 0.3, 1, 3, 10}`. The minimum relative gap `LHS/RHS − 1` was `+3.2·10⁻⁴`. It occurs
     at near-Gaussian `W` (bimodal, `m = 1`, `s = 1`) with small Gaussian `X, Y`. This is the
     second-order regime, where the problem file already notes that the inequality holds.

## Verification

- Densities live on a uniform grid: `2¹⁴` points on `[−60, 60)` for the search, `2¹⁵` points on
  `[−80, 80)` for the scan. Convolutions use FFT and entropies use Riemann sums.
- Discretization error is well below the reported gaps for these widths. This is not a
  certified computation.

## Dead ends

Gaussian-mixture local search drifts to the all-Gaussian equality manifold, so it cannot find a
counterexample. A serious search should freeze `W` far from Gaussian, for example nearly
lattice-supported. It should also keep `X, Y` at a scale comparable to the spacing of `W`.

## References

- T. A. Courtade, "Strengthening the entropy power inequality," arXiv:1602.03033 (published as
  "A strong entropy power inequality," IEEE TIT 64(4), 2018). Fetched and text-extracted
  2026-11-28.
