# The Most Informative Boolean Function Conjecture Holds for n = 4

**Plain-language summary:** Courtade and Kumar asked whether any yes/no summary of a random string of bits can tell an observer more about a noisy copy of that string than simply reporting one of its bits. This paper proves that no summary can, for strings of 4 bits and every noise level, by combining two short hand-checkable lemmas for very low and very high noise with a rigorous interval-arithmetic computer check over the 222 essentially different 4-bit functions in between. The paper is unrefereed and computer-assisted (Python exact-rational and interval-arithmetic code, not Lean), and an internal (non-peer) review is recorded in REVIEW.md; since it was written, the general conjecture for all string lengths has been reported proved by other authors (see `problems/courtade-kumar.md`).

## Files

- `main.tex` — IEEEtran manuscript.
- `main.pdf` — compiled PDF.
- `REVIEW.md` — internal adversarial review.
- Code: `attempts/courtade-kumar/code/` (`endpoint_lemmas_n4.py`, `certify_n4.py`, `verify_endpoints.py`); see
  `attempts/courtade-kumar/2026-07-18-claude-fable-5-n4-full-theorem.md`.

## Building

```bash
cd paper/n4-courtade-kumar
tectonic -X compile main.tex
```
