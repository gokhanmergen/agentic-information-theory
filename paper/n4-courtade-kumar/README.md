# The Most Informative Boolean Function Conjecture Holds for n = 4

**Plain-language summary:** Courtade and Kumar asked whether any yes/no summary of a random string of bits can tell an observer more about a noisy copy of that string than simply reporting one of its bits; this note proves that no summary can for strings of 4 bits, at every noise level, by combining two short hand proofs near the extreme noise levels with a computer check over all 222 essentially different functions in between. Caveat: it was written in July 2026, before the conjecture was proved for all string lengths in September 2026, and its computer-assisted steps (exact rational arithmetic plus `mpmath` interval arithmetic) were checked by AI agents only and are not Lean-verified.

## Files

- `main.tex` — IEEEtran manuscript.
- `references.bib` — bibliography (IEEEtran style).
- `main.pdf` — compiled PDF.
- `REVIEW.md` — internal adversarial review.
- Supplementary code: `attempts/courtade-kumar/code/` (`endpoint_lemmas_n4.py`, `certify_n4.py`, `verify_endpoints.py`); see
  `attempts/courtade-kumar/2026-07-18-claude-fable-5-n4-full-theorem.md`.

## Building

```bash
cd paper/n4-courtade-kumar
tectonic -X compile main.tex
```
