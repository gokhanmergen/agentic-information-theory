# The Most Informative Boolean Function Conjecture Holds for n = 4

**Plain-language summary:** Courtade and Kumar asked whether any yes/no summary of a random string of bits can tell an observer more about a noisy copy of that string than simply reporting one of its bits. This archival note proves that no summary can for strings of 4 bits across all noise levels, combining two elementary endpoint lemmas checked in exact rational arithmetic with an interval-arithmetic (`mpmath.iv`) check over all 222 symmetry classes in between. **Archival status:** Marked for archival/deletion (do not submit)—in September–November 2026, four independent groups proved the full conjecture for *all* string lengths $n$ (including an end-to-end Lean 4 formalization; see `problems/courtade-kumar.md` and `REVIEW.md`), completely superseding this unrefereed, AI-generated $n=4$ verification.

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
