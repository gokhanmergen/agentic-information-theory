# Open Problems in Information Theory Collaboration — Introductory & Methodology Paper

`main.tex` / `main.pdf`: *The Open Problems in Information Theory Collaboration: Bridging Human Information Theory and Agentic Formal Science*. Build: `tectonic -X compile main.tex`.

**Plain-language summary:** This introductory paper presents the mission, architecture, and empirical findings of the *Open Problems in Information Theory Collaboration*—an open research ecosystem trailblazing *Agentic Information Theory* (Lean 4-specified, kernel-verified formal mathematics and automated falsification) and bridging it cleanly to classical *Human Information Theory*. Across 153 cataloged problems (147 active + 6 externally resolved), 50 formalized classical textbook theorems, 60 scored original theories and hypotheses, 177,697 lines of Lean 4 code, 19 kernel-checked formal problem resolutions, and 16 standalone manuscripts (9 *Trans-IT Ready*), we document how often unaudited formal statements fail (>25% of initial frozen statements), introduce our non-vacuity and regression certificate protocol, show how vetted internal theories graduate into full research papers, and distill seven principles for reliable agentic science.

## Build & Reproducibility
- Compile: `cd paper/catalog-methodology && tectonic -X compile main.tex`
- Bibliography: `references.bib` (IEEEtran BibTeX, 23/23 entries cited)
- All counts reflect the December 1, 2026 repository state and can be reproduced directly via `python3 build.py` and `python3 scripts/verify_proof.py --check-catalog`.
