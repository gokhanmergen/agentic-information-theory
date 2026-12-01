---
paper: wyner-ziv-second-order-dispersion
editorial_status: archive-or-delete
target_venue: "Marked for Archival / Deletion (Alternative: CPP/ITP Lean Report)"
category: source-coding
review_rounds: 2
last_reviewed: 2026-12-01
verdict_summary: "Fatal IEEE T-IT scope/motivation flaw: both refuted scalar Gaussian forms were internal catalog inventions never posed in the literature; switching mechanism is prior art (Li-Li 2025, Zhou 2026); prose proof defers thresholds to Lean line numbers."
next_steps: "Archive or remove from IEEE T-IT track. Only retarget to CPP/ITP as a CLT-free Lean 4 formalization report, or start a new paper if a matching converse beyond Zhou's (A2) is proved."
tags: [wyner-ziv, second-order-asymptotics, dispersion, lean4, archive]
---

# Associate Editor & Referee Report: *Refuting Piecewise-Gaussian Second-Order Dispersion for Discrete Wyner–Ziv Coding*

## Editorial Verdict

**Desk-reject / archive for *IEEE Transactions on Information Theory* (Tier 4 — marked for archival or deletion from the T-IT submission track).**

While the underlying 5,304-line Lean 4 formalization (`lean/InfoTheory/Solutions/NonAsymptoticLossyDispersion.lean`) is kernel-checked and mathematically ingenious in avoiding the CLT and Berry–Esseen theorem, the manuscript suffers from three fatal weaknesses for *IEEE Transactions on Information Theory* (along with prose-proof omissions in Theorem 1).

---

## Three Fatal Weaknesses for *IEEE Transactions on Information Theory*

### 1. Fatal Motivation & Scope Flaw: Refuting Internal Catalog Inventions
The headline target of the manuscript is the piecewise-Gaussian dispersion law
$$\lim_{n \to \infty} \sqrt{n}\bigl(R_{\mathrm{WZ}}(n, D, \varepsilon) - R_{\mathrm{WZ}}(D)\bigr) = \sqrt{V(\varepsilon)}\,\Phi^{-1}(1 - \varepsilon)$$
with $V(\varepsilon) = V_{\min}$ for $\varepsilon < 1/2$ and $V_{\max}$ for $\varepsilon \ge 1/2$ (as well as an earlier single-$V$ variant). As the manuscript's own provenance audit admits, **neither scalar Gaussian form was ever conjectured or posed for Wyner–Ziv coding in the published literature**:
- Ingber–Kochman (2011) and Kostina–Verdú (2012) apply to point-to-point lossy source coding only.
- Watanabe–Kuzuoka–Tan (2015) explicitly formulate Wyner–Ziv second-order achievability via a *multivariate* Gaussian region $S(\mathsf{V}, \varepsilon)$, not a scalar quantile $\sqrt{V}\,\Phi^{-1}(1 - \varepsilon)$.
- Li–Li (Oct. 2025, `arXiv:2510.20241`) and Zhou (Oct. 2026, `arXiv:2610.11998v1`) already operate in a non-Gaussian type-deviation framework.

Refuting a strawman formulation invented inside an internal problem catalog does not constitute an information-theoretic contribution suitable for *IEEE Transactions on Information Theory*.

### 2. Core Achievability Mechanism Is Prior Art (Li–Li 2025, Zhou 2026)
The central coding idea—observing the source type/realization $X^n$ at the encoder and switching adaptively between a low-variance ("cautious") mode and a high-variance ("risky") mode to beat $\RWZ(D)$ by $\Omega(n^{-1/2})$ at $\varepsilon = 1/2$—is already established in Li–Li (2025) and Zhou (2026). Constructing a bespoke $4 \times 3 \times 3$ source sitting outside Zhou's technical overlap assumption (A2) ($\kappa_W = 0$) and obtaining an achievability-only upper bound without a matching converse does not advance the general Wyner–Ziv second-order theory beyond those papers.

### 3. Prose Proof of Theorem 1 Is Not Self-Contained (Defers to Lean Line Numbers)
Even setting aside the fatal motivation and novelty flaws, the written proof of Theorem 1 (`subsec:proof-thm1`, `main.tex` lines 1121–1244) is not self-contained by *IEEE Transactions on Information Theory* refereeing standards:
- **Unstated thresholds deferred to Lean source code:** At lines 1128–1130, the proof invokes *"finitely many elementary linear-vs-$\sqrt{n}$ thresholds (spelled out in lines 3942–3956 of the Lean proof)"* instead of stating and proving explicit thresholds in the manuscript. A T-IT proof must stand on its own without requiring referees to inspect line 3942 of a 5,304-line Lean script.
- **Un-derived constant `13` in overhead $\mathrm{ov}_n$:** At line 1171, the proof defines
  $$\mathrm{ov}_n = r_0^- + h_2'(p_0^-/2) + h_2'(d_c/2) + 4\log_2(n+2) + 13$$
  without deriving where the additive constant $13$ comes from (combining floor/ceiling rounding slacks and the $-10$ collision-exponent margin) or verifying that the resulting exponent in the binning bound at lines 1181–1185 actually closes to $\le 2^{-10}$ term by term.
- **AI-generated draft & internal catalog framing:** The manuscript retains heavy internal catalog framing (`NonAsymptoticLossyDispersion.lean`, commit `0c19d64`, repository paths, and AI-only auditing) and has not undergone human expert review.

---

## Two Alternative Dispositions

Do **not** invest further effort trying to polish this manuscript for *IEEE Transactions on Information Theory*. Choose one of the following two clean dispositions:

1. **Archive / Delete from the T-IT track (Recommended if focusing on T-IT):** Preserve the 5,304-line Lean 4 disproof as a repository artifact documenting the catalog statement's refutation, and archive or remove this manuscript from the publication queue.
2. **Retarget to a Formal-Methods Venue (CPP / ITP) — or Start a New Information-Theory Paper:**
   - *Formal-methods path (CPP / ITP):* Rewrite the manuscript from the ground up as a compact formalization report highlighting the **CLT-free / Berry–Esseen-free** proof engineering (exact-radius sphere covering, random binning, three-line Wallis induction, fourth-moment Paley–Zygmund) that made a 5,304-line Lean 4 second-order coding proof feasible without formalizing multivariate Berry–Esseen theory.
   - *New T-IT research paper path (requires new theorems):* If future work establishes a **matching second-order converse** (or exact second-order characterization) for discrete Wyner–Ziv sources violating Zhou's assumption (A2) ($\kappa_W = 0$), that would merit a fresh T-IT manuscript framed around the open literature question rather than the defunct catalog conjecture.
