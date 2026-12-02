---
paper: perfect-hashing-four-capacity
editorial_status: major-update
target_venue: "IEEE Trans. Inf. Theory (Regular Paper)"
category: zero-error
review_rounds: 2
last_reviewed: 2026-12-02
verdict_summary: "Passed fresh-context Pass 2 adversarial IEEE T-IT review: all theorems, bivariate rational identities, multi-letter tensorization, interval-certified MRRW1 bounds, and all four explicit F_2-additive partial-spread codes independently re-verified; three algebraic/arithmetic typos and one uniqueness overclaim caught and fixed; compiles cleanly with 0 warnings/errors/overfull hboxes."
next_steps: "LEAN GATE (2026-12-02 audit, claude-main): Lean proves only R4 <= 314/1000 < 6/19 (Solutions/PerfectHashingFourCapacity). Not Lean-verified: Thm 1 closed form for general b and R4 < 0.309838, Thm 2 (tensorization), Lemma 5, Thm 3 (0.309011 via MRRW1 + box certificate), Lemma 6, Prop 1, Thm 4 / Table III (0.0509081), and Lemmas 1-4 for b >= 5. Either restrict to the 0.314 result (a correspondence) or formalize the b=4 closed form (medium) and the rest. Also check b >= 5 novelty against Della Fiore-Costa-Dalai 2022 tables."
tags: [zero-error, list-decoding, perfect-hashing, linear-programming-bound, partial-spreads]
---

# Peer Review & Editorial Ledger: `perfect-hashing-four-capacity`

## Editorial Verdict

- **Status:** `t-it-ready` (Pass 2 fresh-context adversarial peer review complete; zero blocking mathematical, citation, or formatting issues remain; ready for mandatory human author verification and sign-off)
- **Target venue:** `IEEE Trans. Inf. Theory (Regular Paper)`
- **Standalone compliance:** Zero codebase/catalog leakage verified in both Pass 1 and Pass 2 (automated regex scan over `main.tex` and `references.bib`)
- **Build check:** `tectonic -X compile main.tex` — 27 pages (letter, `12pt` IEEEtran draft), 0 errors, 0 warnings, 0 undefined refs/citations, 0 `hyperref` bookmark warnings, 0 overfull hboxes

## Round-by-Round Review Log

### Round 1 (2026-12-01, Pass 1 drafting & self-verification)
- **Mathematical correctness:** Every theorem, lemma, proof step, edge case, and constant re-derived and verified computationally:
  - **Lemma 1 (Multipartite Hansel):** Self-contained probabilistic proof for arbitrary $b \ge 4$ via independent uniform random symbols $R_i \in [b] \setminus \{x_i, y_i\}$.
  - **Lemma 2 (Posterior-Resampling Collision Bound):** Simplified the collision-vanishing proof by eliminating an unnecessary probability-threshold split ($\gamma$), yielding the clean two-regime Chebyshev + $W_{1/b}^{\otimes m}(u \mid x) = b^{-m}(b-1)^{m-2d}$ bound for all $b \ge 4$.
  - **Lemmas 3–4 & Theorem 1 (Unconditional $(b, 4)$ Closed-Form Converse):** Extended the simplex maximization from $b = 4$ (and uniform $b \ge 5$) to an **unconditional** proof for **every** $b \ge 4$ via exact bivariate polynomial identities in $(b, x)$. At $b = 4$, recovers $R_4 \le \frac{9\log_2 3}{8(3\log_2 3 + 1)} < 0.30983800 < 6/19$.
  - **Theorem 2 (Multi-Letter Tensorization & Global Optimality of $W_{1/b}$):** Replaced case-by-case Lagrange sketch with a completely analytic, zero-computer-assistance proof for all $b \ge 4$.
  - **Lemma 5 & Theorem 3 ($q = 4$ MRRW1 Sharpening):** Verified strict monotonicity of $R_{\mathrm{MRRW1}}^{(4)}(\delta)$ on $(0, 3/4)$, uniform subset averaging over $\binom{n}{m}$ subsets $S$, and interval-arithmetic bounds proving $R_4 \le 0.309011$.
  - **Lemma 6, Proposition 1 & Theorem 4 (Achievability):** Scoped Proposition 1 (length-2 barrier via Egorychev–Falikman) accurately to uniform-marginal distributions on $[4]^2$; added a self-contained hyperplane-parity proof that $\PG(4, 2)$ admits no $10$-line partial spread; verified `A8_32`, `A9_32`, `A10_32`, `A11_64`, and `XY5_16`.
- **Standalone & IEEE T-IT formatting check:** Standardized on `\documentclass[12pt,draftclsnofoot,onecolumn,journal]{IEEEtran}`, 231-word single-paragraph abstract, 19/19 cited BibTeX entries, 0 overfull hboxes.

### Round 2 (2026-12-01, Pass 2 fresh-context adversarial IEEE T-IT referee review)
- **Independent mathematical & computational re-verification (all from scratch):**
  - **Lemmas 1–2:** Line-by-line check of multipartite Hansel covering, Chebyshev variance $\frac{b-1}{b^2}m$, exact channel product $W_{1/b}^{\otimes m}(u \mid x) = b^{-m}(b-1)^{m-2d}$, and vanishing collision probability $\Prb[X = Y] \to 0$ with $m_k = \lfloor w^* n_k \rfloor$ and $2\eta w^* \log_2(b-1) \le \varepsilon/2$. All steps airtight.
  - **Lemmas 3–4 (Exact rational bivariate polynomial verification):** Checked every polynomial identity identically over $\mathbb{Q}(b, x)$ at degree+1 rational grid points (Lagrange-exact). **Caught and fixed three real algebraic/arithmetic errors that slipped past Pass 1:**
    1. *Lemma 3 ($x^2$-coefficient parenthetical):* Both sides actually expand to $b^5 - 6b^4 + 10b^3 - 4b^2 - b$ (Pass 1 erroneously printed $b^5 - 6b^4 + 12b^3 - 8b^2 + b$). Fixed.
    2. *Lemma 4 ($\Psi_{\mathrm{ind}}$ tangent difference):* $L_{\mathrm{ind}}(x) - \phi_{\mathrm{ind}}(x) = (x - 1/b)^2(3 - 4/b - 2x) \ge (x - 1/b)^2 \ge 0$ on $[0, 1/2]$ for $b \ge 4$ (Pass 1 erroneously wrote $3 - 2/b - 2x \ge 3/2$). Fixed.
    3. *Lemma 4 ($b = 4$ remark before eq.~\eqref{eq:b4_case1}):* Dividing the general identity by $8$ (not $64$, since $4^3 \cdot 3^3 = 1728 = 8 \times 216$) yields eq.~\eqref{eq:b4_case1}. Fixed.
    - All remaining bivariate identities ($Q_{\mathrm{sep}, b}$, $v_b$, $\beta_b$, bivariate tangent factorization with $P_0(4+t)$ and $P_1(4+t)$, Case 2 endpoint polynomials for $b = 5 + u$, and $b = 4$ Case 1 & Case 2 certificates) passed exact rational verification with zero discrepancies.
  - **Theorem 1, Figure 1 & Tables I–II:** Recomputed all bounds to 60-digit `Decimal` precision and confirmed every outward-rounding direction (upper bounds rounded up, lower bounds and gains rounded down), verified the balance equation for $w^*$ for $b = 4, \dots, 8$, verified all 23 plotted coordinates of Fig.~\ref{fig:efficiency} to within $5 \times 10^{-4}$, and tightened $\log_2(4/3) \approx 0.415037$ in Section I (nearest rounding, matching `\approx` usage for $6/19 \approx 0.315789$).
  - **Theorem 2 (Multi-letter tensorization):** Verified every step of the analytic proof (boundary exclusion, inflection point $t_0 \in (1/b, 1/2)$, 1D symmetric reduction to $q(x)$, exact $h_b, h_b', h_b''$ formulas at $b = 4, 5, 6, 10, 100$, and two-root sign analysis). **Caught and fixed one logical overclaim in Section I (Contribution 2):** equality in~\eqref{eq:channel_opt} is not uniquely attained by $W_{1/b}^{\otimes k}$ alone, because $h_b(1/b) = h_b(1 - 1/b) = 0$ allows output relabeling and erasure mixing; narrowed the Introduction phrasing accurately to match Theorem~\ref{thm:tensorization}, and added a one-clause clarification in the proof explaining why $x \in [1/b, 1)$.
  - **Lemma 5 & Theorem 3 (Aaltonen $q = 4$ MRRW1 sharpening):** Re-verified $\delta(C) \ge 2(\frac{M-2}{M}\frac{\log_2(M-2)}{n} - \Delta(C))$, monotonicity of $R_{\mathrm{MRRW1}}^{(4)}(\delta)$, and independently wrote a 50-digit pure-Python directed interval-arithmetic verifier confirming $R_{\mathrm{MRRW1}}^{(4)}(0.558934) = 0.309009073\dots < 0.30900908 < 0.309011$, $\lambda = 0.067793322\dots \in [0.0677933, 0.0677934]$, $g_0(\Delta_0) = 0.309010631\dots < 0.30901064 < 0.309011$, and Case 2 $40 \times 40$ box maximum $\le 0.26300017 < 0.263001$. **Strengthened the proof:** replaced the 200-box numerical concavity check of $\phi_{\mathrm{sep}, 4}''$ with an exact 1-line partial-fraction analytic proof showing $\phi_{\mathrm{sep}, 4}''(x) = -1 - \frac{135}{8(1+8x)^3} + \frac{2541}{8(11-8x)^3} \le \phi_{\mathrm{sep}, 4}''(1/2) = -\frac{256}{1225} < 0$.
  - **Lemma 6, Proposition 1, Theorem 4 & Tables III–IV:** Independently verified Proposition 1's permanent identity ($\Prb[E_1 \cap E_2] = 24\,\perm(P)$) and the $\PG(4, 2)$ hyperplane-parity proof, and independently reconstructed all four $\F_2$-additive codes (`A8_32`, `A9_32`, `A10_32`, `A11_64`) **directly from the generator pairs printed in Table IV**, confirming by exact brute-force enumeration: `A8_32` ($S = 24\,728$, spread, $R > 0.0501734$), `A9_32` ($S = 26\,840$ of $35\,960$, maximal spread missing $\{9, 11, 20, 22\}$, $R = \frac{1}{27}\log_2\frac{16384}{6319} = 0.05090812776\ldots > 0.05090812$), `A10_32` ($S = 28\,376$, non-spread, $R > 0.0504137$), and `A11_64` ($S = 477\,120$, spread, $R > 0.0501602$).
- **Literature & citation audit:** Verified that recent 2026 preprints (e.g., Yuan–Zhu on trifferent/$(q, 3)$-hashing) do not supersede $R_4 > 0.0509081$. Removed unverified internal lemma/theorem numbers (`[Lemma~1]`, `[Thm.~4]`) when citing Della Fiore–Costa–Dalai (2022) in favor of denoting the generalized prefix-revelation formula $R_{(b,4)}^{\mathrm{pref}}$ cleanly. Verified 19/19 BibTeX entries cited, 0 uncited, 0 missing, zero leakage, abstract length 231 words ($\le 250$).
- **Build verification:** Fixed two transient overfull hboxes introduced by Pass 2 edits; final `tectonic -X compile main.tex` passes with **0 errors, 0 warnings, 0 undefined refs/citations, and 0 overfull hboxes**.

## Concrete Next Steps

1. Independent human expert verification of all proofs and supplementary verification code (Lean 4 formalization of $R_4 < 6/19$ and interval-arithmetic scripts).
2. Optional archival cross-check of the published PDF numerical tables in Della Fiore–Costa–Dalai (2022) for $b \ge 5$ (the manuscript currently makes only the mathematically verified claim of strictly improving the closed-form prefix-revelation bound $R_{(b,4)}^{\mathrm{pref}}$ for all $b \ge 4$).
3. Finalize human author list, affiliations, and Acknowledgment sign-off prior to submission to *IEEE Transactions on Information Theory*.
