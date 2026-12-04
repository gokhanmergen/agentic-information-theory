---
paper: perfect-hashing-four-capacity
editorial_status: t-it-ready
accepted: 2026-12-03
paper_type: full-paper
target_venue: "AI (Agentic) Trans. Inf. Theory (Full Paper)"
category: zero-error
review_rounds: 5
last_reviewed: 2026-12-03
verdict_summary: "Accepted 2026-12-03. Every stated result is Lean MATCH or NUMERIC (Table II FK/prefix/gain, Table III A_(11,64)); mathematics re-checked by a fresh-context referee; prior-art framing corrected (DGR 2020 already gave 0.31477, now credited, and 0.309838 / 0.309011 improve it). Blocker B1 closed by owner-approved re-citation: the q-ary first LP (MRRW1) bound used as the Lean hypothesis MRRW1Bound4 is now cited to Chailloux-Debris-Alazard, arXiv:2405.07666v2, Theorem 4 (pp. 21-22), which states it verbatim in q-ary units; the q = 4 specialization and the conversion to bits are mechanical. Aaltonen (1990) kept as the original attribution. B2 (DGR minimum-distance overlap) made optional by the owner."
next_steps: "Accepted. Optional: (B2) read the minimum-distance section of Dalai-Guruswami-Radhakrishnan, IEEE T-IT 66(2) 2020, state precisely what Lemma 5/Theorem 3 share with it (the paper already credits DGR for 0.31477 and for the idea of combining Hansel-type bounds with minimum-distance bounds), and confirm 0.31477 vs 0.31478; add the A_(11,64) partial-spread assertion to certify_tables.py and/or a Lean kernel check of the A_(11,64) row (and the Table II FK/prefix/gain columns)."
tags: [zero-error, list-decoding, perfect-hashing, linear-programming-bound, partial-spreads]
---

# Peer Review & Editorial Ledger: `perfect-hashing-four-capacity`

## Editorial Verdict

- **Status:** `t-it-ready` (accepted 2026-12-03; see "Source re-citation and acceptance (2026-12-03)"). Lean gate passed for every theorem/lemma: Lemmas 1-4 and Theorem 1 for all b >= 4, Theorem 2, Lemmas 5-6, Theorems 3-4, Proposition 1; cited hypotheses: q-ary MRRW1 (Aaltonen; Chailloux-Debris-Alazard Th. 4), Egorychev-Falikman; NUMERIC table entries listed below.
- **Target venue:** `AI (Agentic) Trans. Inf. Theory (Regular Paper)`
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
- **Standalone & Agentic T-IT formatting check:** Standardized on `\documentclass[12pt,draftclsnofoot,onecolumn,journal]{IEEEtran}`, 231-word single-paragraph abstract, 19/19 cited BibTeX entries, 0 overfull hboxes.

### Round 2 (2026-12-01, Pass 2 fresh-context adversarial Agentic T-IT referee review)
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
3. Finalize human author list, affiliations, and Acknowledgment sign-off prior to submission to *AI (Agentic) Transactions on Information Theory*.


## Lean campaign (2026-12-02)

All Lean code is in `lean/InfoTheory/PaperProofs/PerfectHashingFourCapacity.lean` and
`lean/InfoTheory/PaperProofs/PerfectHashingFourCapacitySupport/{CouplingB4,Thm1B4,Lemma5,Thm3Cert,Thm3,Concat,InnerCode,Len2,Tensorization,HanselB,CouplingB,SimplexB,Thm1B}.lean`,
building on the (de-privatized) coupling machinery of `lean/InfoTheory/Solutions/PerfectHashingFourCapacity.lean`.
Statements are about the frozen catalog objects `IsFourHashCode` and `fourHashRate`
(`R₄` as the `sInf` of eventual upper bounds, i.e. a `limsup`). The top-level module ends with a
`run_cmd` guard rejecting any non-standard axiom; every module passes `lake build` and
`lake env leanchecker`; `#print axioms` of every headline theorem is `[propext, Classical.choice, Quot.sound]`.
No `sorry`, `axiom`, `native_decide`, `implemented_by` or `extern`; finite enumerations use `decide +kernel`.

### Paper → Lean table

Numbering: Theorem 2 (tensorization, label `thm:tensorization`) is restored, so the compiled PDF again numbers
Theorems 1-4 as before the campaign (`thm:b4_closed_form`, `thm:tensorization`, `thm:mrrw1`, `thm:lower_bound`);
the Lean names `theorem3`, `theorem4` match.

| Paper result | Lean | Verdict |
|---|---|---|
| (b,4)-hash codes, R_(b,4) (limsup as sInf of eventual bounds) | `IsB4HashCode`, `b4HashRate`; `= IsFourHashCode`, `= fourHashRate` at b = 4 by `rfl` (`isB4HashCode_four`, `b4HashRate_four`) | MATCH |
| Lemma 1 (multipartite Hansel), every b ≥ 4 | `lemma1` ((b−2)-ary symbol, Kraft sum `(b−2)^{−τ}`, `log2_le_avg_of_kraft_base`); b = 4 also `lemma1_b4` | MATCH |
| Lemma 2 (symmetry, uniform marginals, collision bound), every b ≥ 4, S = prefix | `GenB.lemma2B_symm`, `GenB.lemma2B_marginal`, `GenB.lemma2B_collision`; b = 4 also `lemma2_*` | MATCH |
| Lemma 3 (diagonal identity, Ψ_ind, Ψ_sep,b), every b ≥ 4 | `GenB.lemma3B_identity`, `GenB.lemma3B_ind`, `GenB.lemma3B_sep` (+ `GenB.QsepB_sub_identity`, Engel over b−1 symbols); b = 4 also `lemma3_*` | MATCH |
| Lemma 4 (simplex maxima + equality at u_b), every b ≥ 4 | `GenB.lemma4B_ind`, `GenB.lemma4B_sep`, `GenB.lemma4B_uniform`; b = 4 also `lemma4_*` | MATCH |
| Lemma 4 proof: eq. (bivariate_tangent), P₀(4+t), P₁(4+t), b ≥ 5 endpoint polynomials in u = b−5, eq. (b4_case2) | `GenB.phiSepB_tangent_identity`, `GenB.P0_shift`, `GenB.P1_shift`, `GenB.tangentSep_nonneg`, `GenB.phiSep4_le` | MATCH |
| Theorem 1: R_(b,4) ≤ R^cc_(b,4) for every b ≥ 4 | `GenB.theorem1B` | MATCH |
| Theorem 1, b = 4: R₄ ≤ 9 log₂3/(8(3 log₂3+1)) < 0.30983800 < 6/19 | `GenB.rccB_four` + `theorem1_b4_numeric` | MATCH |
| Table II, column R^cc_(b,4), b = 4..8 (0.309838, 0.560794, 0.761354, 0.926316, 1.065613, upper bounds) | `GenB.table2_rcc` (log₂3 < 24727/15601, log₂5 < 20087/8651, log₂6 < 40328/15601, log₂7 < 8321/2964 by `decide +kernel`) | MATCH |
| Table II, FK, prefix-revelation and gain columns | `attempts/perfect-hashing-four-capacity/code/certify_tables.py` | NUMERIC (exact rational interval arithmetic) |
| Theorem 2, eq. (tensor_ineq): every b ≥ 4, k, law q on [b]^k | `tensorization_ineq` (Core `ProbDist`, `shannonEntropy`) | MATCH |
| Theorem 2, eq. (channel_opt): uniform X, finite output alphabet U, I(X;U) > 0 | `channel_opt_ratio` (+ additive form `channel_opt`; `collisionGain` = Σ_i(Σ_u Σ_a P(X_i=a,U=u)²/P_U(u) − 1/b)) | MATCH |
| Theorem 2, equality for W_{1/b}^{⊗k}, I(X;U) = k((b−2)/b)log₂(b−1) | `channel_opt_equality`, `channel_opt_equality_ratio` | MATCH |
| Theorem 2 proof: subadditivity, F_b ≤ 0 on Δ_b, h_b ≤ 0 on [1/b,1], eq. (log_bounds) | `Tensorization.entropy_subadditive`, `Tensorization.single_letter`, `Tensorization.hT_nonpos`, `Tensorization.two_mul_div_le_log`, `Tensorization.log_le_sq_sub_one_div` | MATCH |
| Lemma 5 (distance–non-uniformity) | `lemma5` (+ `excess_mem`) | MATCH |
| Eq. (mrrw1), Aaltonen's q = 4 MRRW1 bound | hypothesis `MRRW1Bound4` (ε–N form of α₄(δ) ≤ H₄(θ(δ)), bits) | CITED |
| Theorem 3: R₄ ≤ 0.309011 | `theorem3 : MRRW1Bound4 → fourHashRate ≤ 309011/1000000` | MATCH (modulo CITED hypothesis) |
| Thm 3 numerics: R_MRRW1(δ₀) < 0.30900909, λ ∈ [0.0677933, 0.0677934], g₀(Δ₀) = B < 0.30901065 | `theorem3_numerics` | MATCH (exact rationals; the old 40×40 interval box is replaced by an analytic tangent-line bound, `lagrangian_bound`) |
| Lemma 6 (concatenation + expurgation, any P on [4]^ℓ) | `lemma6` | MATCH |
| Lemma 6, uniform-on-code clause (π = N/M⁴, N ordered separated tuples) | `piSep_codeDist` | MATCH |
| Proposition 1 (length-2 barrier) | `prop1_len2_barrier : VanDerWaerdenBound → …` | MATCH (modulo CITED Egorychev–Falikman, hypothesis `VanDerWaerdenBound`) |
| Theorem 4 (1): disjoint lines, uncovered {9,11,20,22}, XOR 0, maximality | `theorem4_lines` | MATCH |
| Theorem 4 (2)–(3): distinct words, S = 26840, N = 644160 = 24S, π = 10065/16384, R₄ ≥ (1/27)log₂(16384/6319) > 0.05090812 | `theorem4` | MATCH |
| Table III/IV, rows A₈,₃₂, A₁₀,₃₂ (partial spread yes/no, S = 24728 / 28376, N = 24S, π = 9273/16384, 10641/16384, rate ≥ 0.0501734 / 0.0504137) | `InnerA8.lines`, `InnerA8.countS_eq`, `InnerA8.table3_row`, `InnerA10.lines`, `InnerA10.countS_eq`, `InnerA10.table3_row` (`InnerCodes.lean`, `decide +kernel`) | MATCH |
| Table III/IV, row A₁₁,₆₄ | `attempts/perfect-hashing-four-capacity/code/certify_tables.py` | NUMERIC (exhaustive integer enumeration; a kernel check over Fin 64 (2.6·10⁵ ordered triples) did not finish on the shared, swapping machine) |
| Table III, A₉,₃₂ row | `theorem4` | MATCH |
| Remark "Empirical Structural Observations" | — | NONE (labelled empirical, not formally verified) |

Cited hypotheses (stated in the docstrings exactly as the published theorems):
`MRRW1Bound4` — Aaltonen, Discrete Math. 83 (1990), q = 4, in bits:
`∀ δ ∈ (0,3/4), ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ C ⊆ [4]^n, |C| ≥ 2 → d_min(C) ≥ δn → log₂|C|/n ≤ H₄(3/4 − δ/2 − √(3δ(1−δ))/2) + ε`;
`VanDerWaerdenBound` — Egorychev (1981), Falikman (1981):
`∀ n, ∀ A ∈ doublyStochastic ℝ (Fin n), n!/nⁿ ≤ A.permanent`.

### main.tex changes in this campaign
- **Round 2 (general b):** Lemmas 1–4 and Theorem 1 restored to their pre-campaign statements for every
  integer b ≥ 4 (Lemma 1 title "Multipartite Hansel Covering Lemma", Lemma 4 title "Simplex Maxima for All
  b ≥ 4", Theorem 1 title "Unconditional Upper Bound on R_(b,4) and R_4" with the b = 4 corollary);
  Remark `rem:general_b` deleted (its content is now the statements); Table II header and caption say the
  R^cc column is Theorem 1, certified by rational log bounds (stated in the text: 5^8651 < 2^20087,
  7^2964 < 2^8321); abstract, intro, conclusion and `rem:formal` updated. One claim kept weaker than
  pre-campaign: "R^cc strictly improves R^pref" is stated for 4 ≤ b ≤ 8 (Table II), not for every b ≥ 4,
  since no proof of the general claim exists (paper or Lean).
- Lemmas 1–4 and Theorem 1 are stated for b = 4 (proofs kept for general b); the general-b closed form
  is Remark `rem:general_b`, labelled not formally verified; Table II caption says which entries are proved.
- Former Theorem 2 (tensorization) was temporarily Remark `thm:tensorization`; **restored as Theorem 2**
  (Lean round 2, 2026-12-02) with its original content. Changes forced by Lean: the output alphabet
  in (channel_opt) is stated as finite; the equality case states I(X;U) = k((b−2)/b)log₂(b−1). The proof
  now follows the Lean route: entropy subadditivity via Gibbs, the log bounds (log_bounds) from the
  series of ln u, a constructive smoothing argument (merge coordinates above t₀ by convexity, average the
  rest by Jensen) replacing the compactness/maximizer argument, and a four-region analysis of h_b
  (roots ξ₁, ξ₂ of x(1−x) = c_b) replacing the root-counting argument. The intro's unproved parenthetical
  "uniquely, up to output relabeling and erasure mixing" was removed (it was never proved, in the paper
  or in Lean). Abstract, intro, organization paragraph, figure caption, Remark `rem:formal` and the
  conclusion now cite Theorem 2.
- Lemma 2 is stated for the prefix S = {1, …, m}.
- Eq. (mrrw1) restated in the published α₄(δ) form (ε–N); the unused monotonicity claim was removed.
- Theorem 3's proof rewritten to match Lean: rational w, cyclic-shift averaging, tangent-line Lagrangian,
  analytic Case 2, exact rational/integer-power certificates; printed constants 0.30900909, 0.30901065.
- Lemma 6's "in particular" clause stated with the ordered count N; Theorem 4 adds maximality and N = 644160.
- Table III rows other than A₉,₃₂ labelled numerically proved; empirical remark labelled. Round 2: rows A₈,₃₂ and A₁₀,₃₂ now proved (text after Table III and `rem:formal` updated); A₁₁,₆₄ stays numerically proved.
- Formal-verification remark rewritten to list exactly what is and is not verified.

### Novelty for b ≥ 5
Checked against arXiv:2012.00620v3 (Della Fiore–Costa–Dalai, *Improved bounds for (b,k)-hashing*,
22 Mar 2022), via web fetch. Their Table 2 gives the best (b,4) bounds as the generalized prefix bound
(their [6]*): (5,4) 0.57303, (6,4) 0.77709, (7,4) 0.94372 (equal to R^pref of Table II), and their
Theorem 4 proves non-sharpness of that bound for every b > 4 only by a continuity argument (no explicit
improved value). R^cc_(b,4) = 0.560794, 0.761354, 0.926316 is strictly below those tabulated values, so
the b = 5..7 values look new relative to that version. The published IEEE T-IT version was not read;
check it before submission. (The b ≥ 5 bound is now Lean-verified; its novelty still needs the published DFCD tables.)

### Remaining work (plan)
1. ~~General b ≥ 4~~ — **done** (`HanselB.lean`, `CouplingB.lean`, `SimplexB.lean`, `Thm1B.lean`,
   ~1.95k lines); Lemmas 1–4 and Theorem 1 restored for all b ≥ 4; Table II R^cc column MATCH.
2. ~~Tensorization~~ — **done** (`PerfectHashingFourCapacitySupport/Tensorization.lean`, ~1.1k lines;
   restored as Theorem 2).
3. Table III: rows A₈,₃₂ and A₁₀,₃₂ **done** (`InnerCodes.lean`, same kernel-checked pattern as A₉,₃₂, ~3 min).
   Remaining: A₁₁,₆₄. Plan: the per-code template in `InnerCodes.lean` with `par6`/Fin 64 (generator script
   kept in the commit message's description); the cost is `countK` = Σ over 64³ ordered triples. Run it
   alone on an unloaded machine (it thrashed at 14 GB swap with other builds), or replace the `Finset` sums
   by a `Nat`-recursive count plus a correctness lemma to cut kernel memory. S = 477120 then follows from
   N = 64·K = 24·S, which needs either a kernel `countS` (≈ 1.7·10⁷ guarded terms) or a formal N = 24S lemma.

Policy update (2026-12-02): human sign-off is no longer part of the process (AI (Agentic) Transactions on Information Theory).

## Fresh-context referee (2026-12-03)

Independent adversarial pass (fresh context; read AGENTS.md Manuscript Protocol and all of
`paper/MANUSCRIPT_STANDARDS.md`; Lean read as text only, no builds run).

**Verdict: `major-update`.** The mathematics and the Lean correspondence hold up; the blockers are
literature/source-audit items (B1, B2 below), one of which exposed a substantive misstatement of the
prior art that this pass corrected in the text.

### 1. Faithfulness (paper vs Lean, definitions unfolded)
- `IsB4HashCode`, `b4HashRate` (sInf of eventual upper bounds on log2|C|/n over nonempty codes = limsup), `rfl`-equal to the frozen `IsFourHashCode`/`fourHashRate` at b = 4. MATCH.
- Lemma 1 (`lemma1`): b >= 4, M >= 3, x != y, RHS = log2(b-2) * sum_i [x_i != y_i] |{z : z_i notin {x_i,y_i}}|/M. MATCH.
- Lemma 2 (`GenB.lemma2B_symm/_marginal/_collision`): prefix S = {0..m-1}, m >= 1, eta in (0,1/b), `Wm` = W_{1/b}^{(x)m}, pXY = sum_u P_U P(x|u) P(y|u). MATCH.
- Lemma 3 (`GenB.lemma3B_identity/_ind/_sep`, `QsepB_sub_identity`): identity for b >= 2; Psi_ind bound proved for *every* coordinate (paper states i notin S: Lean is stronger); Psi_sep,b for prefix coordinates, b >= 4; `phiSepB`, `PsiIndB`, `PsiSepB` (sum over p_a <= 1/2) match eqs. (phi_ind_def), (phi_sep_def). MATCH.
- Lemma 4 (`GenB.lemma4B_ind/_sep/_uniform`), b >= 4, all of Delta_b, constants (b-1)(b-2)/b^2 and (b-2)(2b-3)/(b^2(b-1)); eq. (bivariate_tangent) = `phiSepB_tangent_identity` (with `vSep`, `betaSep`, `P0`, `P1` exactly as printed), `P0_shift`/`P1_shift`, Case 2 b >= 5 polynomials in u = b-5 (`tangentSep_nonneg`), eq. (b4_case2) (`phiSep4_le`: 5D - 72N = RHS, i.e. the printed identity). MATCH. Eq. (b4_case1) is not a separate Lean lemma but is the b = 4 instance of (bivariate_tangent) divided by 8; re-checked exactly (L_4 = (17-23x)/216, P0(4)/8 = 187, 4P1(4)/8 = 11, 3456/8 = 432).
- Theorem 1 (`GenB.theorem1B : b4HashRate b <= rccB b`, b >= 4); `rccB` is exactly eq. (rcc_def); `rccB_four`, `theorem1_b4_numeric` (< 0.309838 < 6/19). MATCH. Table II R^cc column `GenB.table2_rcc` (strict upper bounds 0.309838, 0.560794, 0.761354, 0.926316, 1.065613; uses log2 6 < 40328/15601 = 1 + 24727/15601). MATCH.
- Theorem 2: `tensorization_ineq` (any `ProbDist` on [b]^k, `shannonEntropy` in bits, `muStar` = (b-2)/((b-1)log2(b-1))); `channel_opt_ratio` (any `Fintype U`, X-marginal uniform, `mutualInfo` = H(X)+H(U)-H(X,U) > 0; `collisionGain` = sum_i(sum_u sum_a P(X_i=a,U=u)^2/P_U(u) - 1/b), i.e. the numerator of (channel_opt)); `channel_opt_equality(_ratio)` for `jointSym` = Unif x W_{1/b}^{(x)k}, I = k((b-2)/b)log2(b-1). **The finite-U restriction is stated in the paper** ("any channel W : [b]^k -> U with finite output alphabet U and I(X;U) > 0"), and in the intro item 2. MATCH.
- Lemma 5 (`lemma5`, n >= 1, M >= 3; `topTwo` = max_{a!=b}(p_a+p_b) = p_(1)+p_(2)). MATCH.
- Theorem 3 (`theorem3 : MRRW1Bound4 -> fourHashRate <= 0.309011`), `theorem3_numerics` (R_MRRW1(0.558934) < 0.30900909, lambda in [0.0677933, 0.0677934], B < 0.30901065), `lagrangian_bound`; w = 974821/2500000, Delta0 = 0.029544, t3 = 0.203 all as printed. MATCH (modulo cited hypothesis).
- Lemma 6 (`lemma6`, l >= 1, any P on [4]^l), `piSep_codeDist`. MATCH. Prop. 1 (`prop1_len2_barrier : VanDerWaerdenBound -> ...`, row/column sums 1/4). MATCH (modulo cited hypothesis).
- Theorem 4 (`theorem4_lines`, `theorem4`), Table III rows A_{8,32}, A_{10,32} (`InnerA8/InnerA10.lines`, `countS_eq`, `table3_row`; generator lists identical to Table IV; encoding <u,h>+2<u,k> as in eq. (additive_enc)). MATCH.
- No Lean/paper mismatch found. The REVIEW table of the Lean campaign is accurate.

### 2. Cited hypotheses
- `VanDerWaerdenBound`: forall n, A in Mathlib `doublyStochastic`, n!/n^n <= perm A. This is exactly the Egorychev (Adv. Math. 42 (1981) 299-305) / Falikman (Math. Notes 29 (1981) 475-479) theorem. **Audited CITED.** (Fixed the Falikman page range in references.bib: 475-478 -> 475-479, per OpenAlex/Springer record.)
- `MRRW1Bound4`: for delta in (0,3/4), eps > 0, eventually every C in [4]^n with |C| >= 2 and d_min >= delta n has log2|C|/n <= H_4(3/4 - delta/2 - sqrt(3 delta(1-delta))/2) + eps, H_4 in bits. The *form* is correct: it is the q = 4 case of the q-ary first LP bound alpha_q(x) <= H_q((sqrt(theta(1-x)) - sqrt(x(1-theta)))^2), theta = 1-1/q (checked algebraically), converted from q-ary units to bits by the factor log2 4. **Attribution not verified verbatim:** the Aaltonen (1990) PDF (ScienceDirect, DOI 10.1016/0012-365X(90)90002-Y) returned HTTP 403 to automated access (not retried). Evidence read: K. Kaipa, arXiv:1705.07785v3 (IEEE T-IT), pp. 2, 20-21 and refs [2],[6]: credits Aaltonen 1990 with the q-ary *second* MRRW bound, which improves the first, and Aaltonen's 1981 Turku report for the convexified first bound; DGR ISIT 2017 author version and DCD arXiv:2012.00620v3 Sec. 5 cite Aaltonen 1990 as "one of the JPL bounds"/a minimum-distance bound without the formula. So the hypothesis is a true published fact (implied by Aaltonen 1990's MRRW2 via MRRW2 <= MRRW1), but it is not yet confirmed to be a verbatim theorem of the cited paper. Text changed from "Aaltonen's ... bound" to "the q-ary first MRRW (MRRW1) bound (see Aaltonen [..])". **Blocker B1.**

### 3. NUMERIC items
- Re-ran `.venv/bin/python attempts/perfect-hashing-four-capacity/code/certify_tables.py` (2.6 s): all OK. Table II: every FK/pref/R^cc entry is an upper bound and every gain a lower bound, via exact rational intervals for log2 k certified by integer power comparisons. Table III: distinct codewords asserted, S counted exhaustively (24728, 26840, 28376, 477120), pi = 24S/M^4 exact, rate bounds certified by 2^p (M^4-24S)^q < M^{4q} (A11: 2^1988 * 5326336^1201 < 16777216^1201). Exact/outward-rounded: yes.
- A_{11,64} is labelled "numerically proved ... by exhaustive integer enumeration" in the text after Table III and in rem:formal. Correct. Gap (minor): the script does not check the "Partial Spread? Yes (PG(5,2))" column of the A_{11,64} row; the referee checked it ad hoc (all 11 lines {h,k,h^k} have 3 nonzero points and are pairwise disjoint; same check gives A8 yes, A10 no):
  `L=[{h,k,h^k} for h,k in gens]; all(len(l)==3 and 0 not in l for l in L) and all(not L[i]&L[j] for i<j)`. Recommend adding this assertion to the script.

### 4. Mathematics (re-derived; exact rational spot checks of every printed identity)
- Lemma 3 x^2 coefficient (both sides b^5-6b^4+10b^3-4b^2-b), full identity, v_b, beta_b, L_ind - phi_ind = (x-1/b)^2(3-4/b-2x), endpoints (b-1)^2(b-4)/b^3, (b-2)^3/(2b^3), eqs. (b4_case1), (b4_case2): all verified exactly at a rational grid.
- Theorem 1 proof: correct (limsup step fine since R(C_k) <= log2 b and P[X=Y] -> 0).
- Theorem 2 proof: Gibbs subadditivity fine; (log_bounds) from the atanh series: lower = first term, upper = geometric series 2y/(1-y^2) = (u^2-1)/(2u). t0 >= 1/b <=> 2(b-1)ln(b-1) <= b(b-2) (upper log bound, u = b-1); t0 <= b/(4(b-1)) (lower log bound). Smoothing: r_a in [t0, M] for a in G, convex weights sum to g-1 copies of t0 plus one M (since M - t0 = s - g t0); the b-1 remaining numbers lie in [0,t0] and sum to 1-M; Jensen. Correct, and it replaces compactness cleanly. Four-region h_b analysis: h_b(1/b) = h_b(1-1/b) = 0, h_b' as printed, h_b'' = (2b/(b-1))(1 - c_b/(x(1-x))) with c_b = (b-2)/(2b ln(b-1)), (b-1)/b^2 <= c_b <= 1/4; items 1-4 correct. **Error fixed:** the paper defined kappa_b = mu*_b ln 2; correct is kappa_b = mu*_b / ln 2 (= (b-2)/((b-1)ln(b-1)), as printed on the right and as in Lean `muStar_eq : muStar b = kap b * log 2`). Everything downstream used the correct value.
- Theorem 3 proof: rational w with w log2(3)/2 = 0.3090109 <= R0; cyclic-shift averaging (each coordinate in exactly m shifted prefixes; floor loss <= Psi_ind <= 3/8); tangent defects of phi_ind ((x-t)^2(3-2x-4t)) and phi_sep,4 (partial fractions and the printed defect formula verified exactly; 2541/(16*343) < 1/2); Case 1 algebra (slopes h'(t1)+lambda = h'(t2), 2t1+2t2 = 1, 2t1 = 1/2+Delta0) verified; Case 2 constant = 0.27394 <= B = 0.30901064 (exact); theta bounds and the two integer power certificates as in Lean; rounding directions correct.
- "R^cc < R^pref" is claimed only for 4 <= b <= 8 (contribution 1, text before Table II): correct, narrowed.
- Prop. 1, Lemma 6, PG(4,2) parity argument and the "affine 2-plane" claim re-derived: correct. Softened "exact bijection" (code <-> partial spread holds up to per-coordinate symbol relabeling) and the remark's "implies" (now "indicates (heuristically ...)").

### 5. Novelty / prior art
- **Major finding (fixed in text):** the published DGR paper (IEEE T-IT 66(2):749-756, 2020, DOI 10.1109/TIT.2019.2933424), which the manuscript already cites, states in its abstract: "using a combination of our approach with a simple idea which exploits powerful bounds on the minimum distance of codes in the Hamming space, we further improve the upper bound to 0.31477" (abstract read via OpenAlex). The manuscript claimed the previous best was 6/19, that "the bound 6/19 at (4,4) remained unbroken", and that DCD "left b = 4 open". Corrected in the abstract (previous best 0.31477), intro, Table I (new row 0.31477), contribution 1 (improves 0.31477 by > 0.0049), contribution 3 and Sec. IV intro (credit DGR for combining Hansel-type bounds with minimum-distance bounds), the Table II discussion, rem:formal, and README. The ISIT 2017 author version (marco-dalai.unibs.it/pub/DGR-ISIT-2017.pdf, read in full) has only 6/19 (it mentions an Arikan+Aaltonen calculation giving 0.3276). The journal full text (iris.unibs.it DGR-TIT-2018_v3.pdf) returned 403 and was not read. The new bounds 0.309838 and 0.309011 still strictly improve 0.31477; whether Lemma 5 / the Delta-trade-off of Theorem 3 overlaps DGR's minimum-distance argument is **unaudited (Blocker B2)**; a secondary snippet suggests DGR's Theorem 6 prints 0.31478 vs. 0.31477 in the abstract (check).
- b >= 5: DCD arXiv:2012.00620v3 (22 Mar 2022; published IEEE T-IT 68(8):4983-4997, 2022, not read) Table 2 lists (5,4) 0.57303, (6,4) 0.77709, (7,4) 0.94372 as best known (their generalized DGR bound); Sec. 5 / Theorem 4 proves non-sharpness for b > 4 by continuity only. R^cc = 0.560794, 0.761354, 0.926316 are strictly smaller; DCD arXiv:2101.10916 (overlapping text) and searches for later (b,4) work found nothing better. Novel as far as checked.
- Lower bound: Xing-Yuan (Combinatorica 43 (2023) 347-366) 0.0495860; the newest related preprint, Li-Shi arXiv:2611.08230 (Nov 2026), proves R_q > B_q for all q >= 3 without an explicit q = 4 value above Xing-Yuan (its Theorem 1.1 evaluates to about 0.04734 at q = 4; its Sec. 7 recovers the Xing-Yuan q = 4 example). 0.0509081 appears new.

### 6. Standards
- Abstract: one paragraph, 209 words, no displays, no \cite/\ref. Venue wording "AI (Agentic) Transactions on Information Theory"; no "IEEE T-IT" venue wording. Leakage scan (catalog/frozen/InfoTheory/paths/REVIEW/agent names/amsthm/tableofcontents): clean.
- Bib: 19 entries, all cited, none missing; Falikman pages fixed.
- `tectonic -X compile main.tex`: 0 errors, 0 undefined references/citations, 0 overfull hboxes (two overfull boxes introduced in the conclusion by this pass's wording change were removed), 27 pages. Remaining engine output is font-substitution chatter and empty `main.tex:43` warnings (pre-existing, not hbox/reference warnings).

### Blockers before `t-it-ready`
- **B1** Aaltonen (1990): confirm the theorem/page stating the q-ary MRRW1 bound in the form of `MRRW1Bound4`, or re-cite to the source that states it verbatim (needs a human-supplied PDF or another legitimate route).
- **B2** DGR IEEE T-IT 2020 full text: read the minimum-distance section; state precisely what Lemma 5 / Theorem 3 share with it; confirm 0.31477 vs 0.31478 for Table I.
- **B3** A short fresh-context check of this pass's literature edits once B1-B2 are settled.

## Source re-citation and acceptance (2026-12-03)

Owner decision: the only blockers were the source checks B1 (Aaltonen 1990, paywalled) and B2 (DGR
2020 minimum-distance section). The owner approved re-citing the MRRW1 bound to an accessible source
that states it verbatim, made B2 optional, and directed acceptance once B1 is closed this way.

**What was read (B1).** A. Chailloux and T. Debris-Alazard, "New solutions to Delsarte's dual linear
programs", arXiv:2405.07666v2 [cs.IT], 27 May 2024 (36 pp.; same paper as IACR ePrint 2024/730),
PDF from `https://arxiv.org/pdf/2405.07666` (open access), read with `pdftotext`:
- p. 3 (introduction): "The first linear programming bound can easily be extended to the q-ary case
  [DL98, §F.], R^(q)(δ) ≤ R_LP^(q)(δ) ≤ R_MRRW1^(q)(δ) = h_q(γ_q(δ))", with
  h_q(x) = −(1−x)log_q(1−x) − x log_q(x/(q−1)) and γ_q(δ) = (1/q)(q − 1 − (q−2)δ − 2√((q−1)δ(1−δ))).
- p. 20 (Sec. 4): R^(q)(δ) = lim_n (1/n) log_q A^(q)(n, ⌊δn⌋), A^(q)(n,d) the largest code in F_q^n with
  minimum Hamming distance ≥ d; h_q as above (base q).
- pp. 21-22, **Theorem 4 (MRRW1-type Bound for A_LP^(q)(n,d))**: for integers q, n ≥ 2 and
  d ∈ [1, ⌊n(q−1)/q⌋], A^(q)(n,d) ≤ A_LP^(q)(n,d) ≤ qd Σ_{x<r} (q−1)^x C(n,x) with r = ⌈first zero of
  K_{d−1}^{n,q}⌉, "which implies asymptotically for any δ ∈ [0,(q−1)/q], R^(q)(δ) ≤ R_LP^(q)(δ) ≤
  h_q(γ_q(δ))", with a complete proof on p. 22 (via the Delsarte–Levenshtein asymptotics of the first
  Krawtchouk zero). This is exactly the requested form R ≤ H_q(((q−1) − (q−2)δ − 2√((q−1)δ(1−δ)))/q),
  H_q in base q.

Corroborating restatement (evidence only, not cited in the paper): S. Della Fiore and M. Dalai,
arXiv:2401.16288v3, eqs. (9)-(10), p. 3-4, state the same inequality R ≤ H_q((1/q)(q−1−(q−2)δ−2√((q−1)δ(1−δ))))
with H_q in base q, attributing it to MRRW (1977) "adapted to q-ary codes" by Aaltonen (1990). Also
checked and *not* usable as a verbatim theorem: Kaipa arXiv:1705.07785v3 (states the first MRRW curve
in passing, Sec. IV, PDF p. 12, no theorem number; credits Aaltonen 1990 with MRRW2), Guruswami–Rudra–Sudan
*Essential Coding Theory* draft (Aug. 2025), Sec. 8.2 (binary only), Barg arXiv:2609.01860 (binary).

**Match check (mechanical conversion, stated).** Specialize Theorem 4 to q = 4:
γ_4(δ) = (3 − 2δ − 2√(3δ(1−δ)))/4 = 3/4 − δ/2 − √(3δ(1−δ))/2 = `thetaMRRW δ` (Thm3Cert.lean), and
(log_2 4)·h_4(x) = −(1−x)log_2(1−x) − x log_2 x + x log_2 3 = `H4 x` (bits), so the bits form of the
bound is `RMRRW4 δ = H4 (thetaMRRW δ)` with log_2|C|/n = 2·log_4|C|/n. (Also checked numerically at
δ ∈ {0.1, 0.3, 0.558934, 0.7}: differences 0 to machine precision; R_MRRW1^(4)(0.558934) = 0.3090091.)
From the asymptotic statement to the ε–N form of `MRRW1Bound4`: for δ ∈ (0, 3/4) and n large,
d = ⌊δn⌋ ∈ [1, ⌊3n/4⌋]; a code with minimum distance ≥ δn has minimum distance ≥ ⌊δn⌋, so
|C| ≤ A^(4)(n, ⌊δn⌋), and Theorem 4's finite bound (exponent → h_4(γ_4(δ))) bounds the limsup; hence
for every ε > 0 there is N with log_2|C|/n ≤ RMRRW4(δ) + ε for n ≥ N (the |C| ≥ 2 side condition is
harmless). Theorem 4 is stated for integers q ≥ 2 (q = 4 is in any case a prime power, and identifying
[4] with F_4 does not change Hamming distances). **Verdict: the Lean hypothesis `MRRW1Bound4` matches
Theorem 4 of the cited source verbatim up to this stated mechanical conversion. B1 closed.** Lean files
unchanged.

**Paper changes.** `main.tex` Sec. IV (paragraph before eq. (mrrw1)) now states the q-ary bound in the
source's form, cites `\cite[Th.~4]{ChaillouxDebrisAlazard2024}`, spells out the q = 4 / bits
conversion and the ⌊δn⌋ / limsup reading, and keeps "(see Aaltonen [..])" as the original attribution;
contribution item 3 cites both. `references.bib`: new `@misc{ChaillouxDebrisAlazard2024}` (arXiv
2405.07666v2; IACR ePrint 2024/730; no journal version found), now 20 entries, all cited.
`tectonic -X compile main.tex`: 0 errors, 0 undefined references/citations, 0 overfull hboxes,
27 pages (only font-substitution warnings, pre-existing).

**B2 (optional per owner).** Not done. The paper already credits DGR (IEEE T-IT 2020) with the
previous best 0.31477 (abstract, intro, Table I, contributions 1 and 3, Sec. IV intro, Table II
discussion) and with the idea of combining Hansel-type arguments with minimum-distance bounds;
both new bounds strictly improve 0.31477. A precise overlap statement for Lemma 5 / Theorem 3 and the
0.31477-vs-0.31478 check remain optional follow-ups. B3 is subsumed: this pass re-read the
2026-12-03 literature edits touched by the re-citation.

**Decision: accepted, `editorial_status: t-it-ready`.**
