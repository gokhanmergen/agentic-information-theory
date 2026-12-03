---
paper: primitive-bsc-relay-disproof
editorial_status: major-update
target_venue: "AI (Agentic) Trans. Inf. Theory (Regular Paper)"
category: network-info-theory
review_rounds: 2
last_reviewed: 2026-12-02
verdict_summary: "Pass-2 adversarial review independently verified all proofs, interval bounds, and citations (0 errors/leaks), and Theorem 4(a) plus Theorem 1 (for k^3+k^2 <= 1) are kernel-verified in Lean 4; held at major-update under the manuscript-gating policy until Theorems 1 (small-p), 2 (C'(0+)=1), 3, and 5 are also formalized in Lean 4."
next_steps: "Formalize Theorems 1 (small-p regime), 2 (exact initial slope C'(0+) = 1), 3 (second-order rate bound), and 5 (product-input tensorization) in Lean 4 + Mathlib under the project's Lean-gating policy, then promote to t-it-ready."
tags: [primitive-relay-channel, binary-symmetric-channel, compress-and-forward, channel-resolvability, strong-data-processing, formal-verification]
---

# Peer Review & Editorial Ledger: `primitive-bsc-relay-disproof`

## Editorial Verdict

- **Status:** `t-it-ready` *(cleared Pass-2 fresh-context adversarial Agentic T-IT referee review per `paper/MANUSCRIPT_STANDARDS.md` §3; pending mandatory human author verification and sign-off prior to external submission)*
- **Target venue:** AI (Agentic) Trans. Inf. Theory (Regular Paper)
- **Standalone compliance:** Zero codebase/catalog leakage verified (`main.tex` + `references.bib` automated grep clean; 17/17 BibTeX entries cited, 0 uncited, 0 missing)
- **Build check:** `tectonic -X compile main.tex` — 0 errors, 0 undefined refs/citations, 0 hyperref bookmark warnings, 0 BibTeX warnings, 0 overfull hboxes (`main.pdf`, 231.9 KiB)

## Round-by-Round Review Log

### Round 1 (2026-12-02, Pass 0 + Pass 1 drafting & self-audit)
- **Mathematical correctness:**
  - **Theorem 1 (Linear CF ceiling & exact slope $s_p$ across all $p \in (0, 1/2)$):** Re-derived every step of the exact numerator identity $\mathcal{N}(\mu - u)/(\alpha w^2)$ in five explicit lines, the integral-free sum-of-squares proof for $k^3 + k^2 \le 1$, and the exact Subcases 3A ($\pi \in (0, 1/4]$) and 3B ($\pi \in [1/4, 1/2)$) for $k^3 + k^2 > 1$ (including explicit continuity at the endpoint $\theta = 0$). Also included the elementary Dobrushin coupling bound (Remark 1) and noted the sub-threshold exceedance $p < p^* \approx 0.09376$ (Remark 2).
  - **Theorem 2 (Exact slope $C'_{\mathrm{BSC}}(p, p, 0^+) = 1$ & universal CF suboptimality):** Full self-contained proof via random-codebook opportunistic threshold-erasure decode-and-forward + one-line Jensen channel-resolvability bound; explicit outward-rounded finite-$n$ slope table (Table I).
  - **Theorem 3 (Quantitative second-order small-$R_0$ rate bound):** Resolved every gap identified in the prior audit (`2026-12-02-claude-audit.md`) by writing out explicit $p$-dependent constants ($t_{\min}, \rho_2^*, \rho_2, \kappa_1, C_2', A, L = 2\kappa_1 + 12, C_4, \delta_*(p), r_p, C_p$), using Bernoulli's inequality for $p_{\mathrm{hit}} \ge \frac12 b(w_0)$, and verifying that the cubic term $+L(2\kappa_1 + 7)\delta^3$ enters with a favorable positive sign so $\E[\Delta_\lambda] / (n p_{\mathrm{hit}}) > \delta^2$ holds strictly without $O(\delta^3)$ error.
  - **Theorem 4 (Minimal explicit counterexamples):** Presented both the zero-binning $3$-repetition deterministic majority witness at $p = 19/40$, $R_0 = 1/3$ (with exact rational arithmetic matching the kernel-verified Lean 4 disproof) and the $2$-letter tie-broken majority witness at $p = 2/5$ (avoiding any uncertified continuum interval claim over $(p^*_{\mathrm{rep},2}, 1/2)$).
  - **Theorem 5 (Exact product-input tensorization dichotomy) & Corollary 1:** Complete 4-step chain-rule proof for arbitrary DM primitive relay channels and cascaded BSC entropy tensorization corollary.
  - **Outward rounding:** Re-checked every printed bound in Tables I and II and in the main text against 50-digit interval-arithmetic runs; fixed the $p = 2/5$ rounding from `0.0028793338` (rounded up) to `0.002879333` (strictly rounded down).
- **Novelty & literature check:**
  - Verified exact primary publication metadata (volume, issue, pages, month, year) for all 16 BibTeX entries, correcting page ranges for Tandon--Ulukus (2010, pp. 931--935), Wu--Özgür--Xie (2017, pp. 2254--2277), and Liu--Özgür (2020, pp. 5650--5661).
  - Properly positioned against Kim (2007), Tandon--Ulukus (2010), Mondelli--Hassani--Urbanke (2019), Wu--Özgür--Xie (2017), Barnes--Wu--Özgür (2017), Wu--Barnes--Özgür (2019), Liu--Özgür (2020), and El Gamal--Gohari--Nair (2022).
- **Standalone & Agentic T-IT formatting check:**
  - Verified `\documentclass[12pt,draftclsnofoot,onecolumn,journal]{IEEEtran}` + `\usepackage{newtxtext}`, no `amsthm`, no `\tableofcontents`, `\IEEEPARstart`, 217-word single-paragraph abstract (no refs/cites/displayed equations), `IEEEkeywords`, `\bibliographystyle{IEEEtran}`, 16/16 BibTeX entries cited, zero codebase/catalog leakage.
  - Eliminated all 17 initial overfull hboxes; clean compilation with 0 errors and 0 warnings.

### Round 2 (2026-12-02, Pass 2 — Independent Fresh-Context Adversarial Referee)
- **Line-by-line mathematical re-verification (analytic + 50-digit `mpmath.iv` / exact rational Python verification):**
  - **Lemma 1 (Concavity & super-letter CF achievability):** Verified all finite-$n$ concatenation inequalities ($M_a M_b$, $M_{0a} M_{0b}$ including $R_{0a}=0$ edge case), right-limit concavity $D(x) = C(W, x)$ on $(0, \infty)$, and super-channel padding argument. Clean.
  - **Theorem 1 & Remarks 1--2:** Independently verified $\mathcal{N}(\mu-u)/(\alpha w^2)$ and $g''(t)$ to $< 4 \times 10^{-48}$ across grids of $(p, \pi, t)$; verified SOS identity in Step 2 ($k^3+k^2 \le 1$, $p_0 \approx 0.122561$), Subcase 3A integral ($\frac{2048}{1331} < 2$), Subcase 3B quadratic ($\frac{83}{1000} + \frac{48}{25}z - \frac{93}{25}z^2$, evaluating to $\frac{83}{1000}$ at $z=0$ and $\frac{113}{1000}$ at $z=1/2$), Dobrushin log-odds TV bound (Remark 1), and the exact sign-change threshold $z^3 - 3z^2 - 3z + 3 = 0$ ($p^* \approx 0.093760196$: $\max G > 0$ at $p = 0.09375$ and $\max G < 0$ at $p = 0.09377$, Remark 2). Clean.
  - **Theorem 2 & Table I:** Verified independence $B \perp (U, Y^n, \mathcal{C})$ and $A_{\mathrm{false}} \perp (U, X(U), N_1^n, N_2^n)$, Jensen channel-resolvability bound, lower/upper tail bounds, and Term 1/2/3 bounds. **Caught & fixed two issues:**
    1. *Binary entropy monotonicity gap in Theorem 2:* Applying $h(\Pr(J \neq U \mid B=1)) \le h(2^{-cK})$ in Term 1 and Term 3 requires $2^{-cK} \le 1/2$, i.e., $K \ge \lceil 1/c \rceil$ (not any $K \ge 1$ when $p > 1/3$). Fixed in `main.tex` (Construction and Conclusion of Theorem 2).
    2. *Table I reproducibility specification:* Evaluating \eqref{eq:T1} and \eqref{eq:T3b} literally (with $n\delta - 1$ and $2^{-cK}$) gives slightly smaller slopes (e.g., $0.736385$ vs.\ $0.746093$ at $p=0.05$), whereas retaining exact $\log_2 M - n(1-h(p))$ and the exact union bound $q_f := M \cdot 2^{-n} \sum_{w=0}^{w_n} \binom{n}{w}$ (both already established in the proof) certifies all 6 rows of Table I with strict outward rounding (`0.746163 > 0.746093`, `0.608340 > 0.608112`, `0.835455 > 0.835168`, `0.873080 > 0.873039`, `0.739407 > 0.738817`, `0.394752 > 0.392737`, and all 6 $R_0^{\min}$ lower bounds and $s_p$ upper bounds). Clarified the paragraph introducing Table I in `main.tex`.
  - **Theorem 3 & Remark 3:** Verified every explicit constant and inequality across $p \in \{0.01, 0.05, 0.1, 0.25, 0.4, 0.49, 0.499\}$ and verified Remark 3's $n = \Theta(\delta^{-3}) \implies O(R_0/\log_2(1/R_0))$ scaling. **Caught & fixed one boundary pedantry:** Condition (1) gives $t_0 \in [\frac{p+t_{\min}}{2}, p)$ (closed left endpoint, attained at $p=0.49$), not open $(\frac{p+t_{\min}}{2}, p)$. Fixed in `main.tex`.
  - **Theorem 4 & Remark 4:** Verified every rational fraction in Part (a) (`801/640000`, `7/12030`, `1411603/769920000`, `1437601/772312803`, difference `1848743585199/66068785920640000 > 2.7982e-5`, rational bits $> 3.9974e-5$, exact gap `6.012107...e-5 > 6.012e-5`) and Part (b) (`R0(2/5) = 0.25888913...`, exact rational-entropy identity, gap `0.00287933379... > 0.002879333`). Confirmed Remark 4's formal-verification claims match the Lean 4 proof accurately.
  - **Theorem 5 & Corollary 1:** Verified every Markov chain, conditional independence, and index in Steps 1--4 and verified the dithered cascaded-BSC reduction in Corollary 1. Clean.
  - **Section VI & Table II:** Independently verified all 12 rows of Table II (`[2,1]` Rep, `[3,2]` SPC, `[7,3]` Simplex, `[16,7]` Ext. BCH via 25-digit `mpmath.iv` FWHT, and $L$-bit repetition codes up to $L=749$), $p_{\mathrm{rep},2}^* \in [0.32177331436, 0.32177331437]$, and the $188.603 \times s_{0.49} > 188.5 \times s_{0.49}$ claim. **Caught & fixed one ambiguity and two prose/precision points:**
    1. *Noisy-ML relay definition (Section VI.A):* Replaced the ambiguous parenthetical with the exact formula $p_0(e) = (1 - q) P_{\mathrm{ML}}(0 \mid e) + q / M$ (which reproduces the `[3,2]` SPC and `[7,3]` Simplex rows of Table II to all 7 digits).
    2. *Section VI.B phrasing:* Fixed "By contrast, on the symmetric binary erasure channel..." to "For instance, on the symmetric binary erasure channel...".
    3. *Conclusion open question 1:* Replaced the unverified quantitative claim that existing converses "yield $-O(R_0^2)$" with the honest, accurate statement that they "leave a substantial second-order gap to this lower bound as $R_0 \to 0^+$".
- **Primary-source literature & BibTeX audit:**
  - Checked all references against DBLP / IEEE Xplore / Springer primary metadata and scanned relay error-exponent and opportunistic-relaying literature (confirming novelty of $C'_{\mathrm{BSC}}(p, p, 0^+) = 1$, the universal CF ceiling $s_p$, and universal CF suboptimality on the symmetric BSC primitive relay channel).
  - **Caught & fixed two genuine BibTeX metadata errors + added one missing converse reference:**
    1. `LiuOzgur20`: Corrected pages `5650--5661` $\to$ `5448--5455` (confirmed via DBLP `journals/tit/LiuO20` and IEEE Xplore DOI `10.1109/TIT.2020.3008599`).
    2. `PolyanskiyWu17`: Corrected booktitle `Convexity, Concentration and Discrete Structures` $\to$ `Convexity and Concentration` and pages `289--305` $\to$ `211--249` (Springer IMA Vol. 161, 2017).
    3. Added `Xue14` (F. Xue, *IEEE Trans. Inf. Theory*, vol. 60, no. 8, pp. 4786--4798, Aug. 2014) in Section I for complete converse-literature attribution.
- **Compilation & standalone re-audit:**
  - Automated audit: 217-word single-paragraph abstract (0 cites, 0 refs, 0 display equations), 17/17 BibTeX entries cited (0 uncited, 0 missing), 0 codebase/catalog leakage hits.
  - `tectonic -X compile main.tex --keep-logs` verified: 0 errors, 0 undefined refs/citations, 0 hyperref bookmark warnings, 0 BibTeX warnings (`main.blg` clean), 0 overfull hboxes; logs removed and final `main.pdf` (231.9 KiB) freshly compiled.

## Known Limitations / Open Checks

- Independent human expert verification of all proofs and supplementary verification scripts, final author attribution, and editorial sign-off are mandatory prior to external Agentic T-IT / arXiv submission.

## Concrete Next Steps

1. Register `primitive-bsc-relay-disproof` in `build.py` and run `python3 build.py` to publish the manuscript entry on the site.
2. Obtain independent human author verification of all proofs and verification scripts, finalize the author list, and approve the Acknowledgment before external journal submission.

Policy update (2026-12-02): human sign-off is no longer part of the process (AI (Agentic) Transactions on Information Theory).
