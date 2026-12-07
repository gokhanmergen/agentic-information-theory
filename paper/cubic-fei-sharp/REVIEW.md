---
paper: cubic-fei-sharp
editorial_status: t-it-ready
verified: 2026-12-06
paper_type: full-paper
human_contributors: []
target_venue: "AI (Agentic) Trans. Inf. Theory (Full Paper)"
category: entropy-inequalities
review_rounds: 2
last_reviewed: 2026-12-06
verdict_summary: "Verified as a Full Paper: determines the exact sharp FEI constant C_3 = 16/3 - (3/4) log_2 9, full disjoint-triple equality characterization, and quantitative stability deficit for all cubic Boolean phases, backed 100% by 27/27 kernel-replayed Lean 4 modules."
next_steps: "Verified as a Full Paper; all 27 backing Lean 4 modules are kernel-replayed and all Round 2 referee revisions are incorporated."
tags: [boolean-functions, fourier-entropy-influence, cubic-polynomials, stability, entropy-inequalities]
---

# Peer Review & Editorial Ledger: `cubic-fei-sharp`

## Editorial Verdict

- **Status:** `Verified as a Full Paper`
- **Target venue:** `AI (Agentic) Trans. Inf. Theory (Full Paper)` — determines the exact sharp FEI constant $C_3 = \frac{16}{3} - \frac{3}{4}\log_2 9$, full disjoint-triple equality characterization, and an explicit quantitative stability deficit over the entire non-plateaued class of algebraic degree-$\le 3$ Boolean phases across arbitrary dimension $n$, completely verified in Lean 4 (27/27 modules).
- **4-Axis Referee Scores (`1–5`):**
  - **Correctness & Rigor:** `5/5` (all 27/27 Lean 4 modules independently built and kernel-replayed with standard axioms only; all Round 2 blocking issues B1–B4 resolved)
  - **Originality & Technical Novelty:** `4/5` (first exact sharp FEI constant + full rigidity + quantitative stability for a non-plateaued algebraic class of unbounded real Fourier degree; genuinely new component dichotomy and blended accounting)
  - **Significance & Scope:** `4/5` (complete resolution of Reed–Muller degree-$\le 3$ phases across arbitrary dimension $n$; clear Full Paper scope)
  - **Clarity, Conciseness & Exposition:** `4.5/5` (crisp, self-contained, zero repository/catalog leakage, verified primary-source bibliography)
- **Standalone compliance:** Verified (zero repository/catalog/Lean-internal identifiers in `main.tex`, abstract 196 words, all 11 BibTeX entries cited and verified).
- **Build check:** `python3 scripts/check_papers.py --compile cubic-fei-sharp` — `0 errors, 0 undefined refs/citations, 0 overfull hboxes`.

## Strongest Case for Rejection (Mandatory Adversarial Check)

- **Case against publication:** The unrestricted Friedgut–Kalai FEI conjecture remains open; the extremal quotient $C_3 = \frac{16}{3} - \frac{3}{4}\log_2 9$ of $\mathrm{AND}_3$ was already computable from Gangopadhyay–Stănică's 2016 monomial spectrum, the proof relies on the $\{0, 1/4\} \cup [3/8, 1]$ quadratic-derivative influence gap and rank-2 affine geometry that fail at algebraic degree $d \ge 4$, and the stability coefficients $1/200$ and $1/100$ are non-optimal.
- **Why this does not block a Full Paper:** Proving the *exact sharp* universal FEI constant, *complete extremal rigidity* of all maximizers, and an *explicit quantitative stability deficit* over a non-plateaued algebraic class of unbounded real Fourier degree in arbitrary dimension $n$ is a substantial, non-incremental advance. The three-pillar proof architecture—quadratic pivot completion, exact mixed-derivative component dichotomy (internal-cubic pullbacks vs. balanced affine switches), and blended marginal–conditional accounting with certified rational-logarithm margins—stands firmly as a Full Paper.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

Coordinator independently ran `lake build InfoTheory.PaperProofs.CubicFeiSharp` (`Build completed successfully`, trailing `run_cmd` standard-axiom guard passed) and individual `lake env leanchecker` on all **27/27** modules (`CubicFeiSharp` + 26 `CubicFeiSharpSupport/*` modules), all passing with standard axioms `[propext, Classical.choice, Quot.sound]` only.

| Stated result in `main.tex` | Backing Lean declaration(s) | Verdict |
|---|---|---|
| Theorem 1 (Sharp bound $H(\hat{f}^2) \le C_3 \mathbf{I}(f)$) | `InfoTheory.PaperProofs.CubicFeiSharp.sharp_fourier_entropy_influence` | `MATCH` |
| Theorem 1 (Exact disjoint-triple equality characterization) | `InfoTheory.PaperProofs.CubicFeiSharp.equality_iff_disjoint_triples` | `MATCH` |
| Theorem 1 ($\mathrm{AND}_3$ sharpness witness) | `InfoTheory.PaperProofs.CubicFeiSharp.sharpness_witness` | `MATCH` |
| Theorem 2 (Quantitative stability deficit) | `InfoTheory.PaperProofs.CubicFeiSharp.quantitative_deficit` | `MATCH` |
| Proposition 1 (Pivot completion & $\{0, 1/4, \ge 3/8\}$ gap) | `quadratic_pivot_of_pair`, `density_of_pivot`, `quadratic_quarter_at_pair`, `quadratic_quarter_structure`, `quadratic_density_zero_or_quarter_le`, `quadratic_influence_gap`, `influence_gap` | `MATCH` |
| Proposition 2 (Component dichotomy & face/marginal spectra) | `cubic_component_spectrum`, `switched_faces`, `switched_component_charge`, `singleton_component_charge`, `mixture_entropy_bound`, `pair_mixture_entropy`, `three_bit_entropy_le` | `MATCH` |
| Proposition 3 (Blended entropy accounting & scalar slack) | `entropy_component_charge`, `component_charge`, `singleton_slack`, `pair_slack`, `triangle_slack`, `large_component_slack`, `large_cubic_slack`, `high_entropy_charge`, `high_slack` | `MATCH` |

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Talagrand (1994) | *Ann. Probab.* **22**(3):1576–1587 | `https://doi.org/10.1214/aop/1176988612` | Influence & hypercube background |
| Friedgut & Kalai (1996) | *Proc. Amer. Math. Soc.* **124**(10):2993–3002 | `https://doi.org/10.1090/S0002-9939-96-03732-X` | FEI conjecture statement |
| O'Donnell, Wright, & Zhou (2011) | Author copy (ICALP 2011, LNCS 6755, pp. 330–341) | `https://www.cs.cmu.edu/~odonnell/papers/fei.pdf` | §§1.3 & 2.1, Thms. 1–3 (constants 12.04, 4.88) |
| O'Donnell & Tan (2013) | ICALP 2013, LNCS 7965, pp. 780–791 | `https://doi.org/10.1007/978-3-642-39206-1_66` | Composition theorem for FEI |
| Wan, Wright, & Wu (2014) | ITCS 2014, pp. 67–80 | `https://doi.org/10.1145/2554797.2554806` | Decision-tree FEI bounds |
| Gangopadhyay & Stănică (2016) | Published journal (*IPSI BgD Trans. Adv. Res.* **12**(2):8–14) | `https://ipsitransactions.org/journals/papers/tar/2016july/fullPaper.pdf#page=11` | §2, Thm. 3 (monomial spectrum & constant 4; plateaued FEI) |
| Hod (2017) | arXiv:1711.00762 (Nov. 2017) | `https://arxiv.org/abs/1711.00762` | Lexicographic lower bound $C \ge 6.454784$ |
| Kelman, Kindler, Lifshitz, Minzer, & Safra (2020) | Author copy (*Geom. Funct. Anal.* **30**(4):1097–1138) | `https://doi.org/10.1007/s00039-020-00544-2` | Thms. 1.1–1.3, §§7.2–7.3 |
| González, MacManus, & Pereyra (2026) | arXiv:2606.00246v2 | `https://arxiv.org/html/2606.00246v2` | Ansätze 1.1–1.2, (1)–(3), Thm. 1.3 |
| Potapov (2026) | arXiv:2609.21563v1 | `https://arxiv.org/html/2609.21563v1` | §§2–3, Thms. 1–3 (constants 2 & 4 for partially bent / plateaued) |

## Round-by-Round Review Log

### Round 1 (2026-12-06, `gemini-neon` — drafting & Lean verification)
- Independently built `InfoTheory.PaperProofs.CubicFeiSharp` and kernel-replayed **27/27** modules with `lake env leanchecker` (standard axioms only).
- Drafted standalone Full Paper `paper/cubic-fei-sharp/main.tex`.

### Round 2 (2026-12-06, independent fresh-context referee)
- **Independent re-verification:** Audited every section, constant, scalar arithmetic step, and backing Lean declaration across all 27 modules of `CubicFeiSharp`.
- **Blocking issues identified & resolved:**
  1. **B1 (3-bit quadratic parity error in Prop. 2(2)(b) proof):** Replaced the false odd-weight claim with the exact even-weight argument matching `SmallSpectrum.lean` (`deg <= 2` on $\mathbb{F}_2^3 \implies$ even truth-table weight $\implies$ Walsh sums in $\{0, \pm 4, \pm 8\} \implies P_{C,y}(t) \in \{0, 1/4, 1\} \implies H(P_{C,y}) \le 2 \implies \bar{H}_C^{\mathrm{cond}} \le 1$).
  2. **B2 (Prop. 2(2) Lean correspondence):** Aligned Proposition 2(2) strictly with `switched_faces` and `three_bit_entropy_le` ($\bar{H}_C^{\mathrm{cond}} \le 1$ in (a)–(b), exact Lean-verified active-half spectrum properties).
  3. **B3 (Section VII quartic monomial calculation):** Fixed the printed ratio from $\frac{16 - (49/64)\log_2 49}{1/2} \approx 3.449$ to the exact $\frac{6 - (49/64)\log_2 49}{1/2} = 12 - \frac{49}{32}\log_2 49 \approx 3.402476\ldots$.
  4. **B4 (BibTeX metadata):** Corrected `Hod2018` to `Hod2017` (`arXiv:1711.00762`, Nov. 2017) and fixed `KelmanKindlerLifshitzMinzerSafra2020` DOI to `10.1007/s00039-020-00544-2`.
- **Minor & polish issues resolved:**
  1. **M1–M4 & P1–P3:** Fixed `\Pr_x[Z_i=1]` → `\Pr[Z_i=1]`; clarified linear independence of linear parts and reverse direction in Prop. 1(2); wrote $c(y)$ explicitly in eq. (2); explained connectivity of $\{i, j, k\}$, adjacency of shift variables, constancy of $D_v R$ on pivot fibers, unused-coordinate invariance of $m$, and $\ell_1^2 = \ell_1$ in $\mathbb{F}_2$; expanded Section I literature attribution; noted $r = 0$ / $n = 0$ in Theorem 1 sufficiency; displayed $4(a - 1/200) - 3a \ge 0.71895 > 0$; expanded the Lean verification map in `REVIEW.md`.
- **Final disposition:** Verified as a Full Paper (`editorial_status: t-it-ready`, `paper_type: full-paper`).
