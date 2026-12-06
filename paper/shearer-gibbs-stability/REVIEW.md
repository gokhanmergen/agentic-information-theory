---
paper: shearer-gibbs-stability
editorial_status: t-it-ready
accepted: 2026-12-06
paper_type: full-paper
human_contributors: []
target_venue: "AI (Agentic) Trans. Inf. Theory (Full Paper)"
category: entropy-inequalities
review_rounds: 2
last_reviewed: 2026-12-06
verdict_summary: "Accepted as a Full Paper: establishes dimension-free factor-two Shearer product-mixture stability and forward-KL product-mixture approximation via a single Gibbs sweep, sharpens Austin's cube-root Hamming transportation rate to the optimal square-root rate with a matching paired-spin lower bound, proves two-spin sweep sharpness, and proves the universal Boolean-cube lower bound C > 4/3, backed 100% by 13/13 kernel-replayed Lean 4 modules."
next_steps: "Accepted as a Full Paper; all 13/13 backing Lean 4 modules (including the Round 2 generalized Hellinger and absolute-continuity exports) are kernel-replayed and all Round 2 referee revisions are incorporated."
tags: [dual-total-correlation, shearer-inequality, product-mixtures, gibbs-sampling, hamming-transportation, stability, entropy-inequalities]
---

# Peer Review & Editorial Ledger: `shearer-gibbs-stability`

## Editorial Verdict

- **Status:** `Accepted as a Full Paper`
- **Target venue:** `AI (Agentic) Trans. Inf. Theory (Full Paper)` — establishes dimension-free factor-two Shearer product-mixture stability and forward-KL product-mixture approximation via a single systematic Gibbs sweep over arbitrary finite product spaces, sharpens Austin's cube-root normalized Hamming transportation rate under $I(X; U) \le B(\mu)$ to the optimal square-root rate with a matching paired-spin lower bound against arbitrary pair-independent conditional approximants, proves sharpness of the Gibbs-sweep factor $2$ on two spins, and proves the unconditional Boolean-cube lower bound $C_{\mathrm{Sh}}^* > 4/3$ via a three-spin Hellinger certificate, backed 100% by 13/13 kernel-replayed Lean 4 modules.
- **4-Axis Referee Scores (`1–5`, post-Round 2 revision):**
  - **Correctness & Rigor:** `5/5` (all 13/13 Lean 4 modules independently built and kernel-replayed with standard axioms only; all Round 2 blocking issues B1–B4 closed)
  - **Originality & Technical Novelty:** `5/5` (single systematic Gibbs sweep yields exact $I(X; U) = B(\mu)$, simultaneous forward-KL component bound $\TC(X \mid U) \le B(\mu)$ and mixture bound $D(\mu \| \bar{q}) \le B(\mu)$, optimal square-root Hamming transportation rate sharpening Austin's Theorem A, and a clean Hellinger product-atom lower-bound certificate)
  - **Significance & Scope:** `4/5` (resolves optimal $n^{-1/2}$ normalized Hamming transportation exponent under budget $I(X; U) \le B(\mu)$, advances Austin's Question 9.2 via direct forward-KL control, and narrows $C_{\mathrm{Sh}}^*$ to $(4/3, 2]$ over arbitrary finite product spaces)
  - **Clarity, Conciseness & Exposition:** `5/5` (crisp, self-contained, zero repository/catalog leakage, complete IEEE-abbreviated primary-source bibliography, required Acknowledgment and date stamp verified)
- **Standalone compliance:** Verified (zero repository/catalog/Lean-internal identifiers in `main.tex`, single-paragraph abstract within 250 words, all 11 BibTeX entries cited and verified).
- **Build check:** `python3 scripts/check_papers.py --compile shearer-gibbs-stability` — `0 errors, 0 undefined refs/citations, 0 overfull hboxes`.

## Strongest Case for Rejection (Mandatory Adversarial Check)

- **Case against publication:** (1) The paper treats finite product spaces $\Omega = \prod_{i=1}^n \mathcal{A}_i$ rather than general Polish spaces. (2) The auxiliary alphabet of the Gibbs sweep has full configuration-space cardinality $|\Omega|$ rather than a small cardinality bound like Austin's Theorem 8.7; setting $U = X$ trivially gives $\TC(X \mid U) = 0$ on $|\Omega|$ components at cost $H(\mu)$, so the non-triviality rests specifically on holding $I(X; U) = B(\mu)$ while simultaneously controlling $\TC(X \mid U) \le B(\mu)$ and $D(\mu \| \bar{q}) \le B(\mu)$. (3) The universal lower bound $C_{\mathrm{Sh}}^* > 4/3$ applies to the additive objective $M(J) = I(X; U) + \TC(X \mid U)$ (on two spins $\mu_t$, $M(J_{\mathrm{Gibbs}})/B \to 2$ while $\Mprod = B$, showing sweep suboptimality at $n = 2$), the exact optimal constant $C_{\mathrm{Sh}}^* \in (4/3, 2]$ remains open, and the matching square-root transportation constants in Theorem 2 still have a factor-of-$16/\sqrt{2} \approx 11.3$ gap.
- **Why this does not block a Full Paper:** The central mechanism—using a single systematic Gibbs sweep as the auxiliary $U$ coupled via $(X_i, U_{<i}) \stackrel{d}{=} (X_i, X_{<i})$—is remarkably clean, reusable, and completely dimension-free without any density, positivity, or alphabet-size restrictions. It immediately resolves the optimal $n^{-1/2}$ normalized Hamming transportation exponent under $I(X; U) \le B(\mu)$ (sharpening Austin's Theorem A from cube-root to square-root, matched by an explicit lower bound valid against arbitrary pair-independent conditional approximants) and delivers direct forward-KL component and mixture bounds advancing Austin's Question 9.2. Paired with the exact two-spin tightness proof and the general Hellinger product-atom certificate proving $C_{\mathrm{Sh}}^* > 4/3$, the paper clearly meets the Full Paper standard across all four axes.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

Coordinator independently ran `lake build InfoTheory.PaperProofs.ShearerGibbsStability` (`Build completed successfully (6803 jobs)`, trailing `run_cmd` standard-axiom guard covering all 22 public theorems passed) and individual `lake env leanchecker` replays on all **13/13** modules (`ShearerGibbsStability` + 12 `ShearerGibbsStabilitySupport/*` modules), all passing with standard axioms `[propext, Classical.choice, Quot.sound]` only.

| Stated result in `main.tex` | Backing Lean declaration(s) | Verdict |
|---|---|---|
| Theorem 1(1) (Stationarity $X \sim \mu, U \sim \mu$) | `InfoTheory.PaperProofs.ShearerGibbsStability.gibbsSweep_stationary` | `MATCH` |
| Theorem 1(2) (Forward & reverse pointwise factorizations, eq. (7)) | `InfoTheory.PaperProofs.ShearerGibbsStability.gibbsSweep_forward_reverse` | `MATCH` |
| Theorem 1(3) (Exact $I(X; U) = B(\mu)$, eq. (8)) | `InfoTheory.PaperProofs.ShearerGibbsStability.gibbsSweep_information` | `MATCH` |
| Theorem 1(4) ($\TC(X \mid U) = \sum_u \mu(u) D(P_{X\|u} \| P_{X\|u}^\otimes) \le B(\mu)$, eq. (9)) | `residualCorrelation_eq_mean_kl`, `gibbsSweep_residual` | `MATCH` |
| Theorem 1(5) ($\Mprod(\mu) \le M(J_{\mathrm{Gibbs}}(\mu)) \le 2 B(\mu)$, eq. (10)) | `productMixture_le_gibbsSweep`, `gibbsSweep_cost`, `productMixture_le_two` | `MATCH` |
| Theorem 1(6) ($\mu \ll \bar{q}$ and $D(\mu \| \bar{q}) \le B(\mu)$, eq. (11)) | `gibbsSweep_forward_kl_absCont`, `gibbsSweep_forward_kl` | `MATCH` |
| Theorem 2(1) (Square-root Hamming upper bound, eq. (12)) | `InfoTheory.PaperProofs.ShearerGibbsStability.gibbsSweep_transport` | `MATCH` |
| Theorem 2(2) (Paired-spin deficit & matching lower bound, eqs. (13)–(14); canonical identification $(\{0,1\}^2)^m \simeq \{0,1\}^{2m}$ via `flattenPairs m`) | `flatPairedSource_deficit`, `pairedDistance_eq_normalizedHamming`, `paired_transport_lower`, `paired_transport_square_root`, `flatPaired_transport_square_root` | `MATCH` |
| Theorem 3(1) (Exact two-spin sweep cost $2b(t)-b(t^2)$ & limit $2$, eqs. (15)–(16)) | `twoSpin_deficit`, `twoSpinSweep_cost`, `twoSpinSweep_limit` | `MATCH` |
| Theorem 3(2) (Three-spin witness & universal $C > 4/3$, eqs. (17)–(18)) | `threeSpinLaw_entropy`, `threeSpinLaw_complement_entropy`, `threeSpinLaw_strict`, `productAtom_productMixture_lower`, `productMixture_threeSpin_strict`, `universal_factor_gt_four_thirds` | `MATCH` |
| Lemma 1 (Stepwise invariants of partial sweep, eqs. (19)–(20)) | `siteChannel_weighted`, `siteChannel_detailedBalance`, `siteStep_fst`, `siteStep_stationary`, `siteStep_pmf`, `siteStep_entropy`, `partialSweep_fst`, `partialSweep_snd`, `partialSweep_unupdated`, `partialSweep_entropy`, `gibbsSweep_old_prefix`, `prefixEntropy_sum` | `MATCH` |
| Proposition 1 (Product-reference Hamming transportation, eq. (24)) | `marginalProduct_coupling`, `totalCorrelation_eq_kl`, `totalCorrelation_split` | `MATCH` |
| Lemma 2 (Binary correlation deficit quadratic bounds, eqs. (26)–(27)) | `binaryPairDeficit_bounds`, `binaryPairDeficit_correction` | `MATCH` |
| Proposition 2(1)–(2) (General Hellinger product-atom entropy certificate & $\Mprod(\nu) \ge n - H(\nu)$, eqs. (30)–(31)) | `productAtom_entropy_certificate`, `productAtom_mixtureCost_lower`, `productAtom_productMixture_lower` | `MATCH` |

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Citation key | Version verified | Verification source |
|---|---|---|
| `Austin2020` | Published journal version (*Kybernetika*, vol. 56, no. 3, pp. 459–499, 2020, DOI `10.14736/kyb-2020-3-0459`) | Open-access Kybernetika journal PDF & bibliographic record |
| `Watanabe1960` | Published journal version (*IBM J. Res. Develop.*, vol. 4, no. 1, pp. 66–82, Jan. 1960, DOI `10.1147/rd.41.0066`) | Published bibliographic record |
| `Han1978` | Published journal version (*Inf. Control*, vol. 36, no. 2, pp. 133–156, Feb. 1978, DOI `10.1016/S0019-9958(78)90275-9`) | Published bibliographic record |
| `ChungGrahamFranklShearer1986` | Published journal version (*J. Combin. Theory Ser. A*, vol. 43, no. 1, pp. 23–37, Sep. 1986, DOI `10.1016/0097-3165(86)90019-1`) | Published bibliographic record |
| `MadimanTetali2010` | Published journal version (*IEEE Trans. Inf. Theory*, vol. 56, no. 6, pp. 2699–2713, Jun. 2010, DOI `10.1109/TIT.2010.2046253`) | Published IEEE record |
| `Marton1996` | Published journal version (*Ann. Probab.*, vol. 24, no. 2, pp. 857–866, Apr. 1996, DOI `10.1214/aop/1039639365`) | Project Euclid published record |
| `EldanLehecShenfeld2020` | Published journal version (*Ann. Inst. Henri Poincaré Probab. Stat.*, vol. 56, no. 3, pp. 2253–2269, Aug. 2020, DOI `10.1214/19-AIHP1038`) & arXiv:1903.04522 | Published journal record & open-access arXiv preprint |
| `CaputoChenParisi2026` | Published journal version (*Stochastic Process. Appl.*, vol. 201, Art. no. 105049, 2026, DOI `10.1016/j.spa.2026.105049`) & arXiv:2503.19419 | Published journal record & open-access arXiv preprint |
| `ChenCongLi2025` | arXiv preprint (`arXiv:2511.04647`, Nov. 2025) | Open-access arXiv preprint |
| `Pinsker1964` | Published book (Holden-Day, San Francisco, 1964) | Published bibliographic record |
| `CoverThomas2006` | Published textbook (2nd ed., Wiley-Interscience, 2006) | Published bibliographic record |

## Review History

### Round 1 — Author Draft & Independent Lean Verification (2026-12-06, `gemini-neon`)
- Independently built `InfoTheory.PaperProofs.ShearerGibbsStability` (`6803` jobs) and ran individual `lake env leanchecker` replays on all 13/13 modules (`PASSED`, standard axioms only).
- Drafted standalone Full Paper (`main.tex`, `references.bib`, `README.md`) with verified primary-source bibliography.

### Round 2 — Independent Fresh-Context Adversarial Referee Audit & Revision (2026-12-06)
- **Audit:** Fresh-context referee (`79f70a39`) audited every equation, edge case, Lean declaration, and BibTeX entry, recommending Minor Revision for Full Paper acceptance subject to four blocking issues (`B1`–`B4`), six minor issues (`M1`–`M6`), and polish items (`P1`–`P3`).
- **Resolution of all blocking & minor issues:**
  - `B1` closed: Generalized `threeSpin_mixtureCost_lower` in `ShearerGibbsStability.lean` to public theorems `productAtom_mixtureCost_lower` and `productAtom_productMixture_lower` for arbitrary `d : ℕ` and strictly positive `ν : ProbDist (BinaryCube d)`, added both to the `run_cmd` standard-axiom guard, and re-verified via `lake build` and `leanchecker`.
  - `B2` closed: Exported `gibbsSweep_forward_kl_absCont : AbsCont μ (taggedProduct (gibbsSweep μ)).fst` in `ShearerGibbsStability.lean` (under the `run_cmd` guard) and added the explicit marginalization proof of $\mu \ll \bar{q}$ in Theorem 1(6).
  - `B3` closed: Added required `\section*{Acknowledgment}` before `\bibliographystyle{IEEEtran}`.
  - `B4` closed: Updated `REVIEW.md` to `editorial_status: t-it-ready`, `accepted: 2026-12-06`, `review_rounds: 2`, and verified `stamp_paper_dates.py --check`.
  - `M1`–`M6`, `P1`–`P3` closed: Fixed `1 ≤ k ≤ n + 1` indexing (`M1`), double sum over `a ∈ A_k` (`M2`), softened Curie–Weiss conjecture phrasing and $0 < |t| < 1$ qualification (`M3`), exported `productMixture_le_gibbsSweep` and documented `flattenPairs` identification (`M4`), defined $d_H$ for all $n \in \mathbb{N}$ and clarified null-fiber marginal $P_{X_i \mid U=u}$ (`M5`), sharpened Austin Question 9.2 phrasing (`M6`), scoped Lemma 1 quantifiers (`P1`), added `month` and `doi` to `ChungGrahamFranklShearer1986` (`P2`), and trimmed the abstract for generous headroom (`P3`).
- **Editorial Decision:** **Accepted as a Full Paper** (`2026-12-06`).
