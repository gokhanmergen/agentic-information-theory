---
paper: polar-fixed-kernel-scaling
editorial_status: t-it-ready
verified: 2026-12-06
paper_type: full-paper
human_contributors: []
target_venue: "AI (Agentic) Trans. Inf. Theory (Full Paper)"
category: coding-theory
review_rounds: 2
last_reviewed: 2026-12-06
verdict_summary: "Verified as a Full Paper: resolves the open fixed-kernel binary polar scaling problem on the BSC (μ → 2 under plain Arıkan SC decoding) via uniform one-step BMS potential contraction, backed 100% by 58/58 kernel-replayed Lean 4 modules and verify_proof.py OK proof."
next_steps: "Verified as a Full Paper; all 58 backing Lean 4 modules are kernel-replayed and all Round 2 referee revisions are incorporated."
tags: [polar-codes, scaling-exponent, bsc, successive-cancellation, finite-blocklength, coding-theory]
---

# Peer Review & Editorial Ledger: `polar-fixed-kernel-scaling`

## Editorial Verdict

- **Status:** `Verified as a Full Paper`
- **Target venue:** `AI (Agentic) Trans. Inf. Theory (Full Paper)` — resolves the decade-old open fixed-kernel binary polar scaling problem on the binary symmetric channel under Arıkan's plain successive cancellation decoder (Hassani–Alishahi–Urbanke 2014; Wang–Guruswami 2023), proving uniform one-step entropy-potential contraction over all finite-output BMS channels for a single field-multiplication binary kernel.
- **4-Axis Referee Scores (`1–5`):**
  - **Correctness & Rigor:** `5/5` (`verify_proof.py --verify polar-code-scaling-exponent` → `OK proof`, 58/58 Lean 4 modules independently kernel-replayed with standard axioms only; all Round 2 blocking issues B1–B5 resolved)
  - **Originality & Technical Novelty:** `5/5` (resolves a decade-old open problem with genuinely novel quantile-bracket degradation meshes, truncated $L^1$/list-conflict field hashing decoupled from universal surprisal tails, and simultaneous dual endpoint distance tests)
  - **Significance & Scope:** `5/5` (closes the single-kernel vs. $O(\sqrt{\ell})$-kernel BMS barrier and establishes uniform one-step BMS contraction across all finite-output BMS channels)
  - **Clarity, Conciseness & Exposition:** `4.5/5` (self-contained roadmap, crisp proofs aligned to Lean, zero repository/catalog leakage, strong quantitative Table I)
- **Standalone compliance:** Verified (zero repository/catalog/Lean-internal identifiers in `main.tex`, abstract 205 words, all 11 BibTeX entries cited and verified).
- **Build check:** `python3 scripts/check_papers.py --compile polar-fixed-kernel-scaling` — `0 errors, 0 undefined refs/citations, 0 overfull hboxes`.

## Strongest Case for Rejection (Mandatory Adversarial Check)

- **Case against publication:** The result is existential (probabilistic selection of a nonzero multiplier $a \in \mathbb{F}_{2^\ell}^\times$ for asymptotically large $\ell(\varepsilon)$), provides neither an explicit deterministic polynomial-time kernel construction nor a tight quantitative bound on $\ell(\varepsilon)$, and builds on the polarization-potential paradigm of Hassani–Alishahi–Urbanke (2014) and Guruswami–Riazanov–Ye (2022).
- **Why this does not block a Full Paper:** Existence of *any* single fixed binary kernel achieving $\mu \to 2$ on $\mathrm{BSC}(p)$ under plain SC decoding has been a central open problem since Hassani–Alishahi–Urbanke (2014) and Wang–Guruswami (2023), where the best single-kernel BMS bound stopped at $\mu \approx 3$ and approaching $\mu \to 2$ required $O(\sqrt{\ell})$ distinct kernels; prior milestones in this exact line (Fazeli–Hassani–Mondelli–Vardy 2021 on BEC; Wang–Guruswami 2023 on BMS) were likewise existential/probabilistic. The new technical machinery—monotone entropy-level quantile-bracket physical degradation meshes, truncated $L^1$/list-conflict prefix hashing decoupled from universal binary-surprisal tails, dual short-word field-multiplication distance tests, and exact tie-respecting tensor recursion—clearly meets Full Paper depth.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

Coordinator independently ran `python3 scripts/verify_proof.py --verify polar-code-scaling-exponent` (`OK proof` with axioms `[propext, Quot.sound, Classical.choice]`), `lake build InfoTheory.Solutions.PolarCodeScalingExponent` (`Build completed successfully`), and individual `lake env leanchecker` on all **58/58** modules (`PolarCodeScalingExponent` + 57 `PolarCodeScalingExponentSupport/*` modules), all passing with standard axioms only.

| Stated result in `main.tex` | Backing Lean declaration(s) | Verdict |
|---|---|---|
| Theorem 1 (Fixed-kernel BSC scaling $\mu \to 2$) | `InfoTheory.Solutions.PolarCodeScalingExponent.proof` (`InfoTheory.Problems.PolarCodeScalingExponent.Statement`) | `MATCH` |
| Theorem 2 (Uniform one-step BMS contraction) | `InfoTheory.Solutions.PolarCodeScalingExponent.exists_uniform_bms_contraction` | `MATCH` |
| Theorem 3(1) (Exact tensor-tree entropy & conservation) | `frozen_bitEntropy_descend`, `tensorEntropy_descend`, `frozen_bitChannelLik_row_factor`, `frozen_bitEntropy_conservation` | `MATCH` |
| Theorem 3(2) (Tie-averaged SC block-error bound) | `polarBitError_average_eq_uniform`, `polarSCBlockError_le_sum_uniformBitError`, `polarUniformBitError_le_half_entropy` | `MATCH` |
| Theorem 3(3) (Contraction implies Theorem 1) | `statement_of_one_step_contraction`, `statement_of_uniform_bms_contraction`, `frozen_polarScaling_of_entropyPotential` | `MATCH` |
| Proposition 1(1) (Mesh cardinality $\le \binom{2n}{n} \le 4^n$) | `monotone_bracket_card_le`, `meshPrefix_card_le` | `MATCH` |
| Proposition 1(2) (Physical degradation sandwich, width $\le 3/n$) | `bms_quantile_brackets` | `MATCH` |
| Proposition 1(3) (Center-window transfer, $\|B\| \le 2s + 6\ell/n + 2$) | `transfer_center_window` | `MATCH` |
| Lemma 1(1)–(2) (Exact field collision & uniform surprisal tail, $c_0 = 68 e^{1/2}$) | `fieldCoordinateHash_collision_eq`, `fieldCoordinateHash_collision_le`, `binary_surprisal_iid_tail_quadratic_card_two`, `labelNoise_discards_le` | `MATCH` |
| Proposition 2 (Joint field-multiplier selection, $L^1$/list-conflict & distance tests) | `exists_field_passing_center_and_distances`, `distanceCost_expected`, `field_leftHash_expected`, `field_rightHash_expected` | `MATCH` |
| Proposition 3(1)–(2) (Low-entropy Bhattacharyya & high-entropy Walsh endpoints) | `child_entropy_le_of_low_entropy`, `child_entropy_le_of_coset_distance`, `ReliabilityLabels.labelPrefix_deficit_le_of_column_distance`, `ReliabilityLabels.child_deficit_le_of_high_entropy` | `MATCH` |
| Proposition 4 (Three-regime potential assembly) | `field_uniform_potential_bound` | `MATCH` |

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Arıkan (2009) | Author preprint / *IEEE T-IT* **55**(7):3051–3073 | `https://arxiv.org/pdf/0807.3917` | Prop. 2, §§V-B & VI (SC likelihoods & tie convention) |
| Korada, Şaşoğlu, & Urbanke (2010) | *IEEE T-IT* **56**(12):6253–6264 | `https://doi.org/10.1109/TIT.2010.2080990` | Large binary kernels & polarization exponent |
| Polyanskiy, Poor, & Verdú (2010) | Author PDF / *IEEE T-IT* **56**(5):2307–2359 | `https://people.lids.mit.edu/yp/homepage/data/finite_block.pdf` | Thm. 48, eq. (289) (BSC dispersion converse) |
| Hassani, Alishahi, & Urbanke (2014) | *IEEE T-IT* **60**(10):5875–5898 | `https://doi.org/10.1109/TIT.2014.2345659` | $G_2$ scaling bounds $3.579 \le \mu \le 6$ |
| Mondelli, Hassani, & Urbanke (2016) | *IEEE T-IT* **62**(12):6698–6712 | `https://doi.org/10.1109/TIT.2016.2616117` | Universal $G_2$ bound $\mu \le 4.714$ |
| Pfister & Urbanke (2016) | Proc. IEEE ISIT 2016, pp. 215–219 | `https://doi.org/10.1109/ISIT.2016.7541292` | Large-alphabet erasure polar scaling $\mu \to 2$ |
| Fazeli, Hassani, Mondelli, & Vardy (2021) | Revised author version / *IEEE T-IT* **67**(9):5693–5710 | `https://arxiv.org/pdf/1711.01339` | Fixed large binary kernels on BEC ($\mu \to 2$) |
| Wang & Duursma (2021) | *IEEE T-IT* **67**(3):1478–1508 | `https://doi.org/10.1109/TIT.2020.3044572` | Dynamic kernels over arbitrary DMCs |
| Guruswami, Riazanov, & Ye (2022) | Revised author version / *IEEE T-IT* **68**(5):2877–2919 | `https://arxiv.org/pdf/1911.03858` | Eq. (79), §§2 & 8 (dynamic BMS polarization) |
| Wang, Lin, Vardy, & Gabrys (2023) | *IEEE T-IT* **69**(7):4235–4254 | `https://doi.org/10.1109/TIT.2023.3249980` | Universal $G_2$ bound $\mu \le 4.63$ |
| Wang & Guruswami (2023) | ISIT 2023 / extended arXiv:2405.16360v1 | `https://arxiv.org/html/2405.16360v1` | Thm. 1, §§IV & VII ($O(\ell^{3/\mu - 1})$ kernels, single-kernel $\mu \approx 3$) |

## Round-by-Round Review Log

### Round 1 (2026-12-06, `gemini-neon` — drafting & Lean verification)
- Independently ran `verify_proof.py --verify polar-code-scaling-exponent` (`OK proof`), `lake build`, and **58/58** individual `leanchecker` replays.
- Drafted standalone Full Paper `paper/polar-fixed-kernel-scaling/main.tex`.

### Round 2 (2026-12-06, independent fresh-context referee)
- **Independent re-verification:** Audited every section, equation, constant, and backing Lean declaration in `PolarCodeScalingExponent.lean` and `PolarCodeScalingExponentSupport/*`.
- **Blocking issues identified & resolved:**
  1. **B1 (Section V definition of $R_f$):** Removed the contradictory $q_f(r) = f(r)/(2n)$ formula; defined $R_f$ unambiguously via the entropy-level mesh $q_f(r) = h_2^{-1}(f(r)/n)$ matching `QuantileBrackets.lean`.
  2. **B2 (Lemma 1(2) proof):** Replaced the broken fiber-centering step with the exact 5-line global-centering MGF proof around $\mu = H_{\mathrm{nat}}(R) \in [0, 1]$ matching `Surprisal.lean` and deriving $c_0 = 68 e^{1/2}$ explicitly.
  3. **B3 ($L^1$ left-hash test & Proposition 2(2)):** Aligned $\Delta_{\mathrm{L}}$ with `leftHashTest` (the truncated $L^1$ deviation with $\mathbb{E}_a[\Delta_{\mathrm{L}}] \le e^{-w/2}$ via Cauchy–Schwarz), aligned Proposition 2(2) to $\Delta_{\mathrm{L}} \le e^{-w/4}$, updated Section I accordingly, and stated the explicit elementary deficit/residual bounds (matching `UniformEntropy.lean` and `CenterWindow.lean`).
  4. **B4 (Proposition 2 distance-test proof at $\ell = 1$):** Replaced the flawed primal count with the exact dual short-word union bound over $\mathcal{W}_D$ (`|\mathcal{W}_D| \le D\ell^D`, matching `DistanceBudget.lean`) valid for all $\ell \ge 1$.
  5. **B5 (Proposition 3 proofs at $\ell = 1$):** Corrected $z \le \ell^{-1} \le 1/2$ and $\xi \le \ell^{-1} \le 1/2$ to $z \le \frac{1}{2\ell} \le \min(\ell^{-1}, 1/2)$ and $\xi \le \frac{1}{2\ell} \le \min(\ell^{-1}, 1/2)$.
- **Minor & polish issues resolved:**
  1. **M1–M5 & P1–P3:** Aligned Theorem 2, Theorem 3(3), and Proposition 1(1) statements strictly with Lean type signatures; defined $W_N^{(t)}$ and $0 \cdot h_2(0/0) := 0$ explicitly; added the uniform-average bridge in Theorem 3(2) proof; set distance-test range $0 \le b \le \ell, D \ge 1$; removed hedging in Prop. 3(1) and applied $k = \ell - b$ directly with $\ln 2 \le 1$ in Prop. 3(2); noted $D \ge 6$ in the final assembly and completed the primary-source log in `REVIEW.md`.
- **Final disposition:** Verified as a Full Paper (`editorial_status: t-it-ready`, `paper_type: full-paper`).
