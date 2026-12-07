---
paper: finite-state-channel-capacity
editorial_status: t-it-ready
accepted: 2026-12-06
paper_type: note
authors: ["Leonard MacEachern", "Gökhan Mergen"]
human_contributors: ["Leonard MacEachern | maceacla | channel construction, mathematical proof, and Lean 4 formalization"]
target_venue: "Note Preprint"
category: channel-capacity
review_rounds: 2
last_reviewed: 2026-12-06
verdict_summary: "Accepted as a Note Preprint (scores 5/4/3/4): constructs an explicit two-state rational one-step indecomposable FSC whose exact renewal capacity strictly exceeds the asymptotic rate of every finite-order Markov input (including non-stationary initializations), resolving the existence remark of Han, Marcus, and Wu (2024, §3); all numbered results are kernel-verified in Lean 4 and passed Pass-2 adversarial referee audit."
next_steps: "None (accepted Note Preprint)."
tags: [finite-state-channels, indecomposable-channels, channel-capacity, markov-inputs, renewal-processes, linear-recurrence]
---

# Peer Review & Editorial Ledger: `finite-state-channel-capacity`

## Editorial Verdict

- **Status:** `Accepted Note Preprint` (`t-it-ready`, `paper_type: note`)
- **Preprint category:** `Note Preprint` — concise, self-contained counterexample resolving the open existence remark of Han, Marcus, and Wu (*Ergodic Theory Dynam. Systems*, 2024, §3) via an explicit two-state rational indecomposable FSC, exact renewal Gibbs variational solution, dyadic-exponent polynomial-root nonrecurrence, and mixture-invariant KL accumulation. Classified as a Note by contribution depth (single engineered counterexample without general-class theory or $M$-dependent convergence rates).
- **4-Axis *IEEE T-IT* Referee Scores (`1–5`, post-Pass-2 revision):**
  - **Correctness & Rigor:** `5/5` (all numbered results Lean-verified via `verify_proof.py --verify`; all Pass-2 scope/wording fixes applied)
  - **Originality & Technical Novelty:** `4/5`
  - **Significance & Scope:** `3/5` (clears Note bar `>= 3/5`)
  - **Clarity, Conciseness & Exposition:** `4/5`
- **Standalone compliance:** Zero repository/catalog leakage verified (`check_papers.py --strict-bib --compile`).
- **Attribution note:** Leonard MacEachern is registered in `contributors/humans.yml` (`maceacla`, Carleton University, ORCID `0009-0006-4396-520X`) and listed as first co-author at the project lead's direction (with non-self-referential contribution disclosure in `\thanks` and `\section*{Acknowledgment}`).

## Strongest Case for Rejection (Mandatory Adversarial Check)

- **Pass-2 adversarial objection:** (i) $W^*$ is a bespoke engineered channel with echoed control bit rather than a canonical physical channel (Ising, trapdoor, or noisy ISI); (ii) Marcus, Petersen, and Williams (1984) proved finite-order nonattainment in the deterministic input-constrained setting; (iii) Theorem 1 proves pointwise nonattainment ($\forall Q \in \mathcal{M}_M,\, R(W^*, Q) < C(W^*)$) with a non-explicit per-source loss $\delta/L$, without formalizing the compactness step for $\sup_Q R(W^*, Q) < C(W^*)$ or convergence rates in $M$.
- **Why overcome as a Note Preprint:** Han, Marcus, and Wu (2024, §3) explicitly state they know of no counterexample outside input-constrained noiseless channels; the present two-state rational one-step indecomposable construction is elementary, non-unifilar, and completely machine-checked in Lean 4, and the renewal-potential + dyadic polynomial-root + mixture-invariant KL-deficit method is a genuinely crisp analytical template fitting a **Note Preprint**.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

Verified independently by the coordinator on 2026-12-06 via `python3 scripts/verify_proof.py --verify finite-state-channel-capacity`:
`VERIFIED finite-state-channel-capacity: OK disproof of InfoTheory.Problems.FiniteStateChannelCapacity.Statement; axioms: #[propext, Quot.sound, Classical.choice] (leanchecker + CheckSolution passed)`.

All declarations live in `InfoTheory.Solutions.FiniteStateChannelCapacity` and `InfoTheory.Solutions.FSC.*` (14 submodules under `lean/InfoTheory/Solutions/FSC/`).

| Stated result in `main.tex` | Backing Lean declaration | Verdict |
|---|---|---|
| Channel transition table & indecomposability ($N=1$) | `InfoTheory.Solutions.FSC.step_table`, `InfoTheory.Solutions.FSC.channel_indecomposable` | `MATCH` |
| Theorem 1 (`thm:main`) | `InfoTheory.Solutions.FSC.channel_capacity`, `InfoTheory.Solutions.FSC.channel_markovRate_lt`, `InfoTheory.Solutions.FiniteStateChannelCapacity.disproof` | `MATCH` |
| Lemma 1 (`lem:block-mi`) | `InfoTheory.Solutions.FSC.fscBlockMI_le_entropy_reward`, `InfoTheory.Solutions.FSC.fscBlockMI_fairPayloadInput`, `InfoTheory.Solutions.FSC.expected_reveals`, `InfoTheory.Solutions.FSC.rewardSum_mono`, `InfoTheory.Solutions.FSC.rewardSum_sub_le` | `MATCH` |
| Proposition 1 (`prop:renewal`) | `InfoTheory.Solutions.FSC.Renewal.a_pos`, `a_le_three_quarters`, `potential_one`, `potential_rec`, `b_le_potential`, `potential_le_one`, `firstReturn_product`, `log_q`, `hasSum_q`, `hasSum_cycle_weights`, `FSC.blockDeficit_exact`, `blockDeficit_upper`, `blockDeficit_optimal_lower`, `FSC.Gap.optimalLaw_return` | `MATCH` |
| Lemma 2 (`lem:nonrecurrence`) | `InfoTheory.Solutions.FSC.nonrecurrence` | `MATCH` |
| Lemma 3 (`lem:block-gap`) | `InfoTheory.Solutions.FSC.exists_returnWord_annihilator`, `InfoTheory.Solutions.FSC.Gap.uniformKL`, `InfoTheory.Solutions.FSC.Gap.markovBlockGap` | `MATCH` |
| Proposition 2 (`prop:linear-kl`) | `InfoTheory.Solutions.FSC.markov_control_kl_linear`, `InfoTheory.Solutions.FSC.klDivergence_mixture_blocks_ge`, `InfoTheory.Solutions.FSC.exists_window_posterior` | `MATCH` |
| Remark 1 (`rem:numerics`) | Numerical bisection ($\lambda \approx 1.849803$) and stationary order-1 optimum ($\approx 1.849709$); explicitly labelled outside Lean 4 | `NONE` |

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Han–Marcus–Wu (2024) | Published open-access PDF (read in 2026-12-01 audit) + Cambridge Core metadata | `https://doi.org/10.1017/etds.2023.103` | §3 verbatim quote on $\mathrm{Cap}_k \neq \mathrm{Cap}$ |
| Gallager (1968) | Standard textbook (Thms. 4.6.1, 4.6.3, 4.6.4 verified via Permuter–Weissman–Goldsmith 2009 & audit) | Textbook §4.6 | Indecomposability criterion (Thm. 4.6.3) & capacity (Thm. 4.6.4) |
| Blackwell–Breiman–Thomasian (1958) | Published metadata | `https://doi.org/10.1214/aoms/1177706452` | Indecomposable FSC capacity theorem |
| Marcus–Petersen–Williams (1984) | Published metadata + cited via Han–Marcus–Wu (2024, pp. 2199–2200) | `https://doi.org/10.1090/conm/026/737408` | Input-constrained deterministic counterexample |
| Chen–Siegel (2008) | Published metadata | `https://doi.org/10.1109/TIT.2007.915709` | Asymptotic sufficiency $\lim_k \mathrm{Cap}_k = \mathrm{Cap}$ |
| Permuter–Weissman–Goldsmith (2009) | Published metadata | `https://doi.org/10.1109/TIT.2008.2009849` | Indecomposable FSC criterion & open classical channels |

## Round-by-Round Review Log

### Round 1 (2026-12-06, `gemini-neon`)
- Independently ran `python3 scripts/verify_proof.py --verify finite-state-channel-capacity` (PASSED: standard axioms only, `leanchecker + CheckSolution`).
- Unfolded all 14 modules in `Solutions/FSC/` plus `Solutions/FiniteStateChannelCapacity.lean`, presenting the exact dyadic-exponent polynomial-root proof from `Nonrecurrence.lean`.

### Round 2 (2026-12-06, fresh-context adversarial referee)
- Audited `main.tex`, `references.bib`, `README.md`, `REVIEW.md`, `contributors/humans.yml`, and all 15 Lean modules line by line, plus independently verified Remark 1's numerical capacity and order-1 Markov optimum in Python.
- **Blocking issues identified and resolved:**
  1. Reclassified from `Full-Paper Preprint` to `Note Preprint` (`paper_type: note`) based on contribution depth (`5/4/3/4`).
  2. Tightened Remark 2 to distinguish pointwise nonattainment (formally proved in Lean 4) from the uniform-supremum separation $\mathrm{Cap}_M < C(W^*)$ via kernel-simplex compactness (explicitly labelled not formally verified in Lean 4).
  3. Corrected the factual direction error in `README.md` (`exp(-(ln 2) * 2^{-(k+1)})` modulates geometrically decaying weights rather than decaying itself) and replaced `"super-exponential"` with `"double-exponential"` in the Abstract.
  4. Corrected all Lean declaration namespaces in the Paper-to-Lean map (`FSC.nonrecurrence`, `FSC.exists_returnWord_annihilator`, `FSC.markov_control_kl_linear`, `FSC.klDivergence_mixture_blocks_ge`, `FSC.exists_window_posterior`, public `Renewal.a_pos`/`a_le_three_quarters`/`potential_one`), and relabelled Remark 1 as `NONE`.
  5. Resolved the self-referential Acknowledgment wording while retaining clean co-author attribution (`Leonard MacEachern and Gökhan Mergen`, `Ottawa, Canada`).
- **Polish items also applied:** Defined $\TV(P,R)$ explicitly, noted uniqueness of $a$ by strict monotonicity of $Z(t)$, introduced $y_t=(a_t,z_t)$, restricted to $j \ge 1$ when dividing by $n_j=M+jL$, aligned intro notation $\mathcal{R}_n(\mathbf{1}_{s_0=1}, A^n)$, and updated Remark 1 to the true stationary order-1 optimum ($\approx 1.849709$, gap $\approx 9.42\times 10^{-5}$ bits/use).
- **Final disposition:** Promoted to `editorial_status: t-it-ready`, `paper_type: note` (4-axis scores: `5/4/3/4`).
