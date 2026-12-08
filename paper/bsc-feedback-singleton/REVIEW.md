---
paper: bsc-feedback-singleton
editorial_status: t-it-ready
verified: 2026-12-07
paper_type: note
human_contributors: []
target_venue: "Note Preprint"
category: channel-capacity
review_rounds: 2
last_reviewed: 2026-12-07
verdict_summary: "Verified Note Preprint (Round 2, 2026-12-07): all numbered results—unconditional stochastic-dominance exchange for singleton feedback across all thresholds/priors/all-but-one list decoding, exact (m-1)-lane tilted-walk representation with L^2 Dirichlet-energy decay yielding exact prefactor (1+a+a^{-1})/9 for m=3 and even/odd parity prefactors for even m>=4, and derandomized pathwise (B,S) partition-budget shortening with binary-testing converse—are kernel-verified across 13 Lean 4 modules (33 public theorems, leanchecker verified); all 4 Round 2 blocking issues resolved; 4-axis scores 5/4/3/4."
next_steps: "Verified; coordinator Lean 4 build, standard-axiom guard, and leanchecker replays passed across all 13 modules (2026-12-07). Open directions: low-rate fixed-length BSC feedback reliability E_f(p,R) for 0 < R < R_crit(p) and Lean formalization of T_{-1}(k,a) > 0 and Claim 4 asymptotics."
tags: [bsc-feedback, reliability-function, singleton-feedback, tilted-markov-walk, list-decoding, meta-converse]
---

# Peer Review & Editorial Ledger: `bsc-feedback-singleton`

## Editorial Verdict

- **Status:** `Verified Note Preprint` (`t-it-ready`, `paper_type: note`, verified 2026-12-07 after Pass 2 fresh-context adversarial referee review and resolution of all 4 blocking items)
- **Preprint category:** `Note Preprint` — clean, original finite-blocklength proofs (`Novelty = 4/5`, `Exposition = 4/5`, `Correctness = 5/5`), while `Significance = 3/5` reflects that $E_f(p,R)$ for $0<R<R_{\rm crit}(p)$ remains open, $m\ge 4$ exact prefactors apply to the strictly suboptimal singleton subclass, and the pathwise $(B,S)$ converse is a finite structural reduction rather than an unconditional new low-rate exponent bound.
- **4-Axis *IEEE T-IT* Referee Scores (`1–5`, post-revision):**
  - **Correctness & Rigor:** `5/5` (all numbered results match kernel-verified Lean 4 proofs 1-to-1 across 13 modules; all 4 Round 2 blocking fixes applied)
  - **Originality & Technical Novelty:** `4/5` (ceiling-rounding stochastic-dominance reduction, exact $(m-1)$-lane tilted walk with explicit invariant measure and $L^2$ energy decay, and derandomized pathwise $(B,S)$ shortening)
  - **Significance & Scope:** `3/5` (closes Burnashev 2022 eq. (28), corrects the $1/2$ finite prefactor asymptotically and at $n=2$, determines exact $m\ge 3$ singleton prefactors, and lifts list/meta-converses to pathwise budgets; positive-rate $E_f(p,R)$ remains open)
  - **Clarity, Conciseness & Exposition:** `4/5` (crisp, self-contained IEEEtran Note with zero repository leakage, zero bookmark warnings, and zero overfull hboxes)

## Strongest Case for Rejection (Mandatory Adversarial Check)

A demanding referee could object that: (1) the main open problem ($E_f(p,R)$ for $0<R<R_{\rm crit}(p)$) remains open, Burnashev (2022) already established the zero-rate exponent $-\log_2 L_3$, and the $m\ge 4$ prefactors concern only the strictly suboptimal singleton subclass; (2) Sections II–III (singleton feedback) and Section IV (pathwise $(B,S)$ partition-budget shortening) are technically independent halves linked thematically; and (3) $L^2(\pi)$ Dirichlet-energy contraction and backward-induction derandomization are standard proof primitives.

**Why the manuscript clears the Verified Note Preprint bar:** The ceiling-rounding stochastic-dominance proof resolves Burnashev's eq. (28) slip and generalizes simultaneously to arbitrary thresholds, nonnegative priors, and all-but-one list decoding; the tilted lane walk yields the exact three-message constant $(1+a+a^{-1})/9$ (refuting Burnashev's $1/2$ lower prefactor in a concrete regime) and reveals an exact parity bifurcation for even $m\ge 4$; and Theorem 4 cleanly lifts time-split list/meta-converses to arbitrary history-dependent paths. Scores `5/4/3/4` clear **Verified Note Preprint** comfortably.

## Paper-to-Lean Verification Map (§1.6)

All Lean declarations reside in `InfoTheory.PaperProofs.BscFeedbackSingleton` (and `BscFeedbackSingletonSupport/*`), verified by the coordinator with `lake build`, `lake env leanchecker` across all 13 modules, and the closing `run_cmd` standard-axiom guard (33 public theorems, `propext`, `Classical.choice`, `Quot.sound` only).

| Stated result in `main.tex` | Backing Lean declaration(s) | Verdict |
|---|---|---|
| Proposition 1, three-message binary questions are singleton/constant up to flip | `three_messages_singleton` | `MATCH` |
| Theorem 1(1), simultaneous threshold optimality $V_{\chi_t}(T,d)\le V_{\chi_t}(G,d)$ | `optimum_isolate`, `SingletonTree.exists_greedy`, `singleton_threshold_optimal` | `MATCH` |
| Theorem 1(2), antitone reward optimality & MAP $z^s$ optimality | `SingletonTree.value_eq_sum`, `singleton_reward_optimal`, `singleton_MAP_optimal` | `MATCH` |
| Theorem 2(1), arbitrary nonnegative nonzero priors $M_z(T,w)\le M_z(G,w)$ | `singleton_prior_optimal` | `MATCH` |
| Theorem 2(2), all-but-one list-decoding dual optimality | `singleton_all_but_one_optimal` | `MATCH` |
| Lemma 1, $L^2$ Dirichlet-energy decay & anchor convergence for two-branch walks | `walk_bound`, `summable_weight_mul`, `WalkPath.append`, `walk_path_difference`, `walk_anchor_difference` | `MATCH` |
| Theorem 3(1), uniform-prior fixed-message singleton optimality | `fixedMessage_optimal` | `MATCH` |
| Theorem 3(2), exact tilted-walk identity & invariant lane measure with total mass $(k+2)/(1-r)$ | `laneMass_summable`, `laneMass_eq`, `laneMass_invariant`, `fixedMessage_identity`, private `laneMass_sum` (`Prefactor.lean:16`) | `MATCH` |
| Theorem 3(3), odd-$m$ exact limiting prefactor & $m=3$ formula $(1+a+a^{-1})/9$ | `lane_limit_odd`, `fixedMessage_prefactor_odd`, `prefactorMoment_pos`, `prefactor_three` | `MATCH` |
| Theorem 3(4), even-$m$ parity-dependent prefactors $T_1 \pm T_{-1} > 0$ | `lane_limit_even`, `fixedMessage_prefactor_even`, `prefactorMoment_pos` | `MATCH` |
| Theorem 4(1), derandomized pathwise $(B,S)$ partition-budget shortening | `transition_nonneg`, `transition_sum`, `shorten_partition_budget` | `MATCH` |
| Theorem 4(2), counting bound $\sum_i(1-P_{e,i})\le 2^B(S+1)$ | `partition_budget_success_le` | `MATCH` |
| Theorem 4(3), non-asymptotic binary hypothesis-testing converse | `partition_budget_test` | `MATCH` |
| Remark 1, Burnashev (2022) eq. (28) & Thm. 1 prefactor audit, $m\ge 4$ suboptimality | None; explicitly labelled not formally verified in Lean 4 | `REMARK` |
| Remark 2, asymptotic capacity / strong converse / sphere-packing consequences | None; explicitly labelled not formally verified in Lean 4 | `REMARK` |

## Primary-Source Literature Verification Log (§1.3)

| Reference | Version inspected | URL / source | Checked claims |
|---|---|---|---|
| Burnashev (2022) | Published *Probl. Peredachi Inf.* 58(3):3–18 (Math-Net.ru `ppi2371`) & English arXiv:2210.06751 (*Probl. Inf. Transm.* 58(3):203–216, DOI `10.1134/S0032946022030012`) | `https://arxiv.org/abs/2210.06751` | Thm. 1 eq. (11) ($1/2$ lower prefactor), Thm. 2 & §3 eq. (28) (three-message MAP optimality) |
| Polyanskiy, Poor, & Verdú (2011) | *IEEE Trans. Inf. Theory* 57(8):4903–4925 | Published journal reference | Theorems 14–15 binary hypothesis-testing meta-converse with feedback |
| Nakiboğlu & Zheng (2012) | *IEEE Trans. Inf. Theory* 58(1):24–49 (arXiv:0903.4386) | Published journal reference | §IV / Theorem 2 time-split list-decoding converse |
| Csiszár & Körner (2011), Dobrushin (1962), Berlekamp (1968), Zigangirov (1970, 1976), Burnashev (1976), Haroutunian (1977), Shannon (1956) | Classical primary references | Standard textbook & journal sources | Fixed-length vs variable-length BSC feedback reliability framework |

## Round-by-Round Review Log

### Round 1 (2026-12-07, drafting pass)
- Drafted standalone `main.tex`, `references.bib`, and `README.md` directly from the 33 kernel-verified Lean 4 theorems in `BscFeedbackSingleton*`.

### Round 2 (2026-12-07, independent fresh-context adversarial referee)
- **Pre-fix scores:** Correctness `4/5`, Novelty `4/5`, Significance `3/5`, Exposition `3/5`.
- **Blocking issues identified and resolved:**
  1. **B1:** Softened `"distinct"` to `"parity-dependent strictly positive"` in Abstract and Section I so no unformalized $T_{-1}(k,a)\ne 0$ claim appears outside Remark 1.
  2. **B2:** Moved the unformalized functional-codes-to-trees implication out of the numbered Proposition 1 environment into prose immediately following its proof.
  3. **B3:** Fixed Remark 1's $n=2$ singleton suboptimality formula to general $m\ge 4$ ($4q^2/m$ vs $(3q^2+pq)/m$, noting $q^2$ vs $(3q^2+pq)/4$ at $m=4$).
  4. **B4:** Wrapped all three section-heading math expressions in `\texorpdfstring` and replaced all 12 stray Markdown backticks (`` `down` ``, `` `up` ``) with `$\mathrm{down}$`, `$\mathrm{up}$`.
- **Non-blocking polish applied:** Tightened Theorem 2(1) zero-weight proof, removed internal declaration-count wording in Section V and `README.md`, added $\alpha\in(0,1]$ in Remark 2, noted $x=0$ tie symmetry in Theorem 3(2), cited Remark 1 in Table 1, changed `"strong induction"` to `"induction"`, renamed Lemma 1 path length $m\to\ell$, and updated `REVIEW.md`.
- **Post-revision disposition:** **Verified Note Preprint** (`t-it-ready`, `paper_type: note`, scores `5/4/3/4`).
