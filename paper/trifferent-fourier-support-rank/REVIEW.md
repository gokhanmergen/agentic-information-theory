---
paper: trifferent-fourier-support-rank
editorial_status: t-it-ready
verified: 2026-12-06
paper_type: note
human_contributors: []
target_venue: "Note Preprint"
category: zero-error
review_rounds: 2
last_reviewed: 2026-12-06
verdict_summary: "Verified Note Preprint: unconditional multilinear support-rank bounds over F_3 (sharp up to Theta(w^{-1/2})), signed incidence rank <= 2^{|S|}, and Fourier LP bit-rate bounds breaking dim(aff C) <= 0.52 n and affine density >= e^{-n/6} below Elias's log_2(3/2); kernel-verified in Lean 4 and passed Pass-2 adversarial review after correcting Bishnoi et al. attribution and all blocking items."
next_steps: "Verified Note Preprint; archived and published on the companion site."
tags: [trifferent-codes, zero-error-capacity, polynomial-method, fourier-lp, ruzsa-distance, lean4-verified]
---

# Peer Review & Editorial Ledger: `trifferent-fourier-support-rank`

## Editorial Verdict

- **Status:** `Verified Note Preprint`
- **Preprint category:** `Note Preprint` — focused structural contribution establishing an unconditional multilinear support-rank method for trifferent codes and strict Elias-beating Fourier LP bounds in the additively structured nonlinear regime ($\kappa \le 0.52$, $\rho \ge e^{-n/6}$, and $\sigma_n \to 0$), while leaving the unrestricted trifference problem open.
- **4-Axis *IEEE T-IT* Referee Scores (`1–5`, post-Pass-2 revision):**
  - **Correctness & Rigor:** `5/5` (all Pass-2 primary-source, proof-completeness, and certificate items repaired; exact 1-to-1 match with kernel-verified Lean 4 suite `InfoTheory.PaperProofs.TrifferentFourierLP`, 142 public theorems)
  - **Originality & Technical Novelty:** `4/5` (unconditional dimension-free multilinear rank bound $2^w$ / $\frac{3}{2}\cdot 2^w$, signed incidence identity $K_S = M_S$, deterministic sharpness construction $3\binom{w}{\lfloor(w-1)/2\rfloor}$, and subspace Fourier first-LP inequality with short-difference tolerance $\eta \ge 0$)
  - **Significance & Scope:** `3/5` (clears the Note bar: breaks the $k = n/2$ barrier to $0.52 n$, beats Elias down to exponential affine density $e^{-n/6}$ for arbitrary nonlinear codes, and extends Bishnoi et al.'s $3^{n/4.55}$ linear-code MRRW1 bound to dense nonlinear codes with zero minimum-distance guarantee)
  - **Clarity, Conciseness & Exposition:** `4/5` (concise abstract $\le 250$ words, accurate prior-art Table I, explicit rational certificate Table II, trigonometry-free Lemma 1(2) proof, zero repo leakage)
- **Standalone compliance:** Zero codebase/catalog/Lean-identifier leakage verified; required personal-capacity disclaimer present in Acknowledgment; 0 uncited `.bib` entries.
- **Build check:** `python3 scripts/check_papers.py --strict-bib --compile trifferent-fourier-support-rank` — `0 errors, 0 warnings, 0 overfull hboxes`.

## Strongest Case for Rejection (Mandatory Adversarial Check)

A strict *IEEE T-IT* Associate Editor could note that (1) the unrestricted exponential trifference rate $C_{3/2,2} < \log_2(3/2)$ remains open, with unstructured codes sitting at $\kappa = 1$ and $\rho \approx 2^{-n} \approx e^{-0.693 n}$ compared to the paper's Elias-beating thresholds $\kappa \le 0.52$ and $\rho \ge e^{-n/6} \approx e^{-0.167 n}$; (2) Bishnoi *et al.* (2024) already obtained the dense MRRW1 rate constant $\approx 0.3483$ for strictly *linear* codes; and (3) Proposition 1's main downstream application (an $\Omega(n)$ entropic Ruzsa-distance barrier) sits in an unformalized Remark.

**Why this objection is overcome for a Note Preprint:** With the Bishnoi *et al.* / Pohoata–Zakharov attribution accurately stated, the paper delivers genuinely new, self-contained tools: the dimension-free multilinear support-rank bound ($2^w$ / $\frac{3}{2}\cdot 2^w$, exponentially sharp via a clean deterministic construction), the signed incidence identity $\operatorname{rank}_{\mathbb{F}_3}(M_S) \le 2^{|S|}$, the tolerant Fourier LP inequality breaking the half-dimension barrier ($0.52 n$) and exponential affine-density barrier ($e^{-n/6}$) for arbitrary *nonlinear* codes, and the extension of Bishnoi *et al.*'s linear-code MRRW1 ceiling to dense nonlinear codes with no minimum-distance hypothesis. This cleanly meets the bar for a **Verified Note Preprint**.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Backing Lean 4 declaration (`InfoTheory.PaperProofs.TrifferentFourierLP.*`) | Verdict |
|---|---|---|
| Theorem 1(1) (Multilinear repeated-difference bounds) | `repeated_card_even`, `repeated_card_odd` (`Rank.lean`) | `MATCH` |
| Theorem 1(2) (Subspace monomial bound) | `repeated_card_subspace` (`Monomial.lean`) | `MATCH` |
| Theorem 1(3) (Signed incidence rank $\le 2^{|S|}$) | `signed_incidence_rank` (`Rank.lean`) | `MATCH` |
| Theorem 1(4) (Deterministic sharpness construction) | `repeated_card_construction`, `repeated_card_construction_exists` (`Construction.lean`) | `MATCH` |
| Theorem 2 (Finite Fourier first-LP inequality) | `fourier_overlap_bound` (`Fourier.lean`) | `MATCH` |
| Lemma 1(1) (Prefactor-free Hamming-ball volume) | `hamming_ball_card_le` (`Ball.lean`) | `MATCH` |
| Lemma 1(2) (Eventual nonnegative spectral witness) | `nonnegative_rayleigh_maximizer`, `hamming_ball_rayleigh`, `hamming_ball_eigenvalue_lower_bound`, `hamming_ball_eventual_witness` (`Ball.lean`, `Spectral.lean`, `Rates.lean`) | `MATCH` |
| Theorem 3(1)–(3) (Dense fixed point, affine-dimension curve, $\sigma_n \to 0$ limsup) | `exists_unique_dense_fixedPoint`, `denseFixedPoint_spec`, `rate_le_M3_of_dimension`, `limsup_rate_le_denseFixedPoint` (`Profile.lean`, `Rates.lean`, `RateBounds.lean`) | `MATCH` |
| Theorem 4(1)–(5) (Five certified upper limiting bit-rate bounds) | `upper_bit_rate_le_0348222`, `upper_bit_rate_lt_05713`, `upper_bit_rate_lt_05846`, `upper_bit_rate_lt_058495`, `upper_bit_rate_lt_04638`, `sparse_threshold_lt_elias` (`Certificates.lean`, `RateBounds.lean`) | `MATCH` |
| Proposition 1 (Coset Ruzsa localization identity) | `coset_ruzsa_localization`, `coset_ruzsa_localization_addSubgroup` (`Coset.lean`) | `MATCH` |
| Remarks 1–2 (Pair counts $P_1, P_2$, $r_S$ refinement, numerical Ruzsa $0.0598/0.0605$, PFR doubling) | Explicitly labelled as not formally verified in Lean 4 inside Remarks | `COMPLIANT` |

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected | URL / bibliographic record | Equations / theorems checked |
|---|---|---|---|
| Elias (1988) | *IEEE Trans. Inf. Theory* 34(5), pp. 1070–1074, Sep. 1988 | DOI `10.1109/18.21232` | Definition of $C_{3/2,2}$ and $T(n) \le 2(3/2)^n$ |
| Körner & Marton (1988) | *Eur. J. Combin.* 9(6), pp. 523–530, Nov. 1988 | DOI `10.1016/S0195-6698(88)80048-9` | Random-coding lower bound $\frac{1}{4}\log_2(9/5)$ |
| Navon & Samorodnitsky (2009) | *Discrete Comput. Geom.* 41(2), pp. 199–207, Mar. 2009 | DOI `10.1007/s00454-008-9128-0` | Spectral Hamming-ball LP method |
| Pohoata & Zakharov (2022) | *IEEE Trans. Inf. Theory* 68(11), pp. 7096–7099, Nov. 2022 | DOI `10.1109/TIT.2022.3183892` | Linear trifferent code dimension $\le (1/4 - \varepsilon)n$ |
| Bishnoi, D'haeseleer, Gijswijt, Potukuchi (2024) | *J. London Math. Soc.* 109(6), e12938, Jun. 2024 (`arXiv:2301.09457`) | DOI `10.1112/jlms.12938` | Linear trifferent codes $|C| \le 3^{n/4.55}$ via ternary MRRW1 |
| Bhandari & Khetan (2025) | *Combinatorica* 45(1), Art. 2, pp. 1–14, 2025 (`arXiv:2402.02390`) | `https://arxiv.org/abs/2402.02390` | General trifferent code bound $T(n) \le c\,n^{-2/5}(3/2)^n$ |
| Gowers, Green, Manners, Tao (2024, 2025) | `arXiv:2404.02244` (bounded torsion) & *Ann. Math.* 201(2), pp. 515–549, 2025 (char 2) | `https://arxiv.org/abs/2404.02244` | Entropic Ruzsa distance and Polynomial Freiman--Ruzsa theorem |
| Cover & Thomas (2006) | *Elements of Information Theory*, 2nd ed., Wiley | ISBN `978-0-471-24195-9` | Shannon entropy conventions |

## Round-by-Round Review Log

### Round 1 (2026-12-06, Author Draft)
- Drafted standalone IEEEtran preprint aligned with `InfoTheory.PaperProofs.TrifferentFourierLP` (12 modules, 142 public theorems, standard axioms only, kernel-replayed with `leanchecker`).
- Compiled with `tectonic` and verified 0 lint errors/warnings via `check_papers.py --strict-bib --compile`.

### Round 2 (2026-12-06, Fresh-Context Adversarial Referee & Revision)
- **Independent fresh-context referee audit** independently verified every proof step and all 5 rational certificates in Python, and caught five blocking issues:
  1. **B1 (Primary-source attribution & novelty framing):** Corrected Section I and Table I to cite Pohoata–Zakharov (2022) and accurately attribute Bishnoi *et al.* (2024) ($|C| \le 3^{n/4.55}$ for linear codes via MRRW1) and Bhandari–Khetan (2025, *Combinatorica*, $n^{-2/5}(3/2)^n$ for general codes), reframing Theorem 4(1) honestly as extending Bishnoi *et al.*'s linear-code MRRW1 bound to dense *nonlinear* codes ($\sigma_n \to 0$).
  2. **B2 (Uncited baseline):** Removed the uncited "Previously" baseline and unproved $e^{-0.061 n}$ mention; contrasted Theorem 1(1) cleanly against both the trivial $3^w$ projection bound and the $k$-variable bound Theorem 1(2).
  3. **B3 (Abstract length):** Tightened abstract to $\le 220$ whitespace tokens.
  4. **B4 (Proof completeness):** Printed all five explicit rational witness tuples $(\delta, b, M, B)$ in Table II (Theorem 4 proof) and replaced Lemma 1(2)'s sine vector with the trigonometry-free constant radial window vector matching `Spectral.lean`.
  5. **B5 (Classification & `REVIEW.md` schema):** Adopted the referee's `note` (`Note Preprint`) classification honestly and upgraded `REVIEW.md` to full template conformance.
  6. **Polish:** Updated `references.bib` with published details for Pohoata–Zakharov (2022) and Bhandari–Khetan (2025), clarified Remark 1's even-weight non-bipartite rank step for $P_2(C) \le 5\binom{n}{2}$, included both $0.0598$ and $0.0605$ nats in Remark 2's disclaimer, and defined $[n]$ on first use.
- **Disposition:** All blocking issues resolved; promoted to `t-it-ready` (`Verified Note Preprint`, `verified: 2026-12-06`).
