---
paper: bsc-undetected-zero-rate-sqrt
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: channel-capacity
review_rounds: 3
last_reviewed: 2026-12-07
verdict_summary: "Full-Paper candidate (Round 3 drafting pass; not self-accepted). Generalizes the verified BSC Note to every strictly positive DMC with two distinct rows: c sqrt(R) <= F_W/ln2 - E_u(W,R) <= C sqrt(R) uniformly on (0,R0], plus Telatar's zero-rate value recovered. Every numbered result maps to a kernel-checked Lean declaration. The sharp BSC constant window is a labelled, unverified remark. Novelty and significance are self-scored 4/5, but Significance is borderline. A fresh-context adversarial referee pass is required."
next_steps: "1) Fresh-context adversarial referee pass (Pass 2) on main.tex against the Lean declarations in the map below; decide Full Paper vs. expanded Note. 2) Coordinator re-run of lake build, leanchecker and axiom guards on all 8 backing PaperProofs modules. 3) Re-read Telatar's thesis Sec. 4.4 (MIT scan; rate-limited during this pass) to confirm Thm. 4.4 is stated for general strictly positive DMCs, and check whether his positive-rate construction already gives the O(sqrt R) achievability for general DMCs. 4) Optional: read the published version of the Nakiboglu-Zheng straight-line argument (only the abstract was read)."
tags: [undetected-error-exponent, erasure-decoding, zero-rate-asymptotics, dmc, exponential-weights, sudakov-minoration, plotkin-bound, gilbert-varshamov]
---

# Peer Review & Editorial Ledger: `bsc-undetected-zero-rate-sqrt`

## Editorial Verdict

- **Status:** In review/revision (`major-update`). This is a Full-Paper upgrade of the Note verified on 2026-12-06. The verified Note text remains in git history. The manuscript is **not** self-accepted.
- **Preprint category (proposed):** Full-Paper Preprint. Contribution-depth justification:
  - (i) it determines the order of the zero-rate deficit for the whole class of strictly positive DMCs, not one channel;
  - (ii) it introduces a reusable tool, the exponential-weights minoration for bounded label-valued product noise (Theorem 2);
  - (iii) it identifies the quadratic form behind Telatar's value as the right Plotkin functional (Lemmas 4–5);
  - (iv) it gives a finite-blocklength converse (Theorem 4).
  The referee should test whether (i)–(iv) clear the Full-Paper significance bar or whether this is an expanded Note.
- **4-Axis *IEEE T-IT* self-scores (drafting agent; a fresh referee must rescore):**
  - **Correctness & Rigor:** `5/5` provisionally. Every numbered result maps to a Lean declaration (map below), and every printed constant equals the Lean witness. The unverified BSC window and the GV heuristic are remarks, explicitly labelled "not formally verified". The score is provisional until the fresh referee audits the proofs line by line.
  - **Originality & Technical Novelty:** `4/5`.
    - New: the converse order $\Omega(\sqrt R)$ for general DMCs. The best closed-form converses near zero rate are linear in $R$ (straight-line; list-genie $F_W-R$).
    - New: the label-valued exponential-weights minoration, and the quadratic-form Plotkin step.
    - Not new: the $O(\sqrt R)$ achievability order for the BSC (Telatar). It is plausibly not new for general DMCs either.
    - Not new: the zero-rate limit (Telatar Thm. 4.4), which the paper only recovers.
  - **Significance & Scope:** `4/5`, **borderline**. It settles the order of the second-order zero-rate behavior for every strictly positive DMC and answers both open problems listed by the Note. However:
    - the regime is $R\downarrow0$ only;
    - the constants are crude and channel-dependent through $B$ and $v$;
    - the positive-rate problem is untouched.
    A strict AE could give 3.
  - **Clarity, Conciseness & Exposition:** `4/5`. Section I answers the four positioning questions, with Table I. A roadmap section ("Why square root") precedes the proofs. Routine estimates (Chernoff, tilt inequality) are in Appendix A, and the unverified sketch is in Appendix B. The length is 19 single-column 12pt pages.
- **Standalone compliance:** no repository or catalog jargon, no Lean module names, and no file paths in `main.tex`/`references.bib`. Lean is mentioned in a single formal-verification paragraph (Sec. VII-C) and in the `\thanks` line.
- **Build check:** `python3 scripts/check_papers.py --compile bsc-undetected-zero-rate-sqrt` reported 0 errors and 0 warnings (0 undefined references/citations, 0 overfull hboxes). `stamp_paper_dates.py --check` exited 0.

## Strongest Case for Rejection (Mandatory Adversarial Check)

An *IEEE T-IT* AE could argue:
1. **Narrow regime.** The open problem in erasure decoding is $E_u(W,R)$ at *positive* rates. A $\Theta(\sqrt R)$ statement as $R\downarrow0$ with non-matching, crude constants is a second-order refinement of Telatar's 1992 limit and does not move the positive-rate problem.
2. **Half of the result is old or routine.** The upper bound $O(\sqrt R)$ is Telatar's for the BSC. For general DMCs it follows from standard pairwise-test random coding with expurgation, and probably from Telatar's own positive-rate construction. Telatar proved the zero-rate limit. The new content is therefore the converse order alone.
3. **The constants are unilluminating.**
   - Theorem 1's constants depend on a worst-case LLR bound $B$ and on a variance constant $v$ that is not given in closed form.
   - For the BSC, the formally verified constant is about $10^4$ times worse than Telatar's upper constant.
   - The sharp window, which is the more interesting statement for the BSC, is only a remark that relies on unformalized Sudakov–Fernique.
4. **The tool is a known-style argument.** Gibbs-measure/cavity proofs of Sudakov-type minorations exist in spin-glass and empirical-process theory. Theorem 2 is elementary and effective only at the scale $\lambda A\lesssim1$, and Section IV does not compare it carefully with that literature (e.g., Talagrand's books, Chatterjee's superconcentration notes).

**Assessment.** Objections 1–2 bound the scope but are not fatal: for every channel in the class, no prior converse achieved the $\sqrt R$ order, and the BSC distance-based approach provably cannot without resolving a GV-versus-LP question. Objection 3 is real and is stated candidly in Section VII. Objection 4 is the most likely to downgrade Novelty to 3. Before acceptance, the referee should search the Gibbs-measure minoration literature for an equivalent elementary statement; if one exists, Theorem 2 should be credited and recast as a lemma. If Significance is scored 3, the honest classification is **Note** (an expanded version of the verified Note), not rejection.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

Namespace for new modules: `InfoTheory.PaperProofs.UndetectedZeroRateDmcSqrt` (main module plus `UndetectedZeroRateDmcSqrtSupport/{Product,Minoration,Channel,Codes,Achievability,Converse}`). The Plotkin lemmas are in `InfoTheory.PaperProofs.UndetectedZeroRateDmc`. The operational definitions are in `InfoTheory.Problems.UndetectedErrorExponentDmc`.

| Stated result in `main.tex` | Backing Lean declaration(s) | Verdict |
|---|---|---|
| Definition 1 ($\Ptot$, $\Pund$, achievability with $M_n=\lceil2^{nR}\rceil$, $E\ge0$, $\sup\emptyset=0$) | `Problems.UndetectedErrorExponentDmc`: `totalMaxError`, `undetectedMaxError`, `IsUndetectedExponentAchievable`, `undetectedErrorExponent` (`sSup`, with `Real.sSup_empty = 0`) | `MATCH` |
| Definition 2 ($F_P$, $F_W=\sup_PF_P$, nats) | `Support.Channel`: `llr`, `rowDiv`, `IsProb`, `quadForm`, `zeroRateValue` | `MATCH` (the prose "attained by compactness" is not used anywhere) |
| Lemma 1 (Chernoff, both tails) | `Support.Product`: `pprob_sum_ge_le_exp`, `pprob_sum_le_le_exp` | `MATCH` |
| Lemma 2(1) (change of measure) | `Support.Codes`: `pprob_llr_ge_le` | `MATCH` |
| Lemma 2(2) (good rows ⇒ $\Pund\ge\frac{p_0}{8}e^{-T}$) | `Support.Converse`: `undet_ge_of_rows` (uses `Codes.wrong_into_ge`, `Codes.sum_wrong_le`) | `MATCH` |
| Theorem 1 (main; $\exists c,C,R_0>0$, uniform on $(0,R_0]$) | `UndetectedZeroRateDmcSqrt.dmc_undetected_zero_rate_sqrt` | `MATCH` |
| Eq. (12) (explicit $c,C,R_0$) | the witnesses in the proof of `dmc_undetected_zero_rate_sqrt`: `c₂/(14√ln2)`, `(2+24B)/√ln2`, `s₀²/ln2`, with `c₂ = min(1/4, vF/64)`, `s₀ = min(1/2, 1/(12B), 14F)` | `MATCH` |
| Corollary 1 ($\Eu\to F_W/\ln2$; Telatar recovered) | `undetectedErrorExponent_tendsto_zero_rate` | `MATCH` |
| Proposition 1 (BSC: $F_W/\ln2=J/2$) | `zeroRateValue_bsc_div_log`, `rowDiv_bsc`; `divergenceJ` from `BscUndetectedZeroRateSqrtSupport.Channel` | `MATCH` |
| Corollary 2 (BSC instance) | `bsc_instance` | `MATCH` |
| Remark 1 (sharp BSC window) | none; labelled "not formally verified in Lean 4" in its title and text | `NONE` (remark) |
| Theorem 2 (label-valued minoration) | `Support.Minoration.label_minoration` (proof steps: `coord_gain`, `total_gain`, `pmean_lavg`, `lavg_le_lmax`) | `MATCH`. The paper writes $A\ge0$, $\lambda,t>0$, $\delta\ge0$ and a nonempty $\cI$; Lean has `[Nonempty I]` and no sign hypothesis on `A` (implied by `hA`) |
| Eq. (tilt) and Lemma 10 (tilt inequality, Appendix A) | `Support.Minoration.exp_sub_mul_sub_ge` (part 1), `tilt_gain` (part 2) | `MATCH` |
| Proposition 2 (weighted GV codebook) | `Support.Achievability.exists_codebook` | `MATCH` |
| Lemma 3 (pairwise-threshold decoder) | `Support.Achievability.exists_decoder` | `MATCH` |
| Theorem 3 (achievability, $\rho\le1/4$) | `Support.Achievability.achievability` | `MATCH` |
| Remark 2 (novelty caveat on achievability) | prose; no mathematical claim | n/a |
| Lemma 4 (quadratic-form Plotkin) | `UndetectedZeroRateDmc.quadratic_plotkin` | `MATCH` |
| Lemma 5 (many near competitors) | `UndetectedZeroRateDmc.dmc_near_competitors` (via `many_near_rows`) | `MATCH` |
| Lemma 6 ($F_W>0$) | `Support.Channel.zeroRateValue_pos` | `MATCH` |
| Lemma 7 (increment energy constant $v$) | `Support.Channel.exists_variance_constant` | `MATCH` |
| Lemma 8 (close competitor) | `Support.Converse.row_close` | `MATCH` |
| Lemma 9 (far-apart near competitors) | `Support.Converse.row_far` | `MATCH`. The paper adds $\kappa>0$ (a stronger hypothesis than Lean's), so the paper statement is a special case |
| Theorem 4 (finite-blocklength converse) | `Support.Converse.finite_converse` | `MATCH` |
| Theorem 5 (asymptotic converse) | `UndetectedZeroRateDmcSqrt.converse_param` | `MATCH` |
| Remark 3 (GV-type obstruction) | none; labelled "heuristic … not formally verified" | `NONE` (remark) |
| Appendix B (sketch of Remark 1) | none; section title says "Not Formally Verified" | `NONE` (sketch) |

Units were checked against the Lean statements: $\Eu$ is in bits (`2^{-n(E-ε)}`), $F_W$ is in nats, and $\rho=R\ln2$. The Lean bound `achievability` reads `zeroRateValue W - (1+24B)√(R ln 2) - R ln 2 ≤ ln 2 · E_u`, which is Eq. (ach). The hypotheses of `converse_param` (`lθ ≤ R ln2/4`, `7κ ≤ c₁`, `c₁/(4B) ≤ 1/2`, `0<κ≤F/2`) are exactly those of Theorem 5.

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected | URL / source | What was checked |
|---|---|---|---|
| Moeini, Dalai, Guillén i Fàbregas (2026) | arXiv:2610.15420**v1** (11 Oct 2026), full text | `https://arxiv.org/pdf/2610.15420` | Definition of $E_u$ (maximal undetected and erasure probabilities → 0, $\liminf\frac1n\log M_n\ge R$); Eqs. (4)–(5): Telatar's zero-rate value $F_W$, citing [Telatar, Thm. 4.4]; Eq. (6): straight-line bound $(1-R/C)F_W$ via Nakiboğlu–Zheng; Eq. (15) and the text after it: $E_u\le F_W-R$; Eq. (18): Telatar's BSC achievable bound $(r-p)\log\frac{1-p}{p}$, $R=\log2-h(r)$; reference list (Telatar–Gallager ISIT'94, Merhav'08). No statement on the speed of convergence to $F_W$ |
| Telatar (1992) | MIT Ph.D. thesis scan, DSpace record read (title, advisor, year); the scan itself was rate-limited (HTTP 429) in this pass | `https://hdl.handle.net/1721.1/13237` | Thm. 4.4 and Sec. 4.4.1 are cited as restated by MDG (above) and as read in the 2026-12-06 audit (pp. 54–59). **Blocking re-check listed in next_steps** |
| Forney (1968) | Published IEEE T-IT record (bibliographic data and DOI) | `https://doi.org/10.1109/TIT.1968.1054129` | Cited only for the erasure/list-decoding framework; no theorem numbers cited |
| Csiszár & Körner (1981) | Not re-read in this pass (book); the bibliographic record was used | ISBN 0-12-198450-8 | Cited only generically (achievable erasure exponents); no theorem numbers cited in `main.tex` |
| Merhav (2008) | arXiv:0711.2501 abstract; journal data from MDG's reference list and the arXiv DOI field | `https://arxiv.org/abs/0711.2501`, DOI 10.1109/TIT.2008.929004 | Random-coding (ensemble) erasure/list exponents via distance enumerators; no optimal-code converse |
| Somekh-Baruch & Merhav (2011) | Published abstract and bibliographic record | DOI 10.1109/TIT.2011.2165826 | Exact random-coding erasure exponents; ensemble, not optimal code |
| Weinberger & Merhav (2017) | arXiv:1412.1964 abstract; journal record | DOI 10.1109/TIT.2017.2689778 | Simplified erasure/list decoders, optimal for random coding at low/high rates |
| Hayashi & Tan (2015) | arXiv:1407.0142v3 abstract; Crossref record (vol. 61, no. 12, pp. 6560–6577) | DOI 10.1109/TIT.2015.2495258 | Moderate-deviations and second-order regimes near capacity; disjoint from the zero-rate regime |
| Nakiboğlu & Zheng (2012) | arXiv:0903.4386 abstract; Crossref record | DOI 10.1109/TIT.2011.2169529 | Generalized straight-line bound for errors-and-erasures (with feedback); the no-feedback specialization is cited as stated by MDG Eq. (6) |
| McEliece–Rodemich–Rumsey–Welch (1977) | Caltech repository copy (read in the Note's pass) | `https://authors.library.caltech.edu/records/3mas1-6h321` | First LP bound $h_2(\frac12-\sqrt{\delta(1-\delta)})$ near $\delta=1/2$ |
| Chatterjee (2005) | arXiv:math/0510424v1 abstract | `https://arxiv.org/abs/math/0510424` | Sudakov–Fernique inequality with error bound (used only in Remark 1 / App. B) |
| Chatterjee (2006) | arXiv:math/0508519v3 abstract; Crossref (Ann. Probab. 34(6):2061–2076) | DOI 10.1214/009117906000000575 | Lindeberg principle (used only in Remark 1 / App. B) |
| Fernique (1975) | Crossref record only (LNM 480, pp. 1–96); the statement is taken as restated by Chatterjee (2005) | DOI 10.1007/BFb0080190 | Sudakov–Fernique comparison (Remark 1 only) |
| Talagrand (2021); Bednorz & Latała (2014) | Book and arXiv:1305.4292 (read in the Note's pass) | `https://arxiv.org/abs/1305.4292` | Sudakov / Bernoulli minoration context for Theorem 2 |

**Novelty searches (2026-12-07, this pass):**
- "undetected error exponent erasure decoding low rate converse square root zero rate discrete memoryless channel 2026" (extended search).
- The arXiv abstracts and full texts listed above.
- The earlier searches recorded in the referee report `attempts/undetected-error-exponent-dmc/2026-12-07-claude-opus-5-5-referee-dmc-sqrt.md`: Merhav 0711.2501/1410.7005, Tan–Moulin 1402.4881, Hayashi–Tan, Nakiboğlu–Zheng, Bondaschi–Dalai 1912.04411, Zhang–Vatedka, Miyamoto–Yang.

Result: no source gives a rate of approach to Telatar's zero-rate value. MDG's closed-form converses are linear in $R$. A 2026 one-shot pairwise-error-probability paper (arXiv:2608.15169, found only in search snippets) states that a converse for the erasure trade-off over all decoders remains open. The general-DMC $\Omega(\sqrt R)$ converse appears new.

## Round-by-Round Review Log

### Rounds 1–2 (2026-12-06): BSC Note
Drafting and a Pass-2 fresh-context adversarial audit of the BSC-only Note ($c_p\sqrt R\le J/2-E_u(\mathrm{BSC}_p,R)\le C_p\sqrt R$ with explicit $c_p,C_p$; Bernoulli exponential-weights minoration). All 4 blocking and 7 polish items were resolved. The coordinator replayed 9/9 modules of `InfoTheory.PaperProofs.BscUndetectedZeroRateSqrt`, and the Note was verified as a Note Preprint on 2026-12-06. That Note's referee listed "extension to asymmetric DMCs" and "sharp leading constant" as the open problems; this revision addresses the first and, partially and unverified, the second.

### Round 3 (2026-12-07, drafting agent `claude-opus-5-5`): Full-Paper rewrite
- **Scope change.** Rewrote `main.tex` as a Full-Paper candidate titled "Square-Root Zero-Rate Behavior of the Undetected-Error Exponent of Discrete Memoryless Channels". Results now hold for all strictly positive DMCs with two distinct rows. The BSC is a corollary (Proposition 1, Corollary 2). The Note's explicit BSC constants $c_p,C_p$ are no longer stated; they remain in the Lean module `BscUndetectedZeroRateSqrt` and are subsumed in order.
- **Mathematical check.** Every proof was rechecked against the Lean statements and proof structure:
  - the parameter bookkeeping of the main proof ($\lambda=\theta=s/2$, $\kappa=c_1/7$, $c_1\ge s\min\{1/4,vF/64\}$ via $e^{-6sB}\ge e^{-1/2}\ge1/2$, $\kappa\le s/28\le F/2$, $p_0\le s/(16B)\le1/2$);
  - the achievability exponents $t^2/(64B^2)=\eta^2/(16B^2)=4\rho$ and $\Ptot\le2e^{-3n\rho}$;
  - the reverse-Markov step $c_1/(4B)$;
  - the margin $n(F+3\kappa)-c_1n/2\le n(F-\kappa/2)$;
  - the Plotkin row-sum bound $n|s|(F+\kappa(|s|-1))\le|s|(nF+n\kappa|s|)$;
  - the minoration chain $\frac{\lambda e^{-6\lambda A}}{2}\cdot\delta n\cdot\frac14$.
- **Positioning.** Added Table I (Telatar limit; Telatar BSC achievability; straight-line converse; list-genie $F_W-R$; distance + LP for the BSC; this paper) and answered the four §1.5 questions in Sec. I-A to I-C.
- **Unverified material.** The sharp BSC window is Remark 1 (title: "not formally verified in Lean 4"), with a sketch in Appendix B. The GV-type obstruction is Remark 3 (labelled heuristic). Neither is used in any numbered result.
- **Bibliography.** Added MDG v1 (corrected title: "An upper bound to the undetected error exponent with erasure decoding at positive rates"), Merhav'08, Somekh-Baruch–Merhav'11, Weinberger–Merhav'17, Hayashi–Tan'15, Nakiboğlu–Zheng'12, Fernique'75, and Chatterjee'05/'06. Removed Kabatiansky–Levenshtein and Cohn–Zhao, which are no longer used. DOIs were checked against Crossref.
- **Build.** `tectonic -X compile main.tex`: 0 errors, 0 undefined references/citations, 0 overfull hboxes (after adding `\emergencystretch`); 19 pages. `scripts/check_papers.py --compile`: 0 errors, 0 warnings; `stamp_paper_dates.py --compile`/`--check`: clean.
- **Lean.** No Lean file was edited. Local rebuild in this pass: `lake build` of `UndetectedZeroRateDmcSqrt` and `UndetectedZeroRateDmc` succeeded ("Axiom guard passed for 164 theorems"), and `lake env leanchecker InfoTheory.PaperProofs.UndetectedZeroRateDmc` exited 0. The coordinator had already replayed the other 7 modules.

## Known Limitations

- Constants are crude. For the BSC, the verified lower constant is far from the unverified sharp window of Remark 1.
- Telatar's thesis could not be re-opened in this pass because of rate limiting. Its Thm. 4.4 is cited as restated by MDG (Eq. (4), general DMC $F_W$) and as read in the 2026-12-06 audit.
- Whether Telatar's positive-rate construction already gives $O(\sqrt R)$ achievability for general DMCs is unchecked. Remark 2 disclaims novelty for that half.

## Concrete Next Steps

1. Fresh-context adversarial referee (Pass 2): line-by-line audit against the Lean map; rescore the four axes; decide Full Paper vs. Note.
2. Coordinator: `lake build` + `lake env leanchecker` + axiom guards on `UndetectedZeroRateDmcSqrt`, its six support modules, and `UndetectedZeroRateDmc`.
3. Re-read Telatar's thesis Sec. 4.4 (blocking for the novelty statement on achievability).
4. Optional: survey Gibbs-measure proofs of Sudakov-type minoration and credit any equivalent elementary statement in Sec. IV.
