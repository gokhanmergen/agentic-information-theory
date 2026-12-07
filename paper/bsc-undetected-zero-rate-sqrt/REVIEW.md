---
paper: bsc-undetected-zero-rate-sqrt
editorial_status: t-it-ready
verified: 2026-12-07
paper_type: note
human_contributors: []
target_venue: "Note Preprint"
category: channel-capacity
review_rounds: 4
last_reviewed: 2026-12-07
verdict_summary: "Verified Note (not Full Paper). Round-4 fresh-context referee: correct and fully Lean-matched proof that c sqrt(R) <= F_W/ln2 - E_u(W,R) <= C sqrt(R) on (0,R0] for every strictly positive DMC with two distinct rows. The general-DMC Omega(sqrt R) converse is new, but the minoration is a one-sided label-valued analogue of Talagrand's 1993 Bernoulli minoration (same min(a sqrt(log m), a^2/b) shape, now credited), the achievability is routine, the regime is zero-rate only, and C/c is about 5e4 to 2e5. Scores 5/4/3/4."
next_steps: "None blocking for the Note. Optional: (1) re-read Telatar's thesis Sec. 4.4 when MIT DSpace stops returning HTTP 429, to cite whether Sec. 4.4.1 already gives O(sqrt R) achievability for general DMCs; (2) decide whether MDG's general list-genie bound (Cor. 1) is linear near R=0 (numerically linear for their BSC auxiliary family, slope about 2.87); (3) a Full-Paper upgrade would need the sharp-constant program (Remark 1 formalized, a general-DMC Gaussian-comparison constant) or a positive-rate consequence; (4) trim toward 15 pages."
tags: [undetected-error-exponent, erasure-decoding, zero-rate-asymptotics, dmc, exponential-weights, sudakov-minoration, plotkin-bound, gilbert-varshamov]
---

# Peer Review & Editorial Ledger: `bsc-undetected-zero-rate-sqrt`

## Editorial Verdict

- **Status (Round 4, fresh referee, 2026-12-07):** **Verified Note Preprint** (`t-it-ready`, `paper_type: note`). The Round-3 Full-Paper proposal is **declined**: Significance scores 3/5, below the Full-Paper bar. See the Round 4 report below. (Round-3 text: "This is a Full-Paper upgrade of the Note verified on 2026-12-06. The verified Note text remains in git history.")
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

### Round 4 (2026-12-07, fresh-context adversarial referee `claude-opus-5-5`): Full Paper vs. Note

**Disposition: Verified Note Preprint (`t-it-ready`, `paper_type: note`). The Full-Paper proposal is declined.**

**1. Correctness: audit performed.**

Every proof in Sections II–VI and Appendix A was re-derived line by line:
- **Lemma 2(2).** The per-message bound $\sum_{i\ne j}P_i(g=j)\ge e^{-T}p_0/2$ is followed by an exchange of sums.
- **Theorem 2.**
  - Step 2: the cavity weights $\pi$ are independent of $Y_k$, so the centering term vanishes; $w_i\le e^{2\lambda A}\pi_i$, which gives the $e^{-6\lambda A}$ factor.
  - Step 4: Markov's inequality on $V^*-\bar V\ge0$; Jensen's inequality gives $w_i\le e^{\lambda t}/|\mathcal I|\le\frac12$ on $G$; hence $\E[1-\sum w_i^2]\ge\frac14$.
- **Tilt identity.** It was re-derived, including its symmetrization.
- **Lemma 5.** Row-sum bound $n|s|(F+\kappa(|s|-1))$, Markov's inequality, and the count $F/(2\kappa)+|s|/2$.
- **Lemma 9.** The increment of $V^{(j)}_i-V^{(j)}_{i'}$ is a constant plus $\ell_{x_{ik},x_{i'k}}$, by $\ell_{a,s'}-\ell_{a,s}=\ell_{s,s'}$. The reverse Markov step gives $c_1/(4B)$, and the margin $3\kappa-c_1/2\le-\kappa/2$.
- **Theorem 4.**
  - Case 1 needs $\kappa\le8B$, which follows from $F_W\le B$.
  - In Case 2, $\mathcal G_0$ is pairwise separated in both orders, because each member is separated from *all* messages.
- **Theorem 5.** $\varepsilon=\min\{p_0/2,(E-u)/2\}$ gives $(E-\varepsilon)\ln2>u\ln2$.
- **Theorem 3.** $t^2/(64B^2)=\eta^2/(16B^2)=4\rho$, $M_n\le2e^{n\rho}$, and $\Ptot\le2e^{-3n\rho}$. The $E\le0$ branch was also checked.
- **Theorem 1 bookkeeping.** $12\lambda B=6sB\le\frac12$; $\kappa\le s/28\le F/2$; $p_0\le s/(16B)\le\frac12$; and the conversion $s=\sqrt{R}\sqrt{\ln2}$.
- **Proposition 1** ($F/\ln2=J/2$) and the intro Pinsker bound $\frac12-\delta_{\rm GV}\le\sqrt{R\ln2/2}$ (bits).
- **Remark 1/App. B constants.** Lower $L\sqrt{2p(1-p)\ln2}$; ratio $1/(2\sqrt{p(1-p)})=5/3$ at $p=0.1$. Remark 3's threshold $(2-\sqrt2)/4$ was also checked.

No error was found. Uniformity on $(0,R_0]$ holds: all constants are fixed before $R$, and Theorem 5 is applied with the $R$-dependent $\lambda=\theta=s/2$, $\kappa=c_1/7$, which satisfy its hypotheses for every $R\le R_0$.

**Numerical sanity check.** Scripts are in the referee's scratch space and are not committed. They recompute $B,F_W,v,c,C,R_0$:

| Channel | $c$ | $C$ | $C/c$ |
|---|---|---|---|
| $\BSC_{0.1}$ | $1.16\times10^{-3}$ | $65.7$ | $5.6\times10^4$ |
| $3\times3$ example | $4.9\times10^{-4}$ | $58.5$ | $1.2\times10^5$ |
| random $3\times4$ | $6.1\times10^{-4}$ | $108$ | $1.8\times10^5$ |

- $F_W/\ln2=J/2$ for the BSC to machine precision.
- Telatar's BSC deficit$/\sqrt R$ tends to $L\sqrt{\ln2/2}=1.866$ (checked at $R=10^{-2..-4}$).
- The verified BSC lower constant is about $1.6\times10^3$ times smaller than Telatar's upper constant. Round 3 said about $10^4$, which is too pessimistic.
- A Monte Carlo check of Theorem 2 on random label-valued instances is consistent, and very loose.

**2. Lean gate: re-run by this referee.**
- **Build.** `lake build` of `UndetectedZeroRateDmcSqrt`, `UndetectedZeroRateDmc` and `BscUndetectedZeroRateSqrt` succeeded, with "Axiom guard passed for 164 theorems".
- **Kernel replay.** `lake env leanchecker` exited 0 on:
  - `UndetectedZeroRateDmcSqrt` and `UndetectedZeroRateDmc`;
  - the `Support.{Minoration,Converse,Achievability,Product,Channel,Codes}` modules;
  - `BscUndetectedZeroRateSqrtSupport.Channel`;
  - `Problems.UndetectedErrorExponentDmc`.
- **Definitions unfolded.**
  - The frozen `undetectedErrorExponent` matches Definition 1 exactly: $E\ge0$; for every $\varepsilon$ and all large $n$, a code with $M=\lceil 2^{nR}\rceil$ has maximal total error $\le\varepsilon$ and maximal undetected error $\le2^{-n(E-\varepsilon)}$; the exponent is `sSup`. These are optimal codes (∃ enc/dec), vanishing total error, bits.
  - The `sSup` pitfall (an unbounded set gives 0) is handled: `undetected_bdd` proves `BddAbove`, and the converse uses `csSup_le` on a nonempty set.
  - `zeroRateValue` is `sSup` over probability vectors, with `zeroRateValue_bdd`. `llr`, `rowDiv` and `quadForm` are as in the paper.
- **Statements compared** (hypotheses and quantifiers): Theorems 1–5, Lemmas 1–10, Propositions 1–2, Corollaries 1–2. All `MATCH`; the map above is confirmed.
- **Remarks.** 1 and 3 and Appendix B are correctly labelled as not formally verified. Remark 2 is prose.
- **Remaining frozen statement.** The `Statement` itself (a Turing-machine computability proxy) is untouched by this paper, which is correct: the paper does not claim to resolve it.

**3. Novelty and prior art.**
- **MDG.** Re-read arXiv:2610.15420v1 in full (the PDF text).
  - It confirms (4)–(6), (15) and (18), and that Telatar's Thm. 4.4 is restated for general strictly positive DMCs.
  - MDG never discusses the speed of approach to $F_W$.
  - Its *general* bound (Cor. 1, an infimum over auxiliary channels, Eq. (12)) is not closed-form. The manuscript's claim "previously known converses are linear" was therefore an overstatement as written.
  - I evaluated MDG's own BSC auxiliary family (17) at $p=0.1$ for $R=10^{-2}\dots10^{-5}$. Its deficit is linear: $\approx2.874R$ nats, versus the straight-line slope $F_W/C\approx2.39$.
  - So the evidence supports novelty of the $\Omega(\sqrt R)$ order, but the general MDG infimum is not proved to be linear.
  - **Fixed in this round** (abstract, Sec. I-A): "closed-form converses", plus a sentence noting that MDG's general bound is not analyzed near $R=0$ in MDG, and that Theorem 1 caps its deficit at $O(\sqrt R)$.
- **Talagrand.** Read Bednorz–Latała (arXiv:1305.4292, Thm. 2.7, restating Talagrand, Ann. Probab. 21 (1993) and *Generic Chaining* Thm. 4.2.4). Talagrand's Bernoulli minoration under sup-norm control states: $\|t_\ell-t_{\ell'}\|_2\ge a$ and $\|t_\ell\|_\infty\le b$ imply $\E\sup\ge L^{-1}\min\{a\sqrt{\log m},a^2/b\}$.
  - Optimizing Theorem 2 over $\lambda$ gives exactly these two regimes, with $a^2=\delta n$ and $b=A$.
  - The manuscript had said only that Bernoulli statements are "deep" and had not credited this result.
  - **Fixed in this round:**
    - Sec. IV and contribution 2 now present Theorem 2 as a one-sided, label-valued, non-identically distributed analogue of that result.
    - `Talagrand93` (DOI 10.1214/aop/1176989409, Crossref-verified) was added.
  - What remains genuinely new in Theorem 2 is the one-sidedness for non-symmetric scores, which symmetrization does not give (it bounds $\E\max V+\E\max(-V)$, not $\E\max V$), together with explicit constants and the short cavity proof. That is a modest novelty.
- **Telatar.** The thesis (MIT DSpace) again returned HTTP 429 on both bitstream URLs; I did not attempt to circumvent it.
  - The 2026-12-06 audit recorded reading pp. 54–59 (Thm. 4.4, Sec. 4.4.1), and MDG v1 restates Thm. 4.4 for general DMCs.
  - The paper uses Thm. 4.4 only for attribution (Cor. 1 reproves it), and Remark 2 disclaims novelty of the achievability order.
  - I therefore downgrade this item to **non-blocking**.
  - I also removed the claim that Definition 1 is exactly "the exponent studied in [Telatar92]". Telatar's error criterion was not re-checked; the sentence now attributes the definition to MDG and only the zero-rate value to Telatar.
- **Telatar–Gallager.** The EPFL infoscience copy at that URL is actually Telatar's ITW'98 list-moment abstract, which is irrelevant here; the ISIT'94 paper was not found openly.

**4. Four-axis scores (this referee).**
- **Correctness & Rigor: 5/5.** Every numbered result was hand-checked and is Lean-matched, and the kernel replay was re-run. Unverified material is confined to labelled remarks.
- **Novelty: 4/5.**
  - The $\Omega(\sqrt R)$ converse for general strictly positive DMCs is new against all sources found, MDG 2026 included.
  - The noise-side idea (Plotkin averaging for the code plus minoration for the noise) cleanly bypasses the GV–LP barrier.
  - Discounts: the tool is a known-shape minoration; the Plotkin step is one-line averaging; the achievability is routine; the BSC case was already in the verified Note.
- **Significance: 3/5.**
  - It settles the *order* of the zero-rate deficit for a whole class of channels.
  - But the regime is $R\downarrow0$ only and the constants are off by $10^4$–$10^5$; the BSC's sharp window is unverified. The positive-rate problem (the open problem) is untouched.
  - The only structural message beyond the BSC Note is "the same architecture works for asymmetric channels". This is a focused special-regime resolution, which the standards place in the Note class.
- **Exposition: 4/5.** Good roadmap ("Why square root"), Table I, routine estimates in App. A, and honest labelling. At 19 pages it is long for a Note, but it is one focused point with complete proofs, which the standards allow.

**Strongest Case for Rejection.**
- A strict T-IT AE would argue as follows.
  - The result is a second-order refinement of Telatar's 1992 limit in a degenerate regime.
  - The constants are so loose ($C/c\sim10^5$) that "$\Theta(\sqrt R)$" carries no quantitative information about any channel.
  - The converse combines a known minoration (Talagrand 1993, adapted) with trivial Plotkin averaging and a standard change of measure. The achievability is textbook pairwise testing with expurgation, and probably already in Telatar's Sec. 4.4.
  - Relative to the authors' own BSC Note, the increment is a generalization by the same method.
  - Finally, the novelty claim rests on the absence of a zero-rate analysis of MDG's general bound, not on a proof that prior bounds are linear.
- **Rebuttal (why not reject).**
  - No previous converse of order $\sqrt R$ exists for any channel, and the obvious distance-based route provably needs a GV-vs-LP breakthrough.
  - The paper explains why the noise-side approach evades it, and the result is exact in order for every channel in the class.
  - That clears the Note bar (Novelty ≥3, Significance ≥3) but not the Full-Paper bar (Significance ≥4).

**Fixes made by this referee** (all small; `check_papers.py --compile` gives 0 errors and 0 warnings; tectonic: 0 undefined, 0 overfull; 19 pp.):
1. Abstract: "Previously known converses" became "Previously known closed-form converses".
2. Sec. I-A: added the sentence on MDG's general bound (Cor. 1).
3. Sec. II (after Definition 1): attribution narrowed to MDG, with only the zero-rate value attributed to Telatar.
4. Sec. IV and contribution 2: credited Talagrand's Bernoulli minoration under sup-norm control (`Talagrand93`, and Bednorz–Latała Thm. 2.7), and stated precisely what Theorem 2 adds.
5. README plain-language summary: matching qualifications.
6. REVIEW frontmatter: `t-it-ready`, `paper_type: note`, `target_venue: "Note Preprint"`, `verified: 2026-12-07`.

**Required fixes before any future Full-Paper re-submission** (none blocking for the Note):
- **R1.** Either prove that MDG's general bound (Cor. 1) has a deficit $\Theta(R)$ near zero, or soften "improves the order of every converse" to the closed-form converses everywhere. Sec. I and Table I are now consistent with the softer reading.
- **R2.** Reduce the constant gap substantially, e.g. a formalized Gaussian-comparison constant (Remark 1) or a general-DMC analogue, or derive a positive-rate consequence.
- **R3.** Re-read Telatar Sec. 4.4.1 and state whether the general-DMC $O(\sqrt R)$ achievability is already there; if so, cite it and shorten Sec. V.
- **R4.** Tighten to $\le15$ pp. if kept as a Note: Remark 3 and App. B could be condensed.

**Literature read in this round:**
| Source | Version | What |
|---|---|---|
| MDG | arXiv:2610.15420v1 | full text; Eqs. (4)–(6), (12)–(18), Cor. 1, Prop. 1 |
| Bednorz–Latała | arXiv:1305.4292 | Thm. 2.7 (Talagrand's sup-norm Bernoulli minoration), refs [17], [22] |
| Talagrand (1993) | Crossref record (Ann. Probab. 21(1):362–432) | bibliographic data; statement taken from Bednorz–Latała's restatement |
| Telatar thesis | MIT DSpace | HTTP 429 again; not read in this round |

## Known Limitations

- Constants are crude. For the BSC, the verified lower constant is far from the unverified sharp window of Remark 1.
- Telatar's thesis could not be re-opened in this pass because of rate limiting. Its Thm. 4.4 is cited as restated by MDG (Eq. (4), general DMC $F_W$) and as read in the 2026-12-06 audit.
- Whether Telatar's positive-rate construction already gives $O(\sqrt R)$ achievability for general DMCs is unchecked. Remark 2 disclaims novelty for that half.

## Concrete Next Steps

1. Fresh-context adversarial referee (Pass 2): line-by-line audit against the Lean map; rescore the four axes; decide Full Paper vs. Note.
2. Coordinator: `lake build` + `lake env leanchecker` + axiom guards on `UndetectedZeroRateDmcSqrt`, its six support modules, and `UndetectedZeroRateDmc`.
3. Re-read Telatar's thesis Sec. 4.4 (blocking for the novelty statement on achievability).
4. Optional: survey Gibbs-measure proofs of Sudakov-type minoration and credit any equivalent elementary statement in Sec. IV.
