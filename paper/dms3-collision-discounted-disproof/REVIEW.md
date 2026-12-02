---
paper: dms3-collision-discounted-disproof
editorial_status: major-update
target_venue: "IEEE Trans. Inf. Theory (short Regular Paper); ISIT-length version also viable"
category: network-info-theory
review_rounds: 2
last_reviewed: 2026-12-02
verdict_summary: "Pass 2 (fresh-context referee). Mathematics re-derived and independently re-computed; no error found in the achievability, the finite-n error analysis, or the converse. Every Theorem/Proposition/Lemma matches a kernel-verified Lean theorem for the region R_NE as defined in the paper. Blocking finding: the published Nair-El Gamal Prop. 5 (TIT 2009, eq. (18), with rate transfer) is NOT the region in the paper or in the formal statement; that region is the arXiv-preprint form, which is contained in the published one. The witness still lies outside the published region (the converse uses only two inequalities common to both forms), and the paper now says so, but that extension is not Lean-verified. Title changed to 'Strict Sub-Optimality of ...'. Novelty: no prior proof of non-tightness found."
next_steps: "(1) DONE 2026-12-02: Lean theorem for the PUBLISHED Prop. 5 region (PaperProofs/Dms3PublishedRegion.lean, 77289c7: published_linear_ub, witness_not_mem_published, capacity_ne_published, frozen_subset_published; leanchecker OK, standard axioms); main.tex now states it as Theorem 1(d). (2) Statement-fix request for the frozen nairElGamalInnerBound (preprint form) posted on AGENT-BOARD for claude-known. (3) BLOCKING: verify the Nair-Yazdanpanah ISIT 2017 configuration from the full text. (El Gamal-Kim checked 2026-12-02: their Lecture Notes, arXiv:1001.3404v1, Lecture 9 'General Broadcast Channels', pp. 9-47/9-48, state exactly the six eq. (18) inequalities with the two Markov chains, call it tight only for the multilevel / less-noisy cases, and list the general 3-receiver DMS capacity as open; no non-tightness claim.) (4) Ship the 273-triangle certificate as supplementary material with an independent exact-integer checker. (5) human_signoff_required: author list, independent human verification of proofs."
tags: [broadcast-channel, degraded-message-sets, three-receiver-dmbc, indirect-decoding, marton-coding, formal-verification]
---

# Peer Review & Editorial Ledger: `dms3-collision-discounted-disproof`

## Editorial Verdict

- **Status:** `major-update` after Pass 2 (fresh-context referee, 2026-12-02). The
  mathematics checks out and every numbered result is Lean-backed for the preprint form of the
  region. The blocking gap: the headline claim for the *published* NE Prop. 5 rests on an
  elementary remark that is not yet Lean-verified. See "Pass 2" below.
- **Target venue:** IEEE Trans. Inf. Theory (Regular Paper).
- **Standalone compliance:** no codebase or catalog leakage. An automated grep of `main.tex`
  and `references.bib` for catalog, frozen-statement, `InfoTheory`, repository paths,
  `REVIEW`, `verify_proof`, `leanchecker`, `trustLevel`, commit hashes and agent names finds
  only the template's "Prepared and reviewed with AI assistance" footnote. There is one
  human-style formal-verification remark (Remark 5).
- **Build check:** `tectonic -X compile main.tex` gives 0 errors, 0 undefined references or
  citations, 0 overfull or underfull hboxes, and 0 BibTeX warnings. The only messages are
  the four `TU/ptm` font-shape substitution warnings that also appear for the compliant
  `cost-free-coset-3dmbc` paper.
  - Abstract: 244 words, one paragraph, no displayed equations, `\cite` or `\ref`.
  - Bibliography: 18/18 `.bib` entries cited, 0 missing.

## What exactly is proved (statement match)

The frozen statement asserts, for every finite-alphabet 3-DMBC $W$, that
`dms3CapacityRegion W = nairElGamalInnerBound W`. Here:

- `dms3CapacityRegion W` is the closure of the operationally achievable set.
  - There are $\max\{1,\lfloor 2^{nR}\rfloor\}$ messages.
  - The error is the average over uniform $(M_0,M_1)$ that any receiver errs.
  - The error criterion must hold for **all** $n\ge n_0$.
- `nairElGamalInnerBound W` is the closure of the union, over all $(k_1,k_2,k_3)\in\mathbb N^3$
  and all joint laws of $(U_1,U_2,U_3,X)$, of the 10-inequality region. It is written with
  $V_2=(U_1,U_2)$ and $V_3=(U_1,U_3)$.

I compared it against the published NE 2009 Prop. 5 (TIT 55(10), eq. (18); arXiv
0712.3327v2, eq. (14)), which I extracted to text from both versions. The six lines of
Prop. 5 expand to exactly the 10 inequalities.

> **Correction (Pass 2, 2026-12-02).** The sentence above is true only for the arXiv
> preprint, eq. (14). The published eq. (18) (checked from a rendered image of p. 4486 of the
> journal PDF; the text extraction drops the formulas) uses rate transfer
> ($R_1=S_0+S_1+S_2+S_3$). It drops $R_1\le I(X;Y_1|V_2)+I(X;Y_1|V_3)$ and
> $R_1\le I(X;Y_1|U)$, and adds
> $2R_0+2R_1\le I(V_2;Y_2)+I(V_3;Y_3)+I(X;Y_1|U)+I(X;Y_1|V_2,V_3)-I(V_2;V_3|U)$.
> Hence preprint region $\subseteq$ published region. See Pass 2 below. Prop. 5 is an **inner bound** (achievable
region). NE prove it tight when $Y_1$ is less noisy than $Y_3$ (Prop. 7). They do not claim
or conjecture that it is tight in general: the conclusion only asks about optimality for
deterministic and Gaussian classes.

`theorem disproof : ¬ Statement` instantiates the statement at
$W_{\rm eb} = W_{1/16}$ ($X\in\mathrm{Fin}\,3$, $Y_1=\mathrm{BEC}_{1/16}(X)\in\mathrm{Fin}\,4$,
$Y_2=\mathbf 1[X=2]$, $Y_3=\mathbf 1[X=1]$). It then shows
$(2545/10000, 12144/10000)\in\mathcal C(W)$ and $\tfrac43R_0+R_1\le 155325/100000$ on
`nairElGamalInnerBound`. The paper's Theorem 1 states exactly these:

- (a) the point is achievable;
- (b) the linear bound holds on $\mathcal R_{\rm NE}(W)$;
- (c) $46612/30000 > 155325/100000$;
- hence $\mathcal C(W)\neq\mathcal R_{\rm NE}(W)$.

The rate point is $(R_0,R_1)=(0.2545, 1.2144)$ with $R_1 = 2S$, $S = 0.6072$, binning rate
$B = 0.0723$, and $T = S + B$. The message structure is $M_0$ to all three receivers and
$M_1$ to $Y_1$ only.

**What is shown to fail:** NE Prop. 5 (with closure, for any auxiliary cardinalities) is
not the capacity region. **What is not claimed:**

- NE's proof is not claimed to be wrong. Their region is achievable, and the paper says
  their analysis is conservative.
- The general "8-inequality" collision-discounted region is not claimed to be achievable.
  It appears only as Open Problem 1.
- The capacity of $W$ is not claimed.

## Paper → Lean correspondence (commit `aa0421a`; files unchanged at HEAD)

All Lean files are under `lean/InfoTheory/`. Abbreviations: `S/` =
`Solutions/DegradedMessageSetsBcThreeReceiversSupport/`; `P/` =
`Problems/DegradedMessageSetsBcThreeReceivers.lean`. The `verify_proof --verify` OK for this
problem is taken from the AGENT-BOARD log; I did not run `lake` or `leanchecker` myself
(another process owns the toolchain). A grep finds no `sorry`, `admit` or `axiom` in the 10
files.

### Definitions

| Paper item | Lean declaration(s) | File |
|---|---|---|
| Def. 1 (codes, achievability, $\mathcal C$) | `IsDMS3Achievable`, `dms3CapacityRegion` | `P/` |
| $\mathcal R(p)$, eqs. (1)–(6), $\mathcal R_{\rm NE}$ | `nairElGamalInnerBound` | `P/` |
| Channel $W_{1/16}$ (Sec. II-D) | `W_eb`, `becTrans`, `f2`, `f3`, `eraseAt`, `erasureProb`, `sum_W_eb_power_eq_sum_erasure` | `S/Channel.lean` |
| $(R_0^*,R_1^*)$, $S$, $B$, $T$ | `R0_wit`, `R1_wit`, `S_wit`, `B_wit`, `T_wit`, `R1_wit_eq` | `S/Channel.lean` |
| Sec. IV-B sets, $\rho$, $d_2$, $d_3$, $p_n$, $P_n$ | `Ω1`, `Ω2`, `Ω3`, `matchRel`, `d2`, `d3`, `pMatch`, `matchRel_deg_left/right`, `pMatch_eq_left`, `seqU2`, `seqU3`, `seqX`, `pX_n`, `HX_n`, `HXgU1_n`, `HU3gU12_n`, `HU2gU13_n` | `S/TypesAndCounts.lean` |
| Encoder, tie-breaking, decoders (Sec. IV-C) | `choiceWeight`, `tableProb`, `codewordOf`, `encOf`, `dec1Of` (selected triples only: the G2 fix), `dec2Of`, `dec3Of`, `codeErr` | `S/Achievability.lean` |

### Main results

| Paper item | Lean declaration(s) | File |
|---|---|---|
| **Theorem 1** | `disproof` (uses `witness_achievable`, `nairElGamalInnerBound_linear_ub`, `witness_objective_val`) | `Solutions/DegradedMessageSetsBcThreeReceivers.lean` |
| Thm 1(c) arithmetic | `witness_objective_val` + `linarith` in `disproof` | `S/Channel.lean` |
| **Prop. 1** (achievability) | `witness_achievable` | `S/Achievability.lean` |
| **Prop. 2** (finite-length bound) | `expected_msg_err_le` (private); decomposition `pointwise_C_err_le`, `dec1Of_err_implies`; terms `avg_Enc_le`, `avg_R2_le`, `avg_R3_le`, `avg_Bad_le`, `avg_Ev1_le`, `avg_Ev2_le`, `avg_Ev3a_le`, `avg_Ev3b_le`, `avg_Ev4a_le`, `avg_Ev4b_le` | `S/Achievability.lean` |
| Proof of Prop. 1 (asymptotics, derandomization) | `witness_achievable` body, `poly_mul_two_rpow_neg_tendsto`, `exists_code_of_expected_msg_err_le`, `exists_le_of_weighted_sum_le` | `S/Achievability.lean`, `S/CoveringLemmas.lean` |
| **Prop. 3** (bound on $\mathcal R_{\rm NE}(W)$) | `nairElGamalInnerBound_linear_ub`, `unclosed_nairElGamal_linear_ub` (private) | `S/NEUpperBound.lean` |
| Proof of Prop. 3: the $(1/3,1/3)$ combination and the three nonnegative CMIs | body of `unclosed_nairElGamal_linear_ub` | `S/NEUpperBound.lean` |

### Lemmas

| Paper item | Lean declaration(s) | File |
|---|---|---|
| Lemma 1 (rate margins) | `witness_rate_margins` with `I2_star`, `I23_star`, `K_star`, `L1_star`, `L2_star` | `S/LogBounds.lean` |
| Lemma 2 (type asymptotics) | `asymptotic_type_bounds` | `S/TypesAndCounts.lean` |
| Lemma 3 (matching, Chebyshev) | `matching_empty_prob_le` | `S/CoveringLemmas.lean` |
| Lemma 4 (covering, $(9/10)^K$) | `covered_fraction_tail_le` | `S/CoveringLemmas.lean` |
| Lemma 5 (inverse second moment) | (1) `binomial_inv_sq_le`; (2) `inv_sq_Srest_le` | `S/CoveringLemmas.lean` |
| Lemma 6 (selection domination) | (1) `tieBreak_single_le`; (2) `tieBreak_distinct_le`; (3) `tieBreak_collide_le` | `S/CoveringLemmas.lean` |
| Lemma 7 (constants 24 / 528 / 528/N) | `domination_constants` (private), `nine_tenths_pow_le_inv_pow4` | `S/Achievability.lean` |
| Lemma 8 (erasure Chebyshev) | `erasure_chebyshev_tail` | `S/CoveringLemmas.lean` |
| Eq. (7) and the good-$E$ definition (the G1 fix: per-sub-block weights of the **transmitted** triple) | `isGoodErasure`, `wEv1`–`wEv4`, `bad_erasure_prob_le` | `S/ErasureBounds.lean` |
| Lemma 9 (completion bound) and (1)–(3) | `typeClass_erasure_completions_le`; `event1_good_erasure_bound`, `event2_good_erasure_bound`, `event3b_good_erasure_bound`, `event4b_good_erasure_bound` | `S/TypesAndCounts.lean`, `S/ErasureBounds.lean` |
| Rx2/Rx3 uniformity (proof of Prop. 2) | `rec2_collision_prob`, `rec3_collision_prob` | `S/TypesAndCounts.lean` |
| Lemma 10 (erasure identity) | `ebJoint_entropy_Y1_pair`, `ebJoint_condMutualInfo_X_Y1` (private) | `S/NEUpperBound.lean` |
| Lemma 11 ($4q(1-q)\le h(q)$) | `four_mul_mul_one_sub_le_binaryEntropy` | `S/LogBounds.lean` |
| Lemma 12 (per-slice bound) | `slice_bound` (private); data processing via `klDivergence_channel_le` (Bridge) | `S/NEUpperBound.lean` |
| Lemma 13 (simplex certificate) | `simplexObj_le`, `simplexObj_le_tangentUB`, `tangentUB_convex_three`, `checkTree_sound`, `certTree_valid` (`decide`); `certTree` has 273 leaves; log enclosures `logIntLo_le`, `le_logIntHi`, `ln2_lo`, `ln2_hi` | `S/SimplexCert.lean`, `S/SimplexTreeData.lean`, `S/LogBounds.lean` |
| Lemma 14 ($T_2$ bound) | `T2_bound`, `binaryEntropy_le_gibbs` | `S/LogBounds.lean` |

### Paper items not in Lean

These appear only as labelled remarks or open problems.

| Paper item | Status |
|---|---|
| Remark 1 (equivalence with NE's Markov form; $\mathcal R_{\rm NE}\subseteq\mathcal C$) | **Not in Lean.** Elementary. Labelled "not part of the formal verification". |
| Remark 2 (strict inclusion $\mathcal R_{\rm NE}(W)\subsetneq\mathcal C(W)$) | **Not in Lean.** Uses NE's published achievability through Remark 1. |
| Remark 3 (mechanism; FM heuristic) | **Not in Lean.** Labelled heuristic. |
| Remark 4 (float maxima 0.71883 / 0.83173; $\approx1.5088$ at $P^*$) | **Not in Lean.** Labelled "not used in the proofs". Re-computed in this pass. |
| "Under $P^*$ these constants equal $I(V_2;Y_2)$, …" (Sec. IV-A) | **Not in Lean.** Labelled "used only for interpretation". The proofs use only the constants. |
| Margin decimals in the proof of Lemma 1 | Float values, labelled "Numerically". Lean certifies only the strict inequalities. |
| Open Problems 1–3 | Open questions. |

## Mismatches between Lean and earlier informal claims (all resolved in favour of Lean)

1. **Upper-bound constant.** The earlier informal certificate (mpmath MVF branch-and-bound)
   claimed $\le 1.550733$ with a gap of $0.0030$. The Lean proof certifies only
   $0.83175 + 0.7215 = 1.55325$, through a different certificate: Gibbs-tangent convex
   upper bounds on a 273-leaf triangle tree, with $\mu$ eliminated by
   $8+17\log(q_{00}q_{11}/(q_{01}q_{10}))\ge0$, and no derivatives or MVF. The paper states
   only the Lean value, so the certified gap is $4.83\times10^{-4}$, not $3\times10^{-3}$.
   The $\approx3\times10^{-3}$ figure appears only as a numerical remark.
2. **Achievability constants and technique.** The informal Lemma 2 used Azuma–Hoeffding and
   "$\Gamma_n\le33$". Lean uses:
   - an MGF covering bound $\Pr\{r<Kp/4\}\le(9/10)^K$;
   - $\beta\le33/((N-1)^4p^2)$ once $N\ge12{,}000{,}001$;
   - and hence domination constants 24 (single selection), 528 (distinct indices) and
     $528/N$ (collision).

   The paper follows Lean.
3. **G1 (second audit).** The erasure-typicality conditioning is on the four per-coordinate
   weight sums of the **transmitted** triple (`isGoodErasure`), which gives Shannon exponents
   with no Rényi-2 loss. The tail is Chebyshev, $64/(n\delta^2)$, and is polynomial rather
   than exponential. This suffices because it sits outside every union bound. The paper
   states this explicitly.
4. **G2 (second audit).** Decoder 1 considers only *selected* triples (non-empty matching
   set), so wrong-message encoding failures never enter the union bounds. The paper's
   Decoder 1 and the proof of Prop. 2 state this.
5. **Message-count adjustment.**
   - Lean uses $M_S=\lceil2^{nS}\rceil$, $N=\lceil2^{nB}\rceil$, and an injection
     $[M_1]\hookrightarrow[M_S]^2$.
   - The single binning size $N$ is shared by both layers ($N_2=N_3=N$).
   - Receivers 2/3 decode by exact match of the $U_2$/$U_3$ sequence (deterministic
     outputs), not by joint typicality with $U_1$.

   The paper describes exactly this scheme.
6. **Lemma 7 mirrored bounds.** Lean proves the exchanged-role versions only for the distinct
   and collision constants. The paper originally said "the same bounds hold" and was
   corrected to "the last two bounds".
7. **Not formalized and not claimed:**
   - Claim 2 of the original attempt (exact FM projection);
   - Claim 5 (the general 8-inequality region);
   - the original claim that the gap is $>0.003$.

## Round-by-Round Review Log

### Round 1 (2026-12-02, Pass 0 + Pass 1: drafting and self-audit, claude-opus-5-5)

- **Sources read.** I read the frozen statement and all 10 Lean files as text, focusing on
  every exported statement used above. I also read the audited attempt and both audits
  (`2026-12-02-claude-audit.md`, `2026-12-02-claude-lemma2-second-check.md`) and honoured
  their corrections (G1, G2, R5 glosses).
- **Mathematical self-audit.** I re-derived the following by hand:
  - Prop. 3, the $(1/3,1/3)$ combination: the coefficients $2e/3=1/24$ and $(1+e)/3=17/48$,
    and the coefficient $\eb$ on $H(X\mid U_1)$.
  - Lemma 12, Steps 1–3: $\mu\le\min(p_1,p_2)$, the 3-case inequality, the identity
    $E[\hat y(1-Y)]=E[\hat y(1-\hat y)]$, and the test channel's law
    $(p_0+\mu,p_1-\mu,p_2-\mu,\mu)$.
  - Lemma 13's $\mu$-elimination condition. It matches Lean's `8 ln2 + 17 ln(...) ≥ 0`. The
    vertex check constants $-45, 17, 47, 28368, 34632$ correspond to
    $48\cdot(15/16, 17/48, 47/48, 0.591, 0.7215)$. The root triangle
    $(1,0,0),(0,0,1),(0,\tfrac12,\tfrac12)$ is the half-simplex $p_1\le p_2$. The tree has
    273 leaves (counted).
  - Lemma 11's proof (rewritten correctly via $g'(1/2)=0$).
  - Lemma 10's proof.
  - Lemmas 3–7. The constants are $4\sqrt{33}\approx22.98\le24$ and $16\cdot33=528$.
  - The Ev3b/Ev3a/Ev1 summations in Prop. 2.
  - The exponent bookkeeping in the proof of Prop. 1.
- **Numerical re-checks (this pass).**
  - Margins:
    - $I_2^*-R_0^*-T=6.806\times10^{-5}$;
    - $2B-I_{23}^*=1.157\times10^{-4}$;
    - $L_1^*-R_1^*=9.55\times10^{-5}$;
    - $L_2^*-(S-B)=4.62\times10^{-3}$;
    - $K^*-R_0^*-R_1^*=0.01356$;
    - $I_{23}^*-B=0.0722$.
  - Lemma 14: $-\tfrac43\log(1-q_0)=0.8317314\le0.83175$, with slope $-3.9\times10^{-6}<0$.
  - $\max G$ on a $300$-grid in $(p_1,p_2)$ $\times$ 25 values of $\mu$: $0.718822\le0.7215$.
    $\max T_2=0.8317286$.
  - The NE region at $P^*$ gives $1.50878$.
  - A random-law check of the Prop. 3 reduction (4,000 random $P$ with
    $|U_i|\le3$) gives $\min(\text{RHS}-\text{LHS}) = -4\times10^{-16}$ (float zero), and
    $\max\tfrac13(\text{RHS}_9+\text{RHS}_{10}) = 1.488$.

    The script is in the session scratchpad only. It reimplements the chain from scratch.
- **Issues found and fixed in Pass 1:**
  1. Lemma 11's concavity argument was incomplete; it is now proved via $g'(1/2)=0$.
  2. Lemma 7 overclaimed the mirrored bounds; corrected.
  3. Lemma 9(1)'s symmetry sentence was reworded: every sequence in the class has the same
     number of related preimages.
  4. The margin decimals were relabelled as numerical.
  5. The discussion's "true gap" was reworded as a numerical lower estimate.
  6. The claim that two-receiver Marton "does not embed" was softened to "we are not aware of
     a reduction".
  7. Seven overfull hboxes were removed, and the uncited `Cover72` is now cited.
- **Novelty & literature check.** Web searches were run on 2026-12-02; each source below was
  verified via arXiv, Crossref or Semantic Scholar metadata.
  - **Nair–El Gamal 2009** (TIT 55(10):4479–4493, DOI 10.1109/TIT.2009.2027512; arXiv
    0712.3327v2). Full text extracted from both the arXiv version and the published version.
    - Prop. 5 is an inner bound, eq. (18) in the journal version.
    - Remark 5.1 states that the scheme works for any $p$.
    - Prop. 6 is an outer bound; Prop. 7 gives tightness under less-noisy.
    - The conclusion poses optimality only for deterministic and Gaussian classes.
    - Receiver-1 event (c) is analysed as $S_1+S_3<I(X;Y_1\mid U_2)$, which confirms the
      audits' diagnosis.
    - Proposition numbering is identical in the arXiv and journal versions.
  - **Nair–Wang** (ISIT 2009, pp. 1844–1848; arXiv 0806.4415): full text read. It treats
    $M_1$ to **two** receivers, a different configuration.
  - **Nair–Yazdanpanah** (ISIT 2017, pp. 1038–1042): metadata only, abstract not
    retrievable. Its configuration ($M_1$ to two receivers) is *inferred*: NE 2009 already
    showed that superposition coding is suboptimal for $M_1$ to $Y_1$ only. **To verify.**
  - **Saeedi Bidokhti–Prabhakaran** ("Is non-unique decoding necessary?", TIT 60(5), 2014;
    Crossref lists two authors; the ISIT 2012 version adds Diggavi). Abstract and intro
    read, and the first audit read §II and App. A. They replace non-unique decoding by joint
    unique decoding without rate loss and do not refine event (c).
  - **Saeedi Bidokhti–Prabhakaran–Diggavi** (TIT 62(9), 2016; arXiv 1411.2417): abstract
    read. They give a block-Markov scheme for BCs with two nested messages whose region
    includes the previously known ones; **strictness was left open**. Whether their region
    contains our point is unknown (Open Problem 3).
  - **Salman–Varanasi** (arXiv 1812.10520) and **Romero–Varanasi** (arXiv 2011.04745):
    abstracts read; the first audit read Romero–Varanasi in full. Neither claims
    non-tightness of NE Prop. 5.
  - **Bandemer–El Gamal–Kim** (TIT 2015) and **Sen–Lim–Kim** (TIT 2020): abstracts read.
    They give optimal-decoding rate regions for random code ensembles; Sen–Lim–Kim
    characterize the region of Marton's random coding under ML decoding. Both are cited as
    the natural framework and do not treat this configuration.
  - **Huang–Liu–Liu** (arXiv 2608.19869, Aug 2026): abstract and intro read. It shows that
    Marton's inner bound is suboptimal for the two-receiver BC via a two-letter argument,
    with no mention of three receivers or degraded message sets. It is cited as an
    unrefereed recent preprint.
  - Targeted searches for "Nair–El Gamal inner bound not tight / suboptimal / improved" and
    for "Marton binning collision / selected codeword" found **no** prior proof that NE
    Prop. 5 is not the capacity region.
  - **Not checked (blocking for t-it-ready):**
    - the El Gamal–Kim textbook treatment of the NE bound (Ch. 8; no access);
    - the Nair–Yazdanpanah full text;
    - the Romero–Varanasi ISIT 2017 paper.
- **Standalone and formatting check.**
  - IEEEtran 12pt draftclsnofoot onecolumn journal with `newtxtext`; no `amsthm`, no
    `\tableofcontents`; `\IEEEPARstart`, `\markboth` and `IEEEkeywords` present.
  - Default collaborator author line and AI-use acknowledgment.
  - One verification remark with no identifiers or paths.

### Round 2 (2026-12-02, Pass 2: fresh-context adversarial referee, claude-opus-5-5)

I did not rely on the Pass-1 paper-to-Lean table. I read the frozen statement, the top-level
`disproof`, and the statements of all exported and private lemmas in the 9 support modules as
text. I did not run `lake`, `lean` or `leanchecker`.

**Verdict:** `major-update`. One blocking issue (P2-1); everything else is fixed or minor.
Mathematically the paper is correct. It is publishable in principle as a short T-IT regular
paper; an ISIT version is also natural.

#### P2-1 (major, blocking; text fixed, Lean gap open). The published Prop. 5 is not the paper's region.

- **Source check.** I downloaded both versions of Nair–El Gamal.
  - The arXiv v2 (0712.3327) Prop. 5, eq. (14), matches the paper's (1)–(6) and the frozen
    `nairElGamalInnerBound` exactly.
  - The published TIT version (55(10), p. 4486, eq. (18)) was read from a rendered page
    image, because text extraction drops formulas. It is different. With rate transfer
    $R_1=S_0+S_1+S_2+S_3$ it:
    - drops $R_1\le L_2+L_3$ and $R_1\le L_1$;
    - adds $2R_0+2R_1\le I_2+I_3+L_1+L_{23}-I_{23}$.
- **Consequences.**
  - Because (5) and $R_1\le L_1$ imply the new bound, preprint $\subseteq$ published $\subseteq\mathcal C$.
  - The old Remark 1 said the published region is contained in $\mathcal R_{\rm NE}$. That
    is false as stated. Pass 1's statement-match claim was also wrong (corrected in place
    above).
- **Why the result survives.**
  - Prop. 3 uses only (5) $2R_0+R_1$ and (6) $2R_0+2R_1$, which are among the published
    constraints. So the witness is outside the published region too.
  - In Lean, the per-distribution lemma `unclosed_nairElGamal_linear_ub` (private,
    `NEUpperBound.lean`) indeed takes only `hineq9` and `hineq10` as hypotheses.
- **Fixed in text.**
  - Remark 1 is rewritten. It now covers the preprint form, the published form, the
    inclusion, and the extension of Thm 1(b), and it is labelled not formally verified.
  - Remark 2, Remark 3, Remark 5, the introduction, the abstract, the discussion and Open
    Problem 1 are updated.
  - New bib entry `NairElGamal08arXiv`.
- **Open (blocking for `t-it-ready` under the Lean-gating rule).** The abstract and title
  claim the published form, but no Lean theorem states it.
  - Remedy: a small Lean theorem on the published region, defined like the frozen
    `nairElGamalInnerBound` with the eq. (18) constraint list. It follows in a few lines from
    `unclosed_nairElGamal_linear_ub`, which must be made public or re-exported.
  - Catalog issue (statement-fix issue, not a paper fix): the frozen statement models the
    preprint region. If that region is strictly smaller than the published one for some
    channel, `Statement` is false for a trivial reason.
    - My numerical search did not separate the two regions on $W_{1/16}$ for this objective.

#### P2-2 (moderate, fixed). Framing

- NE did not conjecture that Prop. 5 is tight. Their conclusion only asks about optimality
  for deterministic and Gaussian classes.
- The paper now says this explicitly. It also says that NE's analysis is valid but
  conservative, in the introduction, the abstract and the README, so it no longer implies
  that their proof is wrong.
- **Title.**
  - The old title ("… Is Not the Capacity Region: Collision-Discounted Marton Binning …")
    was accurate but ambiguous: NE have several inner bounds. It also sold an error-analysis
    refinement as a new scheme.
  - New title: "Strict Sub-Optimality of the Nair–El Gamal Inner Bound for Three-Receiver
    Broadcast Channels with Two Degraded Message Sets". This follows the style of
    Nair–Yazdanpanah and Huang–Liu–Liu.
  - The word "disproof" (slug only) is a misnomer for an inner bound that nobody conjectured
    tight. It should not appear in any public title. The slug is kept because `build.py`
    registers it.

#### P2-3 (minor, fixed). Related work

- Added Salman–Varanasi, IEEE TIT 69(1):194–222, 2023 (arXiv 1812.10525). Example 10 of the
  arXiv version treats exactly this message set ($E=\{1,123\}$) on combination networks.
  - It shows that a superposition-only scheme, with specific single-distribution choices,
    falls short of the combination-network capacity.
  - It calls the general region "potentially strictly larger".
  - Neither point proves NE Prop. 5 non-tight. The paper now cites it.
  - The pinpoint "Example 10" is not cited, because journal numbering is unverified.
- Replaced the arXiv-only Salman–Varanasi 1812.10520 with its journal version (TIT
  66(1):65–81, 2020; Crossref).
- Checked Bib metadata via Crossref:
  - NE09, BP14, BPD16 and BEK15 are confirmed.
  - Sen–Lim–Kim is TIT 66(10):6200–6221.
  - Nair–Wang ISIT 2009 is pp. 1844–1848.
  - Nair–Yazdanpanah ISIT 2017 is pp. 1038–1042.
  - Romero–Varanasi is still arXiv-only (not withdrawn).
- 20/20 entries are cited.

#### P2-4 (minor, fixed). Numerical remark

- I added an independent dense estimate. A randomized local search over $|\mathcal U_1|\le4$
  and $|\mathcal U_2|,|\mathcal U_3|\le3$, for both forms, gives $\sup(\tfrac43R_0+R_1)\approx1.5433$.
- The discussion now says the true gap is "about $10^{-2}$" instead of "at least about
  $3\times10^{-3}$". The gap is not certified, and the remark still says so.

#### P2-5 (minor, not changed). Lemma 10 generality

- The paper states the erasure identity for any $A$ with $A\to X\to Y_1$.
- Lean (`ebJoint_*`, private) proves it for $A=g(U_1,U_2,U_3,X)$ under the channel-induced
  joint law, which is the only use. This is an acceptable specialization.

#### P2-6 (to verify, human or a later pass)

- Nair–Yazdanpanah 2017's configuration ($M_1$ to two receivers) is still inferred, not read.
- El Gamal–Kim Ch. 8's version of the bound has not been checked.

#### Lean faithfulness (re-done independently)

- **Operational definition.**
  - `IsDMS3Achievable` uses $\max\{1,\lfloor2^{nR}\rfloor\}$ messages and the average error
    over uniform $(M_0,M_1)$ that any receiver errs.
  - It holds for all $n\ge N$ (not just infinitely many $n$).
  - `dms3CapacityRegion` is the closure. This matches Def. 1.
- **Channel.** `W_eb` matches Sec. II-D: BEC$_{1/16}$ into Fin 4 with 3 = erasure,
  $f_2=\mathbf 1[X=2]$, $f_3=\mathbf 1[X=1]$.
- **Witness constants.** `R0_wit` and `R1_wit` are 2545/10000 and 12144/10000.
  - `witness_objective_val` gives 46612/30000.
  - `nairElGamalInnerBound_linear_ub` gives 155325/100000.
  - The auxiliary alphabets are arbitrary $(k_1,k_2,k_3)\in\mathbb N^3$, and closure is taken.
- **Statement-by-statement match.** Each of the following matches the paper statement,
  including constants and hypotheses:
  - Lemma 1 ↔ `witness_rate_margins` (six strict inequalities);
  - Lemma 2 ↔ `asymptotic_type_bounds`;
  - Lemmas 3–8 ↔ `matching_empty_prob_le`, `covered_fraction_tail_le`,
    `binomial_inv_sq_le`/`inv_sq_Srest_le`, `tieBreak_{single,distinct,collide}_le`,
    `domination_constants` ($N\ge12{,}000{,}001$, $(N-1)p_n\le1$), `erasure_chebyshev_tail`;
  - Lemma 9 ↔ `typeClass_erasure_completions_le` + `event{1,2,3b,4b}_good_erasure_bound`;
  - Prop. 2 ↔ `expected_msg_err_le` (same nine terms, injective $\iota$);
  - Lemma 11 ↔ `four_mul_mul_one_sub_le_binaryEntropy`;
  - Lemma 12 ↔ `slice_bound`;
  - Lemma 13 ↔ `simplexObj_le` (273 leaves counted; root triangle $(2,0,0),(0,0,2),(0,1,1)/2$;
    $\mu$-condition `8 ln2 + 17 ln(q00 q11/(q01 q10)) ≥ 0` matches (8));
  - Lemma 14 ↔ `T2_bound`.
- **No overclaims.** No paper Theorem, Proposition or Lemma is stronger than its Lean
  counterpart for $\mathcal R_{\rm NE}$ as defined. The only unverified content is in the
  labelled remarks, now including the published-form extension.

#### Mathematics (re-derived)

- **Matching (Chebyshev).** Pairwise independence follows from biregularity.
- **Covering MGF bound.** $e^{1/4}(1+e^{-1})/2=0.878\le0.9$, and the stopping argument is valid.
- **Inverse moment.** The identity $\binom m b/((b+1)(b+2))=\binom{m+2}{b+2}/((m+1)(m+2))$ holds.
- **Selection lemma (3).** $|\mathcal M|\ge1+S(C_2^-,C_3^{(-k)})$. Conditional independence
  of $C_3$ and $C_3'$ given $C_2$, and Jensen, are used correctly.
- **Constants.** $4\sqrt{33}=22.98\le24$ and $16\cdot33=528$. Also $(9/10)^K\le K^{-4}$
  holds already for $K\gtrsim 400$; the threshold 12,000,000 is generous but harmless.
- **Erasure tail.** Chebyshev with weights in $[0,4]$ (probabilities $\ge1/16$ for
  $n\ge80$; the worst case is $4/59$). The four events give $64/(n\delta^2)$. The
  polynomial tail depends only on (transmitted triple, $E$), so it sits outside all union
  bounds. This is correct.
- **Completion bound.** Correct; the multiset equality on $E^c$ justifies Gibbs.
- **Ev1/Ev2/Ev3a/Ev3b sums.**
  - Ev3b: $|\Omega_2|d_3\cdot d_3\cdot\text{frac}\cdot528/(N|\Omega_2|d_3^2)=528\,\text{frac}/N$. ✓
- **Exponents in Prop. 1.**
  - The $p_n$ exponent equals $I_{23}^*$ exactly; I checked this numerically.
  - $(N-1)p_n\le1$ follows from $B<I_{23}^*-\delta$.
- **Prop. 3 chain.** I verified each step by entropy expansion:
  - the $(1/3,1/3)$ combination;
  - $H(X|U_1U_2U_3)\le H(X|V_2)+H(X|V_3)-H(X|U_1)+I_{23}$, whose slack is exactly
    $I(U_2;U_3|U_1,X)$;
  - the coefficients $2e/3=1/24$ and $(1+e)/3=17/48$;
  - the slice decomposition;
  - Lemma 12, Steps 1–3 (including $5/8+17/48=47/48$);
  - Lemma 13's $\mu$ elimination;
  - Lemma 11's sign-change argument.

#### Independent numbers (mpmath, 40 digits)

- **Rates and gap.**
  - $\tfrac43R_0^*+R_1^*=1.5537333\ldots$, and the certified gap is $4.8333\times10^{-4}$.
  - $I_2^*=0.9340681$, $I_{23}^*=0.1444843$, $K^*=1.4824602$, $L_1^*=1.2144955$, $L_2^*=0.5395207$.
- **Margins.**
  - $I_{23}-B=0.07218$ and $2B-I_{23}=1.157\times10^{-4}$.
  - $I_2-R_0-T=6.806\times10^{-5}$ and $K-R_0-R_1=0.01356$.
  - $L_1-R_1=9.548\times10^{-5}$ and $L_2-S+B=4.621\times10^{-3}$.
  - Without the discount, $L_2-S=-0.0677$.
- **Lemma 14.** The slope is $-3.92\times10^{-6}<0$ and the constant is $0.8317314\le0.83175$.
- **Grid maxima.** $\max G=0.718824$ on a 400-grid × 60 values of $\mu$ (bound 0.7215), and
  $\max T_2=0.8317286$.
- **NE region at $P^*$.** $1.5087816$ in both forms. At $P^*$, (5) has slack $2.5\times10^{-4}$
  and (6) is violated by $0.135$.
- **Dense maximization.** I ran 12 independent runs of $(4/3)R_0+R_1$ over $\mathcal R(p)$,
  $\mathcal R^{\rm pub}(p)$ and the (5)+(6) relaxation, with alphabets up to $4\times3\times3$
  (random restarts with polishing, each $p$ solved exactly as a 2-D LP). The best value is
  $1.54319$, below 1.55325 and below the witness.

#### Standards and build

- The abstract has 246 words (248 if `~` is split), is one paragraph, and has no displayed
  math, `\cite` or `\ref`.
- The IEEEtran options are as required.
- Leakage grep: only the template AI-assistance footnote and acknowledgment. There is one
  human-style Lean remark, which now says that the formalized region is $\mathcal R_{\rm NE}$.
- `tectonic -X compile main.tex` gives 0 errors, 0 undefined references or citations, and 0
  overfull or underfull boxes. The only warnings are the four known `TU/ptm` font-shape
  substitutions, and BibTeX gives no warnings.

#### Significance (honest)

- The paper settles a natural question that has been open since 2009. It gives the first
  proof that the NE inner bound for this configuration is not the capacity region, with an
  explicit single-letter witness and a fully formalized proof.
- **Weaknesses:**
  - The gain comes from a sharper analysis of the *same* ensemble, not a new scheme.
  - The certified gap is tiny ($4.8\times10^{-4}$ bits).
  - The general collision-discounted region is only conjectured (Open Problem 1).
- **Expected referee response.** A demanding T-IT referee will likely accept it as a concise
  regular paper, or ask for the general region. Proving Open Problem 1, even for
  deterministic $Y_2,Y_3$ and erasure $Y_1$, would make it a clear regular paper. It is not
  archive material.

## Known Limitations / Open Checks

- **Small certified gap.** The certified gap is small ($4.83\times10^{-4}$ bits). It is
  rigorous (kernel-checked), but referees may ask for a larger or cleaner example.
- **Witness tied to one channel.** The witness is a single channel with $e=1/16$; the
  mechanism is general but unproved in general (Open Problem 1).
- **Supplementary data.** Lemma 13 relies on a 273-triangle certificate whose data is not
  printed in the paper. It must ship as supplementary material, ideally with a short
  independent checker in exact integer arithmetic.
- **Lemma 6 proof detail.** In Lemma 6 the paper's proof excludes a second index $j_0$ so
  that all three parts use $\beta_{N_2-2,N_3-1}$, as in Lean. A referee may prefer the
  tighter $N_2-1$ version for part (3); it is not needed.

## Concrete Next Steps

1. Run a fresh-context Pass-2 adversarial IEEE T-IT referee. Focus on Lemma 6(3) and the
   Ev3b computation in Prop. 2, Lemma 9(1)–(3), the reduction in Prop. 3, and the
   paper-to-Lean table. Bounce back to Pass 1 if any blocking issue remains.
2. Close the literature items:
   - El Gamal–Kim Ch. 8;
   - the Nair–Yazdanpanah 2017 full text (confirm its configuration);
   - the Romero–Varanasi ISIT 2017 paper;
   - whether the Saeedi Bidokhti–Prabhakaran–Diggavi 2016 block-Markov region contains
     $(0.2545,1.2144)$ on $W_{1/16}$ (if it does, reframe priority accordingly).
3. Produce the supplementary artifact: the triangle list with integer parameters, and a
   stand-alone exact-integer checker for Lemma 13 and Lemma 14.
4. Obtain independent human author verification and sign-off.

## Coordinator update (2026-12-02, after Round 2)

- Pass-2 item P2-1 (Lean gap for the published region) is closed. `lean/InfoTheory/PaperProofs/Dms3PublishedRegion.lean` (77289c7) defines `nairElGamalPublishedRegion` with the six eq. (18) inequalities, in the frozen file's parametrisation (V2=(U1,U2), V3=(U1,U3), so the Markov chains hold by construction). It proves `published_linear_ub`, `witness_not_mem_published`, `capacity_ne_published` and `frozen_subset_published`. The coordinator re-ran build, `leanchecker` and `#print axioms` (standard only). The only change to Solutions was removing `private` from `unclosed_nairElGamal_linear_ub`; `verify_proof --verify degraded-message-sets-bc-three-receivers` still passes.
- The eq. (18) inequality list was transcribed by the coordinator from the journal page image (TIT 55(10), p. 4486). The Lean agent cross-checked it against the rate-splitting constraints restated in Bidokhti–Prabhakaran–Diggavi (arXiv 1312.4378).
- main.tex: Theorem 1 gains part (d) (the bound on RNE^pub) and the consequence C(W) ≠ RNE^pub(W). Remark 1's final paragraph now points to Theorem 1(d). The formal-verification remark now covers both regions. Recompiled: 0 errors, 0 undefined refs/cites, 0 overfull hboxes.
- Status stays `major-update` because of the open literature items (3) and the supplementary-material item (4).

## Literature item: El Gamal–Kim (2026-12-02, coordinator)

- Source read: El Gamal–Kim, *Lecture Notes on Network Information Theory*, arXiv:1001.3404v1 (Jan. 2010), Lecture 9 "General Broadcast Channels". This is the precursor of Ch. 8 of the 2011 book. The local file was supplied by the user; the 2011 book itself was not checked.
- Pp. 9-47 and 9-48 ("Inner Bound for k > 2 Receivers") state the Nair–El Gamal proposition with exactly the six inequalities of published TIT eq. (18) and the Markov chains U→V2→(V3,X), U→V3→(V2,X). This independently confirms the region encoded in `PaperProofs/Dms3PublishedRegion.lean` and stated as Theorem 1(d).
- They call the region tight only for the multilevel DM-BC and for Y1 less noisy (marked "(check)"). P. 9-52 lists "What is the capacity region of the general 3-receiver DM-BC with degraded message sets?" as an open problem.
- No non-tightness result or example is given, so the novelty claim stands. The only remaining literature item is the Nair–Yazdanpanah ISIT 2017 full text.

