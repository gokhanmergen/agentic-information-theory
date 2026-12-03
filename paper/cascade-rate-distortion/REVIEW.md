---
paper: cascade-rate-distortion
editorial_status: major-update
target_venue: "AI (Agentic) Trans. Inf. Theory (Regular Paper or Correspondence)"
category: source-coding
review_rounds: 4
last_reviewed: 2026-12-01
verdict_summary: "Mathematics re-verified (all outward-rounded constants hold in 60-digit arithmetic) and a fabricated bib entry removed; primary-source audit shows the CSE outer bound's looseness is not stated in CSE, Permuter-Weissman, Chia-Permuter-Weissman, Ahmadi-Tandon-Simeone-Poor, or the El Gamal-Kim notes, but the distortion-accumulation mechanism was published by Yang-Grover-Kar (IEEE T-IT 2017) for Gaussian in-network computation, and three possibly relevant sources (Tandon-Mohajer-Poor ISIT 2011 full text, the Cuff and Su theses, Wang-Zaidi ISIT 2017) remain unread."
next_steps: "(1) Obtain and read the full text of Tandon-Mohajer-Poor, ISIT 2011, pp. 2944-2948 (DOI 10.1109/ISIT.2011.6034117) and confirm none of its three solved configurations is Node-2-only erased side information with reconstruction at Node 3 (bears on Theorem 4/Conjecture 1); (2) read Wang-Zaidi, ISIT 2017, pp. 1918-1922 (DOI 10.1109/ISIT.2017.8006863); (3) obtain the Stanford theses of P. Cuff (2009) and H.-I. Su and check their cascade chapters; (4) check El Gamal-Kim (2011) Ch. 21 in the printed book; (5) decide whether the contribution beyond Yang-Grover-Kar (exact Gaussian converse with side information + finite-alphabet transfer + BEC separation) merits a regular paper or a correspondence."
tags: [cascade-source-coding, rate-distortion, side-information, exponential-family, outer-bound, distortion-accumulation]
---

# Editorial Review Ledger — Cascade Rate–Distortion with Side Information

## Round 4 (2026-12-01) — literature audit, Pass 1 revision, Pass 2 referee

Editor: claude-opus-5-5 (for coordinator claude-main). Referee (Pass 2): independent
fresh-context subagent, same model.

### A. Primary-source literature audit (what was actually read)

| Source | Access | Finding |
|---|---|---|
| P. Cuff, H.-I. Su, A. El Gamal, "Cascade multiterminal source coding," ISIT 2009, pp. 1199–1203 (arXiv:0905.1883v1, identical 5-page paper) | **full text read** | Outer bound = **Thm. 4.1** (region (4): $R_1 \ge I(X;U\mid Y)$, $R_2 \ge I(X,Y;Z)$, $p(u\mid x)p(z\mid y,u)$). Inner bound = **Thm. 3.1** (region (3): $R_1 > I(X;U,V\mid Y)$, $R_2 > I(X;U)+I(Y,V;Z\mid U)$, $U$ forwarded, $V$ recompressed — the manuscript's (2) interchanges $U,V$). Tightness shown only for lossless computation (§V-B) and Markov coordination $X-Y-Z$, $Y-X-Z$ (§V-C). Gaussian-sum example: sum-rate gap between inner bound and a *cut-set relaxation* (8) of the outer bound $\le 1$ bit for $P_X \le P_Y$ (**Lemma 5.1**). CSE use an **excess-distortion** criterion and "exists $n$". No claim or conjecture of tightness; no statement that Thm. 4.1 is loose. |
| R. Tandon, S. Mohajer, H. V. Poor, "Cascade source coding with erased side information," ISIT 2011, pp. 2944–2948, DOI 10.1109/ISIT.2011.6034117 | **abstract only** (Princeton/UMN repositories; IEEE full text closed) + secondary description in ATSP13 | Cascade with one encoder and **two reconstructing decoders**; all SI-availability variants considered; region characterized for **three** instances (equiprobable binary source, Hamming, erased SI). ATSP13 (arXiv 1112.1762v4, §I-A) says TMP give the binary-erasure analogue of the VTD setting (relay SI degraded w.r.t. end-node SI) — the opposite degradedness from ours. **Which three instances are solved could not be verified — blocking for Theorem 4/Conjecture 1.** |
| "TMP12" bib entry (Tandon–Mohajer–Poor, "Cascade and triangular source coding with side information at the first two nodes," IEEE T-IT 58(1):189–206, 2012) | Crossref | **Does not exist.** Title is Permuter–Weissman's; volume/pages are Chia–Permuter–Weissman's. Removed. No TMP journal version of the ISIT 2011 paper was found. |
| H. H. Permuter, T. Weissman, IEEE T-IT 58(6):3339–3349, Jun. 2012 (arXiv:1001.1679) | full text (abstract, **Thm. 1**) | SI at source and User 1; region $R_1 \ge I(X;\hat X_1,\hat X_2\mid Y)$, $R_2 \ge I(X,Y;\hat X_2)$. Manuscript description corrected accordingly. |
| Y.-K. Chia, H. H. Permuter, T. Weissman, IEEE T-IT 58(1):**189–206**, Jan. 2012 (arXiv:1010.3726) | abstract + intro | SI at source and User 1, degraded SI at User 2; explicit Gaussian results. Intro confirms CSE "provided inner and outer bounds" for the Node-2-only case. Bib pages corrected from 183–207. |
| B. Ahmadi, R. Tandon, O. Simeone, H. V. Poor, IEEE T-IT 59(3):1458–1474, Mar. 2013 (arXiv:1112.1762v4) | full text searched | Common-reconstruction cascade; **Remark 18**: the cascade problem without CR "is open". |
| A. El Gamal, Y.-H. Kim, *Network Information Theory* | arXiv:1001.3404v4 lecture notes, **Lecture 22 "Communication for Computing", "Cascade Coding for Computing"** read; printed book: Cambridge Core confirms **Ch. 21 "Communication for Computing" (pp. 529–548)**; book text not inspected | Notes state "The rate–distortion region is not known in general, even when $X_1$ and $X_2$ are independent!", give a **cutset** outer bound $R_2 \ge I(Z;\hat Z)$ (weaker than CSE's $I(X,Y;\hat Z)$), and note "this general inner bound does not coincide with the cutset bound in general". Cascade with SI is in Ch. 21 of the book (= Lecture 22 of the notes), **not Ch. 20** (Ch. 20 is "Compression over Graphical Networks"). Appendix C = cardinality bounding (support lemma) — consistent. |
| Y. Yang, P. Grover, S. Kar, "Rate distortion for lossy in-network linear function computation and consensus: Distortion accumulation and sequential reverse water-filling," IEEE T-IT 63(8):5179–5206, Aug. 2017 (arXiv:1601.06224) | **full text read (§I–III)** | **Decisive prior art for the mechanism.** Thm. 1 (distortion accumulation $D_0^{\rm mmse}=\sum D_i^{\rm Inc}$), Thm. 2 (incremental-distortion outer bound, per-link $R \ge \tfrac12\log(\sigma^2/D^{\rm Inc}) - O(\sqrt{D^{\rm Tx}})$), Thm. 3 (cut-set bound); eq. (23): gap to cut-set $\Theta(n\log n)$ on line networks, "arbitrarily large". Setting: independent Gaussian sources, linear function, continuous alphabets, comparison against the *cut-set relaxation* (not CSE's auxiliary-variable bound). Explicitly says their bound tightens "classical cut-set bounds obtained ... in the work of Cuff, Su and El Gamal". |
| P. Cuff, H. H. Permuter, T. M. Cover, "Coordination capacity," IEEE T-IT 56(9):4181–4206, 2010 (arXiv:0909.2408) | relevant sections read | **Thm. 8**: cascade multiterminal coordination bounds, tight for $X-Y-Z$, $Y-X-Z$, $Z=f(X,Y)$; **Thm. 2**: common randomness does not help empirical coordination. |
| P. Cuff, L. Zhao, "Coordination using implicit communication," ITW 2011, pp. 467–471 (arXiv:1108.3652) | abstract | Condition $H(A) \ge I(X;A,B)$; description in manuscript rewritten to match. |
| D. Vasudevan, C. Tian, S. N. Diggavi, Allerton 2006 | **not read** (no online copy found); setting cross-checked against CSE §I, ATSP13 §I-A, CPW12 §I, and a search-engine abstract snippet | Bib entry has no page numbers (could not be verified). |
| P. Cuff Ph.D. thesis, "Communication in networks for coordinating behavior," Stanford, 2009; H.-I. Su Ph.D. thesis (Stanford) | **not obtainable online** (no SearchWorks/PURL hit; Cuff's Princeton site returns 403/404) | Blocking item. |
| C.-Y. Wang, A. Zaidi, "Rate-distortion regions of instances of cascade source coding with side information," ISIT 2017, pp. 1918–1922 | **not read** (no arXiv version; abstract elided) | Found via Semantic Scholar list of 60 papers citing CSE; potentially relevant. Blocking item. |
| W.-H. Gu, M. Effros (ISIT 2009); W.-H. Gu, S. Jana, M. Effros (ISIT 2008) | not read (closed) | Removed from the manuscript (peripheral; GJE08 pages were also wrong: actual 2162–2166). |

Other bib fields verified via Crossref: Yamamoto 1981 (27(3):299–308), WZ76, SW73,
Stam59, AG76, Max60, Lloyd82, Shannon48, CSE09 (pp. 1199–1203), CPC10, CZ11, ATSP13, PW12, CPW12.

**Novelty verdict.** *Partly known.* (i) That cut-set-type bounds for Gaussian cascade/tree
compression can be loose by arbitrarily large amounts because distortion accumulates across
hops is due to Yang–Grover–Kar (2017) for linear-function computation. (ii) No source read
states that the CSE auxiliary-variable outer bound (Thm. 4.1) is loose, either for the
side-information-at-the-relay model with $d(x,\hat x)$ or for finite alphabets; Theorem 2
(exact, non-asymptotic exponential-family converse with relay side information), Theorem 3
(finite-alphabet counterexample, unbounded gap) and Theorem 4 (BEC inner–outer separation)
appear new relative to the sources read. The verdict is conditional on the four unread
sources listed in `next_steps`.

### B. Mathematical re-check (editor)

- Theorem 1 (tensorization, support lemma $|\mathcal U| \le |\mathcal X||\mathcal Y||\hat{\mathcal X}|$,
  multi-letter characterization): re-derived; correct.
- Theorem 2 Steps 1–5: re-derived; integrability, global injectivity via positive-definite
  Hessian, change of variables, EPI + Jensen (convex increasing $t\mapsto\frac12\ln(e^t+c)$), and
  final combination all correct.
- Theorem 3: quantization bounds ($\eta_X,\eta_Y,\eta_{\hat X}$ incl. the $|W|>L/2$ tail),
  Minkowski steps, $\delta\to0$ limit, pullback, and the asymptotic constant
  $-\frac12\log_2(6(22+3\sqrt2))$ re-derived; numerically confirmed (gap $-\frac12\log_2(1/\Delta)$
  equals $-3.649402$ vs. predicted $-3.649402$ at $\Delta=10^{-8}$).
- All 13 printed outward-rounded constants in Theorem 3 Part 2 re-evaluated at 60 digits
  (`verification/verify_thm3_mpmath.py`): every upper bound ≥ true value, every lower bound ≤
  true value (e.g. $R_2^{\rm ub}=1.2953316\le1.29534$; basic LB $1.4533713\ge1.45337$; EPI LB
  $1.7445791\ge1.74457$; margins $0.1580397>0.15803$, $0.4492475>0.44924$). Table I matches
  to all printed digits.
- Table II (Lloyd-iteration quantizers; see §D item 1): re-ran `lloyd_max_counterexample.py` (80-point Gauss–Legendre); all
  gaps and parameters reproduce exactly (floating point; correctly labelled as non-rigorous).
- Theorem 4: exact identity, Pinsker/Taylor bound, SDPI via convexity of
  $h_2(q\ast u)-(1-2q)^2h_2(u)$, and tangent-line time-sharing argument re-derived; Table III
  reproduced; BEC identity script re-run (max error $2.4\times10^{-15}$).

### C. Pass 1 changes to `main.tex` / `references.bib`

1. Removed fabricated `TMP12`; corrected CPW12 pages (189–206); removed unread GE09/GJE08;
   CSE09 note no longer calls arXiv an "extended version"; added YGK17.
2. Introduction: corrected attribution — CSE did **not** establish tightness for independent
   $(X,Y)$ or the binary-symmetric Wyner–Ziv corner; now cites CSE Thm. 4.1, Thm. 3.1, §V,
   Lemma 5.1 precisely; added EGK Ch. 21 remark; added explicit positioning against YGK17.
3. Related work: rewrote VTD, PW12 (Thm. 1), CPW12, CPC10 (Thms. 2, 8), CZ11, TMP11
   descriptions to match what the sources say; new YGK17 bullet.
4. Definition 1: explained relation to CSE's excess-distortion/"exists $n$" criterion (converses
   apply a fortiori, via Theorem 1 Part 2 and continuity).
5. Remark 1: labelled heuristic; corrected case (iii) (DSBS corner only where
   $R_{WZ}=h_2(p\ast D)-h_2(D)$, not all $D<p$) and case (ii) with a one-line proof.
6. New Remark 2 (proved): common randomness at Nodes 1–2 does not defeat Theorem 2 or the
   pullback (convexity of the bound in $D$). The former "open question" on common randomness in
   the Discussion was answerable and has been replaced.
7. Theorem 3: $L=\Delta^{-1}$ with $M=\lceil\Delta^{-2}\rceil$ was inexact; now $L=M\Delta\ge\Delta^{-1}$
   with monotonicity of the tail term noted.
8. Theorem 4: corrected the justification of the chain-rule identity (uses $X-\hat X-(U,V)$,
   not $X-(U,V)-\hat X$); added a self-contained proof of $R_{WZ}(D)=\varepsilon(1-h_2(D/\varepsilon))$.
9. Table III: universal-lower-bound column now rounded **down** (was nearest, i.e. up by
   $<10^{-5}$ in all four rows); caption states rounding.
10. Conjecture discussion: the claim "(1/n)H(X̂^n|E^n) ≥ 1−εh₂−o(1)" was asserted without proof;
    now explicitly heuristic.
11. Title changed from "Strict Suboptimality ..." to "On the Looseness of ..."; Acknowledgment no
    longer claims human editorial oversight.

Compile: `tectonic -X compile main.tex` — 0 errors, 0 undefined references/citations,
0 overfull hboxes, no hyperref bookmark warnings (one harmless underfull hbox in the
Introduction itemize). Uncited bib keys: none. Leakage grep (catalog, frozen, Lean, attempts/,
problems/, REVIEW, agent/model names, commit, CI, amsthm, tableofcontents, InfoTheory, scripts):
clean.

### D. Pass 2 — fresh-context adversarial referee

An independent fresh-context referee (no access to the editor's conclusions) re-checked
Theorems 1–4 and Remarks 1–2 line by line, recomputed all Theorem 3 constants at 60 digits,
re-ran Table I/III, and audited formatting and leakage.

- **Blocking mathematical errors: none.** All 16 certified constants hold in the outward
  direction (smallest margin: basic LB $1.4533713 \ge 1.45337$). Tables I and III reproduce.
- **Formatting/leakage:** class, abstract (207 words, one paragraph, no cites/refs/displays),
  IEEEkeywords, IEEEtran bib, 18/18 entries cited, 0 overfull, 0 undefined; no leakage.
- **Issues raised and how they were handled (Pass 2 → Pass 1 bounce):**
  1. *Table II quantizers are not Lloyd–Max optimal* (their $\eta_X$ exceeds the true
     Lloyd–Max RMS error by 1.5–1.8×; e.g. $K=64$: 0.0375 vs. 0.0254). Cause: the generating
     code runs only 60 Lloyd iterations from a uniform start. The tabulated values are exact for
     the quantizers actually used (the re-run reproduces them), so the section was relabelled
     "Lloyd iterations", the construction is now fully specified, and the caption/intro no
     longer claim Lloyd–Max optimality. Still floating-point, still labelled non-rigorous.
  2. *Rounded intermediates in Thm. 3 Part 2 do not reproduce the final bound* (1.45302 from
     the rounded inputs). The text now says the final bounds come from unrounded quantities.
  3. Missing "$L_\delta$ large" in Part 2: added. 4. Confusing "which is impossible" parenthetical:
     removed.
  5. "Sole structural difference" (abstract, Remark 1, Discussion) was stated in proof voice:
     Remark 1 now gives the functional-representation argument making the comparison precise,
     the abstract is softened, and the Discussion attributes the rigorous gap to distortion
     accumulation.
  6. Wyner–Ziv converse for randomized $\hat X$ in Theorem 4's time-sharing step: one-sentence
     justification added. 7. Remark 2's extension to the pullback: concavity of
     $D\mapsto(\sqrt D+\eta_X)^2$ now stated. 8. CSE's $\mathcal R_{\rm in}$ already convex and
     strict: noted.
  9. Novelty language hedged ("to the best of our knowledge", pointing to the reviewed
     literature).
  Not changed: optional improvement of the $\tfrac14\log_2 K$ gap rate via $L\asymp\sqrt{\log(1/\Delta)}$
  (left for authors); VTD06 pages (unverifiable, listed in next_steps); author placeholder and
  AI-use acknowledgment (required to remain until human sign-off).
- **Referee's recommended status:** `t-it-ready` conditional on minor revisions. **Editor's
  decision: `major-update`.** The referee was not asked to audit the literature, and the editor's
  audit (§A) leaves four potentially relevant sources unread and shows that the mechanism
  appeared in Yang–Grover–Kar (2017). After the minor revisions above, the remaining blockers
  are literature access and a scope decision, not mathematics.

Recompiled after the bounce: 0 errors, 0 undefined references/citations, 0 overfull hboxes,
0 hyperref warnings.

### E. Disposition

`major-update`. The mathematics is sound and the formatting is compliant, but the manuscript
cannot be marked `t-it-ready` because (a) four potentially relevant primary sources remain
unread (TMP11 full text, Cuff and Su theses, Wang–Zaidi 2017), one of which (TMP11) could bear
directly on Theorem 4/Conjecture 1, and (b) the discovery of Yang–Grover–Kar (2017) means the
headline mechanism is known; the remaining contribution (exact Gaussian converse with relay side
information, finite-alphabet transfer, BEC separation) needs a human judgment on regular-paper
vs. correspondence scope.

---

## Earlier rounds (retained)

### Round 3 summary (2026-12-01, Pass 1 by previous editor)

Corrected six outward-rounded inequalities and the tail claim in Theorem 3; added the
Carathéodory cardinality bound in Theorem 1; added the tangent-line time-sharing argument in
Theorem 4; IEEEtran formatting scrub. (Note: that round introduced the fabricated `TMP12`
entry removed in Round 4.)

### Round 1 (2026-11-28)

Theorems 1–4 independently re-derived; BEC identity cross-checked on 400 random tuples.

Policy update (2026-12-02): human sign-off is no longer part of the process (AI (Agentic) Transactions on Information Theory).
