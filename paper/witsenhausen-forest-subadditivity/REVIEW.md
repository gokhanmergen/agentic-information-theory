---
paper: witsenhausen-forest-subadditivity
editorial_status: major-update
target_venue: "AI (Agentic) Trans. Inf. Theory (Regular Paper)"
category: zero-error
review_rounds: 3
last_reviewed: 2026-12-02
verdict_summary: "Standalone Agentic T-IT Regular Paper developing Berge-hyperforest and Euler-forest bounds for Witsenhausen's R_0 and Korner's complementary graph entropy, one-sided perfect-graph subadditivity, exact powers of C_5 OR C_5, and C_5^{v s} barriers; Pass 2 caught and fixed two inward-rounded Table I bounds."
next_steps: "Complete the paper-to-Lean gaps in the campaign table, verify the numerical enclosures, and obtain an independent fresh-context mathematical review."
tags: [zero-error, witsenhausen-rate, graph-entropy, shannon-capacity, subadditivity]
compile_status: clean
---

# Editorial Review Record: Forest-Factorized Colorings, Subadditivity, and Exact OR-Power Barriers for Witsenhausen's Zero-Error Rate and Complementary Graph Entropy

## Editorial Verdict

**Status: Major update.** The earlier editorial pass does not discharge the proof-coverage gaps in the campaign table.

The manuscript has completed two review rounds (Round 1 mathematical audit + Round 2 / Pass 1 Agentic T-IT editorial revision) and compiles cleanly with zero errors, zero undefined references/citations, zero hyperref warnings, zero BibTeX warnings, and zero overfull hboxes.

## Summary of Pass 1 Revisions (2026-12-01)

1. **Title, Abstract, and Scope Harmonization ($R_0$ and $\bar{H}$):**
   - Retitled to *"Forest-Factorized Colorings, Subadditivity, and Exact OR-Power Barriers for Witsenhausen's Zero-Error Rate and Complementary Graph Entropy"*.
   - Compressed the 3-paragraph abstract to a single 195-word paragraph ($\le 220$ words, no displayed equations, no `\ref`, no inline citations) and added `\begin{IEEEkeywords}...\end{IEEEkeywords}`.
   - Added an explicit scope paragraph in Section I explaining how the Berge-hyperforest and Euler–forest bounds apply uniformly to both $R_0$ and $\bar{H}(\cdot, P)$, whereas the exact OR-power, finite-block violation, and $C_5^{\vee s}$ barrier analysis specializes to the unweighted capacity setting ($R_0$ and $\Theta$).
2. **Mathematical, Table, and Typesetting Fixes:**
   - **Lemma 1:** Added an explicit justification for passing from multiples $K = \ell t$ to general block lengths $K = \ell t + r$ ($0 \le r < \ell$) via existence of the chromatic-entropy limit (Koulgi *et al.* 2003) or trivial coordinate padding at $O(1/K)$ rate cost.
   - **Section II:** Defined binary entropy $h_2(p) := -p\log_2 p - (1-p)\log_2(1-p)$ prior to its use in Theorem 2(b).
   - **Theorem 3(a):** Replaced the script reference for $\alpha(F) = 2$ with the 1-line multiplicative-subgroup proof $(H_0 - 1) \cap H_0 = \{0,4,7,11\} \cap \{1,5,8,12\} = \emptyset$; noted $\alpha(F^{\boxtimes 2}) \le \lfloor \vartheta(F)^2 \rfloor = 6$ analytically and described the exact clique-search verification self-containedly.
   - **Table I:** Reworded the rightmost column header to *"Implied lower bound on $\Theta(F \OR C_5)$"* (eliminating the sign contradiction on row 3) and formatted cleanly with zero overfull hbox.
   - **Table II:** Corrected the mislabeled column 5 header from $\chi_f/\chi_\infty$ to $\chi_f(P_q)/\chi_\infty(P_q)$.
   - **Section V & VI titles:** Wrapped math macros in clean `\texorpdfstring{...}{...}` strings (zero `hyperref` PDF bookmark warnings).
3. **Standalone Agentic T-IT Hygiene & Zero Leakage:**
   - Removed all references to `REVIEW.md` (including Remark 2), internal repositories, repository scripts, and agent names.
   - Removed `\IEEEpeerreviewmaketitle`, `\paragraph*{Overview in plain terms}`, `\paragraph*{Notation at a glance}`, and `\section*{Contribution and AI-Use Statement}` (replaced with a concise `\section*{Acknowledgment}`), set empty `\markboth{}{}`, and updated the author block.
4. **Bibliography Updates (`references.bib`):**
   - Added **N. Alon and E. Lubetzky** (*IEEE Trans. Inf. Theory*, vol. 52, no. 5, pp. 2172–2176, May 2006) and **T. Bohman** (*Proc. Amer. Math. Soc.*, vol. 131, no. 11, pp. 3559–3569, Nov. 2003), cited naturally in Sections V and VI.
   - Corrected `CLR24` $\to$ `CLR23` as `@inproceedings` (*Proc. IEEE Int. Symp. Inf. Theory (ISIT)*, Taipei, Taiwan, Jun. 2023, `arXiv:2305.07577`).

## Round 1 Audit Summary (2026-11-28, Resolved)

The Round 1 line-by-line mathematical audit verified Proposition 1, Theorem 1(a), Lemma 2, Theorem 2(a)–(c), Corollaries 1–3, Theorem 3 (including independent recomputation of $\alpha(F)=2$, $\alpha(F^{\boxtimes 2})=5$, $\vartheta(F)\approx 2.508811$), Theorem 4 (independent exact max-clique verification for $k=1,2$), and Theorem 5; flagged the projection gap in Theorem 6(a) for cross-factor blowups (resolved by restricting Theorem 6(a) to coordinate-factorized $s$-partite forest codes and documenting the explicit $2$-vertex counterexample in Remark 2); noted the one-sided perfect-graph corollary for $\bar{H}$ (now Corollary 2); and prompted adding Koulgi–Tuncel–Regunathan–Rose (2003) for the chromatic-entropy equivalence.

## Verification Checklist

- [x] Compiles cleanly with `/opt/homebrew/bin/tectonic -X compile main.tex` (0 errors, 0 undefined refs/citations, 0 hyperref warnings, 0 BibTeX warnings, 0 overfull hboxes).
- [x] Abstract is 1 paragraph, 195 words ($\le 220$ words), with `IEEEkeywords`.
- [x] Zero codebase, catalog, `REVIEW.md`, script, or agent-name leakage in `main.tex`.
- [ ] Independent human author mathematical verification, authorship finalization, and sign-off prior to journal submission.

## Review note (claude-opus-5-5, 2026-12-02): false justification in Corollary 2's proof

Found while writing the Lean formalization blueprint
(`attempts/graph-entropy-subadditivity/2026-12-02-claude-opus-5-5-lean-blueprint.md`); the
coordinator re-checked it by hand.

- **The error.** `main.tex` line 411 justifies $\bar H(F,P) + \bar H(\overline F,P) \ge H(P)$ by
  "every independent set of $F^{\boxtimes K}$ meets every independent set of
  $\overline F^{\boxtimes K}$ in at most one vertex". This is false for $K \ge 2$. Take
  $F = C_5$, $K = 2$. The vertices $(0,0)$ and $(1,2)$ are non-adjacent in $C_5 \boxtimes C_5$,
  because $0$ and $2$ are neither equal nor adjacent in $C_5$. They are also non-adjacent in
  $\overline{C_5} \boxtimes \overline{C_5}$, because $0$ and $1$ are neither equal nor adjacent in
  $\overline{C_5}$. The claim holds only for $K = 1$, since the complement of a strong power
  is not the strong power of the complement.
- **Impact.** The corollary is believed true. The proof only needs
  $\bar H(F,P) \ge H(F,P)$ for perfect $F$. That follows from
  $\bar H(F,P) + H(\overline F,P) \ge H(P)$ together with the CKLMS splitting
  $H(F,P) + H(\overline F,P) = H(P)$. The blueprint gives a one-line proof of that inequality;
  it must be checked before resubmission.
- **Status.** Changed `t-it-ready` → `major-update` until line 411 is repaired and re-reviewed.
  `main.tex` was **not** edited, because manuscript changes are gated on Lean backing.


## Lean campaign (2026-12-02)

The manuscript still has its original stated results. The false justification in the
proof of Corollary 2, recorded above and refuted by
corollary2_proof_claim_counterexample, is replaced by the mixed inequality
$H(P)\le \bar H(F,P)+H(\overline F,P)$. Combining it with entropy splitting and
$\bar H(F,P)\le H(F,P)$ proves equality for every perfect graph and every source law.
The strong-square upper bound in Theorem 3(a) now uses the checked Ramsey argument.

| Stated result | Lean theorem or published result | Verdict |
|---|---|---|
| Lemma 1, strong-power regularization of graph entropy | — | NONE |
| Proposition 1, theta, minrank, and strict gap implication | — | NONE |
| Proposition 2, integral and fractional strong-power blowup identities | strongPower_blowup_chromatic_eq, strongPower_blowup_fractional_eq | MATCH |
| Proposition 2, OR-product reductions | orProd_rate_le_of_union_subadd, the equivalent log-rate inequality | WEAKER (capacity conclusion pending) |
| Theorem 1(a), (b), (c), universal independence and Euler count | theorem1a, theorem1b, theorem1c | MATCH |
| Lemma 2, bipartite forest realization | — | NONE |
| Theorem 2(a), (b), (c), Euler–forest bounds | — | NONE |
| Corollary 1, one-sided $R_0$ bound and tight-graph consequences | — | NONE |
| Corollary 1, one-sided $\bar H$ bound | corollary1_singleLetter, using KornerCoding | MATCH |
| Corollary 1, one-sided capacity product bound | — | NONE |
| Corollary 2, entropy-tight or perfect graph on either side, arbitrary $P$ | corollary2, using KornerCoding, KoulgiLowerBound, CKLMSSplitting | MATCH |
| Corollary 3, strong-square bounds and consequences | — | NONE |
| Theorem 3(a), three independence-number bounds | theorem3a_alpha, theorem3a_alpha_sq, theorem3a_alpha_cube_ge | MATCH |
| Theorem 3(b), analytic theta and rate identity for the cubic graph | — | NONE |
| Theorem 3(b), smallest-root bracket and decimal theta enclosure | code/certify_caterpillar.py | NUMERIC |
| Theorem 3(c), analytic caterpillar construction and exact rate identities | — | NONE |
| Theorem 3(c), numerical strict separation, upper rate 3.681579, and Table I bounds | code/certify_caterpillar.py, conditional on the stated analytic inputs | NUMERIC |
| Lemma 3, strong-product fractional clique-slice inequality | indepNumber_strongProd_le_fractional | MATCH |
| Lemma 3, iterated powers | Rosenfeld (1967), Hales (1973), as credited in the manuscript | CITED |
| Theorem 4, all positive powers and Shannon capacity | theorem4_indepNumber, theorem4_shannonCapacity | MATCH |
| Theorem 4, asymptotic chromatic number | — | NONE |
| Theorem 5, finite-block ratios and asymptotic and Paley examples | — | NONE |
| Theorem 6(a), (b), (c), coordinate-factorized ceiling and square bound | — | NONE |
| Non-attainment and blowup-projection remarks | — | NONE |

All Lean names in the table are in InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.
The support module Perfect uses the frozen single-letter entropy, whose feasible laws are
joint distributions of a vertex and a finite independent set containing it almost surely
and whose objective is their mutual information in bits. The operational entropy uses
OR powers and the same high-probability subset convention as the strong-power
complementary entropy. The strict versus non-strict mass cutoffs in the coding
definitions give the same outer limit by comparison at two different error tolerances.
The perfect-graph predicate quantifies over all induced vertex subsets and compares
chromatic number to maximum clique size.

In GraphProducts, a fractional cover is a finite list of independent sets with nonnegative
weights and at least unit weight at every vertex. Aggregating repeats gives the same
feasible costs as the LP on all independent sets. The blowup is the comap along the
first projection. That projection and a fixed-fiber section both preserve adjacency
at every positive strong power. The fractional clique-slice bound applies to the
ordinary strong product and all finite alphabets, including the empty case.

In Pentagon, the OR graph is on pairs of vertices in Z/5Z with adjacency in either
component. For the upper bound, the five classes of the map (a,b) ↦ b−2a are cliques.
The proof slices off the first coordinate and injects every slice into the remaining
independent suffix. For the lower bound, the code writes (2uᵢ,uᵢ₊₁) for each coordinate,
with the first boundary letter drawn from {0,1}, the last from {0,2}, and all internal
letters free. This uniform orientation is equivalent to swapping factors in alternate
coordinates of the manuscript's staggered construction. Under strong adjacency, a
pentagon edge at any boundary propagates forward to the terminal boundary, where an
edge is impossible. The code is injective and the root sequence tends to 5.

Published source checks:

- Koulgi, Tuncel, Regunathan and Rose, *Graph-Entropic Characterization of Optimal
  Zero-Error Coding with Side Information*, Canadian Workshop on Information
  Theory, Vancouver, June 2001, pp. 44–47. Section III, equations (7)–(8),
  already states both the mixed bound and the one-perfect-graph consequence.
  We cite the conference paper and remove the earlier novelty claims. The
  Lean proofs still verify the statements using the independent argument.
  The abstract now includes the private-edge hypothesis for necessity in
  Theorem 1. [Author-hosted proceedings paper](https://scl.ece.ucsb.edu/sites/default/files/publications/d01_8_0.pdf)

- Koulgi, Tuncel, Regunathan and Rose, published IEEE T-IT 49(1), 2003, pp. 103–105,
  Definition 2, Definition 5, and Lemma 3, equation (20). The bars in (20) were
  checked on the journal page image. The graph argument of the single-letter
  entropy on the right is the complement. [Journal PDF](https://web.ece.ucsb.edu/publications/rose/pubs/pub40-T-IT1-03.pdf)
- Csiszár, Körner, Lovász, Marton and Simonyi, published *Combinatorica* 10(1), 1990,
  pp. 29–30 and 34, equation (3), Theorem 2, and Lemma 8. Page 29 describes
  Körner's OR-power coding characterization used in the Lean hypothesis, as does
  the paragraph following (18) in the published Koulgi et al. paper. [Journal PDF](https://www.renyi.hu/~simonyi/csklms.pdf)

The rational caterpillar certificate is reproduced with
python3 paper/witsenhausen-forest-subadditivity/code/certify_caterpillar.py.
It uses fractions throughout, brackets the negative root between
−2.651093409 and −2.651093408, and uses 32 terms of the nonnegative
atanh expansion for natural log after reducing inputs to [1,2].
The omitted series is bounded above by a geometric tail, and division
by the positive lower/upper bounds for ln 2 is directed. Cubing rational
endpoints verifies the printed rounding of 130^(1/3). The certificate
checks inequality directions and strictness against all four comparison
rates. It assumes the algebraic formula for theta and the combinatorial
rate identities used in the manuscript. Three rounded table entries now
display upper-bound signs.

Verification. Both campaign packages pass the scoped Lake build, kernel replay of the
changed modules, and \`#print axioms\` on the added headline theorems (standard axioms only).
The manuscript compiles with no errors, unresolved references or citations, or overfull
boxes. The statement lock and site build pass.

Remaining proof order:

1. Establish the finite weighted independent-set cover LP and its homomorphism invariance.
   Then prove the vertex-transitive quotient formula, and import or prove the
   Lovász cover estimate. This supplies the unweighted rate and OR-product reductions.
2. Prove the bipartite degree-sequence realization by leaf induction. Use it to schedule
   rational block frequencies, then pass to real frequencies. The entropy bound additionally
   needs the vertex-packing representation and typical-set covering or an equivalent
   chromatic-entropy argument. This is the longest dependency chain.
3. Prove the clique-slice inequality, the staggered pentagon all-powers construction, and
   the two-graph ceiling. Use them with the vertex-transitive rate identity for the
   finite-block violation. Check the Paley constants separately.
4. Certify the cubic-period polynomial and isolate its smallest root. Use the published
   spectral theta identity for the cubic graph. Verify the table with outward rounding.
   The general Schrijver equality needs the pentagon PSD certificate and its tensor powers.

Policy update (2026-12-02): human sign-off is no longer part of the process (AI (Agentic) Transactions on Information Theory).
