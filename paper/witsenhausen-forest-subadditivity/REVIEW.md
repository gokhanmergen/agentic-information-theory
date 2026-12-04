---
paper: witsenhausen-forest-subadditivity
editorial_status: t-it-ready
accepted: 2026-12-03
paper_type: full-paper
target_venue: "AI (Agentic) Trans. Inf. Theory (Full Paper)"
category: zero-error
review_rounds: 4
last_reviewed: 2026-12-03
verdict_summary: "Fresh-context referee (2026-12-03): every numbered result is Lean-MATCH (with audited published premises) or exact-arithmetic NUMERIC and every prose proof checks; referee fixed a misattributed non-attainment citation, one inward-rounded Table II lower bound, a weakened Hanson-Petridis quotation, a wrong arXiv number, and an incomplete prior-work list. Accepted."
next_steps: "Coordinator replay of lake build, leanchecker and #print axioms on the PaperProofs module and its Support modules (required for acceptance; not run by the referee). Optional: obtain the 2001 CWIT paper of Koulgi et al. to confirm equation numbers (7)-(8) and (12), which are cited for credit only."
tags: [zero-error, witsenhausen-rate, graph-entropy, shannon-capacity, subadditivity]
compile_status: clean
---

# Editorial Review Record: Forest-Factorized Colorings, Subadditivity, and Exact OR-Power Barriers for Witsenhausen's Zero-Error Rate and Complementary Graph Entropy

## Editorial Verdict

**Status: t-it-ready (fresh-context referee, 2026-12-03).** The Round 6 table records complete coverage of the numbered results; the fresh-context referee pass at the end of this file confirms it and records the fixes made. Coordinator Lean replay remains a precondition of final acceptance.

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
| Proposition 2, OR-product reductions | orProd_chromatic_le_of_union_subadd, orProd_capacity_ge_of_union_subadd with TransitiveRateIdentity | MATCH |
| Theorem 1(a), (b), (c), universal independence and Euler count | theorem1a, theorem1b, theorem1c | MATCH |
| Lemma 2, bipartite forest realization | lemma2_bipartite_forest | MATCH |
| Theorem 2(a), (b), (c), Euler–forest bounds | — | NONE |
| Corollary 1, one-sided $R_0$ bound and tight-graph consequences | — | NONE |
| Corollary 1, one-sided $\bar H$ bound | corollary1_singleLetter, using KornerCoding | MATCH |
| Corollary 1, one-sided capacity product bound | corollary1_or_capacity | MATCH |
| Corollary 2, entropy-tight or perfect graph on either side, arbitrary $P$ | corollary2, using KornerCoding, KoulgiLowerBound, CKLMSSplitting | MATCH |
| Corollary 3, strong-square bounds and consequences | — | NONE |
| Theorem 3(a), three independence-number bounds | theorem3a_alpha, theorem3a_alpha_sq, theorem3a_alpha_cube_ge | MATCH |
| Theorem 3(b), analytic theta and rate identity for the cubic graph | — | NONE |
| Theorem 3(b), Gaussian-period identities, root brackets, and decimal theta enclosure | code/certify_caterpillar.py | NUMERIC |
| Theorem 3(c), analytic caterpillar construction and exact rate identities | — | NONE |
| Theorem 3(c), numerical strict separation, upper rate 3.681579, and Table I bounds | code/certify_caterpillar.py, conditional on the stated analytic inputs | NUMERIC |
| Lemma 3, strong-product fractional clique-slice inequality | indepNumber_strongProd_le_fractional | MATCH |
| Lemma 3, iterated powers | Rosenfeld (1967), Hales (1973), as credited in the manuscript | CITED |
| Theorem 4, all positive powers and Shannon capacity | theorem4_indepNumber, theorem4_shannonCapacity | MATCH |
| Theorem 4, asymptotic chromatic number | theorem4_asymptoticChromatic with TransitiveRateIdentity | MATCH |
| Theorem 5, general finite-block ratio and asymptotic Paley lower bound | — | NONE |
| Theorem 5, Paley independence numbers through 101 and the exact lower bound for P101 | code/certify_paley.py | NUMERIC |
| Theorem 6(a), (c), coordinate-factorized ceiling, Schrijver equality, and square bound | — | NONE |
| Theorem 6(b), bound for every pair of finite block-size distributions | theorem6b, pentagon_block_bound | MATCH |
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
Cyclic integer convolution modulo 13 checks the three symmetric polynomial identities at a primitive root. Exact fractions bracket the negative root between
−2.651093409 and −2.651093408, and uses 32 terms of the nonnegative
atanh expansion for natural log after reducing inputs to [1,2].
The omitted series is bounded above by a geometric tail, and division
by the positive lower/upper bounds for ln 2 is directed. Cubing rational
endpoints verifies the printed rounding of 130^(1/3). The certificate
checks inequality directions and strictness against all four comparison
rates. It assumes the algebraic formula for theta and the combinatorial
rate identities used in the manuscript. Three rounded table entries now
display upper-bound signs.

An additional exact finite certificate, code/certify_paley.py, verifies all
twelve independence numbers in Table II by a bitset search over increasing
tuples. Translation reduces the search to independent sets containing zero.
The pruning rule removes a branch only if it has too few remaining vertices.
Exact fractions and squaring positive rational endpoints certify the displayed
rounding. For P101 the lower bound is exactly 101/25.

The earlier prose implied strict failure for every self-complementary
vertex-transitive graph and could be read as claiming that the P101 ratio
attains the lower bound. The proof only establishes a lower bound, strict
when the independence number is strictly below the square root of the order.
P9 is the rook graph and gives equality in both ratios. The manuscript retains
the original inequality and labels the finite P101 value as a lower bound.
The published Hanson–Petridis article's abstract confirms the cited
prime-field clique-number bound, with the prime restriction also in the
open author version. [Published article](https://doi.org/10.1112/plms.12322)
[Author version](https://arxiv.org/abs/1905.09134)

Verification. The campaign packages pass the scoped Lake build, kernel replay of the
changed modules, and `#print axioms` on the added headline theorems (standard axioms only).
The manuscript compiles with no errors, unresolved references or citations, or overfull
boxes. The statement lock and site build pass.

For Lemma 2, the Lean witness is a finite set of pairs of labeled vertices, one
from each side. The graph only has the listed cross-edges, and the set has
exactly \(K\) elements. Both degrees count the relevant fibers. The induction
permits zero degrees, decrements one positive entry on each side, and uses
a degree-one endpoint to ensure the added edge joins previously unreachable
vertices. It covers the manuscript's positive sequences without adding a
condition. In Transitive, the cited identity is the exponential form of
equation (12) in the 2001 Koulgi et al. paper. The capacity inequality in
Corollary 1 instead uses a coordinatewise independent alphabet in one factor
and a maximum independent set in a strong power of the other factor.
In Theorem 6(b), the block sizes are \(i+1\) and \(j+1\), with finite initial
segments and explicit normalization and Euler inequalities. Zero padding
represents every finitely supported distribution in the statement.

Remaining proof order and estimated implementation size:

1. Finish the fractional chromatic theory through the vertex-transitive
   finite quotient, the Lovász cover estimate, and the infimum/asymptotic
   formula (400–700 lines). Use orthogonal-representation tensoring and
   the rank of a Kronecker product for Proposition 1 (300–500 lines).
2. For Lemma 1, encode minimum chromatic entropy and identify its strong-power
   normalized limit using the published coding theorem. Then add
   unconditional finite product subadditivity and the subadditive limit
   for the regularized graph entropy (500–900 lines).
3. Use Lemma 2 and rational approximation at the Euler boundary to realize
   the schedules in Theorem 2. The probabilistic averaging/typical-set
   argument is the hardest step. Estimate 900–1,600 lines with previously
   formalized block equivalences. Corollary 3 reduces to its square
   specialization and the published vertex-transitive identities.
4. For Theorem 3, derive the cubic Gaussian-period polynomial by exact
   cyclotomic algebra and apply the published spectral theta identity.
   Verify the caterpillar graph bound through the established schedule
   theorem (400–750 lines after Step 3).
5. For Theorem 5, iterate clique slicing, derive the exact self-complementary
   even-power quantities, and implement the Cayley coset coloring.
   Use Hanson–Petridis's published prime-field bound at the last step
   (450–750 lines after Step 1).
6. For Theorem 6(a), prove the private-edge construction respects the
   coordinate-factorized class. Use the existing Euler count and the
   per-block bound to conclude. For part (c), build the pentagon
   Schrijver PSD certificate and tensor it, then combine the triple-power
   independence input with the fractional slice lemma (650–1,000 lines).

Policy update (2026-12-02): human sign-off is no longer part of the process (AI (Agentic) Transactions on Information Theory).

## Lean campaign, round 2 (2026-12-02)

### Cited hypotheses audit

| Hypothesis name | Published source | Faithful? | Action |
|---|---|---|---|
| `KornerCoding` | J. Körner, Trans. Sixth Prague Conf. Inf. Theory (proceedings 1973), pp. 411–425. The exact operational formulation and Theorem 1 with eq. (3) are restated by Csiszár et al., *Combinatorica* 10(1), 1990, pp. 29–30. | Yes. The source and graph are arbitrary finite ones. Independent sets of the OR power are the inverse-image classes of an allowed encoder on its success set. The mass cutoff can be strict or non-strict by comparing two error tolerances before taking the outer limit. Base 2 is the bit convention. | Kept |
| Former `KoulgiLowerBound` | Koulgi, Tuncel, Regunathan and Rose, *IEEE Trans. Inf. Theory* 49(1), 2003, Lemma 3, eq. (20), p. 104 (journal page image). | Yes. Subtracting the graph entropy of the complement preserves exactly the all-laws statement for the strong-power entropy. | Proved. `koulgiLowerBound` uses the audited Körner coding identity and the kernel-verified AEP converse and pair coloring. |
| `CKLMSSplitting` | Csiszár, Körner, Lovász, Marton and Simonyi, *Combinatorica* 10(1), 1990, Theorems 1–2 and eq. (3), pp. 29–30. | Yes. The proof uses the perfect-to-strongly-splitting implication. Graph perfection quantifies over all induced subgraphs and strong splitting holds for every probability law, including laws with zeros. | Kept |
| `TransitiveRateIdentity` | Koulgi, Tuncel, Regunathan and Rose, Proc. Can. Workshop Inf. Theory 2001, Sec. III, eq. (12), author-hosted published proceedings. | Yes. Both the rate and capacity use strong powers. Taking base-2 exponentials of the finite nonempty vertex-transitive assertion yields the exact product equation. | Kept |

For the mixed-entropy bound, `shannonEntropy_le_complete_coEntropy` gives the
AEP converse on a complete graph. Each code induces an injection on the
intersection of its retained set and the weakly typical set. Its mass is at least
1/2, so the normalized log-size is at least H(P) − δ − 1/n.
Pairing the strong-power color on F with the OR-power color on its complement
bounds the complete-graph entropy by their sum. The lower-bound hypothesis has
been removed from `corollary2` and `coEntropy_eq_korner_of_perfect`.

### Updated coverage

| Paper result | Lean proof or certificate | Verdict |
|---|---|---|
| Lemma 1, strong-power regularization | — | NONE |
| Proposition 1, theta and minrank and their strict-gap implication | — | NONE |
| Proposition 2, blowups and OR-product reductions | `strongPower_blowup_chromatic_eq`, `strongPower_blowup_fractional_eq`, `orProd_chromatic_le_of_union_subadd`, `orProd_capacity_ge_of_union_subadd` | MATCH with the audited vertex-transitive identity |
| Theorem 1, universal independence and Euler count | `theorem1a`, `theorem1b`, `theorem1c` | MATCH |
| Lemma 2, bipartite forest realization | `lemma2_bipartite_forest` | MATCH |
| Theorem 2(a), asymptotic chromatic bound | — | NONE |
| Theorem 2(b), probabilistic complementary entropy bound | — | NONE |
| Theorem 2(c), finite independence-number construction at integer schedules | `forest_schedule_independence`, `euler_schedule_independence` | MATCH for the finite construction |
| Theorem 2(c), capacity bound for all finite factors and real finite-support block-size distributions | `theorem2c_euler_capacity` | MATCH |
| Corollary 1, full one-sided tightness result | Single-letter and capacity parts verified in Round 1 | NONE |
| Corollary 2, complementary-entropy subadditivity | `corollary2` | MATCH |
| Corollary 3, strong-square bounds and consequences | — | NONE |
| Theorem 3, analytic caterpillar separation | Independence numbers in (a) remain verified | NONE |
| Theorem 3, cubic-period and caterpillar arithmetic | `code/certify_caterpillar.py` | NUMERIC |
| Lemma 3, strong-product fractional clique-slice bound | `indepNumber_strongProd_le_fractional`, with Rosenfeld–Hales iterated-power result cited | MATCH for the single product |
| Theorem 4, exact powers, capacity, and asymptotic chromatic number | `theorem4_indepNumber`, `theorem4_shannonCapacity`, `theorem4_asymptoticChromatic` | MATCH with the audited vertex-transitive identity |
| Theorem 5, general ratio and asymptotic Paley lower bound | — | NONE |
| Theorem 5, finite Paley checks through 101 | `code/certify_paley.py` | NUMERIC |
| Theorem 6, general ceiling and the three-factor comparison | Part (b) remains verified by `theorem6b` | NONE for the full theorem |

The finite theorem enumerates the edges of the constructed forest by `Fin K` and each
left and right fiber by a finite type of cardinality equal to the prescribed degree.
It injects the product of independent words for every block into the K-fold OR product.
If the images of two words are adjacent, each active block has an incident coordinate
where its own graph has no edge. On the bipartite forest, selecting such a coordinate
at each active vertex gives an adjacent successor and never an immediate backtrack.
This contradicts the forest property. The construction applies to arbitrary finite factors.

The capacity proof rounds down the block counts Kαₘ/m and assigns unused
coordinates to singletons at length K + 1. Together the two sides have at least K + 2 blocks
in total. A log-product estimate loses a fixed sum of block log-independence numbers,
so taking K arbitrarily large recovers the real-weighted capacity bound. Empty alphabets are handled
separately because a positive weight on a positive block size gives a factor of zero.
The same rounding can feed a finite product-cover inequality for part (a) (250–450 lines);
the fractional-to-integral coloring rounding and limiting formula need 400–700 lines.
Part (b) still requires uniform permutation averages over the typical set and the
probabilistic regularization (900–1,600 lines). These estimates supersede the single
combined schedule estimate for Theorem 2.

**Round 2 verification.** The scoped Lake build completed 6,901 jobs. Separate
`lake env leanchecker` runs on `ScheduleCapacity`, `EulerCapacity`, `MixedEntropy`,
`Perfect` and the main module exited zero. All eight explicit headline axiom
checks reported only `propext`, `Classical.choice` and `Quot.sound`.
Both exact arithmetic scripts, the 169 statement locks and the site build
passed. Tectonic reported zero errors, undefined references or citations,
or overfull boxes.

## Lean campaign, round 3 (2026-12-02)

| Stated result | Lean proof, publication, or certificate | Verdict |
|---|---|---|
| Lemma 1, strong-power entropy regularization | — | NONE |
| Proposition 1, theta and minrank bounds | — | NONE |
| Proposition 2, blowup and OR-product reductions | `strongPower_blowup_chromatic_eq`, `strongPower_blowup_fractional_eq`, `orProd_chromatic_le_of_union_subadd`, `orProd_capacity_ge_of_union_subadd` (with the previously audited vertex-transitive identity) | MATCH |
| Theorem 1, universal independence and Euler count | `theorem1a`, `theorem1b`, `theorem1c` | MATCH |
| Lemma 2, bipartite forest realization | `lemma2_bipartite_forest` | MATCH |
| Theorem 2, all three Euler–forest bounds | Parts (a) and (c) are verified below | NONE |
| Corollary 1, full one-sided tightness result | Its single-letter entropy and capacity bounds remain verified | NONE |
| Corollary 2, complementary-entropy subadditivity | `corollary2` (with the previously audited coding and entropy-splitting inputs) | MATCH |
| Corollary 3, strong-square bounds and consequences | The Euler–forest capacity result supplies its capacity inequality | NONE |
| Theorem 3, analytic caterpillar separation | The three independence claims in (a) remain verified | NONE |
| Finite cubic-period and caterpillar comparisons in Theorem 3 | `code/certify_caterpillar.py` | NUMERIC |
| Lemma 3, strong-product and iterated fractional clique-slice bounds | `indepNumber_strongProd_le_fractional` verifies the single product | NONE |
| Theorem 4, all powers, capacity and asymptotic chromatic number | `theorem4_indepNumber`, `theorem4_shannonCapacity`, `theorem4_asymptoticChromatic` (with the previously audited vertex-transitive identity) | MATCH |
| Theorem 5, general finite-block ratio and asymptotic lower bound | — | NONE |
| Finite Paley checks in Theorem 5 | `code/certify_paley.py` | NUMERIC |
| Theorem 6, ceiling and three-factor comparison | `theorem6b` verifies part (b) | NONE |

**Verified components of Theorem 2.** `forest_schedule_fractional`
proves the finite product-cover estimate for any bipartite forest.
An edge of the strong power of the union must map to an edge in
one block graph. Otherwise every active left or right block has
an incident coordinate where its own graph has no edge. Choosing
such a coordinate would give a nonbacktracking walk on a finite forest.
An arbitrary real-valued fractional cover is handled by selecting each
block's cover within a positive tolerance of its infimum and letting the
tolerance tend to zero. The indexed cover's cost is the sum of its
nonnegative real weights. Grouping repeated independent sets adds
their weights and preserves the cost and the vertex cover constraints.

`FractionalCover.exists_coloring` proves deterministic rounding with
at most the ceiling of the cover cost times one plus the natural
logarithm of the vertex count. `witsenhausenRate_eq_fractionalInf`
identifies the infimum of the integral coloring rates with the
infimum of the fractional rates in bits per letter.
`fractionalBlockRate_tendsto_witsenhausenRate` proves convergence.
The proof uses a logarithmic rounding overhead and Mathlib's checked
subadditive-limit theorem through the Fekete bridge.
`theorem2a_euler_rate` gives the exact inequality for every pair of
finitely supported real probability laws satisfying the Euler–forest
condition. Array index i means positive block size i+1. The construction
rounds the block counts down and fills unused coordinates with singletons.
The singleton cost is bounded independently of the block length.
`theorem2c_euler_capacity` still gives (c) for arbitrary finite factors.

**Cited hypotheses audit.** This package introduces no cited
hypothesis into the fractional-cover, limit, or Euler–forest rate
proofs. The checked rounding applies a weighted greedy argument to
each cover. Approximating the fractional optimum gives the integral
asymptotic rate with sublinear overhead. The previously audited
Körner, CKLMS and vertex-transitive inputs retain their Round 2 scope.

The manuscript credits Lovász, *Discrete Math.* 13(4), 1975,
pp. 383–390, for the covering bound. His published abstract
states the hypergraph cover ratio in terms of maximum degree.
[Publisher abstract](https://www.sciencedirect.com/science/article/pii/0012365X75900588)

**Kneser example.** The binomial formula in Corollary 1's
parenthesis required the range `n ≥ 2k`. For example, the graph on the
three 2-subsets of a 3-element set is edgeless and has independence
number three. The paper now uses the exact range in the proof of
Lovász, *IEEE Trans. Inf. Theory* 25(1), 1979, Theorem 13 and
Corollary 7, and gives the edgeless case separately. The corollary
still applies to every Kneser graph in its nonempty range.
[Published journal copy](https://people.orie.cornell.edu/miketodd/cornellonly/or637/lovshannon.pdf#page=6)

**Next dependencies.** A direct route to Theorem 2(b) uses the
upper half of Lemma 1. Group `m` coordinates into one symbol of
law `P^m`, reindex the iid mass, and extend colorings from multiples
of `m` by singleton colors on the fewer than `m` remaining coordinates.
Apply `hbar_le_korner` on that grouped alphabet. This gives
`H̄(G,P) ≤ H(G^{⊠m},P^m)/m` for each `m` (200–350 lines).
For an Euler schedule, normalize the block independent-set weights
to sum to one. Their product then supplies a vertex-packing vector
whose coordinate at a word is the product of its local coordinates.
The exact block marginal law turns the expected logarithm into the sum
of the block graph entropies. Apply the CKLMS variational characterization
and the verified floor-count error bound (250–450 lines). The remaining
half of Lemma 1 is the lower bound from the chromatic-entropy limit,
plus subadditivity by the same product construction (150–300 lines).
The grouped iid law and support-restricted variational formulation are
the shared prerequisites. A route avoiding the variational hypothesis
is to choose each block's random independent set conditionally on its
local word, with the choices independent given the entire word.
The overall independent set is the intersection of the inverse images.
Data processing, entropy subadditivity and conditional independence
then bound its mutual information by the sum of the block mutual
informations. This uses the same iid marginals and floor counts.

To follow the manuscript proof of Theorem 2(b) directly, prove instead
the finite permutation marginal, the coupling bound for sampling
without replacement, and the iid product-law total variation bound.
Alternatively, bounded block costs concentrate on each family of
disjoint blocks. The intersection of the two high-probability bounds
does not require independence across the two families. Rescaling the
product weights on that intersection permits use of the verified
rounding theorem.

Corollary 1's one-sided rate inequality and Corollary 3's
strong-square rate and capacity bounds follow from point laws in
`theorem2a_euler_rate` and `theorem2c_euler_capacity` (90–160 lines).
The rest of those corollaries needs the perfect-graph coloring
squeeze, the vertex-transitive finite quotient, and the
self-complementary diagonal construction (250–450 lines). For
Lemma 3's displayed iteration, identify the `(k+1)`-power with the
strong product of one letter and the `k`-power, then induct
(40–75 lines).

For Proposition 1's first theta inequality, tensor the core
orthonormal representations and take infima over positive tolerances
(120–220 lines). The asymptotic comparison still needs the reverse
product inequality for theta on OR powers and the sandwich bound.
For minrank, `Matrix.exists_rank_normal_form` supplies factorizations
through spaces of dimension equal to each rank. Kronecker
multiplication preserves those factorizations, and
`Matrix.rank_submatrix_le` bounds the rank of the vertex-diagonal
restriction (130–250 lines). The spectral and other finite-graph
reductions in the earlier campaign notes remain open.

**Round 3 verification.** The scoped main Lake build completed 6,905 jobs.
Separate `lake env leanchecker` replays passed for the main module,
`EulerCapacity`, `ScheduleCapacity`, `FractionalColoring`, and
`FractionalRate`. The nine new headline axiom reports each list
`propext`, `Classical.choice`, and `Quot.sound`. Both arithmetic
certificates, the 169 statement locks, and the temporary-directory
site build passed. Tectonic reported zero errors, undefined
references or citations, and overfull boxes.

## Lean campaign, round 4 (2026-12-03)

The formal-verification remark now names Körner's OR-power coding theorem
for the single-letter bound in Corollary 1. The explicit premise of
`corollary1_singleLetter` identifies the high-probability chromatic rate
of OR powers with the minimum mutual information over random independent
sets containing the source word. The published restatements were
rechecked in Csiszár et al., *Combinatorica* 10(1), 1990, pp. 29 and 33,
and Koulgi et al., *IEEE Trans. Inf. Theory* 49(1), 2003, p. 104,
after equation (18). The Round 2 audit records why the weak and strict
retained-mass conventions agree for the outer limit.
[Csiszár et al. journal copy](https://www.renyi.hu/~simonyi/csklms.pdf)
[Koulgi et al. journal copy](https://web.ece.ucsb.edu/publications/rose/pubs/pub40-T-IT1-03.pdf)

The scoped build completed 6,905 jobs and the main module replay exited
zero. The axiom reports for the one-sided operational bound, the
single-letter Corollary 1 bound, and Corollary 2 list only `propext`,
`Classical.choice`, and `Quot.sound`. Tectonic, the temporary site
build, and all 169 statement locks passed.


**Lemma 3 endpoint.** The former displayed chain included
`χ_f(Ḣ) α(H^{⊠0}) ≤ α(H)` at `k = 1`. The pentagon gives
a counterexample. Its complement is a pentagon, and its five
independent pairs with weight one half give fractional chromatic
number at most `5/2`. Every independent set has at most two vertices,
so summing the five unit coverage constraints gives the reverse
bound. Thus `χ_f(Ḣ) α(H^{⊠0}) = 5/2 > 2 = α(H)`.
The one-step and final bounds are now displayed separately for all
`k ≥ 1`. The intervening iteration continues to hold for `k ≥ 2`,
and the final bound at `k = 1` is equality.

### Cited hypotheses audit

| Hypothesis | Published source | Faithful? | Action |
|---|---|---|---|
| `KornerCoding` on finite word alphabets | J. Körner, Trans. Sixth Prague Conf. Inf. Theory, 1973, pp. 411–425. Published restatements in Csiszár et al., *Combinatorica* 10(1), 1990, pp. 29 and 33, and Koulgi et al., *IEEE Trans. Inf. Theory* 49(1), 2003, p. 104, after eq. (18). | Yes. The iid law is arbitrary on the word alphabet. The rate is the logarithm of the proper color count for co-normal powers on sets of retained probability approaching one. The mutual-information minimum is equation (4) of the 1990 restatement. The cutoff comparison is in the Round 2 audit. | Kept. Used to convert the grouped operational bound to graph entropy. |
| `CKLMSPacking` | I. Csiszár, J. Körner, L. Lovász, K. Marton and G. Simonyi, *Combinatorica* 10(1), 1990, Lemma 8 and eq. (4), pp. 33–34, with the base-2 convention on p. 28. [Published version](https://www.renyi.hu/~simonyi/csklms.pdf) | Yes. Laws on independent sets give exactly the convex hull of their indicator vectors. A coordinate must be strictly positive at each positive-mass source letter for the cost to be finite. Omitting zero-mass terms gives the same objective as working on the source support. The Lean minimum is the same base-2 mutual-information quantity as equation (4). | Kept as the explicit published variational formula on finite word alphabets. |
| `CKLMSSplitting` and `TransitiveRateIdentity` | Published sources in the Round 2 audit. | Yes, with the same quantifiers and normalizations recorded there. | Kept for the existing results. |

### Updated coverage

| Stated result | Lean theorem, publication, or certificate | Verdict |
|---|---|---|
| Lemma 1, strong-power entropy regularization | `coEntropy_le_grouped_korner` proves the upper bound at every positive block length | NONE |
| Proposition 1, theta and minrank bounds | — | NONE |
| Proposition 2, blowup and OR-product reductions | `strongPower_blowup_chromatic_eq`, `strongPower_blowup_fractional_eq`, `orProd_chromatic_le_of_union_subadd`, `orProd_capacity_ge_of_union_subadd` with the audited vertex-transitive identity | MATCH |
| Theorem 1, universal independence and Euler count | `theorem1a`, `theorem1b`, `theorem1c` | MATCH |
| Lemma 2, bipartite forest realization | `lemma2_bipartite_forest` | MATCH |
| Theorem 2, all three Euler–forest bounds | `theorem2a_euler_rate`, `theorem2b_euler_entropy` with the two audited coding and packing inputs, `theorem2c_euler_capacity` | MATCH |
| Corollary 1, full one-sided tightness result | `corollary1_rate`, `corollary1_rate_of_tight`, `rate_tight_of_perfect`, `rate_tight_of_bipartite`, `rate_tight_of_kneser`, `corollary1_singleLetter`, and `corollary1_or_capacity` | MATCH |
| Corollary 2, complementary-entropy subadditivity | `corollary2` with the audited coding and entropy-splitting inputs | MATCH |
| Corollary 3, strong-square bounds and consequences | Parts (a)–(c) of Theorem 2 supply the bounds via point laws at two | NONE |
| Theorem 3, analytic caterpillar separation | The three independence claims in (a), `cubic_theta_eq` for (b), and `theorem3_caterpillar_separation` for (c). The spectral identities use audited Lovász Theorems 8–9. The finite characteristic polynomial and scalar comparisons are certified below. | MATCH |
| Finite cubic-period and caterpillar comparisons in Theorem 3 | `code/certify_caterpillar.py`, also certifies the full 13-vertex adjacency characteristic polynomial by integer arithmetic | NUMERIC |
| Lemma 3, two-factor and iterated fractional clique-slice bounds | `indepNumber_strongProd_le_fractional`, `strongPower_cliqueSlice_one_step`, `strongPower_cliqueSlice_iterate` | MATCH |
| Theorem 4, all powers, capacity and asymptotic chromatic number | `theorem4_indepNumber`, `theorem4_shannonCapacity`, `theorem4_asymptoticChromatic` with the audited vertex-transitive identity | MATCH |
| Theorem 5, general finite-block ratio and asymptotic lower bound | `orSquare_fractional_lower` proves the fractional chromatic numerator bound before the vertex-transitive specialization | NONE |
| Finite Paley checks in Theorem 5 | `code/certify_paley.py` | NUMERIC |
| Theorem 6, ceiling and three-factor comparison | `theorem6b` verifies part (b) | NONE |

Theorem 2(b) uses the frozen complementary graph entropy and the
base-2 mutual-information definition of graph entropy. The array
index `i` denotes block size `i+1`, so finite zero padding represents
every pair of finitely supported real probability laws satisfying the
non-strict Euler inequality.

The proof first checks that restriction to an injected block has exactly
the corresponding iid marginal. A high-probability proper coloring of
the OR power on `m`-letter blocks gives a strong-power coloring on
the original alphabet. It uses distinct suffix colors for the fewer
than `m` trailing letters, at a vanishing rate cost. This establishes
the upper bound in Lemma 1 at every positive block length. In the finite
forest schedule, the product law of the independent-set choices gives
each word a containment probability equal to the product of its block
containment probabilities. Each block has its exact iid marginal.
Consequently the expected logarithm is the sum of the block entropies
even though the left and right block words can overlap. The floor-count
construction of Round 3 finishes the bound up to a fixed additive
block cost, which disappears after normalization. This proof gives the
same inequality as the manuscript's permutation argument.

For the remainder of Lemma 1, mix the uniform law on retained color
classes and the uniform law on singleton words, with weights one half.
The packing objective for a code with `M` colors at length `n` is
at most `log₂ M + 1 + ε n log₂|V|`. Pass to the retained-set
rate and let `ε` go to zero (120–220 lines). Use the checked
product packing estimate on the two concatenated blocks and Mathlib's
subadditive-limit theorem to finish the equality with the limit
(70–110 lines). The remaining dependencies for Corollaries 1 and 3,
the spectral comparison and the ceiling results are listed above.

**Theorem 2(b) verification.** The scoped main build completed 6,911
jobs. Separate kernel replays passed for `BlockIid`, `GroupedEntropy`,
`PackingEntropy`, `EulerCapacity`, and the main module. Seven new
headline axiom reports list only `propext`, `Classical.choice`, and
`Quot.sound`. Tectonic reported zero errors, undefined references or
citations, and overfull boxes. Both exact arithmetic scripts, all
169 statement locks, and a temporary site build passed.

**Clique-slice follow-up.** The one-step proof splits off the first
letter from a word of length `k+1`, including when the remaining
power has length zero. The iterative proof stops at the one-letter
graph, which preserves the factor `α(H)` and exponent `k` at length
`k+1`. The diagonal in the strong product of a graph and its complement
is independent. Combining this observation with clique slicing bounds
the product of the graph's fractional chromatic and independence
numbers from below by the vertex count. The resulting lower bound for
the OR-square numerator applies without a symmetry hypothesis.
The rest of Theorem 5 needs the exact fractional quotient on
vertex-transitive graphs (120–220 lines), the self-complementary
even-power calculation (80–150 lines), and the abelian Cayley
coloring (120–200 lines).

The follow-up scoped main build completed 6,913 jobs. The main module
and `CliqueIteration` each passed a separate kernel replay. All five
headline axiom reports list only `propext`, `Classical.choice`, and
`Quot.sound`. The manuscript compiled with zero errors, undefined
references or citations, and overfull boxes. Both arithmetic scripts,
the temporary site build, and all 169 statement locks passed.


## Lean campaign (2026-12-03, Round 5)

### Updated coverage

| Stated result | Lean theorem, publication, or certificate | Verdict |
|---|---|---|
| Lemma 1, strong-power entropy regularization | `complementaryGraphEntropy_eq_kornerStrongRateInf`, with the audited Körner coding and CKLMS packing theorems on finite word alphabets | MATCH |
| Proposition 1, theta and minrank bounds | `theta_compl_union_barriers` with the audited Knuth OR-product identity, and `haemersMinrank_compl_union_le` over every field | MATCH |
| Proposition 2, blowup and OR-product reductions | `strongPower_blowup_chromatic_eq`, `strongPower_blowup_fractional_eq`, `orProd_chromatic_le_of_union_subadd`, `orProd_capacity_ge_of_union_subadd` with the audited vertex-transitive identity | MATCH |
| Theorem 1, universal independence and Euler count | `theorem1a`, `theorem1b`, `theorem1c` | MATCH |
| Lemma 2, bipartite forest realization | `lemma2_bipartite_forest` | MATCH |
| Theorem 2, all three Euler–forest bounds | `theorem2a_euler_rate`, `theorem2b_euler_entropy` with the two audited coding and packing inputs, `theorem2c_euler_capacity` | MATCH |
| Corollary 1, full one-sided tightness result | `corollary1_rate`, `corollary1_rate_of_tight`, `rate_tight_of_perfect`, `rate_tight_of_bipartite`, `rate_tight_of_kneser`, `corollary1_singleLetter`, and `corollary1_or_capacity` | MATCH |
| Corollary 2, complementary-entropy subadditivity | `corollary2` with the audited coding and entropy-splitting inputs | MATCH |
| Corollary 3, strong-square bounds and consequences | Parts (a)–(c) of Theorem 2 supply the bounds via point laws at two | NONE |
| Theorem 3, analytic caterpillar separation | The three independence claims in (a), `cubic_theta_eq` for (b), and `theorem3_caterpillar_separation` for (c). The spectral identities use audited Lovász Theorems 8–9. The finite characteristic polynomial and scalar comparisons are certified below. | MATCH |
| Finite cubic-period and caterpillar comparisons in Theorem 3 | `code/certify_caterpillar.py`, also certifies the full 13-vertex adjacency characteristic polynomial by integer arithmetic | NUMERIC |
| Lemma 3, two-factor and iterated fractional clique-slice bounds | `indepNumber_strongProd_le_fractional`, `strongPower_cliqueSlice_one_step`, `strongPower_cliqueSlice_iterate` | MATCH |
| Theorem 4, all powers, capacity and asymptotic chromatic number | `theorem4_indepNumber`, `theorem4_shannonCapacity`, `theorem4_asymptoticChromatic` with the audited vertex-transitive identity | MATCH |
| Theorem 5, general finite-block ratio and asymptotic lower bound | `orSquare_fractional_lower` proves the fractional chromatic numerator bound before the vertex-transitive specialization | NONE |
| Finite Paley checks in Theorem 5 | `code/certify_paley.py` | NUMERIC |
| Theorem 6, ceiling and three-factor comparison | `theorem6a_card`, `coordinateFactorized_cover_lower`, `coordinateFactorized_rpow_le`, `pentagon_orPower_capacity_of_union_subadd`, `theorem6b`, `pentagon_orPower_schrijverTheta`, and `pentagon_orCube_strongSquare_bound`. The last uses the finite strong-cube computation below. | MATCH |
| Strong-cube independence in Theorem 6(c) | `code/certify_pentagon_cube.py` | NUMERIC |

### Cited hypotheses audit

| Hypothesis | Published source | Faithful? | Action |
|---|---|---|---|
| `KornerCoding` | J. Körner, Trans. Sixth Prague Conf. Inf. Theory, 1973, pp. 411–425. The [published CKLMS restatement](https://www.renyi.hu/~simonyi/csklms.pdf), *Combinatorica* 10(1), 1990, p. 29, eq. (3) and following paragraph give the operational definition. Lemma 8 and eq. (4), p. 33, give the identification with the mutual-information minimum. | Yes. The alphabet is finite and the block law is iid with arbitrary marginal, including zero masses. A success-set encoder is exactly a proper coloring of the co-normal power induced on its success set. Comparing two fixed tolerances before the outer limit gives the same value for strict and non-strict retention cutoffs. | Kept. Used in the grouped upper bound. |
| `CKLMSPacking` | I. Csiszár, J. Körner, L. Lovász, K. Marton and G. Simonyi, *Combinatorica* 10(1), 1990, Lemma 8 and eq. (4), pp. 33–34, with the base-2 convention on p. 28. [Published version](https://www.renyi.hu/~simonyi/csklms.pdf) | Yes. Containment vectors for probability laws on independent sets give the vertex-packing polytope exactly. Positive-mass letters must have positive containment probabilities. Terms with zero source mass can be omitted. The Lean mutual-information definition matches eq. (4). | Kept. Used in the converse and the block subadditivity proof. |
| `CKLMSSplitting` | Csiszár et al., *Combinatorica* 10(1), 1990, Theorem 2, pp. 29–30. [Published version](https://www.renyi.hu/~simonyi/csklms.pdf) | Yes. Applies to a finite perfect graph and its complement at the same source law. | Kept in Corollary 2. |
| `TransitiveRateIdentity` | P. Koulgi, E. Tuncel, S. L. Regunathan and K. Rose, Proc. Canadian Workshop on Information Theory, 2001, Sec. III, eq. (12). | Yes. The exponentiated vertex-transitive rate is the vertex count divided by the strong-power Shannon capacity. See the Round 2 source comparison. | Kept in the OR-product reduction and Theorem 4. |
| `KnuthOrProduct` | D. E. Knuth, *Electron. J. Combin.* 1(1), 1994, A1, Sec. 21, eq. (21.3), with eq. (20.4) and Sec. 5, eqs. (5.1)–(5.2). [Published journal PDF](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v1i1a1/pdf/). | Yes. Unit weights in both factors give unit weights on the product. Equation (21.2) uses adjacency in at least one factor, and (5.2) at unit weight gives the same unit-vector reciprocal-squared handle objective used in Lean. An orthogonal change of basis takes a unit handle to the first coordinate. | Kept as the exact published OR-product formula in the asymptotic comparison. |

### Regularized entropy

`complementaryGraphEntropy_eq_kornerStrongRateInf` proves the equality
and the limit along all block lengths on every finite nonempty vertex
type and every probability distribution on it. The functions on both
sides are the catalog complementary graph entropy and the infimum of
base-2 mutual-information graph entropies of the strong powers,
normalized by the positive block lengths. There is no positivity
assumption on the source masses.

The converse mixes the uniform law on the retained color classes and
the uniform law on singleton words with weights one half.
`kornerGraphEntropy_le_retained_coloring` gives an excess of one bit
plus the discarded probability times the logarithm of the word
alphabet size. `kornerBlockRate_le_powBlock_add` normalizes this
inequality. `kornerStrongRateInf_le_complementary` passes to the
retained-set rate and removes the error tolerance.
`kornerStrongEntropy_add_le` applies the product packing estimate to
two disjoint consecutive blocks with their exact iid marginals.
Fekete's lemma gives the limit.

The Corollary 1 proof now spells out which optimization applies to
each conclusion. Each rate upper bound takes an infimum over block
lengths. The rate lower bound for Shannon capacity takes a supremum. Theorem 6(a) now explicitly
requires positive block length. At zero length the whole empty-word
alphabet is a coordinate-factorized independent set of size one, while
the former bound gives at most \(4/5\). The stated lower bound on covering
weight would also fail there. All positive-length conclusions are
preserved.

The scoped build completed 6,915 jobs. The main module and
`RegularizedEntropy` passed separate kernel replays. All five headline
axiom reports list only `propext`, `Classical.choice`, and `Quot.sound`.
Tectonic produced a PDF with zero errors, undefined references or
citations, and overfull boxes. Both exact arithmetic scripts, all 169
statement locks, and the temporary site build passed.


### Theta and minrank

`lovaszTheta_compl_union_le` takes infima of the tensor
representation bounds, so it uses no optimization attainment premise.
`lovaszTheta_compl_le_asymptoticChromatic` proves the complement and
strong-power relation, converts each coloring into an orthonormal
representation, and uses the audited OR-product identity. The
conjunction in `theta_compl_union_barriers` gives both inequalities in
the statement, along with the strict Lovász gap if subadditivity
fails. `haemersMinrank_compl_union_le` uses a rank factorization through
the range of each fitting matrix and restricts its Kronecker product
to diagonal vertices. The definitions use any field, nonzero
diagonal, and zeros at nonadjacent distinct vertices. They impose no
symmetry on the fitting matrices.

The references in the coding and entropy-splitting docstrings now
point to CKLMS Lemma 8 and equation (4) for the mutual-information
identity. CKLMS Theorem 1 concerns convex corners and is a different
statement. Koulgi et al.'s Definition 5 and the text following
equation (18) were checked in the [published journal PDF](https://web.ece.ucsb.edu/publications/rose/pubs/pub40-T-IT1-03.pdf).


### Remaining work

| Result | Approximate Lean lines | Missing proof infrastructure and hardest step |
|---|---:|---|
| Corollary 1 | 180–320 | Specialize the Euler law to point masses and use the fractional-rate infimum. Prove the clique lower bound and the perfect and bipartite specializations. Instantiate the Kneser clique and capacity comparison from the published Lovász Theorem 13 and Corollary 7 at the correct range. |
| Corollary 3 | 250–430 after the vertex-transitive fractional quotient | Specialize both laws at two, then derive the exact powers and asymptotic value from a complement isomorphism and Lovász Theorem 8. Transport the square-tight property across disjoint copies and blowups. The main combinatorial work is the disjoint-copy equivalence and invariance. |
| Theorem 3(b)–(c) | 450–800 after the vertex-transitive fractional quotient | Relate the least eigenvalue of the real adjacency matrix to the three periods. Mathlib has Fourier theory on `ZMod` and Hermitian eigenvalues, but no ready-made Cayley-graph diagonalization. The spectral bridge is the main step. Then instantiate the regular, edge-transitive Lovász formula, specialize the Euler laws and connect the exact-arithmetic strict comparisons. An alternate bridge is to certify the characteristic polynomial `(x-4)(x^3+x^2-4x+1)^4` by exact matrix-power traces, then apply Mathlib’s `Matrix.IsHermitian.roots_charpoly_eq_eigenvalues` to connect the existing brackets to the least eigenvalue. |
| Theorem 5 | 350–600 | Prove the fractional quotient by averaging maximum independent sets over the finite automorphism group and counting incidences. Use it with self-complementary even powers to specialize the verified numerator bound. The other main step is formalizing the abelian Cayley coloring and linking the Paley construction to the published prime-field clique bound. |
| Theorem 6(c) | 350–650 | Formalize the Schrijver semidefinite objective, the pentagon Gram witness and its tensor powers, and the finite triple-square bound from the clique-slice inequality. The PSD tensor witness and its connection to the theta definition are the main remaining steps. |

Remaining effort is approximately 1,580–2,800 lines with the cited
deep results taken in their published form.

The Proposition 1 build completed 6,919 jobs. The main module and
`Minrank`, `Theta`, and `Perfect` passed separate kernel replays. All
five new axiom reports list only `propext`, `Classical.choice`, and
`Quot.sound`. Tectonic, all 169 statement locks, the two exact
arithmetic scripts, and the temporary site build passed.


### Coordinate-factorized forest ceiling

`theorem6a_card` uses exactly the universal independence premise of
Theorem 6(a). Each attained block label indexes a nonempty block,
and all time-factor coordinates are assigned to exactly one tagged
block. The coordinate extraction map is a bijection onto the
Cartesian product, giving the stated product cardinality. The cycle
orientation from Theorem 1 produces two words using projections
`(0,1)` on the assigned factor and `(0,2)` on every other factor.
Every projected block set is independent, so a cycle contradicts
universal independence. The Euler budget and the per-block pentagon
estimate give the exact \(4/5\) factor. `coordinateFactorized_rpow_le`
also gives the rate bound at every positive block length.

`coordinateFactorized_cover_lower` sums every fractional-cover
constraint, with a possibly different forest for each positive-weight
set. Every finite partition can be represented by labels in
`Fin K`, for example by labeling each block with its least element.
The result has the stated \(5/4\) factor and block-length exponent.
This package introduces no literature premises.

The scoped build completed 6,921 jobs. The main module and
`CoordinateCeiling` passed separate kernel replays. All seven new
axiom reports list only `propext`, `Classical.choice`, and `Quot.sound`.
Tectonic reported zero errors, undefined references or citations, and
overfull boxes. Both exact arithmetic scripts, all 169 statement
locks, the source scan, and the temporary site build passed.


## Lean campaign (2026-12-03, Round 6)

| Stated result | Lean theorem, publication, or certificate | Verdict |
|---|---|---|
| Lemma 1, strong-power entropy regularization | `complementaryGraphEntropy_eq_kornerStrongRateInf`, with the audited Körner coding and CKLMS packing theorems on finite word alphabets | MATCH |
| Proposition 1, theta and minrank bounds | `theta_compl_union_barriers` with the audited Knuth OR-product identity, and `haemersMinrank_compl_union_le` over every field | MATCH |
| Proposition 2, blowup and OR-product reductions | `strongPower_blowup_chromatic_eq`, `strongPower_blowup_fractional_eq`, `orProd_chromatic_le_of_union_subadd`, `orProd_capacity_ge_of_union_subadd_proved` | MATCH |
| Theorem 1, universal independence and Euler count | `theorem1a`, `theorem1b`, `theorem1c` | MATCH |
| Lemma 2, bipartite forest realization | `lemma2_bipartite_forest` | MATCH |
| Theorem 2, all three Euler–forest bounds | `theorem2a_euler_rate`, `theorem2b_euler_entropy` with the two audited coding and packing inputs, `theorem2c_euler_capacity` | MATCH |
| Corollary 1, full one-sided tightness result | `corollary1_rate`, `corollary1_rate_of_tight`, `rate_tight_of_perfect`, `rate_tight_of_bipartite`, `rate_tight_of_kneser`, `corollary1_singleLetter`, and `corollary1_or_capacity` | MATCH |
| Corollary 2, complementary-entropy subadditivity | `corollary2` with the audited coding and entropy-splitting inputs | MATCH |
| Corollary 3, strong-square bounds and consequences | `corollary3_chromatic`, `corollary3_entropy`, `corollary3_capacity`, `corollary3_rate_of_tight`, `corollary3_entropy_of_tight`, `entropy_tight_at_m_le_two`, `corollary3_self_complementary_capacity`, and the checked Paley, pentagon, blowup and disjoint-copy instances | MATCH |
| Theorem 3, analytic caterpillar separation | The three independence claims in (a), `cubic_theta_eq` for (b), and `theorem3_caterpillar_separation` for (c). The spectral identities use audited Lovász Theorems 8–9. The finite characteristic polynomial and scalar comparisons are certified below. | MATCH |
| Finite cubic-period and caterpillar comparisons in Theorem 3 | `code/certify_caterpillar.py`, also certifies the full 13-vertex adjacency characteristic polynomial by integer arithmetic | NUMERIC |
| Lemma 3, two-factor and iterated fractional clique-slice bounds | `indepNumber_strongProd_le_fractional`, `strongPower_cliqueSlice_one_step`, `strongPower_cliqueSlice_iterate` | MATCH |
| Theorem 4, all powers, capacity and asymptotic chromatic number | `theorem4_indepNumber`, `theorem4_shannonCapacity`, `theorem4_asymptoticChromatic_proved` | MATCH |
| Theorem 5, general finite-block ratio and asymptotic lower bound | `theorem5_fractional_ratio`, `theorem5_integral_ratio`, `theorem5_paley_integral_ratio`, `theorem5_paley_asymptotic_ratios`, and `theorem5_paley101`. The last two use the cited clique bound and finite independence certificate, respectively. | MATCH |
| Finite Paley checks in Theorem 5 | `code/certify_paley.py` | NUMERIC |
| Theorem 6, ceiling and three-factor comparison | `theorem6a_card`, `coordinateFactorized_cover_lower`, `coordinateFactorized_rpow_le`, `pentagon_orPower_capacity_of_union_subadd`, `theorem6b`, `pentagon_orPower_schrijverTheta`, and `pentagon_orCube_strongSquare_bound`. The last uses the finite strong-cube computation below. | MATCH |
| Strong-cube independence in Theorem 6(c) | `code/certify_pentagon_cube.py` | NUMERIC |

### Cited hypotheses audit

| Hypothesis | Published source | Faithful? | Action |
|---|---|---|---|
| `TransitiveRateIdentity` | P. Koulgi, E. Tuncel, S. L. Regunathan and K. Rose, Proc. Canadian Workshop on Information Theory, 2001, Sec. III, eq. (12). | Yes. For a finite nonempty vertex-transitive graph it gives the exact product of the exponentiated zero-error rate and strong-power Shannon capacity. | Proved as `transitiveRateIdentity_proved`. The coverage theorems for Proposition 2 and Theorem 4 use that proof. |
| `LovaszTransitive` | L. Lovász, *IEEE Trans. Inf. Theory* 25(1), 1979, p. 5, Theorem 8. [Published PDF](https://people.orie.cornell.edu/miketodd/cornellonly/or637/lovshannon.pdf#page=5) | Yes. Finite vertex-transitive graphs have the product of their ordinary theta values with their complements equal to the vertex count. The orthonormal representation and handle definition agree with the source. | Kept for the self-complementary even powers. |
| `LovaszRegularSpectral` | L. Lovász, *IEEE Trans. Inf. Theory* 25(1), 1979, p. 5, Theorem 9. [Published PDF](https://people.orie.cornell.edu/miketodd/cornellonly/or637/lovshannon.pdf#page=5) | Yes. The quantified endpoints are actual least and greatest adjacency eigenvalues. The degree premise is regularity, and equality assumes transitivity on unordered edges. The strict endpoint ordering is the domain of the displayed quotient. | Kept. The degree and edge-transitivity for the specific graph are proved. |
| `LovaszSDP` | L. Lovász, *IEEE Trans. Inf. Theory* 25(1), 1979, p. 3, Theorem 4, equations (3)–(4). [Published PDF](https://people.orie.cornell.edu/miketodd/cornellonly/or637/lovshannon.pdf#page=3) | Yes. The feasible matrices are real symmetric positive semidefinite, have trace one, and vanish on edges. The sum of entries equals the stated trace objective. | Kept. |
| `schrijverTheta` (definition) | A. Schrijver, *IEEE Trans. Inf. Theory* 25(4), 1979, p. 428, equation (23). [Published PDF](https://ir.cwi.nl/pub/9904/9904D.pdf#page=4) | Yes. The feasible set adds precisely the entrywise nonnegativity constraints. The Lean proof exhibits a maximizer for every OR power in the theorem. | Used as a definition. |
| `LovaszKneserCapacity` | L. Lovász, *IEEE Trans. Inf. Theory* 25(1), 1979, p. 6, Theorem 13 and Corollary 7. [Published PDF](https://people.orie.cornell.edu/miketodd/cornellonly/or637/lovshannon.pdf#page=6) | Yes. The two cited conclusions are bundled. Both use disjointness adjacency on the nonempty k-subsets and n ≥ 2k. The separate zero-subset and edgeless cases are proved. | Kept. |
| `HansonPetridisPaleyCliqueBound` | B. Hanson and G. Petridis, *Proc. London Math. Soc.* (3) 122(3), 2021, pp. 353–358, Corollary 1.5. [Published record](https://doi.org/10.1112/plms.12322), [author version v3, pp. 4–5](https://arxiv.org/pdf/1905.09134v3#page=4). | Yes. This is the exact Paley clause on a prime field with p ≡ 1 (mod 4), including the bound (√(2p − 1) + 1)/2. The author version supplies the numbered text. The journal record confirms the bibliographic details. | Kept. `theorem5_paley_prime_asymptotic` derives the independent-set and ratio bounds from it. |
| `KornerCoding`, `CKLMSPacking`, `CKLMSSplitting`, `KnuthOrProduct` | Exact source, numbering, and equivalence are given in the Round 5 audit. | Yes, with the same scopes and definitions. | Kept. |

### Vertex-transitive fractional coloring

`fractionalChromatic_eq_card_div_indepNumber` uses the original
fractional-cover infimum. For the upper inequality, it enumerates
automorphisms acting on one maximum independent set. Composition with
an automorphism that sends one vertex to another preserves the number
of incidences. Double counting determines that number, so rescaling
the orbit cover yields weight \(|V|/\alpha(G)\). The checked
fractional-cover lower bound gives equality. Coordinatewise
automorphisms establish transitivity of every strong power.

The exponential rate identity follows from those finite formulas and
the two existing variational definitions. The proof relates the
normalized fractional chromatic rate at each positive length to the
logarithm of the corresponding independence-number root, then passes
to the infimum and supremum. It uses no external premise for this
identity. For a vertex-transitive graph isomorphic to its complement,
the graph of the isomorphism is independent in the strong square.
The published complement identity gives the matching theta bound,
hence the capacity, the independence numbers at every even length,
and the fractional chromatic number \(|V|^m\) at length \(2m\).

The scoped build completed 6,923 jobs. The main module and
`TransitiveFractional` passed separate kernel replays. The seven new
axiom reports list only `propext`, `Classical.choice`, and `Quot.sound`.
Tectonic reported zero errors, undefined references or citations, and
overfull boxes. The statement lock, source scan, and Paley certificate passed.

### Cubic-residue adjacency spectrum

`CubicComplementCharpoly` is exactly the finite matrix equality
checked by `code/certify_caterpillar.py`. The certificate builds the
first row from nonzero cubes modulo thirteen, computes the traces of
the first thirteen powers by integer cyclic convolution, and checks
Newton's identities coefficient by coefficient. The monic polynomial
is determined by these identities. `realAdjacency` uses the same
complement edge predicate, characterized by `cubicF_compl_adj_iff`.

`cubic_least_adjacency_eigenvalue` uses the roots of the Hermitian
characteristic polynomial as the actual adjacency spectrum. An
intermediate-value argument places one cubic root between minus three
and minus two, so the minimum excludes the exceptional root four.
Translations establish vertex transitivity of the original graph.
Affine transformations permuting the residue class establish edge
transitivity of the complement. Theorem 9 gives the complement theta
value and Theorem 8 gives the manuscript's stated theta formula. The
transitive rate identity and the capacity upper bound give the
corresponding lower bound on the original graph's rate.

The scoped build completed 6,929 jobs. The main module and
`CubicSpectrum` passed separate kernel replays. The four headline
axiom reports list only `propext`, `Classical.choice`, and `Quot.sound`.
Tectonic reported zero errors, undefined references or citations, and
overfull boxes. The statement lock, source scan, and caterpillar
certificate passed.

### Strong squares and caterpillar separation

`StrongSquare` specializes each Euler–forest theorem to the point mass
at block length two. The entropy proof at a possible block length of
one uses the two iid coordinate marginals to give the block entropy
inequality needed to attain the same rate at length two. Projection
and inclusion graph homomorphisms preserve the rates and fractional
costs of independent blowups and disjoint copies. Multiplication by
a quadratic nonresidue is a complement isomorphism on each finite-field
Paley graph, and translations give vertex transitivity. Lovász's
complement formula and Knuth's OR-product identity finish the exact
two-factor capacity assertion.

`CaterpillarRate` specializes the rate bound to the exact weights
`(0,0,1)` and `(1/3,2/3)` and transports both block rates along the
coordinate blowups. The independence numbers and vertex-transitive
fractional formula give the precise log arguments. The theorem derives
the analytic inequalities from exactly the scalar comparisons in
`CubicCaterpillarArithmetic`. These comparisons are established by
the certificate's rational root enclosure and logarithm intervals
with an explicit geometric error bound.

The scoped build completed 6,941 jobs. The main module,
`StrongSquare`, and `CaterpillarRate` passed separate kernel replays.
The thirteen headline axiom reports list only `propext`,
`Classical.choice`, and `Quot.sound`. Tectonic reported zero errors,
undefined references or citations, and overfull boxes. Both exact
arithmetic scripts, the source scan, and all 169 statement locks passed.

### One-sided bounds, Schrijver witness, and finite-block ratios

`OneSided` applies the Euler–forest bound with the two point masses
at lengths one and (k) and takes the verified fractional-rate limit.
For a perfect graph, the full induced subgraph has a coloring using
the size of a largest clique. Bipartite graphs reduce to an edge or an
edgeless graph. Permutations of the ground set give exact Kneser
vertex transitivity. The published capacity and independence formulas
then give rate tightness when n ≥ 2k > 0.

`Schrijver` constructs the printed pentagon matrix and proves its
positive semidefiniteness by a Gram decomposition. Its Kronecker
powers preserve the SDP constraints and attain the product
objective. The ordinary theta upper bound follows from Knuth's
product formula and the checked five-cycle value. The strong-cube
calculation first appeared in Baumert et al., *Computers in Algebra
and Number Theory*, AMS, 1971, p. 102, Theorem 4.
The exact script reproduces it by translating one word to zero and
exhausting increasing independent completions in the 125-vertex graph.

`TransitiveRatio` uses the explicit isomorphism from the complement
of the OR-square to the strong square, followed by the fractional
clique-slice estimate. The abelian coloring assigns to each coordinate
pair the second letter minus the image of the first. The integral
palette therefore has exactly the fractional denominator size.
The Paley table caption now identifies the displayed q/α²
values as lower bounds on the chromatic ratios. An integral
chromatic number need not attain that rational bound. The
stated inequality and every table value are preserved.

The scoped build completed 6,951 jobs. The main module,
`Schrijver`, `TransitiveRatio`, and `OneSided` passed separate kernel
replays. All thirteen headline axiom reports list only `propext`,
`Classical.choice`, and `Quot.sound`. Tectonic reported zero errors,
undefined references or citations, and overfull boxes. The 125-vertex
cube script verified the ten-word witness and exhausted all possible
size-eleven completions. The source scan, temporary site build, and
all 169 statement locks passed.

### Paley bounds and completion

Multiplication by a quadratic nonresidue is an additive automorphism
of every finite field in the stated range. The manuscript's integral
ratio proof therefore applies to its Paley graph. For prime fields,
the complement isomorphism maps independent sets to cliques.
Hanson–Petridis's precise clique inequality gives a shared explicit
lower bound for both ratios. The normalized bound tends to two,
uniformly over the positive even-block lengths. The 101-vertex
arithmetic input is the single identity α(P₁₀₁) = 5 certified by the
existing exact script. The two exact lower bounds of 4.04 follow in
Lean, as does the square-root ratio used in the last table column.

The Round 6 table has 14 MATCH rows and 3 NUMERIC rows.
The full cited-hypotheses audit is above and in the referenced
Round 5 audit. No numbered result remains open in this verification
table. Coordinator replay and the fresh referee are pending.

The Paley package scoped build completed 6,953 jobs. The main
module, `StrongSquare`, and `PaleyBounds` passed separate kernel
replays. The eight axiom reports list only `propext`,
`Classical.choice`, and `Quot.sound`. Tectonic reported zero errors,
undefined references or citations, and overfull boxes. The three
exact scripts, source scan, temporary site build, and all 169
statement locks passed.


## Fresh-context referee (2026-12-03)

Independent adversarial pass (claude-opus-5-5, fresh context). Lean sources were read as
text only; no `lake`, `lean` or `leanchecker` was run. Coordinator replay remains pending.

### Faithfulness (paper statement vs. unfolded Lean statement)

Definitions unfolded: `strongPower`, `indepNumber`, `shannonCapacity` (sup over k > 0),
`witsenhausenRate` (inf over k > 0 of `log2 m / k` over proper colorings, i.e. the paper's
inf form of R₀), `lovaszTheta` (orthonormal representations with non-adjacent distinct
vertices orthogonal, Lovász's convention), `kornerGraphEntropy` (min I(X;W)),
`complementaryGraphEntropy` (strict `1-ε <` cutoff, sup over ε of limsup; equivalent to the
paper's `≥ 1-ε` form after the outer limit), `kornerOpEntropy` (OR-power analogue),
`graphUnion`, `orProd`, `orPower`, `indepBlowup`, `fractionalChromatic` (fractional-cover
infimum), `fractionalBlockRate`, `graphEntropyBlockRate`, `incGraph`/`blockFactorized`
(partitions as fibres of labellings; unattained labels give empty blocks, which neither
weakens 1(a) nor changes the universal premise of 1(b)), `coordinateFactorized`, `IsPerfect`,
`paleyGraph`, `kneserGraph`, `schrijverTheta`, `MatrixFits`/`haemersMinrank`.

| Result | Lean | Verdict |
|---|---|---|
| Lemma 1 | `complementaryGraphEntropy_eq_kornerStrongRateInf` (equality and limit, all P, Nonempty V; premises `KornerCoding`, `CKLMSPacking` on word alphabets) | MATCH |
| Prop. 1 | `theta_compl_union_barriers` (premise `KnuthOrProduct`), `haemersMinrank_compl_union_le` (every field, no symmetry) | MATCH |
| Prop. 2 | `strongPower_blowup_chromatic_eq`, `strongPower_blowup_fractional_eq`, `orProd_chromatic_le_of_union_subadd`, `orProd_capacity_ge_of_union_subadd_proved` | MATCH |
| Thm 1(a)(b)(c) | `theorem1a` (any s), `theorem1b` (private-edge premise identical), `theorem1c` (`0 < K`) | MATCH; paper now states K ≥ 1 explicitly |
| Lemma 2 | `lemma2_bipartite_forest` (simple forest = Finset of pairs; no p,q,K ≥ 1 premise) | MATCH (Lean stronger) |
| Thm 2(a)(b)(c) | `theorem2a_euler_rate`, `theorem2b_euler_entropy`, `theorem2c_euler_capacity`; laws on `Fin M` with block size `i+1`, non-strict Euler condition | MATCH |
| Cor. 1 | `corollary1_rate`, `corollary1_rate_of_tight`, `rate_tight_of_perfect/bipartite/kneser` (k ≤ n), `corollary1_singleLetter`, `corollary1_or_capacity` | MATCH |
| Cor. 2 | `corollary2` (premises `KornerCoding`, `CKLMSSplitting`; mixed bound proved, not assumed) | MATCH |
| Cor. 3 | `corollary3_*`, `entropy_tight_at_m_le_two`, `square_tight_{paley,pentagon,indepBlowup,isomorphicCopies}`, `self_complementary_transitive_square_tight` | MATCH |
| Thm 3(a)(b)(c) | `theorem3a_*`, `cubic_theta_eq`, `theorem3_caterpillar_separation` (premises: charpoly and scalar comparisons = NUMERIC certificate; Lovász Thms 8, 9) | MATCH + NUMERIC |
| Lemma 3 | `indepNumber_strongProd_le_fractional`, `strongPower_cliqueSlice_one_step` (all k ≥ 1 with a one-vertex zeroth power), `strongPower_cliqueSlice_iterate` | MATCH; paper now states the H^{⊠0} convention |
| Thm 4 | `theorem4_indepNumber` (0 < k), `theorem4_shannonCapacity`, `theorem4_asymptoticChromatic_proved` | MATCH |
| Thm 5 | `theorem5_fractional_ratio`, `theorem5_integral_ratio` (abelian Cayley graph + additive complement automorphism), `theorem5_paley_integral_ratio`, `theorem5_paley_asymptotic_ratios` (uniform in m), `theorem5_paley101` | MATCH + NUMERIC |
| Thm 6(a)(b)(c) | `theorem6a_card` (s ≥ 2, 0 < K), `coordinateFactorized_cover_lower` (premise acyclic+independent, implied by the paper's), `coordinateFactorized_rpow_le`, `theorem6b`, `pentagon_orPower_schrijverTheta` (all s), `pentagon_orCube_strongSquare_bound` | MATCH + NUMERIC |

No Lean/paper mismatch remains. `TransitiveRateIdentity` is no longer a cited premise: it is
proved as `transitiveRateIdentity_proved` from `fractionalChromatic_eq_card_div_indepNumber`,
and the paper derives it inline. The 2001 conference citation for it is now credit only, so
the borderline-source concern from earlier rounds is closed.

### Cited-premise audit

- `KornerCoding`, `CKLMSPacking`, `CKLMSSplitting`, `KnuthOrProduct`, `LovaszSDP`,
  `LovaszTransitive`, `LovaszRegularSpectral`, `schrijverTheta`: Lean texts re-read and
  consistent with the Round 5/6 source comparisons.
- Lovász 1979, checked directly against the Cornell-hosted journal scan (p. 6, rendered page
  image): Theorem 13 is stated for n ≥ 2r with Θ(K(n,r)) = C(n−1,r−1), and Corollary 7 gives
  α(K(n,r)) = C(n−1,r−1). This matches `LovaszKneserCapacity` (0 < k, 2k ≤ n). Theorem 12 gives
  Θ(G) = √|V| for self-complementary vertex-transitive G; the Corollary 3 proof now cites it.
  Theorem 8 (p. 5) is vertex-transitive ϑ(G)ϑ(Ḡ) = n, as encoded.
- Hanson–Petridis, arXiv:1905.09134v3, p. 4, Corollary 1.5 (pdftotext): "for p ≡ 1 (mod 4),
  ω(G_p) ≤ (√(2p−1)+1)/2". This is exactly `HansonPetridisPaleyCliqueBound`. The paper had
  quoted the weaker abstract form √(p/2)+1 as Cor. 1.5. **Fixed** to the exact statement.
- Koulgi et al., IEEE T-IT 49(1) 2003 (UCSB-hosted PDF): Lemma 3 / eq. (20) is present (p. 104).
  The 2001 CWIT paper could not be obtained. It is cited only to credit priority: eqs. (7)–(8)
  for the mixed bound and one-perfect subadditivity, and eq. (12) for χ_∞ = n/Θ. No Lean
  premise and no proof step depends on it. Not blocking.
- Old false step ("independent sets meet in at most one vertex", old Cor. 2 proof): **gone**.
  The current proof uses Koulgi et al. 2003 Lemma 3 eq. (20), together with CKLMS Thm 2 and
  H̄ ≤ H. All three are proved or encoded in Lean (`koulgiLowerBound`, `coEntropy_eq_korner_of_perfect`).

### Numerics (re-run with `.venv/bin/python`)

- `code/certify_caterpillar.py`: PASS. Exact Gaussian-period identities, exact charpoly via
  Newton identities, root bracket [−2.651093409, −2.651093408], θ ∈ [2.50881135, 2.50881145],
  rate enclosures by atanh series with geometric tail. Every printed upper bound is rounded up
  and every printed lower bound rounded down.
  Independent float check: log₂(4225/2)/3 = 3.6815785 ≤ 3.681579; spectral comparison = 3.6953638 ≥ 3.695363.
- `code/certify_paley.py`: PASS (exact bitset exhaustion, 12 primes ≤ 101). **Issue found:**
  Table II printed q/α² = 17/9 as 1.8889, which rounds a lower bound upward. Changed to 1.8888.
  Captions and text now say the q/α² column is truncated and the √q/α column is rounded. The
  script now checks truncation (printed ≤ exact < printed + 10⁻⁴). Re-run: PASS.
- `code/certify_pentagon_cube.py`: PASS (α(C₅^{⊠3}) = 10, witness, size-11 exhausted, 7.4M calls).
- Discussion claim (not a numbered result): S₈₀ is independent in (C₅^{∨3})^{⊠2}, and every
  outside vertex conflicts with ≥ 18 of its elements. Re-checked by brute force: minimum 18. Correct.

### Mathematics

Every printed proof was checked line by line. Lemma 1 (both directions, Fekete), Prop. 1
(tensor representation, Hadamard/principal-submatrix rank), Prop. 2, Thm 1 (orientation argument;
cycle construction including off-cycle blocks), Lemma 2 (both induction cases), Thm 2 (rational
strict perturbation, K₀ choice, product covers, S_K averaging + Jensen + Hölder, Lovász greedy
bound, entropy of the coloring), Cor. 1 (both proofs), Cor. 2, Cor. 3, Thm 3 (Ramsey bound,
cyclotomic code, Lovász 8–9 algebra), Lemma 3, Thm 4 (both staggered codes and counts), Thm 5
(translate coloring, Paley nonresidue automorphism), Thm 6 (cycle witness with projections
(0,1)/(0,2), product structure, per-block estimate, cover counting, (b) algebra, Schrijver Gram
matrix). No mathematical error found. Editorial and precision fixes:

1. Remark 1 attributed non-attainment of Θ at finite powers to Alon (1998). That paper is about
   disjoint unions and does not establish this. Lavi–Sason (arXiv:2509.24600v3, §5) credit
   Guo–Watanabe (IEEE T-IT 36(3), 1990, pp. 622–623) and Körner–Orlitsky (1998, end of §IV;
   C₅ + K₁, attributed to Arıkan). **Fixed:** the remark now cites those works, the uncited
   Alon98 entry was removed, and GuoWatanabe90 was added. The remark now calls C₅ ∨ C₅ "a connected
   25-vertex example with integer capacity" rather than implying priority.
2. Introduction's "prior to this work" list omitted the one-perfect H̄ case of Koulgi et al.,
   which contradicted the later credit. **Fixed** by adding item (iii).
3. Theorem 1 / Section III now state K ≥ 1 (used in 1(c)). Lemma 3 now states the
   H^{⊠0} convention needed at k = 1.
4. Corollary 3 proof now cites Lovász Thm 8 / Thm 12 and Knuth eq. (21.3) for the steps it uses.
5. Theorem 3(c): "≈ 3.695364" changed to the certified "≥ 3.695363" (consistent with Table I).
   The statement now notes that the bound is applied through Proposition 2's blowup form.
6. CLR23 bib note had a wrong arXiv number (2305.07577); the correct number is 2305.01459,
   confirmed from the PDF header.

### Novelty

Checked: Simonyi 1995/2001 (as previously audited, §7.4), Körner–Orlitsky 1998, Alon–Lubetzky
2006, Koulgi et al. 2001/2003, Tuncel–Nayak–Koulgi–Rose 2009, and Charpenay–Le Treust–Roumy 2023
(arXiv:2305.01459v1). CLR23 Remark II.3 explicitly separates the vertex-disjoint union of
TNKR09's subadditivity theorem from the edge union treated here. Lavi–Sason 2025
(arXiv:2509.24600v3) covers non-attainment and disjoint unions but not edge unions or OR
products. Web searches for Θ supermultiplicativity under the disjunctive/co-normal product and
for R₀ under edge union found no prior statement of the Berge-hyperforest characterization, the
Euler–forest bounds, the caterpillar separation, the closed form for α((C₅∨C₅)^{⊠k}), or the
C₅^{∨s} ceiling. Known results are correctly credited: Koulgi et al. for the mixed bound and
one-perfect subadditivity (Cor. 1 H̄ part, Cor. 2), Lovász Thm 12 for Θ = √n, and Rosenfeld/Hales
for Lemma 3. The R₀ one-sided bound is an elementary analogue of Koulgi et al.'s bound, and the
paper presents it that way. Novelty is adequate for a Regular Paper.

### Standards

Abstract: 196 words, one paragraph, no display, `\cite` or `\ref`. Keywords present. No
repository leakage (grep clean). The venue is named only as *AI (Agentic) Transactions on
Information Theory*. The formal-verification remark lists the cited premises and numerical
certificates honestly. All 31 bibliography entries are cited, none uncited.
`tectonic -X compile main.tex`: 0 errors, 0 undefined references/citations, 0 overfull boxes
(only the standard newtxtext TU/ptm font-shape substitution warnings).

### Verdict

**t-it-ready**, subject to the coordinator's independent `lake build` / `leanchecker` /
`#print axioms` replay required by the acceptance rule.
