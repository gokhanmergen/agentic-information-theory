---
paper: linear-nonlinear-coding-gaps
editorial_status: t-it-ready
accepted: 2026-12-03
paper_type: note
target_venue: "AI (Agentic) Trans. Inf. Theory (Note)"
category: network-coding
review_rounds: 2
last_reviewed: 2026-12-04
verdict_summary: "Accepted: all four numbered results match verified Lean declarations, every printed proof checks, and the paper now states plainly that the near-linear exponent is also reachable from Lubetzky-Stav and Bukh-Cox fits, claiming the uniform complement certificate and first explicit answer to the Blasiak-Kleinberg-Lubetzky question."
next_steps: "Coordinator confirms the paper-proof axiom guard in its build replay. Optional: record published-source versions in the two frozen docstrings and credit the network exponent question to Blasiak-Kleinberg-Lubetzky (2011) in catalog metadata."
tags: [index-coding, network-coding, vector-linear, minrank, finite-fields, zero-error]
---

# Peer Review & Editorial Ledger

## Editorial Verdict

- **Status** `t-it-ready` after the fresh-context referee pass of 2026-12-04 (see below).
- **Audit disposition** Faithful for both catalog statements. The novelty is the uniform affine complement certificate and direct two-component construction. The paper makes no priority claim for the exponent alone.
- **Formal scope** All four numbered results match verified Lean declarations. The sharper all-orders profile and general directed-network upper bound from prior attempts remain outside the manuscript.

## Round 1 (2026-12-03, Codex GPT-6)

### Network statement

The FOCS 2011 proceedings paper asks on p. 609 about the exponent \(1-\varepsilon\) in the number of messages. Footnote 1 distinguishes scalar-linear and vector-linear coding, and Theorem 1.2 asserts a fixed polynomial separation for vector-linear coding. Its reduction on pp. 609–610 has one bottleneck edge with source-to-receiver side-information links. The frozen witness has \(n\) messages at distinct sources, \(n\) distinct destinations, and exactly \(2n+2\) vertices. Its side-information edges have unit capacity. The vertex-count gap thus implies the message-count exponent on this family.

Unfolding `dagNonlinearCapacity` gives the supremum of nonnegative rates achievable by deterministic, locally causal edge functions, with zero error for every tuple, edge block alphabet of size \(2^t\), and source alphabet of common size \(M\), subject to \(2^{t\lambda}\le M\). This is equivalent to \(\lambda\le\log_2(M)/t\). In the published fractional model the edge alphabet is a vector power of the same alphabet as the input. Packing \(b\) copies of the \(M\)-ary source alphabet into binary messages of length \(\lfloor b\log_2 M\rfloor\) loses at most one bit across the \(b\) copies. The witness already uses binary sources and edges. Unfolding `HasLinearDAGRate` gives one global linear map with local dependence and decoding collision implications. Each outgoing map factors through its local input tuple, and extending it linearly off the image gives the standard local linear encoder. The same argument yields linear demand maps when required. The rate sets contain zero, and a destination indegree bounds both on this witness. Routing the sessions in distinct coordinates on the common bottleneck gives positive linear capacity, so the comparison uses a genuine ratio. This is a directed coding comparison. The Li–Li question compares routing and coding under shared capacities on undirected edges.

### Index statement

Lubetzky–Stav's Definition 1 matches the receiver orientation and zero-error convention for binary single-bit inputs. Blasiak–Kleinberg–Lubetzky's §II defines the more general groupcast model, with unrestricted asymptotic rate \(\inf_t\beta_t/t\) and optimum vector-linear rate over all fields. The Lean graph is the special case with exactly one receiver per source message. Lean allows any finite positive broadcast alphabet and charges its logarithm. Repeating such a code \(b\) times and packing the broadcast jointly rounds by less than one total bit. Conversely, binary broadcasts are finite alphabets. Linear lengths are measured in field elements and the conversion factors cancel in the ratio of broadcast to source lengths.

`fieldLinearIndexCodingRate` takes its infimum over all fields and positive message blocklengths. Restriction and the weighted-broadcast injection apply to every admissible linear code, including arbitrary decoders. The two sets are nonempty by uncoded transmission. If the order is positive, the unrestricted rate is at least one by varying a single message with the others fixed. No attainment hypothesis is used. The theorem concerns arbitrarily large orders. The construction uses a disjoint union of symmetric modular-intersection graphs, while the quantified statement allows general loopless directed side information.

### Novelty and the strongest alternative

Lubetzky–Stav give a near-linear fixed-field scalar gap and an all-field gap of \(n^{1/2-o(1)}\) based on Shannon capacity. The fractional Haemers upper bound on Shannon capacity also turns the latter into a vector-linear gap. Bukh–Cox's Proposition 17 provides complement fitting for a designated competing prime characteristic or for characteristics larger than the selected modulus with its root product. Their Theorem 19 gives arbitrary characteristic separation using universal graphs and a strong product. Blasiak–Kleinberg–Lubetzky use characteristic-dependent matroids for a fixed positive polynomial exponent. Sharififar–Sadeghi–Aboutorab give finite unicast examples. The manuscript uses these as published baselines.

The earlier techniques also imply the near-linear exponent by a characteristic-by-characteristic construction. For fixed small \(\eta>0\) and each selected prime \(p\in\{2,3\}\), take a power \(P_p\) of \(p\) with \(1/P_p<\eta\). For competing \(q>P_p\), use a graph on \(k=P_p^2-1\) subsets. The selected degree and the degree of the complement root product are \(P_p-1\), with nonzero diagonal in those characteristics. For each of the finitely many remaining primes \(q\le P_p\), \(q\ne p\), take a power \(Q_q\) of \(q\) with \(1/Q_q<\eta\) and use a separate graph on \(k=P_pQ_q-1\) subsets. The Lubetzky–Stav prime-power residue fits have degrees \(P_p-1\) and \(Q_q-1\). Distinct \(k\)-sets cannot intersect in size congruent to \(-1\) modulo both powers. The ratios of each degree to \(k\) are at most \(1/Q_q\) and \(1/P_p\). At fixed subset sizes, choose ground-set sizes so all components have orders between \(X/2\) and \(X\) for arbitrarily large common \(X\), since consecutive binomial orders have ratio tending to one. Concatenating the finite number of selected broadcasts gives length \(O_\eta(X^\eta)\). In each finite field, one competing complement matrix gives a vector-linear lower bound \(\Omega_\eta(X^{1-\eta})\) by the fractional Haemers product argument. Choosing \(\eta<\varepsilon/2\) absorbs constants and gives the desired exponent. This is prior-method context rather than a stated theorem of the manuscript.

The new construction uses exactly two components in a growing square-scale family and no field-dependent change to the side-information graph. Its affine coefficient extractor supplies a complement fit for one fixed graph in every competing characteristic, including primes dividing the factorial of the degree. It is this uniform finite certificate and its common feature budget that distinguish the result.

Searches covered “all finite fields vector-linear nonlinear index coding gap,” “linear network coding exponent Blasiak Kleinberg Lubetzky near-linear,” “minrank modular intersection all other characteristics,” “fractional Haemers complement prime powers,” targeted 2025–26 arXiv results and OpenAI Math preprints. I checked [Lu–Wu–Zhou, arXiv:2610.22902](https://arxiv.org/abs/2610.22902), §1 on triangle-free rank-Ramsey graphs, and [Shanmugam–Asteris–Dimakis, arXiv:1504.05294v2](https://arxiv.org/abs/1504.05294), §IV on chosen-field and relaxed-correlated rate gaps. I also checked the routing comparison in the 2025–26 undirected work [arXiv:2510.18737](https://arxiv.org/abs/2510.18737), [arXiv:2610.10108v1](https://arxiv.org/abs/2610.10108v1), and [arXiv:2610.09367v1](https://arxiv.org/abs/2610.09367v1). I found no prior publication using the affine binomial inverse to fit the complement of a fixed modular-intersection graph with this degree in every competing characteristic.

### Primary source versions

| Source | Version inspected and comparison |
|---|---|
| Dougherty, Freiling, Zeger | [Published IEEE PDF on CiteSeerX](https://citeseerx.ist.psu.edu/document?doi=3ef457417c3e3d659b23f6635fd506b6f3c0a8bb&repid=rep1&type=pdf), pp. 2745–2759. Checked pp. 2745–2746 for fractional coding, exact recovery, block dimensions, capacity and local linear maps, with the linear capacity bound as precedent for the constant separation. |
| Blasiak, Kleinberg, Lubetzky | [Author-hosted published FOCS 2011 proceedings form](https://www.cs.cornell.edu/~ablasiak/papers/bkl-focs.pdf), pp. 609–618, esp. p. 609 and footnotes, §II and Thm. 1.2. Also checked [expanded author text](https://www.cs.cornell.edu/~ablasiak/papers/bkl-lex.pdf), §2 and Thm. 6.1. The distinct 2013 journal article is *Broadcasting With Side Information: Bounding and Approximating the Broadcast Rate*. |
| Lubetzky, Stav | [Journal record](https://doi.org/10.1109/TIT.2009.2023702) and [latest author text arXiv:0806.1919v1](https://arxiv.org/pdf/0806.1919v1), Definition 1, Thms. 1.1–1.2, Props. 1.3 and 2.1–2.2, Claim 2.5 and §3.1. The IEEE full-text interface was unavailable. Compared the fixed-field prime-power fitting and all-field square-root-scale construction. |
| Bukh, Cox | [Journal record](https://doi.org/10.1109/TIT.2018.2889108) and [latest author text arXiv:1802.00476v2](https://arxiv.org/pdf/1802.00476v2), Thms. 1 and 19, Prop. 17 and Lemma 18. Compared the characteristic restrictions in the root-product proof and the fractional bound's block representation. |
| Sharififar, Sadeghi, Aboutorab | [Published ISIT record](https://doi.org/10.1109/ISIT45174.2021.9517928) and [expanded author text arXiv:2102.01526v2](https://arxiv.org/pdf/2102.01526v2), model and main result. Used as a finite unicast example without inferring a normalized gap from finite-block exclusion. Also checked [arXiv:2407.12215v1](https://arxiv.org/pdf/2407.12215v1), §I and its characteristic assertions. |

### Paper-to-Lean table

Here `S` abbreviates `InfoTheory.Solutions` and `M` abbreviates `S.LinearNetworkCodingGapSupport`.

| Stated result | Lean declaration | Verdict | Exact content |
|---|---|---|---|
| Theorem 1, index gap | `S.IndexCodingLinearNonlinearGap.proof` | MATCH | Real positive slack, every minimum order, and the same two infima. |
| Theorem 2, network gap | `S.LinearNetworkCodingGap.proof` | MATCH | Real positive slack, every minimum order, positive unrestricted capacity and the cross-multiplied inequality. |
| Lemma 1, affine complement kernel | `M.ModularIntersection.complement_weights` | MATCH | Nonnegative \(m,k\), positive \(P\) coprime to a prime field characteristic, degree \(k/P\) in the binomial basis, diagonal one and zero at adjacent distinct pairs. |
| Lemma 2, weighted-broadcast converse | `M.vector_lower_bound_on` | MATCH | Finite sets \(I,B\), any finite field, nonnegative dimensions, the same collision predicate and the same cardinality inequality. The known sets are encoded by the Boolean relation. |

For proof steps, `M.ModularIntersection.selected_weights` handles the selected characteristic, `M.ModularIntersection.fin_factor` gives incidence factors, and `M.ModularIntersection.square_weights` fixes a modulus before quantifying over competing characteristics. `M.square_mixed_features` fixes the common feature budget. The private `mixed_index_bounds` under `S.IndexCodingLinearNonlinearGap` and `M.mixed_capacity_gap` give the finite comparisons. `M.growth` gives the arbitrary order and exponent. The simple network is the construction in `M.Bottleneck.lean`. Symmetry follows directly from its index witness's intersection formula and is not an extra quantifier in Theorem 1. The index upper bound \(\beta_{\rm lin}\le n\) also matches `InfoTheory.Known.Certificates.IndexCodingLinearNonlinearGap.betaLin_le_n`, and the lower bound \(\beta\ge1\) matches `InfoTheory.Known.Certificates.IndexCodingLinearNonlinearGap.one_le_beta`.

### Standalone and verification

- Started from the two standard templates and used the prescribed IEEEtran review format, author attribution, IEEE keywords, and one brief formal-verification remark.
- Both frozen solutions were independently replayed before drafting using only `propext`, `Quot.sound`, and `Classical.choice`. The two cited lemmas are in their proof dependency graph. The paper-specific audit module `InfoTheory.PaperProofs.LinearNonlinearCodingGaps` imports the existing verified proofs and guards all four named declarations against other axioms. It passed `lake build` and `lake env leanchecker`. Explicit `#print axioms` returned only the three standard axioms for each declaration.
- Catalog and all 169 frozen statement locks passed. The submission leaves frozen statements, existing manuscripts, and external pull requests untouched.
- Tectonic compiled the final eight-page PDF with no errors, undefined citations or references, overfull hboxes, or bookmark warnings. I rendered and visually inspected all eight pages using Poppler. All five BibTeX entries are cited.

## Fresh-context referee (2026-12-04)

Fresh-context adversarial referee (Claude Opus 5.5). I read the Lean sources as text and did not run Lean. The coordinator reports that both `verify_proof` solutions pass its replay.

### Verdict

`t-it-ready`. Every numbered result is MATCH and every printed proof is correct. The novelty framing was incomplete, and I repaired it in `main.tex`; see "Novelty" below.

### Paper-to-Lean audit (re-done by unfolding)

| Stated result | Lean declaration | Verdict | Notes |
|---|---|---|---|
| Theorem 1 | `InfoTheory.Solutions.IndexCodingLinearNonlinearGap.proof` | MATCH | `indexCodingBroadcastRate` is an infimum of log2(M)/t over t-bit messages, an M-ary broadcast and side-information-invariant decoders. `fieldLinearIndexCodingRate` is an infimum over `F : Type` with `Field` and `Fintype`, t>0, m>=0 and F-linear encoders with arbitrary decoders. The quantifiers (every real eps>0, every N, N<=n, 0<n) and the inequality n^(1-eps)*beta <= beta_lin are identical to the paper. |
| Theorem 2 | `InfoTheory.Solutions.LinearNetworkCodingGap.proof` | MATCH | `DAGNetwork` is simple, unit-capacity, acyclic by vertex order, with arbitrary sessions. The nonlinear set uses binary t-bit edge words, an M-ary source alphabet and 2^(t*lam)<=M. The linear set is a global F-linear edge map with local causality, which is equivalent to local linear maps (the paper argues this correctly). The conjuncts V0<=V, 0<V, 0<C_nl and V^(1-eps)*C_lin<=C_nl match. `le_csSup` for C_nl is applied with the proved bound `nlSet_bdd`, so neither capacity takes a junk sSup value. |
| Lemma 1 | `...LinearNetworkCodingGapSupport.ModularIntersection.complement_weights` | MATCH | m,k:N; 0<P; P coprime to a prime q; any field of characteristic q (finite or not); weights indexed by `Fin (k/P+1)`; diagonal 1; zero on `Adj P` (distinct and intersection congruent to k mod P). |
| Lemma 2 | `...LinearNetworkCodingGapSupport.vector_lower_bound_on` | MATCH | The collision predicate, the factor conditions on the known set, and \|I\|k <= \|B\|t are identical. |

The construction in `Bottleneck.lean` matches Sec. IV-B: the vertex order is sources, then u, then v, then destinations, and the arcs are s_i->u, u->v, v->d_i and s_j->d_i when i knows j. The paper proves the same finite bounds as `mixed_index_bounds` and `mixed_capacity_gap`. `Growth.lean` uses a different but equivalent exponent bookkeeping, 18R^2 <= V^eps. I re-derived the paper's own chain, (18R^2 <= N^delta, V <= 6N, delta = min(eps,1)), line by line, and it holds.

The two new remarks (Remark 1, Remark 2) are labelled "not formally verified" as Sec. 1.6 requires. Remark 1 gives an alternative proof of Lemma 1, and Remark 2 is prior-art context. Neither states a new result.

### Faithfulness of the frozen statements to the published problems

- **Network.** I checked the BKL FOCS'11 author PDF (cs.cornell.edu/~ablasiak/papers/bkl-focs.pdf), p. 609. The text reads "not known whether this gap can be improved to n^{1-ε}, or even possibly to Θ(n)". Footnote 1 distinguishes scalar-linear coding (where a gap of n^{1-ε} is already known from [LS]) from vector-linear coding. Thm. 1.2 normalizes by the number of messages n. The frozen statement normalizes by the vertex count V. For the paper's witness V = 2n+2 and there are n sessions, so the witness answers the published message-count question. The paper now says this explicitly in the Discussion. The zero-error, exact-recovery fractional model matches DFZ'05 and BKL. The binary-word edge alphabet gives the same supremum as the common-alphabet model of DFZ after packing, and the witness is itself a valid DFZ code with binary alphabet, k=1 and n=3R. The Langberg–Effros question (zero-error versus vanishing-error capacity) is a different question and is not touched. **Catalog metadata nit (non-blocking for the paper).** `problem.posedBy` credits DFZ 2005, but DFZ only established the 11/10 gap, and the n^{1-ε} formulation is BKL 2011. Neither frozen docstring records the published version and equation, as AGENTS.md "Encode the published source" asks.
- **Index.** I checked LS arXiv:0806.1919v1. Thm. 1.1 gives minrk_2 >= n^{1-ε} and ell <= n^ε. Thm. 1.2 gives minrk_F >= sqrt(n) for every F, via H = G + complement(G) and Shannon capacity. Prop. 1.3 covers any prescribed finite set of fields with n^{1-ε}. The concluding remarks do not pose the all-field vector-linear question verbatim. The frozen statement is the index-coding (single-bottleneck) specialization of BKL's vector-linear question. BKL note that "no separation was known between these parameters for index coding". It is a faithful and natural encoding, and it is attributed jointly to LS and BKL. The receiver orientation, the zero-error convention, and the infimum over fields and blocklengths all match BKL Sec. II, eq. (2), and their lambda_F.

### Mathematics (every printed proof re-checked)

- **Lemma 1.** Q = q^d > d. u is invertible mod Q because gcd(P,q)=1, and u >= 1 because Q > 1. For d < Q, binom(s,d) mod q depends only on s mod Q. The identity b+u(k-jP) = d-j (mod Q) holds. The expansion (1+z)^{b+ux} = (1+z)^b sum binom(x,j) A^j holds in Z[z], and truncation at j <= d is valid because z | A. *Added:* adjacent pairs have intersection k-jP with 1 <= j <= d, which the proof had used tacitly.
- **Selected fit.** With P = p^e, binom(x+c, P-1) in characteristic p is the indicator of x = k (mod P). The case P=1 (a complete graph, which occurs for p=3 when a=2) is handled.
- **Lemma 2.** The weighted-broadcast injectivity argument is correct, and so is the cardinality count.
- **Construction.** Since P_p <= a < pP_p, the bounds floor(a^2/P_p) <= 3a-1 and P_p-1 <= 3a hold. The broadcast uses at most R bits over F_2 plus 2R bits over F_3, so beta <= 3R. *Added:* restriction to one component preserves decoding, because the side information never crosses components.
- **Network.** v's outgoing values are functions of the middle word, and s_j's outgoing values are functions of x_j, so the middle word is a linear index code. Both rate sets contain 0 and are bounded by the indegree at a destination.
- **Growth.** binom(m,k) >= (m/k)^k >= a^{a^2}, using m-k+1 >= ak for a >= 2. R <= (3a+1)m^{3a} <= a^{12a+3}. V^{1-δ} <= 6N^{1-δ}. *Added:* the step "multiply by 3N" needed for Theorem 1.

### Novelty

The round-1 ledger above already conceded that the exponent follows from earlier tools, but `main.tex` did not say so. Its introduction implied that the two-component construction was needed for the exponent. I checked Bukh–Cox arXiv:1802.00476v2: Prop. 17(1)–(3) (B_n^{p,q} graphs; the root product for characteristic > p), Lemma 18 and Thm. 19. Combining them with LS prime-power fits and Lemma 2 gives n^{1-O(η)} with a number of components that grows as η→0. I re-derived this route: the selected-degree ratio is 1/(P+1) or below 1/Q, and the complement-degree ratio is 1/(P+1) or below 1/P. It is now Remark 2, labelled not formally verified, and the introduction states plainly that the exponent is reachable this way. A demanding referee would also note that Lemma 1 is a binomial-Vandermonde observation: det = (-P)^{d(d+1)/2}. That is now Remark 1, so the paper does not oversell the "affine substitution".

Searches covered vector-linear versus nonlinear index coding at n^{1-ε} over all fields, follow-ups to the BKL question in 2025–26, and minrank, complement and fractional Haemers separation. Results included BKL arXiv:1108.2489, Blasiak et al. arXiv:1004.1379, SAD arXiv:1402.3898, arXiv:2510.18737 and arXiv:2512.13615. None states an n^{1-ε} all-field vector-linear separation. **Assessment.** The theorem settles the exponent in an explicitly published, frequently cited question (BKL 2011), and as far as we can find it has not appeared in print. The proof is short, self-contained and fully formalized, and the framing is now honest about how close the earlier tools come. That is adequate for acceptance as a short regular paper or correspondence. The technique alone would not carry a long paper.

### Standards and compilation

- The abstract is one paragraph of 183 words, with no displays, `\cite` or `\ref`.
- There is no repository leakage in `main.tex` or `references.bib`.
- The author line, `\thanks` footnote and Acknowledgment follow Sec. 1.4. The formal-verification paragraph lists exactly the four verified results.
- All five DOIs resolve via Crossref to the stated titles, pages, volumes and issues, and all five entries are cited.
- `tectonic -X compile main.tex` reports 0 errors, 0 undefined references or citations, 0 overfull hboxes and no bookmark warnings, on 9 pages. The only messages are the standard newtxtext font-substitution notes.

### Changes made in this pass

1. In the introduction, LS09 is now described accurately: separations against any prescribed *finite set* of fields, not one field. The paper now states that it answers the BKL question, that published tools also reach the exponent (pointing to Remark 2), and what the contribution is.
2. In the proof of Lemma 1, the paper now states explicitly that adjacency forces intersection k-jP with 1 <= j <= d.
3. Remark 1 (not formally verified) is new. It gives the binomial-Vandermonde determinant (-P)^{d(d+1)/2} as an equivalent route to Lemma 1.
4. Sec. IV now states that restriction to one component preserves decoding, and that multiplying (exponent) by 3N gives the step used for Theorem 1.
5. The Discussion now gives the message-count normalization of the network witness (n sessions, 2n+2 vertices) and the new Remark 2 (not formally verified) on the route through LS09 and BC19 fits.
