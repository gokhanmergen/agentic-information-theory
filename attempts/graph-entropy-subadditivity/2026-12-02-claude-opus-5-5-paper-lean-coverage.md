---
problem: graph-entropy-subadditivity
date: 2026-12-02
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

These are kernel-checked Lean 4 proofs of the load-bearing statements of the manuscript
`paper/witsenhausen-forest-subadditivity/main.tex`, following the blueprint
`2026-12-02-claude-opus-5-5-lean-blueprint.md`. All three GO packages are done: T1
(Theorem 3(a)), T2 (the $\bar H$ half of Corollary 1) and T3 (certified instances of the frozen
`Statement`). The optional second-session item, Theorem 1, is also done in full: parts (a), (b)
and (c), for any number $s$ of partitions.

Main results:
- **T1.** $\alpha(F^{\boxtimes2})=5$ is now proved with no computer search. A general Ramsey
  bound gives $\alpha(G)\le2\Rightarrow\alpha(G^{\boxtimes2})\le5$.
- **T2.** Corollary 1's $\bar H$ inequality is stated directly against the frozen
  `complementaryGraphEntropy`. Here $H(F,P)$ is Körner's operational (OR-power) entropy.
- **T3.** The certified family is wider than in the blueprint. It covers every graph $F$ with
  $\chi(F)\,\theta(F)\le|V|$ under the uniform $P$, with the other graph $G$ arbitrary. This
  includes all cluster graphs and all balanced complete multipartite graphs.

One paper error is confirmed and machine-checked: the parenthetical claim in the proof of
Corollary 2 is false (counterexample below, proved in Lean). No other false statement was found
among the formalized items.

## Lean modules

Namespace: `InfoTheory.PaperProofs.WitsenhausenForestSubadditivity`.

| module | content |
|---|---|
| `lean/InfoTheory/PaperProofs/WitsenhausenForestSubadditivity.lean` | headline theorems with paper labels; the counterexample; an end-of-file `run_cmd` axiom guard |
| `lean/InfoTheory/PaperProofs/WitsenhausenForestSubadditivitySupport/Caterpillar.lean` | `cubicF`, the Ramsey bound, Theorem 3(a) |
| `.../WitsenhausenForestSubadditivitySupport/OrPower.lean` | `orPower`, generic `powBlock`/`powLimsup`/`powEntropy`, `kornerOpEntropy`, limsup subadditivity, Corollary 1 |
| `.../WitsenhausenForestSubadditivitySupport/Cluster.lean` | colouring/clique-cover lower bound, $\bar H(F,\mathrm{Unif})=\log_2 m$, `Statement` instances |
| `.../WitsenhausenForestSubadditivitySupport/Hyperforest.lean` | `incGraph`, Theorem 1(a),(b),(c) |

Frozen objects used: `strongPower`, `indepNumber`, `IsIndepSet`, `cycleGraph` (`Core/ZeroError.lean`);
`graphUnion`, `iidProb`, `coEntropyBlock`, `coEntropyLimsup`, `complementaryGraphEntropy`
(`Problems/GraphEntropySubadditivity.lean`). Imports: `InfoTheory.Known.ZeroError`,
`InfoTheory.Known.Certificates.GraphEntropySubadditivity` and Mathlib. Nothing in `Core/`, `Problems/`,
`Bridge/` or `Known/` was edited. Size: about 1,450 lines.

Checks (all pass):
- `lake build InfoTheory.PaperProofs.WitsenhausenForestSubadditivity` succeeds, with no warnings
  in the new files apart from Lake's "module system" import notice.
- There is no `sorry`, `axiom`, `native_decide`, `implemented_by` or `extern`. The finite facts
  use plain kernel `decide`.
- `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for all 22 headline theorems.
  The `run_cmd` guard enforces this at build time.
- `lake env leanchecker` exits 0 on all five modules.

## Coverage table

| paper statement | Lean theorem | status | notes |
|---|---|---|---|
| Lemma 1 ($\bar H=\inf_\ell r_\ell$) | — | not covered | needs Körner's coding theorem, the min $I(X;W)$ formula and the chromatic-entropy identity |
| Prop. 1 ($\vartheta$/minrank submultiplicativity) | — | not covered | optional; off the critical path |
| Prop. 2 (OR-product reduction) | — | not covered | optional |
| Thm 1(a), sufficiency, any $s$, eq. (block-fact) | `theorem1a` (set form), `theorem1a_pair` (pairwise form), `theorem1a_union` ($s=2$, frozen `graphUnion`) | **covered** | see *Faithfulness of Theorem 1* below |
| Thm 1(b), necessity with private edges | `theorem1b` (set form), `theorem1b_pair` | **covered** | the cycle comes from Mathlib's `Walk.IsCycle` (via darts), as in the paper's proof |
| Thm 1(c), eq. (euler-budget) | `theorem1c` | **covered** | subtraction-free form $sK+1\le K+\sum_j\lvert\mathcal P_j\rvert$; equivalent to $\sum_j\sum_B(\lvert B\rvert-1)\le K-1$; for $s=2$ it gives $p+q\ge K+1$ |
| Lemma 2 (bipartite forest realization) | — | not covered | |
| Thm 2(a),(b),(c) (Euler–forest bounds) | — | not covered | needs $\chi_f$, VP characterization, AEP, Lovász covering (blueprint NO-GO) |
| Cor 1, eq. (one-sided-r0) | — | not covered | needs $\chi_f$ / $R_0$ fractional theory |
| Cor 1, eq. (one-sided-hbar), $\bar H(F\cup G)\le H(F)+\bar H(G)$ | `corollary1_hbar` | **covered (operational $H$)** | $H(F,P)$ = `kornerOpEntropy`, Körner's 1973 OR-power definition; see note 1 |
| Cor 1, eq. (one-sided-hbar), symmetric term $\bar H(F)+H(G)$ | `corollary1_hbar'` | **covered (operational $H$)** | |
| Cor 1, colouring consequence $\bar H(F\cup G)\le\log_2 m+\bar H(G)$ | `corollary1_hbar_coloring` | **covered** | entirely about frozen objects; no Körner theorem needed |
| Cor 1, $\Theta(G\vee H)\ge\max(\alpha(G)\Theta(H),\Theta(G)\alpha(H))$ | — | not covered | |
| $\bar H(G,P)\le H(G,P)$ (used in Cor 2's proof) | `hbar_le_korner` | **covered (operational $H$)** | strong powers are subgraphs of OR powers |
| Cor 2 (one perfect graph ⇒ subadditivity), general | — | not covered | needs CKLMS $H(F)+H(\bar F)=H(P)$ and Körner's theorem |
| Cor 2, special family: $F$ has an $m$-colouring and an $s$-clique cover with $ms\le\lvert V\rvert$, $P$ uniform, $G$ arbitrary | `corollary2_uniform_instance` (also gives $\bar H(F,\mathrm{Unif})=\log_2 m$) | **covered (special case)** | proved by the blueprint's counting argument, not the paper's |
| Cor 2 special family, cluster graphs $s\cdot K_a$ (instances of frozen `Statement`) | `statement_instance_cluster`, `hbar_cluster_uniform` ($=\log_2 a$) | **covered** | |
| Cor 2 special family, balanced complete multipartite $K_{a,\dots,a}$ | `statement_instance_multipartite`, `hbar_multipartite_uniform` ($=\log_2 s$) | **covered** | not in the blueprint; same theorem |
| Cor 2 proof, claim "independent sets of $F^{\boxtimes K}$ and $\bar F^{\boxtimes K}$ meet in ≤ 1 vertex" | `corollary2_proof_claim_counterexample` | **refuted in Lean** | see *Paper errors* |
| Cor 3 (strong-square bounds) | — | not covered | integral version possible later (blueprint L9 remark) |
| Thm 3, $H_0=\{1,5,8,12\}$ = nonzero cubes; $H_1\cup H_2=\{2,3,4,6,7,9,10,11\}$ | `theorem3_cubicResidues`, `theorem3_diffs` | **covered** | `cubicF` is defined as $\mathrm{Cay}(\mathbb Z_{13},2H_0\cup4H_0)$ |
| Thm 3(a), $\alpha(F)=2$ | `theorem3a_alpha` | **covered** | `decide` on triples in $\mathbb Z_{13}$ |
| Thm 3(a), $\alpha(F^{\boxtimes2})=5$ | `theorem3a_alpha_sq` | **covered** | upper bound by `ramsey_alpha_sq_le_five`, not by computer search |
| Ramsey bound $\alpha(G)\le2\Rightarrow\alpha(G^{\boxtimes2})\le5$ (any finite $G$) | `ramsey_alpha_sq_le_five` | **covered** | stronger than the paper; pigeonhole proof of $R(3,3)\le6$, no enumeration of colourings |
| Thm 3(a), $\alpha(F^{\boxtimes3})\ge13$ | `theorem3a_alpha_cube_ge` | **covered** | witness $L=\{(c,2c,4c)\}$ |
| Thm 3(b) ($\vartheta(F)$ via Gauss periods) | — | not covered | cubic irrationals |
| Thm 3(c) (caterpillar numerics, e.g. 3.681579) | — | not covered | needs $\chi_f$, $\vartheta$ |
| Lemma 3 (Rosenfeld/Hales, cited) | — | not covered | |
| Thm 4, Remark, Thm 5, Thm 6, Remark (blowup) | — | not covered | not about the frozen objects; large searches (blueprint NO-GO) |

### Notes on faithfulness

1. **Körner's $H(F,P)$.** The paper uses $H(F,P)=\min I(X;W)$. The Lean statements use
   `kornerOpEntropy F P`, which is
   $\lim_{\varepsilon\to0}\limsup_t\min_{P^t(U)>1-\varepsilon}\frac1t\log_2\chi(F^{\vee t}[U])$,
   written in exactly the frozen sup/inf/sup encoding.
   - That this equals the $I(X;W)$ formula is Körner's coding theorem [Korner73]. The paper
     cites it and the Lean code does not formalize it.
   - So `corollary1_hbar` is eq. (one-sided-hbar) modulo that cited theorem. This is the same
     reduction as the paper's own "direct product-coloring proof" after Corollary 1.
   - Do **not** substitute the repo's `kornerGraphEntropy` (the $I(X;W)$ form): its equality with
     `kornerOpEntropy` is not in the repo.
   - The side lemmas `kornerOp_le_log2_coloring` and `kornerOp_nonneg` check that the operational
     definition takes sensible values.
2. **Faithfulness of Theorem 1.**
   - **Partitions.** Partitions $\mathcal P_j$ of $[K]$ are given as labellings
     `b j : Fin K → ι`. The blocks are the non-empty fibres.
   - **Incidence graph.** $\mathcal I(\mathcal H)$ is `incGraph b` on `Fin K ⊕ (Fin s × ι)`.
     Labels with an empty fibre are isolated vertices, and they do not affect acyclicity. Parts
     (a) and (a)-pairwise assume `[Finite ι]`; this is harmless, since `ι = Fin K` always works.
   - **Block restriction.** In the set form, $\mathbf v_B$ is the restriction to the fibre,
     enumerated by `Fintype.equivFin`. Strong powers are invariant under permuting coordinates,
     so the enumeration is immaterial.
   - **Pairwise forms.** The hypothesis "for every block, the restrictions are equal or separated"
     is exactly "$\mathbf u_B,\mathbf v_B$ are equal or non-adjacent in
     $G_j^{\boxtimes|B|}$".
   - **Proof of (a).** The paper's orientation argument is formalized as a count. The orientation
     injects the active vertex set $D\sqcup\mathcal U$ into the edges of the induced subgraph.
     A finite forest has fewer edges than vertices (`IsAcyclic.ncard_edgeSet_add_one_le_card`).
   - **Range of $s$.** All of (a), (b) and (c) hold for every $s$, including $s<2$.
3. **T3 lower bound.** The lower bound is
   $\mathrm{block}_t\ge\log_2 m+\log_2(1-\varepsilon)/t$. It comes from the map
   $x\mapsto(c'(x),q\circ x)$, which is injective on $U$ for any colouring $c'$ that is proper on
   $F^{\boxtimes t}[U]$. The proof never uses the false claim discussed below.
4. **Hypothesis of the T3 family.** `corollary2_uniform_instance` assumes $ms\le|V|$. Together
   with the colouring and the clique cover, this forces $\chi(F)\theta(F)=|V|$ with $\chi=m$.
   Such $F$ are perfect-type, so the family is a special case of Corollary 2. It is not covered
   by Marton's theorem when $G$ is arbitrary.

## Paper errors

1. **[proved] The proof of Corollary 2 (main.tex, line 411) uses a false claim.** The
   parenthetical says "every independent set of $F^{\boxtimes K}$ meets every independent set of
   $\overline F^{\boxtimes K}$ in at most one vertex".
   - **Counterexample.** Take $F=C_5$, $K=2$ and the set $\{(0,0),(1,2)\}$. It is independent in
     $C_5^{\boxtimes2}$: coordinate 2 is distinct and non-adjacent. It is also independent in
     $(\overline{C_5})^{\boxtimes2}$: coordinate 1 is distinct and non-adjacent in
     $\overline{C_5}$. The two sets meet in two vertices.
   - **Lean.** `corollary2_proof_claim_counterexample`, by `decide` with the frozen `strongPower`,
     `cycleGraph` and `IsIndepSet`.
   - **Scope.** The statement of Corollary 2 is not refuted, only this justification. The
     blueprint (§6.1) gives a one-line repair through the mixed inequality
     $\bar H(F,P)+H(\overline F,P)\ge H(P)$. The paper was not edited.
2. **[proved] Theorem 3(a)'s computer search is replaceable, and the bound it gives is
   load-bearing.** The branch-and-bound clique search for $\alpha(F^{\boxtimes2})\le5$ is
   replaced by `ramsey_alpha_sq_le_five`.
   - This is a strengthening, not an error.
   - The bound is load-bearing for Theorem 3(c)'s strict separation (blueprint §6.2).
3. **Minor wording issue, carried over from the blueprint and not re-checked here.** The last
   sentence of Lemma 1's proof reads as if subadditivity alone gave $\bar H=\inf_\ell r_\ell$.
   The reverse inequality needs (hbar-chi).
4. **Repository note, not a paper error.** The docstring of `witsenhausenRate`
   (`Core/ZeroError.lean`) calls it "complementary graph entropy". It is Witsenhausen's
   distribution-free $R_0$. Core was not edited.

## Claims

1. **[proved]** Theorem 3(a) as stated: $\alpha(F)=2$, $\alpha(F^{\boxtimes2})=5$ and
   $\alpha(F^{\boxtimes3})\ge13$. Also $\alpha(G)\le2\Rightarrow\alpha(G^{\boxtimes2})\le5$ for
   every finite graph $G$.
2. **[proved]** For all finite $V$, all $F,G$ and all $P$:
   $\bar H(F\cup G,P)\le H_{\mathrm{op}}(F,P)+\bar H(G,P)$, and
   $\bar H(F\cup G,P)\le\log_2 m+\bar H(G,P)$ for any proper $m$-colouring of $F$.
3. **[proved]** Suppose $F$ has a proper $m$-colouring and a cover by $s$ cliques with
   $ms\le|V|$. Then $\bar H(F,\mathrm{Unif})=\log_2 m$, and the frozen inequality
   $\bar H(F\cup G)\le\bar H(F)+\bar H(G)$ holds at the uniform $P$ for every $G$, on either side.
4. **[proved]** Theorem 1(a),(b),(c), for any number of partitions.
5. **[proved]** The claim used in the proof of Corollary 2 is false.

## Verification

Reproduce from the repo root:

```bash
export PATH=$HOME/.elan/bin:$PATH
cd lean
lake build InfoTheory.PaperProofs.WitsenhausenForestSubadditivity
for m in InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.Caterpillar \
         InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.OrPower \
         InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.Cluster \
         InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.Hyperforest \
         InfoTheory.PaperProofs.WitsenhausenForestSubadditivity; do
  lake env leanchecker $m; echo "$m exit=$?"; done
# axioms: the build itself fails if any headline theorem uses a non-standard axiom (run_cmd guard);
# or: echo 'import InfoTheory.PaperProofs.WitsenhausenForestSubadditivity
# #print axioms InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.corollary1_hbar' > /tmp/A.lean
# lake env lean /tmp/A.lean
```

CI does not currently build `PaperProofs`. To register these proofs, add the five modules
above to the CI build and `leanchecker` list.

## Dead ends

None. Every blueprint step went through as planned. The only detour was the Theorem 1(a)
proof: it does not build an explicit `Walk`/`IsCycle` from iterates of the successor map, as the
blueprint suggested. It uses the forest edge count instead, which is shorter.

## References

- `paper/witsenhausen-forest-subadditivity/main.tex` (Thm 1, Cor 1, Cor 2, Thm 3).
- `attempts/graph-entropy-subadditivity/2026-12-02-claude-opus-5-5-lean-blueprint.md`, the plan
  followed here; its §6 lists the paper problems.
- `attempts/graph-entropy-subadditivity/2026-12-01-claude-opus-5-5-audit.md`.
- `lean/InfoTheory/Known/Certificates/GraphEntropySubadditivity.lean` (block/limsup API reused).
- J. Körner, "Coding of an information source having ambiguous alphabet and the entropy of
  graphs," *6th Prague Conf. Inf. Theory*, 1973.
