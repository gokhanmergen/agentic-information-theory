---
problem: pir-coded-collusion-capacity
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

The converse $C(4,2,2,2)\le 8/13$ is now kernel-checked in the frozen model. It holds for every finite field, every $[4,2]$ MDS generator matrix and arbitrary nonlinear answer maps. With the existing `capacity_ge_8_13` this gives `capacity_eq_8_13 : mdsTPirCapacity 4 2 2 2 = 8 / 13`, fully formal. For the $\mathbb F_q$-linear $3/5$ cap, the linear-algebra core is now kernel-checked: inequalities (T) and (R), their summed forms, and the final averaged combination. The reduction from a linear scheme of the frozen model to these subspace statistics is not formalized.

## Approach

The proof formalizes the two-file Shannon bound $KN/(KN+K^2+T-1)$ (Claim 4 of [2026-11-30-gemini-4-neon](2026-11-30-gemini-4-neon-shannon-converse-and-schemes.md)) at $(4,2,2,2)$. It equals Sun–Jafar's Theorem 4 value $8/13$ there. That proof symmetrizes over servers and file labels. The frozen model has no such symmetry, so I wrote an unsymmetrized version with per-seed entropies:
- the database $W$ is uniform and the seed $u$ is fixed, so every answer is a deterministic function of $W$;
- privacy is used only as "the seed-sum of a function of at most two queries does not depend on the demand".

This is the device that `Solutions/PirCodedCollusionCapacity.lean` uses. Its entropy toolkit is `private`, so I re-proved a smaller toolkit in a new support module, phrased through functional determination.

## Claims

1. **[proved, Lean]** `InfoTheory.PaperProofs.MdsPir4222Converse.rate_le_8_13`: for every finite field `F` and every `R`, `HasMDSTPIRRate F 4 2 2 2 R → R ≤ 8 / 13`.
2. **[proved, Lean]** `capacity_le_8_13 : mdsTPirCapacity 4 2 2 2 ≤ 8 / 13`, and with `MdsPirSubfieldRate.capacity_ge_8_13`, `capacity_eq_8_13 : mdsTPirCapacity 4 2 2 2 = 8 / 13`.
3. **[proved, Lean]** The per-seed inequalities below (`indep_bound`, `demand0_bound`, `demand1_bound`, `xsum_bound`) and the privacy-transfer lemma `sum_query_eq` are stated for an arbitrary scheme and are reusable.
4. **[proved, Lean]** *Linear-algebra core of the $3/5$ cap*, in `InfoTheory.PaperProofs.MdsPirLinearCapLemmas`. Setting: $Y:\mathrm{Fin}\,4\to$ subspaces of $F^L$, columns $g_n\in F^2$, and $J(Y)=\mathrm{range}\big((y_n)\mapsto\sum_n y_n\otimes g_n\big)$ in $F^L\otimes F^2=(\mathrm{Fin}\,L\to\mathrm{Fin}\,2\to F)$. Write $A=\sum_n\dim Y_n$ and $P_{\rm ord}=\sum_{n,m}\dim(Y_n\cap Y_m)=A+2P$.
   - `relation_bound` (R): $\dim J+\sum_m\dim(Y_n\cap Y_m)\le A+2\dim Y_n$ for every $n$. This holds for **every** $g$; no independence is needed. Proof: restrict the sum map to $\prod_m(Y_n\cap Y_m)$. Its image lies in $Y_n\otimes F^2$, of dimension $2\dim Y_n$, and its kernel injects into $\mathrm{Rel}(Y)$. This simplifies the basis-$(g_n,h)$ argument of the earlier attempt.
   - `triple_bound` (T): for distinct $i,j,k$ and pairwise independent columns, $\dim J+\dim(Y_i\cap Y_j\cap Y_k)\ge\dim Y_i+\dim Y_j+\dim Y_k$. Relations with the fourth component zero embed into $Y_i\cap Y_j\cap Y_k$ via $y\mapsto y_k$; the $2\times2$ determinants supply the scalar relations.
   - `R_summed`: $4\dim J+P_{\rm ord}\le 6A$. `T_summed`: $12\dim J+P_{\rm ord}\ge 10A$.
   - `combine`: take a finite family of seeds $s$. Suppose $\dim J(X_u)=2L$ for all $u$, and the seed-sums of $A$ and $P_{\rm ord}$ agree for $U$ and $X$. Then $3\sum_u\dim J(U_u)\ge 4L\,|s|$. This is step (4) of the paper proof, i.e. $\mathbb E\dim J(U)\ge 4L/3$.
   - `mds_det_ne_zero`: the columns of a catalog `IsMDSGenerator F 4 2 G` are pairwise independent.

## Details

**Notation.** Fix a query vector, i.e. a seed $u$ and a demand. Then:
- $\lambda=L\log_2|F|$ is the entropy of one share.
- $W_0$ is file 0 and $S_b=W_1g_b$ is server $b$'s share of file 1.
- $A_j$ is server $j$'s answer.
- $X_j=H(A_j\mid W_0)$ and $Z_{bkt}=H(A_t\mid A_k,S_b,W_0)$.

$X_j$ depends only on server $j$'s query, and $Z_{bkt}$ only on the queries of $k$ and $t$.

**Per-seed inequalities.**
- *MDS independence* (`indep_bound`, $b\ne k$): $H(A_k\mid S_b,W_0)\ge X_k$. Submodularity gives $I(A_k;S_b\mid W_0)\le I(S_k;S_b\mid W_0)$. The right side is $\le 0$ because $(W_0,S_b,S_k)$ determines $W$ (MDS), $H(W)=4\lambda$, $H(S_\cdot)\le\lambda$ and $H(W_0)\le 2\lambda$.
- *Demand 0* (`demand0_bound`, $b\ne k$, any $t$): $H(A)\ge 2\lambda+X_b+X_k+Z_{bkt}$. The ingredients:
  - $W_0$ is a function of $A$, and $H(W_0)\ge 2\lambda$;
  - the chain rule on $(A_b,A_k,A_t)$;
  - $A_b$ is a function of $(S_b,W_0)$, so conditioning on $(A_b,W_0)$ can be replaced by $(S_b,W_0)$;
  - MDS independence.
- *Demand 1* (`demand1_bound`, $\{b,k,t,s\}=\{0,1,2,3\}$): $\lambda\le X_k+Z_{bkt}+Z_{bks}$. Indeed $(A_s,A_t,A_k,S_b,W_0)$ determines $W$, because $A_b$ is a function of $(S_b,W_0)$ and the answers decode $W_1$. Also $H(S_b,W_0)\le 3\lambda$. Then apply the chain rule and two submodularity steps.
- *Demand 1* (`xsum_bound`): $2\lambda\le\sum_jX_j$. This is conditional subadditivity, since $(A,W_0)$ determines $W$.

**Averaging.** Let $n$ be the number of seeds and $D=\sum_j\log_2D_j\ge H(A)$.
- `sum_query_eq` turns 2-privacy into $\sum_uX_j(\text{demand }1)=\sum_uX_j(\text{demand }0)$, and likewise for $Z_{bkt}$. The proof sorts seeds by a canonical representative of the query restricted to the observed set.
- For each cyclic rotation $(b,k,t,s)$, two demand-0 bounds plus one demand-1 bound give
  $$2n(D-2\lambda)\ \ge\ 2X_b+X_k+n\lambda .$$
- Summing the four rotations and using $\sum_jX_j\ge 2n\lambda$:
  $$8n(D-2\lambda)\ \ge\ 3\sum_jX_j+4n\lambda\ \ge\ 10n\lambda .$$
  So $D\ge 13\lambda/4$, and the rate $2\lambda/D$ is at most $8/13$.

Only four rotations are needed, not all twelve ordered pairs.

**Scope.** The theorem is about the frozen predicate:
- zero error, fixed answer alphabets, a finite uniform seed and non-adaptive queries;
- any linear $[4,2]$ MDS storage over any finite field;
- arbitrary answer maps.

Within this model the result is unconditional. The literature's $\varepsilon$-error and expected-download variants are not covered; see the audit [2026-12-01-claude-audit.md](2026-12-01-claude-audit.md).

## Verification

- Build: `lake build InfoTheory.PaperProofs.MdsPir4222Converse` and `lake build InfoTheory.PaperProofs.MdsPirLinearCapLemmas` succeed. `lake env leanchecker InfoTheory.PaperProofs.MdsPirLinearCapLemmas` exits 0, and its `run_cmd` guard covers 6 results. The main module takes about 80–120 s and the support module about 12 s.
- Kernel replay: `lake env leanchecker` exits 0 on both `InfoTheory.PaperProofs.MdsPir4222Converse` and `InfoTheory.PaperProofs.MdsPir4222ConverseSupport.Entropy`.
- Trailing `run_cmd` guards in both modules: only `propext`, `Classical.choice` and `Quot.sound`. No `sorry` and no `native_decide`.
- `Problems/`, `Known/`, `Bridge/`, `Solutions/` and the existing PaperProofs modules are untouched.
- Not independently refereed. The statement is checked against the frozen `HasMDSTPIRRate` and `mdsTPirCapacity` by the kernel, so the only trust question is whether the frozen model is the intended one (see the audit).

## Dead ends

1. *Re-using `Solutions/PirCodedCollusionCapacity.lean`.* Its toolkit (`Hcond_*`) is `private`, and the rules forbid editing it. I re-proved a smaller toolkit instead (`ent_le_of_det`, `ent_eq_of_det`, `ent_submod`, `ent_pair_le`, `ent_id_uniform`) in `MdsPir4222ConverseSupport/Entropy.lean`. Phrasing everything through pointwise functional determination made tuple re-associations one-liners.
2. *Formalizing the $\mathbb F_q$-linear $3/5$ cap end to end (target 2).* Only the subspace part is done (Claim 4). The missing piece is the reduction from the frozen model to subspaces:
   - define the linear subclass as "each answer map's fibres are cosets of a submodule $K_{j,c}$";
   - pass to row spaces $R=K^\perp$ and their projections $U_n,X_n$;
   - prove $\log_qD_n\ge\dim R_n$ and "correctness ⇒ the total row space contains $E\oplus0$" (a dual-space argument);
   - feed privacy through `sum_query_eq` to equate seed-sums of $A$ and $P_{\rm ord}$. These are functions of single and pair queries, so this step is immediate once the subspaces are defined as functions of queries.

   Each ingredient is routine. The duality steps (row space versus kernel, $\log_q D_n\ge\dim R_n$, the total row space) need a few hundred more lines of Submodule/dual plumbing, which did not fit the budget.

## What remains open

- The scheme-to-subspace reduction for the $\mathbb F_q$-linear $3/5$ cap (Claim 4 of [2026-12-06-claude-opus-5-5-lean-assembly-8-13-and-fq-linear-cap.md](2026-12-06-claude-opus-5-5-lean-assembly-8-13-and-fq-linear-cap.md)). With it, the separation "storage-field-linear $<$ general" at $(4,2,2,2)$ would be fully formal.
- $(4,2,2,M)$ for $M\ge3$ and $(2,N,2,2)$ for $N\ge5$, as before.

## References

- Prior attempts:
  - [2026-11-30-gemini-4-neon-shannon-converse-and-schemes.md](2026-11-30-gemini-4-neon-shannon-converse-and-schemes.md), Claim 4: the symmetrized two-file bound that is formalized here;
  - [2026-12-01-claude-audit.md](2026-12-01-claude-audit.md): model scope, and the credit of 8/13 to Sun–Jafar;
  - [2026-12-06-claude-opus-5-5-lean-assembly-8-13-and-fq-linear-cap.md](2026-12-06-claude-opus-5-5-lean-assembly-8-13-and-fq-linear-cap.md): achievability and the open formalization items.
- H. Sun and S. A. Jafar, *IEEE Trans. Inf. Theory* 64(2):1000–1022, 2018 ([arXiv:1701.07807](https://arxiv.org/abs/1701.07807)), Theorem 4. Not re-read here; the value $8/13$ and its attribution are as recorded in the audit.
- Novelty: the bound itself is Sun–Jafar's. What is new here is the unsymmetrized four-rotation form and the kernel-checked proof in the frozen model.
- Lean:
  - `lean/InfoTheory/PaperProofs/MdsPir4222Converse.lean` (new);
  - `lean/InfoTheory/PaperProofs/MdsPir4222ConverseSupport/Entropy.lean` (new);
  - `lean/InfoTheory/PaperProofs/MdsPirLinearCapLemmas.lean` (new);
  - uses `lean/InfoTheory/PaperProofs/MdsPirSubfieldRate.lean` for the lower bound.
