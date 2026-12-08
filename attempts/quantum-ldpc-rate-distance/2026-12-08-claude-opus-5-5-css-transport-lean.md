---
problem: quantum-ldpc-rate-distance
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

The CSS GV statement already has a reviewed mathematical proof
(`2026-12-02-codex-solve-first.md`, `2026-12-03-codex-attack-qldpc.md`,
`2026-12-06-claude-opus-5-5-review-css-gv-proof.md`). What is missing is a Lean proof. This
attempt formalizes the last stage of that construction, the random CSS-preserving change of
basis. The formalization is stated directly against the frozen predicate
`ExistsQLDPCCSSCode`, so a later formal proof can use it as is.

- A sparse change of basis $(H_X,H_Z)\mapsto(H_XP,\,H_ZQ)$ with $PQ^{\mathsf T}=I$
  preserves commutation and $k$.
- It multiplies the LDPC weight by at most $m$, where $m$ bounds the row and column
  weights of $P$ and $Q$.
- The new logical operators are exactly the images of the old ones.
- A finite union bound over any ensemble of such maps produces a frozen-predicate witness.

Everything is kernel-checked in `InfoTheory.PaperProofs.QuantumLdpcCssTransport`. The
problem itself stays formally open: the high-rate base family, the AEL concatenation and
the expander/cut step are still unformalized.

## Approach

**Resolution attempt.** I re-read the full proof chain and checked it against the frozen
`Statement`.

- The quantifier order is $w$ before $N$.
- Distance is the minimum of the two pure distances.
- The predicate only needs $k\le n-\operatorname{rank}H_X-\operatorname{rank}H_Z$.

I found nothing to correct. A complete Lean proof is far beyond one session. Its first
missing dependency is a high-rate binary CSS LDPC family with linear distance
(Leverrier–Zémor Thm. 10, or Panteleev–Kalachev). Nothing equivalent exists in Mathlib,
`InfoTheory.Known` or `InfoTheory.Bridge`.

**Fallback.** I took the most self-contained step of the pipeline that has not been
formalized: the final block randomization. Both proofs end with it. Codex-solve-first uses
independent $A_i\in GL_m(\mathbb F_2)$ with $A_i^{-\mathsf T}$ in the other sector.
Codex-attack uses scalars in $\mathbb F_{2^m}^\times$ with reciprocals. This step has to
produce every clause of `ExistsQLDPCCSSCode` at once, and it is where the probabilistic
argument meets the frozen matrices. The existing Lean lemmas (`Shortening.lean`,
`ScalarOrbit.lean`) are abstract counting statements that never mention the frozen
predicate.

## Claims

All claims are about binary matrices over `ZMod 2`. The frozen definitions `binWeight` and
`rowSpace` are used throughout.

1. **[proved]** *(Weight of products.)*
   - If every row of $B$ has weight $\le m$, then row $i$ of $AB$ has weight
     $\le \mathrm{wt}(A_{i,\cdot})\cdot m$.
   - If every column of $A$ has weight $\le w$, then column $u$ of $AB$ has weight
     $\le \mathrm{wt}(B_{\cdot,u})\cdot w$.
   - If a square $P$ is nonzero only inside blocks of size $\le m$ (i.e. $P_{tu}\ne0\Rightarrow
     \mathrm{blk}(t)=\mathrm{blk}(u)$ and every fibre of $\mathrm{blk}$ has size $\le m$), then
     all its rows and columns have weight $\le m$.

   Lean: `binWeight_row_mul_le`, `binWeight_col_mul_le`, `binWeight_row_le_of_blocks`,
   `binWeight_col_le_of_blocks`.
2. **[proved]** *(Rank and logical transport.)* Suppose $PQ^{\mathsf T}=I$. Then:
   - $\operatorname{row}(HP)=\{r P : r\in\operatorname{row}H\}$, and
     $\dim\operatorname{row}(HP)=\dim\operatorname{row}H$.
   - $v$ is a new $Z$-logical, i.e. $(H_XP)v=0$ and $v\notin\operatorname{row}(H_ZQ)$, iff
     $Pv$ is an old $Z$-logical. Equivalently, the new $Z$-logicals are exactly
     $\{uQ\}$ for old $Z$-logicals $u$.
   - Symmetrically, $v$ is a new $X$-logical iff $Qv$ is an old $X$-logical. The new
     $X$-logicals are $\{uP\}$.

   Lean: `rowSpace_mul`, `finrank_rowSpace_mul`, `zLogical_transport_iff`,
   `xLogical_transport_iff`.
3. **[proved]** *(CSS transport, `css_transport`.)* Assume:
   - $(H_X,H_Z)$ satisfies every clause of `ExistsQLDPCCSSCode n k · w` except distance;
   - $PQ^{\mathsf T}=I$, and all rows and columns of $P$ and $Q$ have weight $\le m$;
   - every old $Z$-logical $u$ has $\mathrm{wt}(uQ)\ge d'$, and every old $X$-logical $u$
     has $\mathrm{wt}(uP)\ge d'$.

   Then `ExistsQLDPCCSSCode n k d' (w*m)` holds, witnessed by $(H_XP, H_ZQ)$.
4. **[proved]** *(Union-bound endgame, `exists_good_transport`.)* Let $(P_c,Q_c)_{c\in\iota}$
   be any finite ensemble satisfying the hypotheses of Claim 3. Suppose
   $$\sum_{u\ \text{old }Z\text{-logical}}\#\{c:\mathrm{wt}(uQ_c)<d'\}+\sum_{u\ \text{old }X\text{-logical}}\#\{c:\mathrm{wt}(uP_c)<d'\}<|\iota| .$$
   Then `ExistsQLDPCCSSCode n k d' (w*m)` holds.
5. **[proved]** *(Monotonicity, `ExistsQLDPCCSSCode.mono`.)* The predicate is antitone in
   $k$ and $d$ and monotone in $w$.
6. **[sketch]** *(How this fits the reviewed proof.)*
   - Write the right-block randomization of codex-solve-first as $P=\mathrm{diag}(A_i)^{\mathsf
     T}$ and $Q=\mathrm{diag}(A_i^{-1})$. Then $PQ^{\mathsf T}=I$, and Claim 1 gives $m$ as
     the weight factor, the same $m$ as in the reviewed weight bound.
   - The codex-attack scalar ensemble is the special case where $A_i$ is the matrix of
     multiplication by $a_i\in\mathbb F_{2^m}^\times$ in a binary basis. The other sector uses
     the trace-dual basis, which yields $A_i^{-\mathsf T}$.
   - A coordinate permutation (the regrouping step) is the case $m=1$.
   - Feeding the reviewed probability estimate (1) of codex-solve-first into Claim 4 gives
     the distance conclusion. The remaining formal work is to bound the left-hand count by
     the orbit-uniformity and exact-support counts.

## Details

**Claim 1.** If $(AB)_{iu}=\sum_t A_{it}B_{tu}\ne0$, some $t$ has $A_{it}\ne0\ne B_{tu}$. So the
support of row $i$ of $AB$ lies in $\bigcup_{t\in\operatorname{supp}A_{i,\cdot}}\operatorname{supp}B_{t,\cdot}$.
Bound the size of the union by the sum of the sizes. The column case is the same, with the
roles of $A$ and $B$ swapped. For block matrices, $\operatorname{supp}P_{t,\cdot}$ lies in
the fibre of $\mathrm{blk}(t)$.

**Claim 2.** Row $i$ of $HP$ is $H_{i,\cdot}P$. Taking spans gives
$\operatorname{row}(HP)=\operatorname{row}(H)P$ (`Submodule.map_span`). The map $x\mapsto xP$
is injective because $xPQ^{\mathsf T}=x$. Hence it restricts to a linear equivalence onto
the image, and the dimensions agree.

For the logicals, $PQ^{\mathsf T}=I$ gives $Q^{\mathsf T}P=I$ and $P^{\mathsf T}Q=I$ (square
matrices over a field). Then:
- $(H_XP)v=H_X(Pv)$, and $v=(Pv)Q$;
- $v=rQ$ with $r\in\operatorname{row}H_Z$ forces $Pv=P Q^{\mathsf T}r=r$.

The $X$ sector is symmetric.

**Claims 3–5.**
- Commutation: $(H_XP)(H_ZQ)^{\mathsf T}=H_X(PQ^{\mathsf T})H_Z^{\mathsf T}=0$.
- Weights: use Claim 1.
- $k$: use Claim 2.
- Distance: Claim 2 identifies each new logical $v$ with the old logical $Pv$ (or $Qv$),
  and $(Pv)Q=v$.
- Claim 4: the bad members form the union, over old logicals, of the sets
  $\{c:\mathrm{wt}(uQ_c)<d'\}$ (and their $X$ analogues). Its size is below $|\iota|$, so
  some $c$ lies outside it. Apply Claim 3 to that $c$.

## Verification

- Lean module `lean/InfoTheory/PaperProofs/QuantumLdpcCssTransport.lean`, namespace
  `InfoTheory.PaperProofs.QuantumLdpcCssTransport`, 16 theorems, imports the frozen
  `InfoTheory.Problems.QuantumLdpcRateDistance`.
- `lake build InfoTheory.PaperProofs.QuantumLdpcCssTransport` succeeded. The built-in
  `run_cmd` guard reports "axiom guard passed for 16 public theorems", meaning only
  `propext`, `Classical.choice` and `Quot.sound` are used.
- `lake env leanchecker InfoTheory.PaperProofs.QuantumLdpcCssTransport` exited 0.
- No `sorry`, no `native_decide`, and the frozen statement file was not modified.
- What this does **not** establish: it is not a proof of `Statement`. Claim 6 is a sketch
  of how the pieces connect and has not been formalized.

**Novelty check.** These are routine linear-algebra and union-bound facts. The novelty
lies only in the formal interface to the frozen predicate. I grepped
`lean/InfoTheory/{Known,Bridge,Solutions,PaperProofs}` for CSS transport and weight-of-product
lemmas and found none. The existing `Shortening.lean` and `ScalarOrbit.lean` are abstract
counts.

A web search on 2026-12-08 ("CSS quantum LDPC codes Gilbert-Varshamov bound bounded check
weight 2026 arXiv") found nothing newer than what the problem file records. It returned
Kasai arXiv:2603.24588 and arXiv:2604.15307, Matsumoto arXiv:1705.04087, and the partially
concatenated CSS GV paper arXiv:2107.05174 (dense codes). None of these gives a
bounded-row-and-column-weight binary CSS GV theorem.

## Dead ends

- **Formalizing the full Statement now.** The obstruction is the base family. AEL needs
  binary CSS LDPC codes with rate $\ge1-\xi$ for every $\xi>0$ and fixed linear distance.
  Rate multiplies (rate $=(k_0/\Delta)R_b$), so a single good family of fixed rate does
  not suffice.
  - No such family is formalized anywhere I could find.
  - QECert's Tanner-family theorem (noted in `2026-12-03-codex-attack-qldpc.md`) is
    conditional on Cayley-graph spectral hypotheses and pins a different Lean version.
  - I see no elementary route that boosts a fixed-rate good qLDPC family to rate $\to1$
    with $O(1)$ weight. Tensoring and hypergraph products lose linear distance; direct
    sums keep the rate.
- **Stating transport for block-diagonal maps via `Fin (n*m) ≃ Fin n × Fin m`.** I
  abandoned this for the index-free form of Claims 1 and 3. Reindexing products in Lean is
  costly, and the block hypothesis is only used through row/column weight. The block form
  is recovered by `binWeight_*_le_of_blocks` with any `blk : Fin N → Fin n`.

## References

- Prior attempts: `2026-11-28-claude-opus-5-5-preprint-verification.md`,
  `2026-12-02-codex-open-codes.md`, `2026-12-02-codex-solve-first.md`,
  `2026-12-03-codex-attack-qldpc.md`, `2026-12-06-claude-opus-5-5-review-css-gv-proof.md`.
- Lean: `lean/InfoTheory/Solutions/QuantumLdpcRateDistanceSupport/{Shortening,ScalarOrbit}.lean`.
- A. Leverrier, G. Zémor, arXiv:2206.07571 (Thm. 10).
- K. Kasai, [arXiv:2603.24588](https://arxiv.org/abs/2603.24588); K. Kasai,
  [arXiv:2604.15307](https://arxiv.org/html/2604.15307).
- R. Matsumoto, [arXiv:1705.04087](https://arxiv.org/pdf/1705.04087).
- [arXiv:2107.05174](https://arxiv.org/pdf/2107.05174) (partially concatenated CSS codes, dense).
