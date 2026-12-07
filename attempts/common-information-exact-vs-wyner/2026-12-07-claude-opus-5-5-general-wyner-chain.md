---
problem: common-information-exact-vs-wyner
date: 2026-12-07
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

I prove, and kernel-verify in Lean 4 for **every** finite source $P$, the Wyner chain inequality
$G_1(P^{\otimes(k+j)})\ge G_1(P^{\otimes k})+j\,C_W(P)$. Its consequences, also verified in Lean:

- $C_W\le G$;
- monotonicity of the excess $G_1(P^{\otimes n})-nC_W(P)$;
- a necessary condition for attainment at blocklength $n$: $G_1-G\le(n-1)(G-C_W)$;
- for sources with $G=C_W$, the criterion that **finite-blocklength attainment holds iff $G_1=C_W$, iff it holds at $n=1$**, with a uniform excess $G_1(P^{\otimes n})-nG\ge G_1-G$ whenever it fails.

On paper I add a combinatorial form of the criterion. For $G=C_W$, attainment holds iff the support of $P$ splits into disjoint product rectangles whose mass vector has entropy $C_W(P)$.

The general case $G>C_W$ remains open. I record why the chain argument does not extend to it.

## Approach

The prior chain proofs either needed Wyner tensorization or were specific to SBES:

- [2026-12-03-codex-attack-exact-common-info.md](2026-12-03-codex-attack-exact-common-info.md), Claim 4, uses $I(W;Z_B)\ge\sum_i I(W;Z_i)$;
- the Note's Lean proof is specific to $\mathrm{SBES}(3/4)$, and its Remark 2 is not formally verified.

Here I peel off the **first** letter instead of the tail:
$$H(W)=H(W\mid Z_1)+I(W;Z_1).$$
Conditioned on $Z_1=z_1$, the label $W$ still synthesizes the tail $P^{\otimes m}$ exactly, so $H(W\mid Z_1)\ge G_1(P^{\otimes m})$. Marginally, $(X_1,Y_1,W)$ is a Wyner-feasible coupling of $P$, so $I(W;Z_1)\ge C_W(P)$. Neither step needs tensorization, superadditivity of mutual information, or "conditioning reduces entropy". The induction then runs over blocklength.

## Claims

Notation: $G_1(Q)=\min_{X-W-Y}H(W)$ over finite $W$ (KLE one-shot), $C_W$ is Wyner's common information, and $G(P)=\inf_{n\ge1}G_1(P^{\otimes n})/n$. All are exactly the Core definitions `exactCommonInfoSingle`, `wynerCommonInfo` and `exactCommonInfo`.

1. **[proved]** (Lean `chain_step`, `chain_general`.) For every finite source $P$ and all $k,j\ge0$, $G_1(P^{\otimes(k+j)})\ge G_1(P^{\otimes k})+j\,C_W(P)$.
2. **[proved]** (Lean `chain_from_one`, `exactCommonInfoSingle_bipartitePower_one`.) For $n\ge1$, $G_1(P^{\otimes n})\ge G_1(P)+(n-1)C_W(P)$, and $G_1(P^{\otimes1})=G_1(P)$.
3. **[proved]** (Lean `excess_monotone`, `wyner_mul_le`, `wyner_le_exactCommonInfo`.) The excess $n\mapsto G_1(P^{\otimes n})-nC_W(P)$ is nondecreasing. Also $nC_W(P)\le G_1(P^{\otimes n})$, and $C_W(P)\le G(P)$.
4. **[proved]** (Lean `attainment_forces_gap_bound`.) If $G(P)=G_1(P^{\otimes n})/n$ for some $n\ge1$, then $G_1(P)-G(P)\le(n-1)\,(G(P)-C_W(P))$. Equivalently, the smallest attaining blocklength $n^*$, if one exists, satisfies
   $$n^*\ \ge\ 1+\frac{G_1(P)-G(P)}{G(P)-C_W(P)}.$$
   If $G=C_W<G_1$, no $n^*$ exists.
5. **[proved]** (Lean `attainment_iff_of_eq_wyner`, `attainment_iff_one_of_eq_wyner`, `uniform_excess_of_eq_wyner`, `not_attained_of_eq_wyner_lt`.) Suppose $G(P)=C_W(P)$.
   - The infimum defining $G(P)$ is attained at some finite $n$ iff $G_1(P)=C_W(P)$, iff it is attained at $n=1$.
   - In every case $G_1(P^{\otimes n})-nG(P)\ge G_1(P)-G(P)$ for all $n\ge1$.
   - So if attainment fails, the total excess is bounded below by a positive constant that does not depend on $n$.
6. **[proved]** (Paper proof, not in Lean.) $G_1(P)=C_W(P)$ iff $\operatorname{supp}P$ is a disjoint union of rectangles $A_j\times B_j\subseteq\operatorname{supp}P$ such that:
   - $P$ restricted to each $A_j\times B_j$ is a product law;
   - $H\big((P(A_j\times B_j))_j\big)=C_W(P)$.

   Combined with Claim 5: for a source with $G=C_W$, finite-blocklength attainment is equivalent to the existence of a Wyner-optimal partition of the support into product rectangles.

## Details

**Claim 1, $k=m$, $j=1$.** Let $Q$ be a finite coupling of $(X^{m+1},Y^{m+1},W)$ with $(X^{m+1},Y^{m+1})\sim P^{\otimes(m+1)}$ and $I(X^{m+1};Y^{m+1}\mid W)=0$. Write $Z_1=(X_1,Y_1)$ and let $T=(X_2^{m+1},Y_2^{m+1})$ be the tail. Lemma 1 of the Note (Lean `factor_of_condMutualInfo_eq_zero`) gives $Q(x,y,w)=f(x,w)g(y,w)$.

- (i) *Head marginal.* $Q(a,b,w)=\big(\sum_{x'}f((a,x'),w)\big)\big(\sum_{y'}g((b,y'),w)\big)$, so $X_1\perp Y_1\mid W$. By the product form of $P^{\otimes(m+1)}$, $(X_1,Y_1)\sim P$. Hence $(X_1,Y_1,W)$ is feasible for $C_W(P)$, and $I(Z_1;W)\ge C_W(P)$. (Lean `headTriple_marginal`, `headTriple_condMutualInfo`, `wyner_le_mutualInfo_headW`.)
- (ii) *Tail given head.* Fix $z_1=(a,b)$ with $P(a,b)>0$. The conditional law of $(T,W)$ is $Q((a,x'),(b,y'),w)/P(a,b)$. It factorizes as $[f((a,x'),w)/P(a,b)]\cdot g((b,y'),w)$. Its $(X',Y')$-marginal is $P(a,b)P^{\otimes m}(x',y')/P(a,b)=P^{\otimes m}(x',y')$. Hence $H(W\mid Z_1=z_1)\ge G_1(P^{\otimes m})$. Averaging gives $H(W\mid Z_1)\ge G_1(P^{\otimes m})$. (Lean `restGiven_marginal`, `restGiven_condMutualInfo`, `condEntropy_wHead_ge`.)
- (iii) $H(W)=H(W\mid Z_1)+I(Z_1;W)$ (Lean `entropy_w_eq`). Take the infimum over $Q$.

Induction on $j$ gives Claim 1.

**Claim 2.** The identity $G_1(P^{\otimes1})=G_1(P)$ needs both directions.

- "$\le$" is the relabelling already in `ExactCommonInformationNonattainment`.
- "$\ge$" follows from the Note's tail-conditioning chain (`chain_entropy_bound`) at $m=0$. There $H(P^{\otimes0})=0$, and the conditional entropy of the empty tail is at most $\log_2 1=0$.

**Claim 3.** Monotonicity is Claim 1 with $j=1$. For $n\ge1$, $nC_W\le G_1(P^{\otimes n})$ follows from Claim 2 and $C_W\le G_1$ (certificate `wynerCommonInfo_le_exactCommonInfoSingle`). Dividing by $n$ and taking the infimum gives $C_W\le G$. This is KLE's inequality. Its certificate docstring listed it as "not certified (needs tensorization)", and it is now certified without tensorization.

**Claim 4.** If $G_1(P^{\otimes n})=nG$, Claim 2 gives $nG\ge G_1(P)+(n-1)C_W$. Rearrange.

**Claim 5.**

- (⇒) If $G=C_W$, Claim 4 gives $G_1(P)\le G=C_W\le G_1(P)$.
- (⇐) If $G_1(P)=C_W(P)=G(P)$, then $G_1(P^{\otimes1})/1=G_1(P)=G$.
- *Uniform excess.* Claim 2 with $C_W=G$ gives $G_1(P^{\otimes n})-nG\ge G_1(P)-G$.

**Claim 6.**

- (⇐) Let $W=j$ on $A_j\times B_j$. Then $W$ is a function of $(X,Y)$, and given $W=j$ the law is $P|_{A_j\times B_j}$, which is a product. Hence $G_1\le H(W)=C_W\le G_1$.
- (⇒) By KLE's cardinality bound (arXiv:1402.0062v1, Prop. 5), $G_1$ is a minimum over $|\mathcal W|\le|\mathcal X||\mathcal Y|$. The feasible set is compact: the marginal constraint and $I(X;Y\mid W)=0$ are closed conditions in the simplex, and $H(W)$ is continuous on it. So some feasible $W$ has $H(W)=G_1=C_W$.
  - Since $C_W\le I(W;XY)\le H(W)=C_W$, we get $H(W\mid X,Y)=0$, so $W=\phi(X,Y)$ almost surely.
  - Every component with $\lambda_w>0$ is $a_w\otimes b_w$ with support $R_w=\operatorname{supp}a_w\times\operatorname{supp}b_w\subseteq\operatorname{supp}P$.
  - The sets $R_w$ are pairwise disjoint: a cell in $R_w\cap R_{w'}$ would give $P(W=w\mid x,y)$ and $P(W=w'\mid x,y)$ both positive. They cover $\operatorname{supp}P$.
  - On $R_w$ only component $w$ contributes, so $P|_{R_w}=\lambda_wa_w\otimes b_w$ is a product, $\lambda_w=P(R_w)$, and $H(W)=H((P(R_w))_w)$.

**Examples and consistency.**

- *$\mathrm{SBES}(e)$, $e\in(\frac12,1)$.* KLE give $G=C_W=h(e)<G_1=\min\{1,h(e)+1-e\}$. Claim 5 recovers non-attainment, with total excess at least $\min\{1-h(e),1-e\}$ for every $n$. This is the Note's Remark 2 constant; Claim 5 is now its Lean-checked general form, and only the KLE values are cited.
- *Generalized erasure sources and four-cycle-free supports.* By the 2026-12-03-codex-scheduled attempt, Claim 2, and Vellambi–Kliewer, $G=C_W$ there, so Claims 5–6 apply. Product rectangles in a four-cycle-free support are stars. Claim 6 therefore says that attainment holds iff some star partition of the support is Wyner-optimal. This agrees with that attempt's side test: the $q$-ary uniform erasure source with erasure probability $\varepsilon$ attains iff $q\varepsilon\le1$, through the input-star partition of entropy $\log_2q$.
- *Uniform off-diagonal $q\times q$.* By the 2026-12-03-codex-attack attempt, Claim 4, $G=C_W$ there. Claim 6 reduces attainment to an exact partition into maximum rectangles. This matches that attempt.

## Verification

Lean module `lean/InfoTheory/PaperProofs/ExactCommonInformationChain.lean`, namespace `InfoTheory.PaperProofs.ExactCommonInformationChain`:

- It imports `PaperProofs.ExactCommonInformationNonattainment` and `Known.Certificates.CommonInformationExactVsWyner`, the latter through a selective `open`, so no names collide.
- It ends in a `run_cmd` guard over 21 declarations that rejects any axiom outside `propext`, `Classical.choice` and `Quot.sound`.
- It contains no `sorry`, `admit`, `native_decide` or `axiom`.

Commands, run from `lean/` with `export PATH="$HOME/.elan/bin:$PATH"`:

```
$ nice -n 10 lake build InfoTheory.PaperProofs.ExactCommonInformationChain
Build completed successfully (6811 jobs).      # no diagnostics in this module
$ nice -n 10 lake env leanchecker InfoTheory.PaperProofs.ExactCommonInformationChain
(exit 0, no output)
$ python3 scripts/verify_proof.py --check-lock     # repo root
STATEMENT LOCK CHECK PASSED: 169 frozen files match SHA-256 hashes.
```

No frozen `Problems/` file, Solutions file, Core, Bridge or Known file was changed.

Claim-to-declaration map:

| Claim | Lean |
|---|---|
| 1 | `chain_step`, `chain_general` |
| 2 | `chain_from_one`, `exactCommonInfoSingle_le_bipartitePower_one`, `exactCommonInfoSingle_bipartitePower_one` |
| 3 | `excess_monotone`, `wyner_mul_le`, `wyner_le_exactCommonInfo` |
| 4 | `attainment_forces_gap_bound` |
| 5 | `attainment_iff_of_eq_wyner`, `attainment_iff_one_of_eq_wyner`, `uniform_excess_of_eq_wyner`, `not_attained_of_eq_wyner_lt` |
| 6 | paper proof only (needs KLE cardinality and compactness, which are not formalized) |

## Dead ends

1. **Replacing $C_W$ by $G$ in the chain, i.e. $G_1(P^{\otimes n})\ge G_1(P)+(n-1)G(P)$.** This would show that finite attainment always reduces to $n=1$ (Claim 5 without the hypothesis $G=C_W$). It fails at the mutual-information step: $I(W;Z_B)$ is bounded below only by $(n-1)C_W$. By Yu's identity, the transport objective of a component splits into $I(W;Z)$ plus a nonnegative transport excess $\sum_w\lambda_w[\mathcal T_{c_P}(a_w,b_w)-\mathbb E_{a_w\otimes b_w}c_P]$. Neither split ($Z_1$ first or tail first) gives the excess term a home in the one-shot bound. In the $Z_1$-first split, $H(W\mid Z_1)\ge G_1(P^{\otimes m})\ge mG$, but then $I(W;Z_1)\ge C_W$ only.
2. **Tightness of Yu's additivity.** If $W$ attains $G_1(P^{\otimes n})=nG$, every component must "touch": there is a coupling $\pi_w$ of $(A_w,B_w)$ with $\lambda_wA_w(x)B_w(y)=P^{\otimes n}(x,y)$ on $\operatorname{supp}\pi_w$. Equality must also hold in Yu's product-coupling step. The one-letter decomposition produced by Yu's construction has labels $(w,y_B)$ and weights $\lambda_wB_w(y_B)$. Its components satisfy $\lambda_wA_w(x_1)B_w(y_1,y_B)=P(z_1)\,P^{\otimes m}(z_B)/A_w(x_B\mid x_1)$ on touching cells. They touch $P$ only if $A_w(x_B\mid x_1)=P^{\otimes m}(z_B)$, which fails in general. So the construction certifies $\Gamma$-optimality but not $H=\Gamma$, and the reduction to $n=1$ does not follow. This is the precise obstruction to classifying attainment when $G>C_W$.
3. Sources with $G>C_W$ that attain at $n=1$ would have to satisfy $G_1(P)=\Gamma(P)$ with touching components. A deterministic product-rectangle partition $W$ always has transport objective exactly $H(W)$. So $\Gamma(P)\le G_1(P)\le\min_{\text{partitions}}H\big((P(R_j))_j\big)$, and attainment at $n=1$ holds whenever that minimum equals $\Gamma(P)$. I did not find, or rule out, a source with $\Gamma(P)$ strictly above $C_W$ that attains in this way. For DSBS, the symmetric two-component decomposition $\tfrac12 a\otimes a+\tfrac12\bar a\otimes\bar a$ ($a=(1-p,p)$, crossover $2p(1-p)$) does not touch. I could not access the Yu–Tan 2020 full text to compare with their DSBS value, so I make no claim about the DSBS.

## Novelty check

- The chain inequality in tensorized form appears informally in the 2026-12-03-codex-attack attempt (Claim 4) and in the Note's Remark 2, labelled not formally verified there. The Lean development that existed covered only $\mathrm{SBES}(3/4)$ (`sbes_chain_lower_bound`). The general Lean proof, the tensorization-free head-peeling route, and the Lean certification of $C_W\le G$ are new here.
- The certificate module explicitly lists $C_W\le G$ as uncertified.
- The rectangle-partition form of Claim 6 is a standard consequence of $H(W\mid XY)=0$. I did not find it stated as an attainment criterion in KLE (arXiv:1402.0062v1, abstract and Sec. I–III as summarized in the Note's REVIEW, Round 5).
- Yu's arXiv:2609.24120v1 (HTML read via a fetch for this attempt) defines no one-shot quantity. It discusses finite-length attainment only for channel synthesis. Its Theorem 2 is $C_{\rm Exact}=\Gamma$, with $\Gamma$ given by its eqs. (7)–(8).
- The Yu–Tan 2020 PDF could not be read this session.
- Searches that found no attainment classification: "exact common information finite blocklength attainment", "common entropy G_1 = Wyner common information rectangle partition".

## Assessment for the Note

Claims 1–5 promote the Note's Remark 2 (eq. (4) and the "attainment iff $G_1=C_W$" reduction) from "not formally verified" to Lean-backed theorems for all finite sources. Claim 6 adds a combinatorial test. This strengthens the Note's generality. It does not by itself reach a Full Paper: the mathematics is elementary, and the $G>C_W$ classification, which is the consequential open part, remains open.

## References

- G. R. Kumar, C. T. Li, A. El Gamal, "Exact common information," Proc. IEEE ISIT 2014; arXiv:1402.0062v1 (Prop. 5 cardinality; Example 1 and App. A, SBES values).
- A. D. Wyner, "The common information of two dependent random variables," IEEE Trans. Inf. Theory 21(2), 1975.
- L. Yu, V. Y. F. Tan, "On exact and ∞-Rényi common informations," IEEE Trans. Inf. Theory 66(6):3366–3406, 2020 (not re-read; cited through Yu 2026 for $C_{\rm Exact}=\lim\Gamma(\pi^{\otimes n})/n$).
- L. Yu, "Exact common information and exact channel synthesis for correlated discrete sources," arXiv:2609.24120v1, eqs. (5)–(8), Theorems 1–2.
- B. N. Vellambi, J. Kliewer, Allerton 2016 (equality $G=C_W$ for classes including generalized erasure sources).
- Prior attempts: [2026-11-26-gemini-4-neon.md](2026-11-26-gemini-4-neon.md), [2026-12-02-codex-open-quantum.md](2026-12-02-codex-open-quantum.md), [2026-12-03-codex-attack-exact-common-info.md](2026-12-03-codex-attack-exact-common-info.md), [2026-12-03-codex-scheduled.md](2026-12-03-codex-scheduled.md); Note `paper/exact-common-information-nonattainment/` (Remark 2).
