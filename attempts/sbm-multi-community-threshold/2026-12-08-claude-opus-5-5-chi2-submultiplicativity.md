---
problem: sbm-multi-community-threshold
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This attempt proves Claim 4 of `2026-12-05-gemini-4-neon-hybrid-kl-chi2-converse.md`, which was
left `[conjectural]`. The claim is that $\chi^2$-information is sub-multiplicative,
$1+\chi^2(X;Y_1,Y_2)\le(1+\chi^2(X;Y_1))(1+\chi^2(X;Y_2))$, for conditionally independent
$S_q$-symmetric observations of a uniform $q$-ary $X$. The proof works for every $q\ge2$ and uses
only a transposition-swap coupling and Chebyshev's sum inequality, applied twice. It needs only
**one** of the two channels to be symmetric.

As that file anticipated, the hybrid information $I_{\rm KL}+c\,I_{\chi^2}$ is then subadditive
over symmetric channels for all
$c\le c_{\rm new}(q)=2\alpha_{\rm KL}(q)/(q-1)$. This is $(q+5)/4$ times the earlier
$c_{\rm an}(q)$: 2 at $q=3$ and 2.5 at $q=5$. Fed into the 12-05 path-suppressed converse, the
exact five-community, assortative certificate moves from $d=2.243$ to $d=2.252$ at
$\lambda=13/20$. The exact threshold for $q\ge5$ remains open, and nothing here bears on a Lean
proof of the frozen $q=4$ `Statement`.

## Approach

The strongest open thread in the attempt log was the 12-05 conjecture: the cruder bound
$K_{\chi^2}\le\frac{q+5}{8}X_2Y_2$ was the bottleneck in the hybrid constant, and the 12-06
numerics showed that $c_{\rm an}$ loses a factor of 3–5. For orbit pairs the conjecture reads
$\mathbb E_\pi[A_\pi/B_\pi]\le\mathbb E_\pi A_\pi/\mathbb E_\pi B_\pi$, where $A_\pi$ and
$B_\pi$ are linear statistics of a uniformly random permutation matrix with coefficients
$c_{ij}^2$ and $c_{ij}$, $c=pr^{\mathsf T}$.

Numerics first showed which structure matters (Dead ends 1–2). The inequality is false for
general nonnegative $c$ and for TP$_2$ kernels $e^{\beta u_iv_j}$, so the rank-one structure has
to be used. The proof splits $\mathbb E[A/B]=\sum_ip_i^2k_i$ with
$k_i=\mathbb E[r_{\pi(i)}^2/B_\pi]$. It shows that $k$ is ordered opposite to $p$, applies
Chebyshev with weights $p$, and then repeats the argument with the roles of $p$ and $r$
exchanged.

## Claims

Notation: $\Delta_q$ is the probability simplex, $\pi\sim{\rm Unif}(S_q)$,
$P_2=\sum_ip_i^2$, $R_2=\sum_jr_j^2$, $B_\pi=\sum_ip_ir_{\pi(i)}$,
$A_\pi=\sum_ip_i^2r_{\pi(i)}^2$, and $A_\pi/B_\pi:=0$ when $B_\pi=0$.

1. **[proved]** *(Orbit inequality.)* For every $q\ge2$ and $p,r\in\Delta_q$,
   $$\mathbb E_\pi\!\left[\frac{A_\pi}{B_\pi}\right]\le P_2R_2 .$$
   Equivalently, in homogeneous form for $x,y\in\mathbb R_{\ge0}^q\setminus\{0\}$:
   $\mathbb E_\pi\big[\sum_ix_i^2y_{\pi(i)}^2/\sum_ix_iy_{\pi(i)}\big]\le\|x\|_2^2\|y\|_2^2/(\|x\|_1\|y\|_1)$.
2. **[proved]** *(One-sided $\chi^2$ sub-multiplicativity.)* Let $X$ be uniform on $[q]$, and
   let $Y_1\perp Y_2\mid X$ with $Y_2$ $S_q$-symmetric. That is, the law of the posterior
   $P_{X|Y_2}$ is invariant under color permutations. $Y_1$ is arbitrary. Then
   $1+\chi^2(X;Y_1,Y_2)\le(1+\chi^2(X;Y_1))(1+\chi^2(X;Y_2))$, where
   $\chi^2(X;Y)=\chi^2(P_{XY}\|P_XP_Y)$. This settles 12-05 Claim 4, which is the case where
   both channels are symmetric.
3. **[proved]** *(Improved hybrid constant.)* In the notation of 12-05 Claim 1(b), take
   $S_q$-symmetric $Y_1,\dots,Y_m$ and $0\le c\le c_{\rm new}(q):=\frac{2\alpha_{\rm KL}(q)}{q-1}$,
   where $\alpha_{\rm KL}(q)=\frac{q\ln q-q+1}{(q-1)^2}$. Then
   $I_{f_c}(X;Y_1,\dots,Y_m)\le\sum_iI_{f_c}(X;Y_i)$. For $c<c_{\rm new}(q)$, the pairwise
   deficit is at least
   $(\frac{\alpha_{\rm KL}(q)}{q-1}-\frac c2)X_2Y_2=4(\frac{\alpha_{\rm KL}(q)}{q-1}-\frac c2)I_{\chi^2}(X;Y_1)I_{\chi^2}(X;Y_2)$.
   Here $c_{\rm new}/c_{\rm an}=(q+5)/4$.
4. **[proved, conditional on 12-05 Claims 2–3(a), exact rational arithmetic]** For $q=5$,
   $\lambda=13/20$, $c=1/8\le c_{\rm new}(5)\approx0.126475$, and $d\in\{2.250,\,2.252\}$, the
   path-suppressed hybrid multiplier satisfies $\mathcal R_{5,c}(d,\lambda)<99999/100000$.
   Hence the Potts model on the Poisson($d$) tree does not reconstruct, and the assortative SBM
   with these $(q,d,\lambda)$ has no weak recovery. The previous certified value was
   $d=2.243$ (12-05), and the pure-KL path-suppressed value was $2.2357$ (12-04). The 12-05
   Claim 2 (Case 1) sufficient discriminant conditions hold at $c_{\rm new}(q)$ for all
   $3\le q\le12$ (checked in floating point; the conditions are explicit). The certifier fails
   at $d=2.253$.
5. **[heuristic]** The sub-multiplicative bound is tight on the face-centre pairs found in 12-05,
   so $K_{\chi^2}\le\frac12X_2Y_2$ is the best constant that can be obtained from $\chi^2$
   alone. The remaining gap to the empirical $c^*(q)$ of 12-06 (2.91, 3.73 and 4.67 times
   $c_{\rm an}$, against 2, 2.25 and 2.5 here) must come from coupling the KL and $\chi^2$
   deficits orbit by orbit instead of bounding them separately.

## Details

### Claim 1

First assume $p,r>0$ coordinatewise, so that $B_\pi>0$. Write $R_i:=r_{\pi(i)}$, which is an
exchangeable random vector, and $S:=B_\pi=\sum_ip_iR_i$.

*Swap principle.* For $i\ne l$, let $\tau=(i\,l)$. Since $\pi\mapsto\pi\circ\tau$ is a bijection of
$S_q$, the pair $(R,R')$ with $R':=R\circ\tau$ is exchangeable. Swapping the two coordinates
changes $S$ to $S'$ with
$$S'-S=p_iR_l+p_lR_i-p_iR_i-p_lR_l=(p_l-p_i)(R_i-R_l).$$

**Lemma B.** Let $k_i:=\mathbb E[R_i^2/S]$. If $p_i\le p_l$ then $k_i\ge k_l$.

*Proof.* By exchangeability of $(R,R')$, $k_l=\mathbb E[R_l'^2/S']=\mathbb E[R_i^2/S']$ and
$k_i=\mathbb E[R_i'^2/S']=\mathbb E[R_l^2/S']$. Hence
$k_i-k_l=\mathbb E[R_i^2(\frac1S-\frac1{S'})]=\mathbb E[R_l^2(\frac1{S'}-\frac1S)]$. Averaging
the two expressions,
$$k_i-k_l=\tfrac12\mathbb E\Big[(R_i^2-R_l^2)\frac{S'-S}{SS'}\Big]=\tfrac12(p_l-p_i)\,\mathbb E\Big[\frac{(R_i+R_l)(R_i-R_l)^2}{SS'}\Big]\ge0.\ \square$$

**Lemma C.** Let $P_j:=p_{\pi^{-1}(j)}$, so that $S=\sum_jr_jP_j$, and let
$g_j:=\mathbb E[P_j/S]$. If $r_j\le r_m$ then $g_j\ge g_m$.

*Proof.* This is the same argument with $\pi\mapsto\tau\circ\pi$, $\tau=(j\,m)$. Here
$S'-S=(r_m-r_j)(P_j-P_m)$, and
$g_j-g_m=\frac12\mathbb E[(P_j-P_m)\frac{S'-S}{SS'}]=\frac12(r_m-r_j)\mathbb E[\frac{(P_j-P_m)^2}{SS'}]\ge0$. $\square$

**Weighted Chebyshev.** Let $w\ge0$ with $\sum w_i=1$, and let $a,b$ be oppositely ordered:
$(a_i-a_l)(b_i-b_l)\le0$ for all $i,l$. Then $\sum w_ia_ib_i\le(\sum w_ia_i)(\sum w_ib_i)$,
because $\sum_{i,l}w_iw_l(a_i-a_l)(b_i-b_l)=2[\sum wab-(\sum wa)(\sum wb)]\le0$.

**Proof of Claim 1.** By Lemma B, $(p_i)$ and $(k_i)$ are oppositely ordered. When $p_i=p_l$
the lemma gives $k_i=k_l$ in both directions. Chebyshev with weights $p$ gives
$$\mathbb E\Big[\frac{A_\pi}{S}\Big]=\sum_ip_i\cdot p_i\cdot k_i\le P_2\sum_ip_ik_i .$$
Re-indexing by $j=\pi(i)$, $\sum_ip_ik_i=\mathbb E[\sum_ip_iR_i^2/S]=\mathbb E[\sum_jr_j^2P_j/S]=\sum_jr_j\cdot r_j\cdot g_j$.
By Lemma C and Chebyshev with weights $r$, this is at most
$R_2\sum_jr_jg_j=R_2\,\mathbb E[S/S]=R_2$.

For the boundary of the simplex, note that $A_\pi=\sum z_i^2\le(\sum z_i)^2=B_\pi^2$ for
$z_i=p_ir_{\pi(i)}\ge0$. So $A_\pi/B_\pi$ (with value $0$ at $B_\pi=0$) is continuous on
$\Delta_q^2$, and the inequality extends from the interior by continuity. The homogeneous form
follows by scaling. $\square$

Remarks. The proof uses closure of the averaging group under transpositions. That matches the
12-05 counterexample for cyclic $\mathbb Z_4$ averaging. It also uses rank-one coefficients
$p_ir_j$, which matches the failure for general and TP$_2$ matrices (Dead ends 1–2).

### Claim 2

Let $\mu_1,\mu_2$ be the laws of the posteriors $P_{X|Y_1},P_{X|Y_2}$. For uniform $X$ and
$Y_1\perp Y_2\mid X$, the density of the true joint law of $(Y_1,Y_2)$ relative to the product of
marginals is $q\langle p,r\rangle$. The joint posterior is $p\odot r/\langle p,r\rangle$. Hence
$$1+\chi^2(X;Y_1,Y_2)=\mathbb E\Big[q\sum_xP(x|Y_1,Y_2)^2\Big]=q^2\iint\frac{\sum_xp_x^2r_x^2}{\langle p,r\rangle}\,d\mu_1(p)\,d\mu_2(r).$$
By invariance of $\mu_2$ alone, the inner integrand can be replaced by its average over
$r\mapsto r\circ\pi$. Claim 1 then bounds the expression by $q^2\int P_2\,d\mu_1\int R_2\,d\mu_2$,
which equals $(1+\chi^2(X;Y_1))(1+\chi^2(X;Y_2))$ because $1+\chi^2(X;Y)=q\,\mathbb E\sum_xP(x|Y)^2$.
(Finite output alphabets suffice for the tree application. The general case is identical with
integrals.) $\square$

### Claim 3

12-05, Step 2 writes $2K^{\rm sym}_{\chi^2}(p,r)=\mathbb E_\pi[\mathbf 1_{V>0}M_\pi/V_\pi]-(1+X_2+Y_2)$,
with $M_\pi/V_\pi=q^2A_\pi/B_\pi$ and $1+X_2=qP_2$, $1+Y_2=qR_2$. By Claim 1,
$2K^{\rm sym}_{\chi^2}\le(1+X_2)(1+Y_2)-(1+X_2+Y_2)=X_2Y_2$. 12-05 Step 1 gives
$K^{\rm sym}_{\rm KL}\le-\frac{\alpha_{\rm KL}(q)}{q-1}X_2Y_2$. That step uses
$\frac{v\ln v-v+1}{(v-1)^2}\ge\alpha_{\rm KL}(q)$ on $[0,q]$ and
$\mathbb E_\pi\Delta_\pi^2=X_2Y_2/(q-1)$; I re-derived both. Therefore
$K_{\rm KL}+cK_{\chi^2}\le(\frac c2-\frac{\alpha_{\rm KL}(q)}{q-1})X_2Y_2$. Integrating over
$\mu_1\otimes\mu_2$ and inducting on $m$ as in 12-05 proves the claim. $\square$

### Claim 4

This is the 12-05 certifier (`certify_hybrid_point`, exact `Fraction` arithmetic, convexity of
$H_q$, rational logarithm enclosures). The only change is that its admissibility check now uses
the certified lower enclosure $c_{\rm new}(5)\ge0.12647467\ge1/8$. The bracket for the
single-child probability $p$ is certified inside the routine. The claim is conditional on the
12-05 Claims 2 and 3(a) for $c$ up to $c_{\rm new}$:

- 1-heavy extremality. Its Case 1 argument requires the three discriminant brackets to be
  negative, and they are at $c_{\rm new}(5)$.
- The path-suppression and tree-to-graph transfer.

I have not independently re-proved those claims. I spot-checked the Case-1 inequality
$(1+cq)\eta_{\rm KL}(M_t)-cqt^2<qt^2/(1+(q-1)t)$ in floating point (grid of 500 values of $t$ and 20001 values of
$x$) for $q\in\{3,4,5,6,10\}$, at both $c=c_{\rm an}$ and $c=c_{\rm new}$. It holds with margin
about $2$–$6\times10^{-4}$, which is not a proof. Since
$R_{q,c}<1$ is strict, the strict deficit at $c=c_{\rm new}$ is not needed.

## Verification

`python3 attempts/sbm-multi-community-threshold/code/chi2_submultiplicativity.py`. The output is
saved in `code/chi2_submultiplicativity.log`, and the run takes under 1 s.

- Part 1, exhaustive over $S_q$ for $q\le6$ with about 3000 random and face-centre pairs:
  - Claim 1 relative excess $\le7\times10^{-16}$.
  - Lemma B and Lemma C monotonicity: zero violations.
  - The one-sided channel form (arbitrary $W_1$, symmetric $W_2$) for $q=3,4,5$: excess
    $\le5\times10^{-16}$.
- Part 2: $c_{\rm new}/c_{\rm an}=(q+5)/4$, and the 12-05 Case-1 conditions for $3\le q\le12$.
- Part 3: exact certificates at $d=2.250$ (60 dyadic intervals) and $d=2.252$ (107 intervals).

The proofs of Claims 1–3 are short and self-contained. They are not formalized in Lean; this
attempt adds no Lean module.

## Dead ends

1. **General nonnegative coefficient matrices.** The inequality
   $\mathbb E_\Pi[\langle\Pi,c^2\rangle/\langle\Pi,c\rangle]\le\langle J,c^2\rangle/\langle J,c\rangle$
   fails for general $c\ge0$, with relative excess 2.8% at $q=3$. It also fails for TP$_2$
   kernels $c_{ij}=e^{\beta u_iv_j}$ (1.5% at $q=3$, 0.09% at $q=5$). Any proof must use rank one.
2. **Harris/FKG on the pair law.** Writing the left side as $\mathbb E_\nu[p_Ir_J]$, with
   $\nu_{ij}=p_ir_jw_{ij}$ and $w_{ij}=\mathbb E[1/B_\pi\mid\pi(i)=j]$, it would suffice for
   $w$ to be coordinatewise decreasing. It is not: $w_{qq}$ is small because forcing
   $\pi(q)=q$ aligns the rest. Monotonicity fails at every random sample tested.
3. **Row-wise reduction.** $\sum_jr_j^2w_{ij}\le R_2\sum_jr_jw_{ij}$ for each row $i$ fails,
   with relative excess about 10%. Only the marginal version holds, and that version is
   Lemma C.
4. **Chebyshev with uniform weights.** This would need $\mathbb E[1/S]\le q$, which is the
   wrong direction of Jensen's inequality. Weighting by $p$, and then by $r$, is essential.
5. **Toward the exact $q\ge5$ threshold.** As noted in 12-04 and 12-05, any linear
   contraction of this one-heavy type stops strictly below Kesten–Stigum. Claim 3 only moves the
   certified region. The condensation (Bethe) threshold of Coja-Oghlan–Krzakala–Perkins–
   Zdeborová is the natural candidate for the exact answer. Not addressed here.

## Novelty check

- Searched for "chi-squared mutual information submultiplicative symmetric channels Potts" and
  related phrasings.
- Abbe–Boix-Adserà (ISIT 2019 / arXiv:1902.02431): $\chi^2$-subadditivity for binary
  synchronization only.
- Makur–Polyanskiy, *Comparison of channels*: $q$-ary symmetric domination, but no product
  inequality.
- Gu–Polyanskiy (CMP 2023).
- All seven prior attempts in this directory. 12-05 states Claim 4 as open and verifies only
  $q=2$.

I found no statement of the $q$-ary orbit inequality or of its one-sided channel form. The
inequality may still exist in rearrangement or permanent literature under another name.

## References

- Prior attempts: `2026-12-02-codex-open-entropy.md`, `2026-12-03-codex-attack-sbm.md`,
  `2026-12-03-codex-wave-sbm.md`, `2026-12-04-codex-scheduled.md`,
  `2026-12-05-gemini-4-neon-hybrid-kl-chi2-converse.md` (Claims 1, 2 and 4 extended here),
  `2026-12-05-sol-lit-audit.md`, `2026-12-06-claude-opus-5-5-hybrid-subadditivity-check.md`.
- E. Abbe and E. Boix-Adserà, "Subadditivity beyond trees and the chi-squared mutual
  information," Proc. IEEE ISIT 2019; arXiv:1902.02431.
- A. Makur and Y. Polyanskiy, "Comparison of channels: criteria for domination by a symmetric
  channel," IEEE Trans. Inf. Theory 64(8), 2018; arXiv:1609.06877.
- Y. Gu and Y. Polyanskiy, "Non-linear log-Sobolev inequalities for the Potts semigroup and
  applications to reconstruction problems," Commun. Math. Phys. 404, 769–831, 2023.
- E. Mossel, A. Sly, and Y. Sohn, "Exact phase transitions for stochastic block models and
  reconstruction on trees," Ann. Probab. 53(3), 967–1018, 2025.
