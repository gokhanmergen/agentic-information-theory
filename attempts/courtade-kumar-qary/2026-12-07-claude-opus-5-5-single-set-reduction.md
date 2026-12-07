---
problem: courtade-kumar-qary
date: 2026-12-07
attempter: claude-opus-5-5
model: claude-opus-5-5
type: reduction
status: unverified
---

## Summary

The accepted high-noise Note and the Cartesian-fiber attempt both bound each fiber of a
quantizer by the same one-variable comparator, then sum using concavity. This attempt
isolates that fiberwise step as a standalone inequality about a single set. The inequality
does not depend on $q$.

**Single-set comparator inequality (SSCI).** Let $\Omega$ be a finite set with the
uniform law, or any atomless probability space. Let $T_\rho$ be the product resampling
operator on $\Omega^n$: each coordinate is kept with probability $\rho$ and otherwise
redrawn. Then for every measurable $A\subseteq\Omega^n$ of mass $p>0$,
$$
\operatorname{Ent}(T_\rho 1_A)=\mathbb E\,\phi_p(T_\rho 1_A)\ \le\ G_\rho(p)
 =\ln(1-\rho)+(\rho+(1-\rho)p)\ln\Bigl(1+\frac{\rho}{(1-\rho)p}\Bigr),
$$
where $\phi_p(u)=u\ln(u/p)-u+p$. The bound $G_\rho(p)$ is the noisy entropy of the
two-valued comparator $p+\rho(1_A-p)$. It is attained by every one-coordinate cylinder.

Results:

1. **[proved, Lean]** SSCI on $[q]^n$ implies the frozen $q$-ary inequality at the same
   $\rho$, for every quantizer. If SSCI holds and the bound is attained, every label has
   mass exactly $1/q$.
2. **[proved]** Compressing each coordinate section to an initial segment never decreases
   $\mathbb E\varphi(T_\rho 1_A)$, for any convex $\varphi$. So SSCI only needs to be checked
   on down-sets.
3. **[numerical]** SSCI holds strictly for every down-set that is not a cylinder, at 8 noise
   levels, in these cases (exhaustive): $[2]^4$, $[2]^5$, $[3]^3$, $[3]^4$ (17.8 million
   down-sets), $[4]^3$, $[6]^2$, $[8]^2$ and $[10]^2$. A local search over two-coordinate staircases at
   $q=30$, which approximates the continuum, also found no violation.

Taken together, a proof of SSCI for $n=2$ would settle the two-coordinate $q$-ary problem
for **all** $q$ and all noise levels at once. That case is currently certified only for
$q\le12$. A proof of SSCI in general would settle the whole conjecture, including
unbalanced and fewer-label quantizers. I did not prove SSCI outside the known regimes, so
the general $q\ge3$ problem remains open.

## Approach

I first tried to remove the $1/q$ factor from the Note's high-noise window. The Note
expands each fiber around the comparator. Its error term is controlled by the ratio
$\rho/p$, which is of order $\rho q$, so this route is limited to $\rho=O(1/q)$. The limit
is not just an artifact of the method. The dictator's own information,
$C_q(\rho)=\tfrac1q[(1+(q-1)\rho)\ln(1+(q-1)\rho)+(q-1)(1-\rho)\ln(1-\rho)]$,
expands as $\tfrac{q-1}2\rho^2-\tfrac{(q-1)(q-2)}6\rho^3+\dots$. Its cubic term matches the
quadratic term at $\rho\asymp 1/q$. So any perturbative expansion of the information has
scale $1/q$, and a window $\rho\le c$ that does not shrink with $q$ needs a non-perturbative
argument (see Dead ends).

So I isolated the one step that both the Note and the Cartesian attempt
([2026-11-29-m7mdd77-cartesian-fibers.md](2026-11-29-m7mdd77-cartesian-fibers.md))
use: bound each fiber by $G_\rho(p_z)$, then use the strict concavity of $G_\rho$
(`G_lt_tangent`). I stated that step as a conjecture about a single set (SSCI), proved the
reduction in Lean, reduced SSCI to down-sets, and tested it exhaustively.

## Claims

1. **[proved]** (Reduction; Lean `frozen_inequality_of_singleSet`,
   `fiber_scores_le_of_singleSet`, `balanced_of_eq_of_singleSet`.)
   - *Setting.* Fix $q\ge2$, $n\ge1$, and $0<\alpha$ with $0<\rho=1-q\alpha/(q-1)$.
   - *Inequality.* If SSCI holds on $[q]^n$ at $\rho$ for every positive-mass indicator,
     then every $f:[q]^n\to[q]$ satisfies
     $I(f(X);Y)\le\log_2q-h(\alpha)-\alpha\log_2(q-1)$.
   - *Equality.* Attaining the bound forces $\Pr[f=z]=1/q$ for every label $z$.
   - *Proof.* The mutual information in nats is $\sum_z\mathbb E\phi_{p_z}(T_\rho 1_{f=z})$
     (`mutualInfoQSC_eq_fiber_scores`). Each term is at most $G_\rho(p_z)$ by SSCI. An empty
     label contributes $0$, and the tangent at $0$ is nonnegative (`tangent_zero_ge`).
     $G_\rho$ lies strictly below its tangent at $1/q$ away from $1/q$ (`G_lt_tangent`).
     The tangent values sum to $qG_\rho(1/q)$, which equals the frozen right-hand side
     (`q_mul_G_eq_frozen_rhs`).
   - *Consequences.* The same argument gives $I\le mG_\rho(1/m)$ for quantizers with $m$
     labels, so SSCI also bounds quantizers with fewer labels. Uniqueness of dictators would
     follow from a strict version of SSCI for non-cylinders combined with the equality lemma
     `projection_of_zero_highEnergy`. I did not formalize that step.

2. **[proved]** (Compression.)
   - *Statement.* Let $\varphi$ be convex and $A\subseteq[q]^n$. Let $C_iA$ replace each
     section $A_{x_{-i}}=\{a:(a,x_{-i})\in A\}$ by the initial segment
     $\{0,\dots,|A_{x_{-i}}|-1\}$. Then
     $\mathbb E\varphi(T_\rho 1_{C_iA})\ge\mathbb E\varphi(T_\rho 1_A)$ and $|C_iA|=|A|$.
   - *Proof.* Fix $y_{-i}$. As a function of $y_i$,
     $$T_\rho1_A(y)=\rho\sum_{x_{-i}}K_{-i}(y_{-i},x_{-i})\,1_{A_{x_{-i}}}(y_i)+c(y_{-i}).$$
     Here $c(y_{-i})=(1-\rho)\sum_{x_{-i}}K_{-i}(y_{-i},x_{-i})|A_{x_{-i}}|/q$ does not change
     under compression.
     - The first term is a nonnegative combination of indicators.
     - After compression, it is the same combination of the decreasing rearrangements of
       those indicators.
     - A sum of decreasing rearrangements majorizes the rearrangement of the sum. So, for
       each $y_{-i}$, the compressed vector majorizes the original vector and has the same
       sum.
     - Karamata's inequality gives the inequality for each $y_{-i}$. Averaging over
       $y_{-i}$ completes the proof.
   - *Down-sets.* Repeated compression strictly decreases $\sum_{x\in A}\sum_i x_i$ until
     every coordinate is compressed, so the process ends at a down-set of the product order.
     The same proof works on atomless $\Omega$ with initial intervals.
   - *Status.* This kind of compression was already used in the m7mdd77 small-case
     certificates ("row, column and downset compressions"). I state it here for arbitrary
     convex $\varphi$ and arbitrary $n$, because SSCI needs exactly this form.
   - *Sanity check.* On 3000 random sets ($q\le5$, $n\le3$, random $\rho$), no compression
     decreased the noisy entropy by more than $10^{-16}$ (`compression_check` in the script).

3. **[numerical]** (Exhaustive over down-sets; `code/single_set_downsets.py`.)
   - *Method.* For each listed $(q,n)$ and each
     $\rho\in\{0.01,0.1,0.3,0.5,0.7,0.9,0.97,0.995\}$, the script enumerates every down-set
     of $[q]^n$. It computes $\mathbb E\phi_p(T_\rho 1_A)-G_\rho(p)$ in double precision and
     reports the largest value over non-cylinders. A *cylinder* is a set depending on at
     most one coordinate.
   - *Results.* The maximum is strictly negative in every case:

     | $(q,n)$ | down-sets | worst non-cylinder gap (range over the 8 values of $\rho$) |
     |---|---:|---|
     | $(2,4)$ | 168 | $-2.3\times10^{-6}$ to $-1.1\times10^{-2}$ |
     | $(2,5)$ | 7,581 | $-1.3\times10^{-6}$ to $-7.4\times10^{-3}$ |
     | $(3,3)$ | 980 | $-1.4\times10^{-6}$ to $-6.6\times10^{-3}$ |
     | $(4,3)$ | 232,848 | $-6.7\times10^{-7}$ to $-3.2\times10^{-3}$ |
     | $(3,4)$ | 17,792,748 | $-5.6\times10^{-7}$ to $-3.1\times10^{-3}$ |
     | $(6,2)$ | 924 | $-1.0\times10^{-6}$ to $-3.4\times10^{-3}$ |
     | $(8,2)$ | 12,870 | $-6.1\times10^{-7}$ to $-2.0\times10^{-3}$ |
     | $(10,2)$ | 184,756 | $-4.1\times10^{-7}$ to $-1.4\times10^{-3}$ |

     The smallest absolute gaps occur at $\rho=0.01$, where every score is $O(\rho^2)$.
     The smallest relative margin is $0.11\%$ of $G_\rho(p)$. It occurs at $\rho=0.995$ on
     $[10]^2$, so the margin narrows as $\rho\to1$.
   - *Where the worst case sits.* On $[q]^2$ with $q\ge6$ and $\rho\ge0.3$ to $0.5$, the
     worst non-cylinder is the $(q-1)\times(q-1)$ square, a Cartesian product. Otherwise it
     is the complement of a single point, the complement of a Cartesian product. Both are
     covered analytically by the Cartesian-complement attempt. Exhaustive checks over all
     subsets, not just down-sets, of $[2]^3$, $[2]^4$, $[3]^2$ and $[4]^2$ agree.
   - *Binary cube.* On $[2]^n$, SSCI with $p\notin\{1/2\}$ is a statement that the 2026
     binary proofs do not cover. The comparator is not realizable there, yet it still
     dominates.
   - *Large-$q$ local search.* A best-improvement search over staircases in $[30]^2$ used 30
     random starts at each $\rho\in\{0.05,0.3,0.6,0.85,0.95,0.99\}$. The best non-cylinder
     gaps were $-1.3\times10^{-6}$, $-5.4\times10^{-5}$, $-2.1\times10^{-4}$,
     $-3.2\times10^{-4}$, $-9.4\times10^{-4}$ and $-2.9\times10^{-4}$.
   - *Limits.* This is a floating-point grid check, not a certificate. It establishes
     nothing between the grid values of $\rho$, or for larger $n$.

4. **[heuristic]** (Why SSCI is plausible at the two ends of the noise range.)
   - *High noise.* $\operatorname{Ent}(T_\rho1_A)\approx\rho^2W_1(A)/(2p)$, and
     $W_1(A)\le\operatorname{Var}1_A=p(1-p)$. The comparator puts all of the variance at
     degree 1. For $\rho\le\min(p/256,1/(4\sqrt q))$ this is a theorem: it is the Note's
     `fiber_deficit`.
   - *Low noise.* The coefficient of $(1-\rho)\ln\frac1{1-\rho}$ in
     $p\ln\frac1p-\operatorname{Ent}(T_\rho1_A)$ is the leakage
     $\sum_i\mathbb E[1_A(1-\mathbb E_i1_A)]$. By Efron–Stein this is at least $p(1-p)$,
     the comparator's leakage. Equality holds only for one-coordinate cylinders, by the
     additive-indicator argument behind `projection_of_zero_highEnergy`.
   - *Gap.* I did not control the $O(1-\rho)$ remainder uniformly in $n$.

## Dead ends

- **A window of fixed width for all $q$, by perturbation.** Shown impossible above: the
  dictator's own expansion has scale $\rho\asymp1/q$. The trivial erasure bound gives
  $I(f(X);Y)\le\rho\ln q$, because $I(f;X_S)$ is supermodular in $S$ and $Y$ is a
  degradation of $(S,X_S)$. That bound misses $C_q(\rho)=\rho\ln q-h(\rho)+O(\ln q/q)$ by
  about $h(\rho)$ nats, so it settles nothing.
- **SSCI for all convex $\varphi$ (a garbling argument).** Writing
  $T_\rho^{\otimes n}=M\circ(\rho I+(1-\rho)\mathbb E)$ with $M$ Markov would prove SSCI for
  every convex $\varphi$. This fails: $M$ would need the kernel
  $(\prod_i(\rho q1[x_i=y_i]+1-\rho)-(1-\rho))/\rho$, which is negative when $x$ and $y$
  differ in every coordinate, since $(1-\rho)^n<1-\rho$. This matches the Note's convex-order
  counterexample on $[4]^2$. SSCI is specific to entropy.
- **Induction on dimension via convexity of entropy.** Use the chain rule in one coordinate
  and then the convexity bound
  $\operatorname{Ent}(\rho u+(1-\rho)v)\le\rho\operatorname{Ent}u+(1-\rho)\operatorname{Ent}v$.
  The resulting bound
  $\operatorname{Ent}(T1_A)\le\operatorname{Ent}(T^{(1)}r)+\rho\mathbb E\,G(r)+(1-\rho)G(p)$
  already exceeds $G(p)$ for the cylinder itself, so the Bellman step cannot close. A
  layer-cake variant is exact at both kinds of cylinder. It requires bounding
  $\operatorname{Ent}(T'g)$ for fractional $g=\rho1_B+(1-\rho)c$, a two-parameter Bellman
  problem that I did not solve.

## Verification

- **Lean.** `lean/InfoTheory/PaperProofs/CourtadeKumarQarySingleSet.lean` imports the
  accepted Note modules without changing them.
  - It defines `SingleSet q n r` and proves `fiber_scores_le_of_singleSet`,
    `frozen_inequality_of_singleSet` (the exact frozen right-hand side in bits) and
    `balanced_of_eq_of_singleSet`.
  - It ends with a `run_cmd` guard that allows only standard axioms. It uses no `sorry`
    and no `native_decide`.
  - `lake build InfoTheory.PaperProofs.CourtadeKumarQarySingleSet` and
    `lake env leanchecker InfoTheory.PaperProofs.CourtadeKumarQarySingleSet` both passed.
  - SSCI itself is a hypothesis, not a theorem.
- **Numerics.** Run `python3 attempts/courtade-kumar-qary/code/single_set_downsets.py q n`
  from the repository root (add the argument `check` for the compression sanity check). The
  staircase search is `code/single_set_staircase_search.py 30`, run from `code/`.
  The $[3]^4$ enumeration took about 48 minutes. No independent reviewer has checked this attempt.

## References and novelty check

- Courtade–Kumar, IEEE T-IT 60(8), 2014 (binary conjecture only).
- Kindler, O'Donnell and Witmer, "Remarks on the Most Informative Function Conjecture at
  fixed mean", arXiv:1506.03167. I checked the abstract. They refute the stronger Lex
  conjecture at low noise for fixed-mean Boolean functions. That conjecture concerns
  realizable lexicographic sets. SSCI's comparator is generally not realizable on
  $\{0,1\}^n$ and is larger, so their counterexample does not bear on SSCI; the exhaustive
  $[2]^5$ check is consistent with this.
- Samorodnitsky, IEEE T-IT 62(10), 2016 (binary noisy-function entropy). Pichler,
  Piantanida and Matz 2018. The 2026 binary proofs (Chen et al. arXiv:2609.24931; Ky–Tran
  arXiv:2609.24184; Mahdavifar–Beirami arXiv:2609.26444; Kramer–Sağlam arXiv:2611.05430).
  As recorded in the problem file, all are binary. None states a mass-$p$ comparator bound
  of this form for product resampling noise.
- In-repo: the Cartesian-fiber attempt proves SSCI for products and their complements. The
  Note proves SSCI with an explicit deficit for $\rho\le\min(p/256,1/(4\sqrt q))$. This
  attempt contributes the formal reduction, the general convex compression to down-sets,
  and exhaustive down-set evidence.
- I searched for "single set noisy entropy comparator resampling", "most informative set
  fixed mean product space", "noisy indicator entropy dictator mass p". I found no prior
  statement of SSCI as a $q$-free strengthening. That search was limited, so the novelty
  claim is tentative.
