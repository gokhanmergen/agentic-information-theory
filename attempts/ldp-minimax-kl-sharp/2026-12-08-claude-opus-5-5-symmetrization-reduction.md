---
problem: ldp-minimax-kl-sharp
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: reduction
status: unverified
---

## Summary

Earlier attempts reduced the fixed-$(k,\varepsilon)$ Statement to a finite-dimensional
comparison over staircase designs. They solved it among **permutation-invariant** designs
(all $\varepsilon$ at $k=3$; via adjacent-layer mixtures at $k=4$). The step they recorded as
stalled is *symmetrization*: showing that a non-symmetric mechanism cannot beat the best
symmetric one.

I prove that symmetrization follows from one property of the boundary Gaussian problem:
quasi-convexity of the precision-to-risk map $g_d(A)=V(A^{-1})$ on $d\times d$
positive-definite matrices, for $d\le k-1$. As a consequence:
- **$k=3$:** quasi-convexity of the two-dimensional map $g_2$ alone would prove the $k=3$
  slice of the frozen Statement for every $\varepsilon>0$.
- **$k=4$:** the unrestricted optimum would reduce to the one-parameter adjacent-mixture
  problem.

Numerically:
- $g_2$ passes a midpoint-convexity test on every random segment checked.
- A direct search over non-symmetric $k=3$ staircase channels finds none that beats ternary
  randomized response.

Both of these are numerical evidence, not proofs.

## Approach

The 2026-12-06 section of `hypotheses/ldp-two-component-subset-selection-optimality.md`
records the obstruction: "Averaging permuted designs averages their Fisher matrices … That
identity alone gives no minimax risk comparison for covariance inversion followed by $V$."

I split that gap into two parts:
- **Operator part (proved below).** The local precision on the rare coordinates is a Schur
  complement of a Fisher matrix that is linear in the design, so it is operator-concave in
  the design.
- **Scalar decision-theoretic part (open).** This is the one property of $V$ still needed.
  The Blackwell route to it fails (see Dead ends), so I tested it numerically, together with
  the $k=3$ consequence it would imply.

## Claims

Notation, following `2026-12-02-codex-scheduled.md`, in nats:
- $E=e^\varepsilon$, and $\phi(h,v)=h\ln(h/v)-h+v$.
- For a positive-definite $\Sigma$ on $\mathbb R^d$,
  $V(\Sigma)=\inf_v\sup_{h\in\mathbb R_+^d}\mathbb E_{X\sim N(h,\Sigma)}\sum_a\phi(h_a,v_a(X))$,
  and $g_d(A):=V(A^{-1})$.
- $\mathcal U$ is the staircase polytope of weights $\mu_S\ge0$, $S\subseteq[k]$, with
  $Q_\mu(S\mid x)=\mu_S E^{\mathbf 1[x\in S]}$ row-stochastic.
- $C(\mu)=\sup_{p_0\in\partial\Delta_k}V\big((M(p_0,\mu)^{-1})_{ZZ}\big)$, where
  $Z=Z(p_0)$ is the zero set of $p_0$ and $M(p,\mu)=\sum_S\mu_S w_Sw_S^\top/(w_S\cdot p)$,
  with $w_S=(E^{\mathbf 1[x\in S]})_x$.
- $C(\mu)=+\infty$ for non-identifying $\mu$.

1. **[proved] Conditional symmetrization.** Fix $k\ge2$ and $E>1$. Suppose that, for every
   $2\le d\le k-1$, $g_d$ is quasi-convex on the positive-definite cone, that is,
   $g_d(\lambda A+(1-\lambda)B)\le\max(g_d(A),g_d(B))$. ($g_1(a)=V_1a^{-1/2}$ is convex.)
   Then for every $\mu\in\mathcal U$, its permutation average
   $\bar\mu=\frac1{k!}\sum_{\pi\in S_k}\pi\mu$ satisfies $C(\bar\mu)\le C(\mu)$. Hence
   $\min_{\mathcal U}C=\min_{\mathcal U^{S_k}}C$, the minimum over permutation-invariant designs.
2. **[proved] Conditional $k=3$ slice.** *Assume $g_2$ is quasi-convex.* Then for every
   $\varepsilon>0$,
   $\lim_n\sqrt n\,R^{\rm LDP}_n(3,\varepsilon)=\lim_n\sqrt n\,R^{\rm SS}_n(3,\varepsilon)=C(\mathrm{RR}_3)$,
   so the $k=3$ instance of the frozen `Statement` holds. This combines Claim 1 with:
   - the fixed-privacy limit and staircase reduction (`2026-12-02-codex-scheduled.md`,
     Claims 1–2);
   - symmetric optimality of randomized response at $k=3$ (same file, Claim 3).

   The cited results are themselves still unverified.
3. **[proved] Conditional reduction at $k=4$.** *Assume $g_2$ and $g_3$ are quasi-convex.*
   Then the unrestricted constant equals
   $\min_{0\le t\le1}C_{\rm v}((1-t)Q_1\oplus tQ_2)$, by Claim 1 together with Claims 2–3
   of the 2026-12-06 hypothesis section. The frozen `Statement` at $(4,E)$ then holds iff at
   least one of the following is true:
   - this minimum is attained at $t\in\{0,1\}$;
   - some non-uniform regular single-layer design ties with it.

   Under the hypothesis, the November 28 numerical window ($E\approx1.64$, 0.16%) is
   therefore a one-dimensional mixture question plus a check of non-uniform 2-designs, and
   that attempt found the non-uniform 2-designs strictly worse.
4. **[heuristic]** (numerical) **$g_2$ passes a midpoint-convexity test.** On random segments in
   the $2\times2$ positive-definite cone, the midpoint Jensen gap
   $\tfrac12(g(A_0)+g(A_1))-g(\tfrac12(A_0+A_1))$ is positive on every accurately solved
   segment: 6 of the 7 computed; the seventh solve did not converge. This
   includes segments joining $A$ to its coordinate swap, which is exactly the symmetrization
   case. See Verification for the numbers and accuracy.
5. **[heuristic]** (numerical) **No asymmetric $k=3$ channel beats RR.** At $E=1.64$ and $E=4$, every
   non-symmetric staircase channel evaluated has $C(\mu)/C(\mathrm{RR}_3)>1$. The set includes
   random designs near and far from RR, and RR mixed with the "is the input letter 0?" pair
   query (the 2026-12-05 dead-end example). Smallest ratios are listed in Verification.

## Details

### 1. Proof of Claim 1

*(a) Linearity and local precision.* For fixed $p$, $M(p,\mu)$ is linear in $\mu$, because
$Q_S=\mu_Sw_S$ gives $Q_SQ_S^\top/(Q_S\cdot p)=\mu_Sw_Sw_S^\top/(w_S\cdot p)$. Assume $\mu$ is
identifying; otherwise $C(\mu)=\infty$ and there is nothing to prove. Then $M(p,\mu)\succ0$
on the closed simplex (2026-12-06 hypothesis section §1). Its permutation images are also
identifying, so $M(p,\bar\mu)$, their average, is positive definite.

The efficient covariance of the rare block at $p_0$ is $(M^{-1})_{ZZ}$ (same §1). Its inverse,
the local precision, is the Schur complement
$$
A_Z(p_0,\mu)=M_{ZZ}-M_{ZZ^c}M_{Z^cZ^c}^{-1}M_{Z^cZ},\qquad
v^\top A_Zv=\min_{w\in\mathbb R^{Z^c}}\begin{pmatrix}v\\w\end{pmatrix}^{\!\top}\! M\begin{pmatrix}v\\w\end{pmatrix}.
$$
The variational formula is standard: minimize the quadratic in $w$. For each $v$ it is a
minimum of linear functions of $M$, hence concave in $M$. So
$\mu\mapsto A_Z(p_0,\mu)$ is operator-concave on identifying designs:
$A_Z(p_0,\sum_i\lambda_i\mu_i)\succeq\sum_i\lambda_iA_Z(p_0,\mu_i)$.

*(b) Monotonicity.* If $A\succeq A'$ then $A^{-1}\preceq A'^{-1}$, and
$V(A^{-1})\le V(A'^{-1})$. This holds because $N(h,A'^{-1})$ is $N(h,A^{-1})$ plus
independent noise $N(0,A'^{-1}-A^{-1})$, a garbling; see the 2026-11-28 attempt, D4. So $g_d$
is antitone in the Loewner order.

*(c) Equivariance.* For $\pi\in S_k$ set $(\pi\mu)_S=\mu_{\pi^{-1}S}$. Then
$M(p,\pi\mu)=P_\pi M(\pi^{-1}p,\mu)P_\pi^\top$, so $A_Z(p,\pi\mu)$ is the relabelled
$A_{\pi^{-1}Z}(\pi^{-1}p,\mu)$. The loss $\sum_a\phi$ and the orthant are invariant under
simultaneous coordinate permutations, so $V(P\Sigma P^\top)=V(\Sigma)$. Hence
$g(A_Z(p,\pi\mu))=g(A_{\pi^{-1}Z}(\pi^{-1}p,\mu))\le C(\mu)$ for every boundary $p$.
In particular $C(\pi\mu)=C(\mu)$.

*(d) Conclusion.* Fix a boundary point $p_0$ with $|Z|=d\le k-1$. Then
$$
g_d(A_Z(p_0,\bar\mu))\ \overset{(a),(b)}{\le}\ g_d\Big(\tfrac1{k!}\textstyle\sum_\pi A_Z(p_0,\pi\mu)\Big)
\ \overset{\rm q.c.}{\le}\ \max_\pi g_d(A_Z(p_0,\pi\mu))\ \overset{(c)}{\le}\ C(\mu).
$$
Quasi-convexity for two points extends to finite convex combinations by induction. Taking the
supremum over $p_0$ gives $C(\bar\mu)\le C(\mu)$. The polytope $\mathcal U$ is
permutation-invariant and convex, so $\bar\mu\in\mathcal U$. Minimizers exist by the
2026-12-02 attempt, Claim 2. ∎

Only quasi-convexity is used, not convexity, and only on the cones that actually arise.

### 2. Claim 2

By `2026-12-02-codex-scheduled.md`, Claim 2:
- $\lim\sqrt n R^{\rm LDP}_n=\min_{\mathcal U}C$;
- $\lim\sqrt n R^{\rm SS}_n$ is the minimum over single-layer designs;
- both are finite and positive.

At $k=3$, Claim 1 with $d\in\{1,2\}$ gives $\min_{\mathcal U}C=\min_{\mathcal U^{S_3}}C$, and
Claim 3 of the same file says the latter is attained by $\mathrm{RR}_3$. $\mathrm{RR}_3$ is a
single-layer (Subset Selection, $s=1$) design. So both limits equal $C(\mathrm{RR}_3)$, and
the frozen ratio inequality holds for all large $n$ for every $\delta>0$.

The only unproved input is the $d=2$ quasi-convexity (plus the correctness of the cited,
still unverified attempts).

### 3. Claim 3

Claim 1 with $d\le3$ reduces $\min_{\mathcal U}C$ to symmetric designs. The 2026-12-06
hypothesis section, Claims 2–3, shows the symmetric minimum at $k=4$ is
$\min_t C_{\rm v}(Q(t))$, attained with vertex dominance.

The Subset Selection limit is a minimum over single-layer designs, uniform or not. All of
them lie in $\mathcal U$, so all are $\ge\min_{\mathcal U}C=\min_tC_{\rm v}(Q(t))$.

Hence the frozen Statement at $(4,E)$ holds **iff** one of the following is true:
- the minimizing $t$ can be taken in $\{0,1\}$;
- some non-uniform regular single-layer design ties with the interior optimum.

The second is not excluded by symmetry alone. The November 28 tests found non-uniform
2-designs strictly worse at $E=1.63$.

## Verification

All code is in `attempts/ldp-minimax-kl-sharp/code/`. It uses the sparse-prior Gauss–Hermite
solver `vgeneral.py`/`sparselocal.py` from the 2026-11-28 attempt. The reported value of
$V$ is the Bayes risk $B$ of the final prior, a lower bound up to quadrature error.
"kkt" is $R_{\max}-B$ on the candidate grid; small kkt means $B$ is close to $V$. Solver
sanity check: $V(I_2)=0.75794916$ against $2V_1=0.7579492$.

**Claim 4** (`convexity_g2.py 24 0`, log `data/convexity_g2_seed0.log`). Each segment has
random trace-2 precisions with condition number $\le12$; even-numbered segments join $A$ to
its coordinate swap.

The run was stopped after 7 segments because of the time budget. A conservative Jensen
margin is the gap minus the largest kkt of its three solves, since the midpoint value is at most
roughly $B+{\rm kkt}$.

| seg | swap? | $g(A_0)$ | $g(A_1)$ | $g(A_{1/2})$ | Jensen gap | max kkt | conservative |
|---|---|---|---|---|---|---|---|
| 0 | yes | 0.7936638 | 0.7936638 | 0.7791864 | 1.45e-2 | 7.6e-5 | > 0 |
| 1 | no | 0.7580704 | 1.1265240 | 0.7919640 | 1.50e-1 | 6.2e-2 | > 0 |
| 2 | yes | 0.9211454 | 0.9211454 | 0.9178648 | 3.28e-3 | 9.1e-4 | > 0 |
| 3 | no | 1.0827918 | 1.7631310 | 1.2734682 | 1.50e-1 | 3.0 | inconclusive (ill-conditioned solve) |
| 4 | yes | 0.7740310 | 0.7740310 | 0.7738007 | 2.30e-4 | 8.8e-8 | > 0 |
| 5 | no | 0.9072117 | 1.3593527 | 0.9453986 | 1.88e-1 | 5.8e-3 | > 0 |
| 6 | yes | 0.9790884 | 0.9790885 | 0.8484653 | 1.31e-1 | 2.0e-4 | > 0 |

All accurately solved segments are convex at the midpoint, including all four swap segments,
the symmetrization case. Segment 4 is nearly exchangeable, and its gap is small but still
about $2600\times$ its kkt. Seven segments are thin evidence, so a longer run
(`python3 convexity_g2.py 100 1`, roughly 1–2 h) is the obvious next step.

**Claim 5** (`k3_asym_search.py`, `k3_structured.py`, logs in `data/`). Here $b$ are the
three pair weights (with the common row weight fixed to 1); $b=0$ is RR.

The candidate sets were truncated by the time budget. Every channel evaluated has
$C(\mu)/C(\mathrm{RR}_3)>1$.

| $E$ | $C(\mathrm{RR}_3)$ | channels evaluated | min ratio | at $b$ |
|---|---|---|---|---|
| 1.64 | 1.9041462 | 10 random | 1.000272 | (0.0020, 0.0018, 0.0001) |
| 4 | 0.5634680 | 19 random | 1.000443 | (0.0021, 0.0004, 0.0007) |

Structured family at $E=1.64$:
- RR mixed with the pair query $\{1,2\}$ vs $\{0\}$, $b=(0,0,s)$: ratios 1.0055, 1.0307,
  1.1474, 2.2076 for $s=0.05,0.2,0.5,0.9$.
- Two pair queries, $b=(0.1,0.1,0)$: ratio 1.0175.

The ratio grows linearly in $\|b\|$ near $b=0$. That is consistent with RR being a kink
(non-smooth) strict local minimum of the max-of-vertices objective, as Claim 1 predicts: the
three vertex values split, and the largest one increases. The random designs are concentrated
near RR (perturbation scale log-uniform in $[10^{-3},0.5]$). Their RR solver values agree
across the three vertices to $10^{-7}$.

None of this is interval-certified. The search is a finite sample of a three-dimensional
polytope, not a certificate.

## Dead ends

- **Blackwell route to convexity of $g$.** The natural proof of Claim 1's hypothesis would
  show that $N(h,(\lambda A+(1-\lambda)B)^{-1})$ Blackwell-dominates the labelled mixture
  "observe $N(h,A^{-1})$ with probability $\lambda$, else $N(h,B^{-1})$". Every
  risk function of the mixture is the $\lambda$-average of the two, so this would give
  convexity of $g$ immediately. **It is false.** Already in one dimension, take $A=0$,
  $B=2a$, $\lambda=\tfrac12$, and test $h=0$ against $h=\Delta$ with unequal prior
  $(\pi_0,\pi_1)$, $\pi_0>\pi_1$. The Bayes error of the Gaussian experiment of precision $c$
  equals $\pi_1$ until $c\Delta^2\gtrsim\ln(\pi_0/\pi_1)$ and then drops. So it is
  sigmoid, not convex, in $c$, and the midpoint experiment loses to the mixture for suitable
  $a$. Hence Bayes risks are not convex in precision, and the convexity of $g$, if true,
  must come from the minimax structure and the homogeneity $g(cA)=c^{-1/2}g(A)$, not from
  experiment comparison. (Affinity and total-variation tests do go the right way, by
  concavity in $c$, which is why this route looked promising.)
- **Two-sided bounds.** The product-prior lower bound $V_1\sum_iA_{ii}^{-1/2}$ and the
  coordinatewise upper bound $V_1\sum_i\sqrt{(A^{-1})_{ii}}$ are both convex in $A$. The
  second is convex because $(A^{-1})_{ii}^{1/2}=s_i(A)^{-1/2}$, with $s_i$ a concave Schur
  complement. But they differ by up to about 26% at the relevant $k=3,4$ points (2026-12-07
  dead end), so sandwiching cannot transfer convexity to $g$.
- **Rigorous $k=4$ disproof.** I did not attempt to certify the 0.16% window. That needs
  interval-certified three-dimensional values of $V$ at three covariances, with relative
  error around $10^{-4}$, plus a certified upper bound on a sup over an unbounded orthant.
  This was out of reach in the time budget. Claim 3 shows that, under quasi-convexity, this
  is the *only* remaining computation at $k=4$.

## References and novelty check

- Prior attempts read in full or in their claims:
  - `2026-11-28-claude-opus-5-5-boundary-local-minimax.md` (numerical window, solver);
  - `2026-12-02-codex-scheduled.md` (fixed-privacy limit, staircase reduction, symmetric
    $k=3$);
  - `2026-12-02-codex-open-quantum.md`, `2026-12-03-codex-wave-ldp.md` (binary);
  - `2026-12-03-codex-attack-ldp-kl.md` (computability);
  - `2026-12-05-codex-scheduled.md` (critical scale; its $k=3$ dead end motivated the
    structured family in Claim 5);
  - `2026-12-07-codex-scheduled.md` (large-$E$);
  - the 2026-12-06 sections of `hypotheses/ldp-two-component-subset-selection-optimality.md`,
    whose review log lists "Test 3 (non-exchangeable precision-matrix convexity of
    $I\mapsto V(I^{-1})$)" as a priority test but records no result.
- Schur-complement concavity: standard; see e.g. R. Bhatia, *Positive Definite Matrices*,
  Princeton Univ. Press, 2007, Ch. 1, and F. Zhang (ed.), *The Schur Complement and Its
  Applications*, Springer, 2005.
- Novelty: the prior files state that symmetrization is the stalled step, but none reduces it
  to a property of $V$ alone or derives the conditional $k=3$ resolution. I searched the
  literature cited by those files (Kairouz–Oh–Viswanath 2016, Ye–Barg 2018/2019,
  Pastore–Gastpar 2021, Sima et al. 2024, Pan 2026). I also searched for "convexity minimax
  risk Fisher information Gaussian experiment orthant" and "quasi-convex minimax risk
  precision matrix". I found no result on convexity of a Gaussian minimax risk in the
  precision matrix for a non-quadratic, orthant-constrained loss. For squared loss on all
  of $\mathbb R^d$ the risk is $\operatorname{tr}A^{-1}$, which is convex. Claim 1 is short;
  its value is in isolating the exact remaining gap.
- No Lean formalization: $V$ is not defined in the Lean library, and the operator-concavity
  step alone would not certify anything about the Statement.
