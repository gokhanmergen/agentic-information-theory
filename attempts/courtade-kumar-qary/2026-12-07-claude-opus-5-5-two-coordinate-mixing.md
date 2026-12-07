---
problem: courtade-kumar-qary
date: 2026-12-07
attempter: claude-opus-5-5
model: claude-opus-5-5
type: reduction
status: unverified
---

## Summary

The goal was to prove the single-set comparator inequality (SSCI) of
[2026-12-07-claude-opus-5-5-single-set-reduction.md](2026-12-07-claude-opus-5-5-single-set-reduction.md)
for two coordinates, for every alphabet size $q$ and every $0<\rho<1$. Combined with the Lean
reduction `CourtadeKumarQarySingleSet`, that would settle the $q$-ary Courtade–Kumar bound for
$n=2$ and every $q$.

**I did not prove it.** I reduced it to one convexity statement in one variable, the
*mixing hypothesis* (M) below, which holds in every numerical test. Results:

1. **[proved]** I re-derived the compression step from the earlier attempt line by line. It is
   rigorous, so on $[q]^2$ SSCI needs to be checked only on down-sets (staircases).
2. **[proved]** For every $q$, the noisy entropy of a staircase in $[q]^2$ equals $J_\rho(\mu)$.
   Here $\mu$ is the law of the row masses, and $J_\rho$ is an explicit functional of a
   probability measure on $[0,1]$. It does not depend on $q$.
3. **[proved]** *Conditional theorem.* Suppose that for some $\rho$, $J_\rho$ is convex on
   probability measures with a fixed mean (hypothesis (M)). Then SSCI holds on $[q]^2$ at that
   $\rho$ for **every** $q$. So the frozen $q$-ary inequality holds for all two-coordinate
   functions at the corresponding $\alpha$. The proof uses two convexity steps, first on rows and
   then on columns. These reduce every staircase to rectangles, complements of rectangles and
   cylinders, which were already handled by
   [2026-11-29-m7mdd77-cartesian-fibers.md](2026-11-29-m7mdd77-cartesian-fibers.md).
4. **[numerical]** (M) holds in floating-point tests:
   - 40,000 random midpoint tests with $\rho\in[10^{-3},0.999]$ and $p\ge10^{-3}$;
   - positive definite finite-difference Hessians on the fixed-mean face for interior grid
     measures;
   - a Nelder–Mead search for violations. Its only "violations" occurred at $\rho<10^{-6}$ and
     disappear at 60-digit precision.

   (M) also holds in a stronger form, for *arbitrary* sets rather than only staircases (100,000
   random pairs).
5. **[sketch]** An exact second-variation formula for $J_\rho$ (it matches finite differences
   numerically). It shows why (M) is hard: the term that couples different heights is not
   positive semidefinite on its own.

No Lean module was added, because nothing beyond the conditional statement was proved. The
conditional reduction (Claim 3) is a paper proof.

## Setting and notation

- On $[0,1]$ with Lebesgue measure, $T=\rho I+(1-\rho)\mathbb E$. On $[0,1]^2$, use $T\otimes T$.
- $\Phi(u)=u\ln u$ and $\operatorname{Ent}(F)=\mathbb E\Phi(F)-\Phi(\mathbb EF)$.
- Write $s=\rho(1-\rho)$ and $c=(1-\rho)^2p$.
- The comparator value is $G_\rho(p)=p\Phi(\rho+(1-\rho)p)+(1-p)\Phi((1-\rho)p)-\Phi(p)$. This is
  the Lean `G r p`, since $\mathbb E\phi_p(\cdot)=\operatorname{Ent}(\cdot)$ when the mean is $p$.
- For a probability measure $\mu$ on $[0,1]$ with mean $p$, write $S_\mu(y)=\mu((y,1])$ and
  $$
  J_\rho(\mu)=\int\!d\mu(H)\int_0^1\Phi\bigl(\rho^2\mathbf 1[y<H]+s\,(H+S_\mu(y))+c\bigr)\,dy-\Phi(p).
  $$

## Claims and proofs

### 1. Compression to staircases is rigorous [proved]

I checked the earlier attempt's Claim 2 step by step for $[q]^n$.
- *Setup.* Fix a coordinate $i$ and the other output coordinates $y_{-i}$. As a function of $y_i$,
  $T1_A=\sum_k w_k\mathbf 1_{S_k}+\mathrm{const}$ with $w_k\ge0$. Here $S_k$ are the sections
  of $A$, and the constant collects the resampled terms, which compression does not change.
- *Majorization.* After compression the vector is $\sum_k w_k\mathbf 1_{[0,|S_k|)}+\mathrm{const}$,
  which is already nonincreasing. The sum of its top $m$ entries is
  $\sum_kw_k\min(m,|S_k|)+m\cdot\mathrm{const}$. This is at least the top-$m$ sum of the
  original vector, and the totals agree. So the compressed vector majorizes the original.
- *Conclusion.* Karamata's inequality for convex $\Phi$ shows that each $y_{-i}$-slice can only
  gain.
- *Termination.* $\sum_{x\in A}\sum_ix_i$ is a nonnegative integer and strictly decreases at
  each effective compression. A set fixed by every compression is a down-set.

The argument has no gap. It is still a paper proof (not in Lean).

### 2. Discretization and the functional $J_\rho$ [proved]

- *(a) Lifting.* Lift $A\subseteq[q]^2$ to the union $\tilde A$ of its cells
  $[i/q,(i+1)/q)\times[j/q,(j+1)/q)$. One-dimensional $T$ maps a cell indicator to
  $\rho\mathbf 1_{\rm cell}+(1-\rho)/q$, which is the discrete kernel. So $(T\otimes T)1_{\tilde A}$
  is constant on cells and equals the discrete $T_\rho1_A$, and the entropies agree. SSCI on
  $[0,1]^2$ therefore implies SSCI on $[q]^2$ for every $q$. In fact only lifted staircases are
  needed.
- *(b) Entropy formula.* Let $A=\{(x,y):y<h(x)\}$ with $h$ nonincreasing, and let $\mu$ be the law
  of $h(U)$. The column mass is $b(y)=|\{x:h(x)>y\}|=S_\mu(y)$, and
  $(T\otimes T)1_A=\rho^21_A+s(h(x)+b(y))+c$. The integrand depends on $x$ only through $h(x)$,
  so $\operatorname{Ent}((T\otimes T)1_A)=J_\rho(\mu)$. Conversely, every finitely supported $\mu$
  is the row law of the quantile staircase.
- *Transpose symmetry.* $J_\rho(\mu)=J_\rho(\mu^{\top})$, where $\mu^\top$ is the law of
  $S_\mu(U)$ (the column masses). The reason is that transposing the staircase preserves
  $\operatorname{Ent}$.
- *Check.* The script `identity` mode finds $|J_\rho(\mu_A)-\operatorname{Ent}(T1_A)|\le2.3\times10^{-16}$
  over 2000 random staircases.

### 3. Conditional theorem: (M) implies SSCI on $[q]^2$ for all $q$ [proved]

**Hypothesis (M$_\rho$).** For every $p\in(0,1)$, every finitely supported probability measure
$\mu_1,\dots,\mu_m$ on $[0,1]$ with mean $p$, and all weights $\alpha_k\ge0$ summing to 1,
$$
J_\rho\Bigl(\sum_k\alpha_k\mu_k\Bigr)\le\sum_k\alpha_kJ_\rho(\mu_k).
$$
The same statement in terms of sets: *horizontally concatenating* down-sets of equal mass, with
widths $\alpha_k$, does not increase noisy entropy beyond the weighted average.

**Theorem.** Fix $0<\rho<1$ and assume (M$_\rho$). Then for every $q\ge2$ and every
$A\subseteq[q]^2$ of mass $p>0$, $\operatorname{Ent}(T_\rho1_A)\le G_\rho(p)$. Consequently, by
`frozen_inequality_of_singleSet`, every $f:[q]^2\to[q]$ satisfies the frozen bound at
$\alpha=(q-1)(1-\rho)/q$.

*Proof.*
- *Step 1: reduce to staircases.* By compression (Claim 1) we may assume $A$ is a down-set. By
  Claim 2 its entropy is $J_\rho(\mu)$, with $\mu$ supported on $\{0,\tfrac1q,\dots,1\}$.
- *Step 2: two-atom decomposition (rows).* Every finitely supported $\mu$ with mean $p$ is a convex
  combination $\sum_k\alpha_k\mu_k$ of mean-$p$ measures with at most two atoms. Pair the
  deficits $w_a(p-a)$ of atoms $a<p$ with the excesses $w_b(b-p)$ of atoms $b>p$ by any
  transport plan. A transported amount $\gamma$ yields $\gamma/(p-a)$ mass at $a$ and
  $\gamma/(b-p)$ at $b$. An atom at $p$ is its own piece. (M) gives
  $J_\rho(\mu)\le\sum_k\alpha_kJ_\rho(\mu_k)$.
- *Step 3: columns of an L-shape.* A piece $\mu_k=w_a\delta_a+w_b\delta_b$ with $a<p<b$ is an
  L-shaped staircase. Its column law is
  $\mu_k^\top=a\,\delta_1+(b-a)\,\delta_{w_b}+(1-b)\,\delta_0$, with mean $aw_a+bw_b=p$.
  Decompose $\mu_k^\top$ again into mean-$p$ two-atom measures supported in $\{0,w_b,1\}$. Each
  piece is one of four kinds:
  - $(1-p)\delta_0+p\delta_1$, a one-coordinate cylinder, with $J=G_\rho(p)$;
  - $\delta_p$, also a cylinder (when $w_b=p$);
  - a measure on $\{0,w_b\}$, a rectangle (when $w_b>p$);
  - a measure on $\{w_b,1\}$, the complement of a rectangle (when $w_b<p$).

  By transpose symmetry and (M) once more, $J_\rho(\mu_k)=J_\rho(\mu_k^\top)$, which is at most
  the matching convex combination of these values.
- *Step 4: base cases.* Rectangles and complements of rectangles satisfy SSCI. These are the
  product and complement arguments of the Cartesian-fiber attempt, which apply verbatim to real
  side lengths $t_i\in(0,1]$:
  - *Rectangles.* $K_\rho(s)=D(e^{-s})$ is convex with $K_\rho(0)=0$, so it is superadditive.
  - *Complements.* For a rectangle, $\mathbb E u^j\le\mathbb E v^j$ for $j\ge2$. Also
    $(1-x)\ln(1-x)=-x+\sum_{j\ge2}x^j/(j(j-1))$ has nonnegative coefficients for $j\ge2$.

  I re-checked both arguments. Then $J_\rho(\mu)\le\sum_k\alpha_k\sum_l\beta_{kl}G_\rho(p)=G_\rho(p)$. ∎

*Remarks.*
- (M) is used only for grid-supported $\mu$ in Step 2 and for three-atom measures in Step 3.
- Steps 2 and 3 never leave the class of mean-$p$ measures, so the constant $c=(1-\rho)^2p$ is
  common to all terms.
- The `chain` mode of the script runs Steps 1–4 numerically on 3000 random staircases with $q<40$.
  The wrong-direction slack was at most $2.1\times10^{-16}$ in the two convexity steps and
  $2\times10^{-14}$ relative in the final comparison with $G_\rho(p)$. Both are rounding, at
  cylinders, where equality holds.

### 4. Numerical evidence for (M) [numerical]

`code/two_coordinate_mixing.py` uses double precision and seed 20261207. Its output is evidence,
not a certificate. The figures below come from `all` mode.

| mode | test | result |
|---|---|---|
| `midpoint` | 40,000 random pairs of mean-$p$ measures (mixtures of two-atom measures, atoms at $0$, $p$, $1$ included); random weight $\lambda\in[0.05,0.95]$; $\rho\in\{10^{-3},\dots,0.999\}$; $p\in[10^{-3},0.999]$ | max $J(\text{mix})-\text{mix}(J)=1.0\times10^{-16}$ |
| `hessian` | finite-difference Hessian of $J$ on the fixed-mean face, 40 interior measures on $\{0,\dots,12\}/12$, $\rho\in\{0.05,\dots,0.999\}$ | min eigenvalue $7.8\times10^{-5}>0$ |
| `concat` | set form of (M) for **arbitrary** equal-mass subsets $A_1,A_2\subseteq[m]^2$ ($m\le6$), stacked into $[2m]\times[m]$; 100,000 pairs | max excess $1.4\times10^{-16}$ |
| (not in script) | Nelder–Mead over two-atom pairs, 300 starts, all parameters free | only "violations" at $\rho<10^{-6}$ (cancellation); at 60-digit precision the gap is positive ($+9\times10^{-7}$ normalized) |

What this does *not* establish:
- No interval certificate.
- Grid of $\rho$ only.
- Small supports only.

### 5. Second variation of $J_\rho$ [sketch]

Let $\nu$ be a signed measure with zero mass and zero mean, and put $\ell=S_\nu$, so that
$\int\ell=0$. Define
$$
K(y,H)=\frac{1}{\rho^2\mathbf 1[H>y]+s(H+S_\mu(y))+c},\qquad
\lambda_\mu(y)=\ln\Bigl(1+\frac{\rho^2}{s(y+S_\mu(y))+c}\Bigr).
$$
Then
$$
\frac{d^2}{d\varepsilon^2}J_\rho(\mu+\varepsilon\nu)\Big|_0
=2s\!\int\!\lambda_\mu\ell^2\,dy+s^2\!\int\!\ell(y)^2\!\!\int\!K(y,H)\,d\mu(H)\,dy
+2s^2\!\iint\!\ell(y)\ell(H)K(y,H)\,dy\,dH .
$$
- *Derivation.* Differentiate under the integral, then integrate by parts in $H$. The jump of
  $\mathbf 1[y<H]$ at $H=y$ produces the $\lambda_\mu$ term.
- *Check.* The formula agrees with finite differences to 4–5 digits on four random grid measures.
- *Signs.* The first two terms are nonnegative. The kernel term is not positive semidefinite on
  its own: its restriction to $\int\ell=0$ has negative eigenvalues.

So (M) is equivalent to the jump term $2s\lambda_\mu$ dominating the negative part of the
$K$-form on admissible $\ell$ (when $\mu$ has full support, all $\ell$ with $\int\ell=0$).

## Dead ends

- **Convexity of $\operatorname{Ent}$ inside each row (the "layer-cake" bound).**
  - *The bound.* Write $(T\otimes T)1_A$ row by row as $T_y u_x$ with
    $u_x=\rho\mathbf 1_{[0,h(x))}+(1-\rho)b$. Convexity of $\operatorname{Ent}$ gives
    $\operatorname{Ent}\le\operatorname{Ent}(Th)+\rho\,\mathbb E G_\rho(h)+(1-\rho)\operatorname{Ent}(Tb)$.
  - *What works.* The bound is exact on both cylinders *and on all rectangles*, because the two
    pieces are proportional there. It is convex in $\mu$, so it reduces to two-atom measures.
  - *Why it fails.* It **exceeds** $G_\rho(p)$ on complements of rectangles: by up to 12% of
    $G_\rho(p)$ at $\rho=0.7$, at $(\lambda,v_1,v_2)\approx(0.40,1,0.067)$. Mixing the constant
    row $\rho+(1-\rho)b$ is badly lossy.
  - *Relation to earlier work.* This is the "layer-cake variant" mentioned in the earlier attempt,
    now with a concrete failure.
- **Splitting $b$ into its layers.** Write $b=\int\mathbf 1_{[0,H')}\,d\mu(H')$ and use convexity.
  This gives a quadratic form in $\mu$ that is again exact on cylinders and rectangles. On
  complements of rectangles it overshoots by up to 77% at $\rho=0.01$.
- **Pointwise rearrangement for the pairwise form of (M).** A sufficient condition for (M) is
  $\bar C_{11}+\bar C_{22}\ge\bar C_{12}+\bar C_{21}$, where
  $\bar C_{ij}=\iint\Phi(\rho\,T_y1_{A_i}+(1-\rho)T_yb_j)$. This holds numerically (30,000 pairs,
  min $+2.7\times10^{-9}$).
  - *Why it doesn't follow pointwise.* By supermodularity of $\Phi(a+b)$ it would follow if
    $(T_y1_{A_1}-T_y1_{A_2})(b_1-b_2)\ge0$ pointwise. That fails, and no coupling of rows repairs
    it, because the $y$-coupling is forced.
  - *Why convex order doesn't help.* The two posteriors differ by shrinking block means toward the
    global mean while keeping a block-dependent fluctuation. That would be a convex-order
    contraction only if the fluctuation were independent of the block. It is not, which is why
    (M) is specific to entropy, like SSCI itself.
- **Schur/AM–GM test on the second variation without using $\int\ell=0$.** With weight 1 it
  needs
  $s\int K(y,\cdot)+s\int K(\cdot,y)\le2\lambda_\mu(y)+\dots$. This fails at small $p$: near the
  top of the support of $\mu$, $s\int K\approx\ln(\rho/((1-\rho)p))$, while
  $2\lambda_\mu\approx2\ln(1/(1-\rho))$. The mean-zero constraint, and the fact that
  $\ell=S_\nu$ vanishes above $\operatorname{supp}\mu$, must be used.

## Precise obstruction and what remains open

- **The open step.** The whole two-coordinate problem, for every $q$ and the full noise range,
  now rests on hypothesis (M). It is a convexity statement about one probability measure on
  $[0,1]$, with three scalar parameters ($\rho$, $p$, and the direction).
  - What is needed is a proof that the jump term $2s\lambda_\mu\ell^2$ dominates the
    sign-indefinite kernel $K$ on mean-zero $\ell$. Alternatively, an information-theoretic proof
    of the set form: concatenating equal-mass sets along one coordinate does not raise noisy
    entropy above the average.
  - The `concat` numerics suggest the set form holds for arbitrary sets, not just staircases. A
    structural proof, for example a coupling or a data-processing argument specific to entropy,
    may exist, but I did not find one. Note that the concatenated noise
    $\rho I+(1-\rho)\mathbb E_{Z,X}$ is *not* a garbling of the block-preserving noise
    $\rho I+(1-\rho)\mathbb E_{X\mid Z}$.
- **Beyond $n=2$.** For $n\ge3$ the row law becomes a law on down-sets of $[0,1]^{n-1}$, and the
  rectangle/complement base cases no longer exhaust the extreme points. So this route does not
  directly extend.
- **Feasible next targets.**
  - (M) in a perturbative window. At leading order in $\rho$, $J$ is
    $\tfrac{\rho^2}{2p}(\operatorname{Var}_\mu H+\operatorname{Var}S_\mu)$. This is linear plus
    convex in $\mu$, but the window would depend on $p$.
  - An interval-arithmetic certificate of (M) for small grids, which gives SSCI on $[q]^2$ for
    small $q$. The m7mdd77 certificates already cover CK itself for $q\le12$.

## Verification

- **Script.** Run `python3 code/two_coordinate_mixing.py all` from `attempts/courtade-kumar-qary/`.
  It takes about 15 s. Modes: `identity`, `midpoint`, `hessian`, `chain`, `concat`. The Hessian
  and second-variation cross-checks above are also reproducible with it. The 60-digit re-check of
  the Nelder–Mead candidates used Python `decimal`; that code is not in the repository.
- **Lean.** No Lean code was added. Claim 3 composes with the existing Lean theorem
  `frozen_inequality_of_singleSet`, whose hypothesis `SingleSet q 2 r` is exactly SSCI on $[q]^2$.
- No independent reviewer has checked this attempt.

## References and novelty check

- In-repo prior work:
  - The single-set reduction and its compression lemma.
  - The Cartesian-fiber attempt, the source of the rectangle and complement base cases.
  - The noise-endpoint and small-case certificates.
- Literature: Courtade–Kumar (IEEE T-IT 2014); Kindler–O'Donnell–Witmer (arXiv:1506.03167); and
  the 2026 binary proofs listed in the problem file. None treats noisy entropy of planar sets as a
  functional of the row-mass law.
- I know of no prior statement of the row-law functional $J_\rho$ or of the
  concatenation-convexity hypothesis (M). My search was limited to these sources and my own
  knowledge, so the novelty claim is tentative.
