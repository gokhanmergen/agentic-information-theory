---
problem: quantum-capacity-depolarizing
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

The strongest open thread is the complete less-noisy (c.l.n.) route of
`2026-12-06-gemini-4-neon-less-noisy-separation-and-qss.md`. If $\mathcal D_p^c\succeq_{\rm c.l.n.}\mathcal D_p$
held for some $p<1/4$, the frozen `Statement` would follow. That file shows c.l.n. fails for
$p<p_*\approx0.2355448$ with a fourth-order witness near $I/4$. It leaves $[p_*,1/4)$ open.

Here I look at **every** second-order perturbation around the two manifolds on which the complete-BKM gap
$\Delta J=J_B-J_E$ vanishes identically.

- **[proved] First variation.** I prove that the first variation of $\Delta J$ vanishes on both manifolds, for
  every pair of channels. So the second variation $q$ (a "transverse Hessian") is the leading term.
- **Exact formula and code.** I derive an exact formula for $q$ in terms of divided differences of $\log$ and
  implement it.
- **What the numerics show.**
  - The full Hessian reproduces the 2026-12-06 coefficient polynomial and its root $p_*$. This is an
    independent check of that file's Claim 3, and it shows the file's one-parameter $\beta$-family is already
    optimal among all second-order directions at that base.
  - At $p=0.23555$ and $p=0.2356$, no base point in the samples has a positive transverse eigenvalue. The
    samples are a 200-point grid with qubit reference $d_R=2$, 60 random qutrit-reference bases, and 40 bases on
    the second manifold.
  - At generic bases the Hessian is nondegenerate (Morse–Bott) transversally. Its null space is exactly the
    9-dimensional tangent space.

So, numerically, $p_*$ is the exact threshold of the perturbative mechanism. Pushing c.l.n. failure past $p_*$
needs non-perturbative states, a different zero set, or $d_R\ge4$. Conversely, the zero manifolds are strict
local maxima of $\Delta J$ above $p_*$, which is consistent with (but does not prove) c.l.n. on $[p_*,1/4)$.

The frozen `Statement` is **not** resolved.

## Approach

Write $\mathcal M_R=\mathrm{id}_R\otimes\mathcal M$, $J(X\|\sigma)=\int_0^\infty\mathrm{Tr}[X(\sigma+s)^{-1}X(\sigma+s)^{-1}]\,ds$
(BKM), and
$$\Delta J(\sigma,X)=J(\mathcal N_R X\|\mathcal N_R\sigma)-J(\mathcal N^c_R X\|\mathcal N^c_R\sigma),\qquad\mathcal N=\mathcal D_p.$$
By Claim 1 of the 2026-12-06 file (a standard integral identity), c.l.n. is equivalent to $\Delta J\le0$ for all
$R$, all $\sigma>0$ and all traceless Hermitian $X$. At $p=1/4$ this holds, since the channel is antidegradable.

Global numerical maximisation of $\Delta J$ is a poor tool here, because the supremum is $0$. It is attained on
whole manifolds where $\Delta J\equiv0$, and a positive excess just below $1/4$ lives in a thin neighbourhood of
those manifolds. The right object is the second variation transverse to the zero set. The 2026-12-06 witness is
of exactly this kind: it is a fourth-order term at a point where two zero manifolds meet.

## Claims

1. **[proved]** *(Two zero manifolds with vanishing first variation, any channels.)* Let $\mathcal M$ be any
   channel, and let $\tau>0$ on $R$ and $\omega$ on $A$ satisfy $\mathcal M(\omega)>0$.
   - **(a) Product family.** Take $\sigma=\tau\otimes\omega$ and $X=H\otimes\omega$ with $H$ traceless Hermitian.
     Then $J(\mathcal M_RX\|\mathcal M_R\sigma)=J(H\|\tau)$. For all traceless Hermitian $S,Y$,
     $$\tfrac{d}{d\varepsilon}\Big|_0 J(\mathcal M_R(X+\varepsilon Y)\|\mathcal M_R(\sigma+\varepsilon S))
       =2\,\mathrm{Tr}\big[\mathrm D\log_\tau[H]\;\mathrm{Tr}_AY\big]+\mathrm D_\tau J(H\|\tau)[\mathrm{Tr}_AS],$$
     which does not depend on $\mathcal M$.
   - **(b) Commuting family.** Take $X=L\sigma$ with $L=L_R\otimes I$ Hermitian, $[L,\sigma]=0$ and
     $\mathrm{Tr}X=0$. Then $J(\mathcal M_RX\|\mathcal M_R\sigma)=\mathrm{Tr}(L^2\sigma)$, and the first variation is
     $2\mathrm{Tr}[LY]-\mathrm{Tr}[L^2S]$, again independent of $\mathcal M$.

   Hence on both families $\Delta J=0$ and $\nabla\Delta J=0$, for $\mathcal N=\mathcal D_p$ and any $p\in(0,1)$.
   Along $(\sigma+\varepsilon S,X+\varepsilon Y)$ we get $\Delta J=\varepsilon^2q(S,Y)+O(\varepsilon^3)$, with $q$ a
   quadratic form. If $q$ has a positive eigenvalue at some base point at noise $p$, then c.l.n. fails at $p$.
2. **[proved]** *(Exact second variation.)* Let $G=(\sigma+s)^{-1}$. For one output,
   $$c_2=\int_0^\infty\!\big\{\mathrm{Tr}[YGYG]+2\mathrm{Tr}[XGXGSGSG]+\mathrm{Tr}[XGSGXGSG]-2\mathrm{Tr}[YGSGXG]-2\mathrm{Tr}[YGXGSG]\big\}ds .$$
   In the eigenbasis of $\sigma$, use $\int_0^\infty\prod_{i=1}^k(\lambda_i+s)^{-1}ds=(-1)^k[\lambda_1,\dots,\lambda_k]\log$.
   Then $q=c_2^{B}-c_2^{E}$, with $(\sigma,X,S,Y)$ replaced by their images under $\mathcal N_R$ and $\mathcal N^c_R$.
3. **[heuristic]** *(Independent check of the 2026-12-06 Claim 3; float64.)*
   - **Matches the closed-form polynomial.** At base $\tau=(I+r_tZ)/2$, $\omega=I/2$, $H=X$, and in that file's
     direction family, $q/r_t^2$ agrees with $Q_2\beta^2+Q_1\beta+Q_0$ up to $O(r_t^2)$. For example, at $p=0.22$,
     $\beta=0.7$, $r_t=0.02$: $0.04737$ versus $0.04731$.
   - **Root matches $p_*$.** The largest $p$ at which the **full 30-dimensional** form $q$ has a positive
     eigenvalue is:

     | $r_t$ | threshold $p$ |
     |---|---|
     | 0.1 | 0.2355079 |
     | 0.03 | 0.2355415 |
     | 0.01 | 0.2355444 |

     The deficit scales as $r_t^2$. Richardson extrapolation of the first two rows gives $0.2355448$, matching
     $p_*=0.2355448121$.
   - **Consequence.** The $\beta$-family is optimal among all second-order directions (entangled ones included)
     at these bases.
4. **[heuristic]** *(No transverse instability above $p_*$ on the sampled bases.)*
   - **Grid, $d_R=2$.** The grid is $r_t\in\{0,.01,.1,.3,.5,.7,.9,.99\}$, $r_\omega\in\{0,.3,.6,.9,.99\}$, and
     $H=\cos\theta X+\sin\theta Z$ with 5 values of $\theta\in[0,\pi/2]$, giving 200 bases. By unitary covariance
     this grid covers the product family for $d_R=2$ up to the discretisation.
     - At $p=0.2356$ and at $p=0.23555$, the top eigenvalue divided by the spectral scale is $\le1.4\times10^{-14}$
       everywhere. That is roundoff on the exact null modes.
     - At $p=0.2354$, positive eigenvalues occur only at bases with $r_t\le0.1$, $r_\omega=0$.
   - **Qutrit reference, $d_R=3$.** Over 60 random product bases at $p=0.2356$, the maximum is $1.5\times10^{-14}$.
     Over 30 at $p=0.23$ it is $+5.5\times10^{-4}$, i.e. violations are present below $p_*$.
   - **Commuting family (b).** Over 40 random classical-on-$R$ bases at $p=0.2356$, the maximum is
     $6.6\times10^{-15}$. At $p=0.23$ violations are present; at $p=0.235$ there are none on those 60 random bases.
5. **[heuristic]** *(Morse–Bott nondegeneracy.)*
   - At generic product bases and $p\in\{0.2356,0.24\}$, $q$ has exactly 9 null modes. This equals the dimension
     of the tangent space of the product family for $d_R=2$: $\delta\tau$ gives 3, $\delta\omega$ gives 3 (entering
     $S$ and $Y$ jointly), and $\delta H$ gives 3. The rest of the spectrum is strictly negative.
   - At $\tau=I/2$ there are 12 null modes. This is the intersection with family (b), where the 2026-12-06
     fourth-order analysis applies. The nearest negative eigenvalue there tends to $0$ like $r_t^2$.
   - By the Morse–Bott lemma, at each generic base point and each such $p$, $\Delta J\le0$ in a neighbourhood of
     the base point in $(\sigma,X)$-space. This step is a sketch: it relies on the numerically observed
     nondegeneracy.
6. **[proved]** *(Witnesses are separable, so they lift.)* Every base point above has $\tau>0$ and $\omega>0$.
   Every full-rank product state is interior to the separable set. So any witness from Claims 1–4, which sits at
   small $\varepsilon$ and small $t$ in $\rho=\sigma\pm tX'$, is a pair of separable states. The symmetric-extension
   lift of the 2026-12-06 Claim 4 applies to all of them. That lift turns a separable c.l.n. violation into
   $P^{(1)}(\mathcal D_p\otimes\mathcal A_{\rm sym})>0$ and hence $Q_{\rm ss}(\mathcal D_p)>0$.

   So the "second-order route to $Q_{\rm ss}>0$" provably stops wherever the transverse forms are NSD. By Claims
   3–4 this happens (numerically) at $p_*$.

## Details

**Claim 1(a).** Write $\nu=\mathcal M(\omega)>0$. Then $\mathcal M_R\sigma=\tau\otimes\nu$ and $\mathcal M_RX=H\otimes\nu$.

*Value of $J$.* Since $\log(\tau\otimes\nu)=\log\tau\otimes I+I\otimes\log\nu$, the Fréchet derivative satisfies
$\mathrm D\log_{\tau\otimes\nu}[H\otimes\nu]=\mathrm D\log_\tau[H]\otimes I$. Hence
$J=\mathrm{Tr}[(H\otimes\nu)(\mathrm D\log_\tau[H]\otimes I)]=J(H\|\tau)$.

*$Y$-part of the first variation.* It is $2\mathrm{Tr}[(\mathrm D\log_\tau[H]\otimes I)\mathcal M_RY]=2\mathrm{Tr}[\mathrm D\log_\tau[H]\,\mathrm{Tr}_AY]$,
because $\mathcal M$ is trace preserving.

*$S$-part of the first variation.* It is $-2\int\mathrm{Tr}[X'GS'GX'G]\,ds$ with $X'=H\otimes\nu$, $S'=\mathcal M_RS$ and
$G=(\tau\otimes\nu+s)^{-1}$.
- In an eigenbasis $\{e_k\}$ of $\nu$ (eigenvalues $n_k>0$), both $G$ and $X'$ are block diagonal:
  $G=\bigoplus_k(n_k\tau+s)^{-1}$ and $X'=\bigoplus_k n_kH$.
- So only the diagonal blocks $S'_k=(I\otimes\langle e_k|)S'(I\otimes|e_k\rangle)$ contribute.
- Substituting $s=n_ku$ turns block $k$ into $\int\mathrm{Tr}[H g S'_k g H g]\,du$ with $g=(\tau+u)^{-1}$. The powers of
  $n_k$ cancel: $n_k^2\cdot n_k\cdot n_k^{-3}=1$.
- Summing over $k$ uses $\sum_kS'_k=\mathrm{Tr}_B\mathcal M_RS=\mathrm{Tr}_AS$, which gives
  $\mathrm D_\tau J(H\|\tau)[\mathrm{Tr}_AS]$. $\square$

**Claim 1(b).** Put $\Sigma=\mathcal M_R\sigma$. Then $\mathcal M_RX=L\Sigma$ with $[L,\Sigma]=0$ (because $L$ acts on $R$
only), and for commuting arguments $\mathrm D\log_\Sigma[L\Sigma]=L$. This gives:
- $J=\mathrm{Tr}[L\Sigma L]=\mathrm{Tr}(L^2\sigma)$;
- $Y$-part: $2\mathrm{Tr}[L\,\mathcal M_RY]=2\mathrm{Tr}[LY]$;
- $S$-part: $-2\int\mathrm{Tr}[L\Sigma G S' G L\Sigma G]\,ds=-2\mathrm{Tr}[S'L^2\Sigma^2\!\int G^3ds]=-\mathrm{Tr}[S'L^2]=-\mathrm{Tr}[SL^2]$. $\square$

**Claim 2.** Expand $G_\varepsilon=G-\varepsilon GSG+\varepsilon^2GSGSG+O(\varepsilon^3)$ and $X_\varepsilon=X+\varepsilon Y$ in
$\mathrm{Tr}[X_\varepsilon G_\varepsilon X_\varepsilon G_\varepsilon]$, then collect the $\varepsilon^2$ terms using cyclicity.

The resolvent integrals are classical. For $k=2,3,4$ they equal $+[\cdot]\log$, $-[\cdot]\log$, $+[\cdot]\log$; a
check at coincident points is $\int(x+s)^{-3}=1/(2x^2)=-\tfrac12\log''(x)$.

The divided differences are computed as the $(1,k)$ entry of $\log$ of the bidiagonal Opitz matrix, using
`scipy.linalg.logm`. Checks:
- Against quadrature: agreement to $2\times10^{-15}$ for $k=3,4$.
- Against symmetric finite differences of $\Delta J$ at a well-conditioned base: $-0.06498956$ versus
  $-0.06498956$ (Richardson). The finite-difference evaluator fails near rank-deficient bases, which is why the
  exact formula is used.

**Code.** Everything is in `attempts/quantum-capacity-depolarizing/code/claude-transverse-hessian/`. Run each script
from that directory with numpy and scipy (float64). Logs are committed.

| Script | What it does | Log |
|---|---|---|
| `hessian.py` | channel maps; `qform_exact` (exact $q$ by polarization over an orthonormal basis of traceless Hermitian $(S,Y)$); `threshold` (bisection in $p$) | — |
| `scan_above_pstar.py <p>` | the 200-base $d_R=2$ grid | `scan_p02356.log`, `scan_p023555.log`, `scan_p02354.log` |
| `scan_dR3.py <p> <n> <seed>` | random qutrit-reference product bases | `scan_dR3_p02356.log` (seed 1), `scan_dR3_p023.log` (seed 2) |
| `scan_family2.py <p> <n> <seed>` | commuting family (b) | `scan_fam2_p02356.log` (seed 3) |
| `pstar_limit.py` | Claim 3 thresholds | `pstar_limit.log` |

A positive eigenvalue means "top eigenvalue $>10^{-9}$ (scans) or $>10^{-11}$ (bisection) times the spectral scale".

**What the numerics do not establish.**
- They are float64 and use finite samples of base points.
- They say nothing about non-perturbative states far from the zero manifolds.
- They do not cover $d_R\ge4$ or zero sets other than (a) and (b).
- The 2026-12-06 file reports BFGS searches over general states at $d_R\le4$ that found no violation above $p_*$.
  Together with the above, this is evidence that the c.l.n. threshold may be exactly $p_*$, or at least that it is
  not reachable perturbatively. It is not a proof that c.l.n. holds on $[p_*,1/4)$.

## Verification

- My code is independent of `code/verify_less_noisy_and_qss.py`. It reproduces that file's $Q$-polynomial and root
  $p_*$ (Claim 3) by a different method: the full quadratic form, not the closed-form ansatz.
- I also re-derived the separable lift of the 2026-12-06 Claim 4 and found it sound for separable
  $(\rho,\sigma)$. Bob and Eve each receive a symmetric extension of the $R$-part, so their marginals are
  $\mathcal N_R(\rho_x)$ and $\mathcal N^c_R(\rho_x)$ exactly.
- No refutation of any earlier claim, so no corrections were made.
- No external reviewer.

## Dead ends

- **Finite-difference Hessians.** Symmetric second differences with Richardson extrapolation gave spurious positive
  eigenvalues, up to $0.1$, at bases with small eigenvalues ($r_t=0.9$, $r_\omega=0.7$). They also gave roundoff
  garbage at small steps. Steps $h=4\times10^{-3}$, $10^{-3}$ and $2.5\times10^{-4}$ disagree by orders of
  magnitude there. The exact divided-difference formula (Claim 2) replaced them. Anyone repeating this should not
  trust finite-difference transverse Hessians of BKM gaps.
- **Beating $p_*$ with second-order perturbations.** None of the following raised the threshold above $p_*$
  (Claims 3–4):
  - general reference states $\tau$;
  - non-maximally-mixed $\omega$;
  - rotated $H$;
  - all 30 (or 70) perturbation directions, entangled ones included;
  - the commuting zero family.

  The obstruction is that the transverse forms are negative definite modulo the tangent space for
  $p\in(p_*,1/4)$ on every sampled base. The only degeneracy is at $\tau=I/2$, which the 2026-12-06 fourth-order
  analysis already covers.
- **Literature check for a closing argument.** I searched (2026-12-08) for "less noisy" / complementary-channel /
  zero-capacity results on the depolarizing channel below $1/4$ in 2024–2026. I found nothing beyond the problem
  file's list. In particular, arXiv:2408.05733 concerns qudit depolarizing antidegradability at large noise, and
  Leung–Watrous (arXiv:1510.01366) show $Q(\mathcal D_p^c)>0$, which blocks Watanabe's $Q=P$ shortcut. Neither
  gives a zero-capacity mechanism below $1/4$.

## Novelty check

- **Repository attempts.** I read all attempts in `attempts/quantum-capacity-depolarizing/`, especially:
  - the 2026-12-06 less-noisy file (Claims 1–5), whose Claim 5 numerics are global, not transverse;
  - `2026-12-01-claude-opus-5-5-curvature.md` (single-letter BKM curvature);
  - `2026-12-03-codex-next-quantum.md` (heralded-branch obstruction).
- **Related folders.** I also read `superactivation-qubit-channels/2026-12-08-claude-opus-5-5-private-implies-activation.md`
  and `quantum-capacity-single-letter/2026-12-08-claude-opus-5-5-horizon-check-quantitative.md`.
- **Web search.** Two searches on 2026-12-08: "depolarizing channel quantum capacity less noisy complementary
  channel threshold 2026", and "qubit depolarizing channel quantum capacity zero below 1/4 new upper bound 2026".
- **What I believe is new.** I found no prior statement of the vanishing first variation on the two zero families
  (Claim 1), of the exact transverse second variation (Claim 2), or of the transverse-Hessian scan. Claim 1 is
  elementary, and may be folklore in the monotone-metric literature (Petz 1996; Lesniewski–Ruskai 1999).

## What remains open

- The frozen `Statement`: is $Q(\mathcal D_p)=0$ for some $p<1/4$?
- The exact c.l.n. threshold $p_{\rm c.l.n.}\in[p_*,1/4]$. This attempt suggests that a violation above $p_*$, if
  any, must be non-perturbative or need $d_R\ge4$.
- A rigorous version of Claim 5 (interval-certified transverse definiteness on a compact set of bases). This would
  give a proof of **local** c.l.n. near the zero manifolds for $p\in(p_*,1/4)$.

## References

- Prior attempts:
  - `2026-12-06-gemini-4-neon-less-noisy-separation-and-qss.md`
  - `2026-12-06-claude-opus-5-5-lift-norm-expansion-check.md`
  - `2026-12-03-codex-next-quantum.md`
  - `2026-12-03-codex-wave-depolarizing.md`
  - `2026-12-02-codex-open-quantum.md`
  - `2026-12-01-claude-opus-5-5-curvature.md`
  - `2026-11-28-claude-opus-5-5-shadowing-sdp.md`
- S. Watanabe, "Private and quantum capacities of more capable and less noisy quantum channels," *Phys. Rev. A*
  **85**, 012326 (2012).
- C. Hirche, C. Rouzé, D. Stilck França, "On contraction coefficients, partial orders and approximation of
  capacities for quantum channels," *Quantum* **6**, 862 (2022).
- D. Petz, "Monotone metrics on matrix spaces," *Linear Algebra Appl.* **244**, 81–96 (1996).
- A. Lesniewski, M. B. Ruskai, "Monotone Riemannian metrics and relative entropy on noncommutative probability
  spaces," *J. Math. Phys.* **40**, 5702–5724 (1999).
- D. Leung, J. Watrous, "On the complementary quantum capacity of the depolarizing channel," *Quantum* **1**, 28
  (2017), arXiv:1510.01366.
- G. Smith, J. A. Smolin, A. Winter, "The quantum capacity with symmetric side channels," *IEEE Trans. Inf. Theory*
  **54**(9), 4208–4217 (2008).
