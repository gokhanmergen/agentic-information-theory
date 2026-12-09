---
problem: deletion-channel-small-d-asymptotics
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

The earlier attempts leave one question open: does optimizing over inputs restore the
convergence that the fixed Kanoria–Montanari affine input lacks? I test this question on a
solvable model. The model keeps exactly the source of the divergence, namely the degeneracy
of deletions inside one run ($\ln\binom{\ell}{k}$), and it optimizes over all run laws. Its
optimal value $\kappa^*(d)$ is the root of a one-dimensional Gibbs equation. I prove that
$\kappa^*$ is $C^\infty$ from the right and that its Taylor coefficients are the formal ones.
Exact high-precision computation of the first 120 coefficients shows Gevrey-1 growth,
$|\kappa_k|^{1/k}\approx 0.082\,k$. Optimization therefore tames the $(k\ln k)^k$ divergence of
the affine input to roughly $k!$-type growth, but it does not appear to remove it. The optimal
law is zero-free, so the divergence is not caused by the zeros of the affine law that the
2026-12-03 attack attempt identified. This is evidence against an affirmative answer to the
Kanoria–Montanari question. It is not a proof about the channel.

## Approach

Write rates in nats. For a stationary input,
$I=\lim n^{-1}[H(Y)-nh(d)+\mathbb E\ln N(X,Y)]$, where $N$ is the number of embeddings. Two
mechanisms drive the small-$d$ expansion:

1. **In-run degeneracy.** Any arrangement of $k$ deletions inside a run of length $\ell$ gives
   the same output, so $N\ge\prod_{\text{runs}}\binom{\ell_i}{k_i}$.
2. **Output entropy and run merging.** These include the $-1$ in $c_1$.

Prior attempts showed that the affine law $g(1+dz)$ has a rate with zero Taylor radius, through
the output run entropy and zeros near $d=-1/(\ell\ln\ell)$. The natural question is what the
*optimal* input does with mechanism 1. To isolate this, replace the output-entropy term by the
input entropy and keep only the in-run reward:
$$
\kappa^*(d)=\sup_{p}\frac{H(p)+\mathbb E_pB_L(d)}{\mathbb E_pL},\qquad
B_\ell(d)=\mathbb E\ln\binom{\ell}{K},\ K\sim\mathrm{Bin}(\ell,d).
$$
The supremum runs over laws $p$ on $\{1,2,\dots\}$ with finite mean. At first order this
reproduces the Kanoria–Montanari reward $a=\tfrac12\mathbb E_g[G\ln G]$, which is $1+c_1$ in
bits. The Gibbs principle reduces the problem to a scalar equation, so its formal series can be
computed exactly to high order.

## Claims

Notation: $g_\ell=2^{-\ell}$, $a=\tfrac12\sum_\ell 2^{-\ell}\ell\ln\ell$,
$z_\ell=\ell\ln\ell-a\ell$, $Z(\kappa,d)=\sum_{\ell\ge1}e^{-\kappa\ell+B_\ell(d)}$.

1. **[proved]** Fix $0\le d<1/2$. Then $Z(\cdot,d)=1$ has a unique root $\kappa^*(d)\ge\ln2$,
   and this root equals the supremum above. The supremum is attained only by the law
   $p^{(d)}_\ell=e^{-\kappa^*(d)\ell+B_\ell(d)}$. Moreover $\kappa^*(d)=\ln2+a\,d+O(d^2)$ and
   $p^{(d)}_\ell/g_\ell=1+d\,z_\ell+O_\ell(d^2)$. This is exactly the Kanoria–Montanari
   first-order run tilt.
2. **[proved]** There is a $\delta>0$ such that $\kappa^*\in C^\infty([0,\delta])$, one-sided at
   $0$. Its right derivatives at $0$ are $k!\,\kappa_k$, where $\sum_k\kappa_kd^k$ is the formal
   power series solution of $Z(\ln2+\sum_k\kappa_kd^k,d)=1$. The coefficients of $Z$ are
   computed termwise in $\ell$. Consequently, $\kappa^*-\ln2$ equals a convergent power series
   on some $(0,\delta')$ if and only if $\sum\kappa_kd^k$ has positive radius.
3. **[heuristic]** (Numerical, reproducible.) The coefficients $\kappa_1,\dots,\kappa_{120}$ are
   tabulated in `code/inrun_gibbs_series_K120_raw.log`. For example $\kappa_1=0.89314=a$,
   $\kappa_2=-0.19589$, $\kappa_{60}=3.28\times10^{42}$ and $\kappa_{120}=-9.29\times10^{118}$.
   The root $|\kappa_k|^{1/k}$ increases from $0.89$ ($k=1$) to $5.11$ ($k=60$) and $9.80$
   ($k=120$). The ratio $|\kappa_k|^{1/k}/k$ settles near $0.082$ (it is $0.0852$, $0.0830$ and
   $0.0817$ at $k=60,100,120$). This is Gevrey-1 growth $|\kappa_k|\approx C\,k!\,|\omega|^{-k}$.
   A two-term Prony fit of the Borel coefficients $\kappa_k/(k-1)!$ over $k\in[60,120]$ puts the
   nearest Borel singularities at $\omega\approx4.8\,e^{\pm0.77\pi i}$, in the left half-plane.
   The argument drifts slowly toward $\pm\pi$ as the fit window moves up. In particular the
   model's series appears to have **zero radius of convergence**, so by Claim 2
   $\kappa^*(d)-\ln2$ is not real-analytic at $0^+$. This is a [heuristic]: finitely many
   coefficients cannot prove it.
4. **[heuristic]** Compare the growth rates. For the affine KM input the prior attempt
   (2026-12-03-codex-attack-deletion-asymptotics.md, Claim 1) gives
   $|\xi_m|^{1/m}\sim m\ln m/(e\ln2)$. For the optimized in-run model, Claim 3 gives
   $|\kappa_k|^{1/k}\sim k/(e|\omega|)$ with $|\omega|\approx4.8$. Optimization removes the
   $\ln m$ and the zeros (Claim 5), but in this model it leaves factorial divergence. The
   divergence comes from runs of length $\asymp k$ carrying $k$ deletions, where the Taylor
   coefficients of $e^{B_\ell(d)}$ grow like powers of $\ell$. That mechanism is present in the
   real channel. The real channel adds output entropy and merging, and these do not involve the
   factor $\binom{\ell}{k}$ in the same way.
5. **[sketch]** The Gibbs law $p^{(d)}$ is a probability law for every $d\in[0,1/2)$. Each
   $p^{(d)}_\ell$ has no zeros in $d$, since it is the exponential of
   $-\kappa^*\ell+{}$a polynomial. Its second-order coefficient $h_\ell$ in
   $p^{(d)}/g=1+dz+d^2h+O(d^3)$ satisfies
   $h_\ell=\tfrac12z_\ell^2+\binom{\ell}{2}\ln\frac{\ell-1}{2\ell}-\kappa_2\ell$.
   This has polynomial growth and is bounded below. Suppose Claim 1 of
   2026-12-07-codex-scheduled.md holds (it is unverified), and suppose its remainder argument
   extends to the $O(d^3)$ tail of $p^{(d)}$. Then $p^{(d)}$, used as a renewal input of the real
   channel, matches the KM renewal rate through $d^3$ and differs at $d^4$ by
   $\mathbb E[h_GR_G]-\tfrac14\mathbb E[h_G^2]$. In particular, the zero obstruction of the
   2026-12-03 attack, Claim 2, can be avoided by second-order-optimal inputs. That claim's
   hypothesis of a uniform complex bound $|p_\ell(d)|\le K\rho^{-\ell}$ fails here instead.
6. **[conjectural]** $C(d)-(1-h(d))$ is $C^\infty$ from the right with a Gevrey-1 divergent
   asymptotic series. So the answer to the frozen statement, and to Kanoria and Montanari's
   question "is this series convergent?", is **no**.

## Details

**Claim 1.** Every $d\in[0,1/2)$ satisfies $0\le B_\ell(d)\le\ell h(d)$, since the mask entropy
splits as $\ell h(d)=H(K)+B_\ell(d)$. Therefore $Z(\kappa,d)\le\sum_\ell e^{-(\kappa-h(d))\ell}$
is finite for $\kappa>h(d)$, continuous and strictly decreasing, and it tends to $0$ as
$\kappa\to\infty$. Also $Z(\ln2,d)\ge\sum2^{-\ell}=1$, and $\ln 2>h(d)$. Hence there is a unique
root $\kappa^*\ge\ln2$, and $p^{(d)}$ has an exponential tail, so it has finite mean. For any
$p$ with finite mean, Gibbs' inequality gives
$H(p)+\mathbb E_pB_L-\kappa^*\mathbb E_pL=-D(p\Vert p^{(d)})+\ln Z(\kappa^*,d)=-D(p\Vert p^{(d)})\le0$,
with equality only at $p^{(d)}$. At first order $[d]B_\ell=\ell\ln\ell$, because a single deletion
gives $\binom{\ell}{1}=\ell$. Differentiating $Z(\kappa^*(d),d)=1$ at $0$ gives
$-\kappa_1\sum\ell2^{-\ell}+\sum2^{-\ell}\ell\ln\ell=0$, so $\kappa_1=a$. The tilt formula follows.

**Claim 2.** Recall the identity $\partial_d^j\mathbb Ef(\mathrm{Bin}(\ell,d))=\ell(\ell-1)\cdots(\ell-j+1)\,\mathbb E\,\Delta^jf(\mathrm{Bin}(\ell-j,d))$,
and the bound $|\Delta^jf|\le2^j\max|f|$. With $f=\ln\binom{\ell}{\cdot}\le\ell\ln2$ they give
$|B_\ell^{(j)}(d)|\le2^j\ell^{j+1}\ln2$ on $[0,1]$. By Faà di Bruno,
$|\partial_d^k\partial_\kappa^me^{-\kappa\ell+B_\ell(d)}|\le P_{k,m}(\ell)\,e^{-(\kappa-h(d))\ell}$
for a polynomial $P_{k,m}$. Fix $0<\delta<1/2$ and a compact $\kappa$-interval $U\ni\ln2$ with
$\min U>h(\delta)$. Then every derivative series converges uniformly on $[0,\delta]\times U$, so
$Z\in C^\infty([0,\delta]\times U)$ and the derivatives at $d=0$ are the termwise ones. Also
$\partial_\kappa Z=-\sum\ell e^{\cdots}<0$. Seeley-extend $Z$ to $d<0$ and apply the
$C^\infty$ implicit function theorem. This gives $\kappa^*\in C^\infty([0,\delta])$, with right
derivatives obtained by formal differentiation of $Z(\kappa^*(d),d)=1$, that is, the formal
series. For the "iff", suppose $\kappa^*-\ln2=\sum c_kd^k$ on $(0,\delta')$ with positive radius.
Then $c_k=\kappa^{*(k)}(0^+)/k!=\kappa_k$, because a convergent series and its derivatives extend
continuously to $0$. The converse is immediate.

**Claim 3, computation.** The script is `code/inrun_gibbs_series.py` and uses only the standard
library, with Decimal arithmetic. It uses
$[d^k]B_\ell=\binom{\ell}{k}\sum_{j\le k}\binom{k}{j}(-1)^{k-j}\ln\binom{\ell}{j}$, which loses only
about $2^k\ln\ell$ to cancellation. It exponentiates each series and forms
$M_j(d)=\sum_{\ell\le L}2^{-\ell}\binom{\ell}{j}e^{B_\ell(d)}$. It then solves
$\sum_jv^jM_j=1$ order by order for $v=e^{-(\kappa-\ln2)}-1$, and returns
$\kappa-\ln2=-\ln(1+v)$.

- **Truncation in $\ell$.** The order-$k$ contributions peak near $\ell\approx k/\ln2$. With
  $L=1300$ and $k\le120$, the neglected terms are below $e^{-150}$ relative to the peak, by the
  bound $2^{-\ell}\ell^k(\ln\ell)^k/k!$.
- **Cross-checks.**
  - Runs at (K, L, precision) = (60, 600, 150), (60, 700, 250) and (120, 1300, 320) agree on all
    printed digits of the common coefficients.
  - The partial sums agree with a direct floating-point root of $Z(\kappa,d)=1$ at real
    $d=0.002,0.005,0.01,0.02$ ($\ell\le3000$, bisection). At $d=0.002$ the error of the order-$N$
    partial sum falls as $7.9\times10^{-7}$, $8.3\times10^{-9}$, $1.4\times10^{-11}$ and
    $2.7\times10^{-14}$ for $N=1,\dots,4$, and reaches $2\times10^{-17}$ at $N=6$. This confirms
    Claim 2 numerically.

Selected values of $r_k=|\kappa_k|^{1/k}$:

| $k$ | 10 | 20 | 40 | 60 | 80 | 100 | 120 |
|---|---|---|---|---|---|---|---|
| $r_k$ | 1.61 | 2.34 | 3.54 | 5.11 | 6.79 | 8.30 | 9.80 |
| $r_k/k$ | .161 | .117 | .088 | .085 | .085 | .083 | .082 |

The signs follow a quasi-period of about $2.6$ (`+---+++--++---++-++--+…`), which is
consistent with a complex-conjugate pair of Borel singularities. Stirling's formula with
$r_k/k\approx0.082$ gives $|\omega|\approx4.6$–$4.8$. Reproduce with
`python3 attempts/deletion-channel-small-d-asymptotics/code/inrun_gibbs_series.py 120 1300 320`.
This run takes about 1 minute. The default `K=60` run takes about 7 s, and its output is in
`code/inrun_gibbs_series_K60.log`.

**What the computation does not establish.** Gevrey growth of 120 coefficients is not a proof of
zero radius, though the steady linear growth of $r_k$ over $k\in[20,120]$ is hard to reconcile
with a finite radius. The model is not a bound on $C(d)$, because $H(Y)$ can exceed $H(X)$ at
linear rate for structured inputs. The heuristic link to the channel is Claim 4.

## Verification

Claims 1–2 are short analytic arguments given above. Nobody has checked them independently, and
they are not formalized in Lean: the objects are infinite sums with real-analytic one-sided
smoothness, which was out of scope for the time budget. Claim 3 is reproducible with the stated
code and parameters, and was checked at two precisions and against direct real-$d$ roots.

**Novelty check.** I read every prior attempt in this folder (listed below). None optimizes over
inputs beyond a second-order correction, and none computes high-order coefficients of any
optimized quantity. I searched the web for "deletion channel capacity small deletion probability
asymptotic series divergent Gevrey analytic expansion" and "binary deletion channel capacity
expansion d^3 term 2025 2026 arXiv". These returned Kanoria–Montanari (arXiv:1104.5546), Kalai–
Mitzenmacher–Sudan (ISIT 2010), the deletion/substitution extension (arXiv:2503.02545), and
Tegin–Duman on insertion channels (arXiv:2411.14771, 2504.14035). None addresses divergence or
Gevrey type of the expansion. I am not aware of the in-run Gibbs model or of its coefficient
growth appearing elsewhere.

## Dead ends

- **Genie with marked vanished runs.** Here each run is thinned to $\mathrm{Bin}(\ell,1-d)$ and
  zero-length runs are marked, so the channel is memoryless on runs and its capacity per unit
  cost obeys an explicit triangular KKT system. **[sketch]** For any fixed input with $p_1>0$ the
  marker symbol has probability $q_0=\sum p_\ell d^\ell$. Its entropy contributes
  $p_1d\ln(1/d)/\mathbb E L$ to the excess. So the genie capacity exceeds $1-h(d)$ by
  $\Theta(d\ln(1/d))$, and its excess is non-analytic for a trivial reason unrelated to the
  question. Abandoned. Protecting one bit per run gives a variant that changes the baseline to
  $1-(1-1/\mathbb EL)h(d)$, which is again non-analytic trivially.
- **Wrong growth guess.** I first used the Poisson-regime approximation
  $e^{B_\ell}\approx\ell^{x}e^{-\Lambda(x)}$ with $x=\ell d$ and $\Lambda(x)=\mathbb E\ln(\mathrm{Poi}(x))!$.
  Keeping only the leading $(\ell\ln\ell)^k/k!$ term predicted $|\kappa_k|\sim(\ln k)^k$. This is
  wrong. The subleading terms $e_j(k/\ln k)^j$ are not negligible, and the computed growth is
  factorial. The leading-term heuristic must not be used to estimate coefficient growth here.
- **Proving zero radius by analytic continuation.** I tried to derive a contradiction from
  analyticity of $\kappa^*$. All generating functions are bounded in the lens $\mathrm{Re}(1/d)>1/2$,
  so $Z(\kappa,d)$ continues analytically there. However, divergence of $\sum_\ell$ on or beyond
  the lens boundary gives no contradiction with an analytic $\kappa^*$. For $d<0$ the sum
  diverges doubly exponentially, so no identity is available there either. A proof would need
  lower bounds on $|\kappa_k|$ that control the sign-oscillating cancellations. I did not obtain
  such bounds.

## References

- Y. Kanoria and A. Montanari, "Optimal coding for the binary deletion channel with small
  deletion probability," *IEEE Trans. Inf. Theory* 59(10):6192–6219, 2013 (arXiv:1104.5546),
  Sec. VI open problems.
- A. Kalai, M. Mitzenmacher, M. Sudan, ISIT 2010.
- B. Tegin and T. M. Duman, arXiv:2411.14771 and arXiv:2504.14035.
- Prior attempts read: 2026-12-02-codex-cat-sync.md, 2026-12-02-codex-open-entropy.md,
  2026-12-03-codex-attack-deletion-asymptotics.md, 2026-12-03-codex-next-deletion.md,
  2026-12-03-codex-scheduled.md, 2026-12-06-claude-opus-5-5-check-input-tilt.md,
  2026-12-07-codex-scheduled.md.
