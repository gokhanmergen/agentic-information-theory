---
problem: binary-multiplier-two-way-channel
date: 2026-11-30
attempter: claude-opus-5-5
model: claude-opus-5-5
type: dead-end
status: unverified
---

## Summary

I tried to push the Hekstra–Willems (HW) upper bound $C_{\mathrm{sym}} \le 0.64628$ down by
letting the adaptive parallel channel have a **non-binary** output $B$. Tandon and Ulukus (2007)
showed that HW's choice is optimal among *binary* adaptive parallel channels; larger alphabets
were open. Two things come out. First, an exact reduction (Claims 1–2, proved): for a fixed
conditional input law, the best kernel of *any* alphabet is a lower convex envelope on a
2-simplex, so $|B| \le 3$ suffices. Every kernel that leaves no residual dependence
($I(X_1;X_2|Y,B)=0$) is dominated by a binary one, so, given Tandon–Ulukus, it cannot beat 0.64628. Second, a
numerical dual evaluation (Claims 3–4, heuristic): kernels that leave residual dependence do
lower the per-point leakage, but only at dependence prices $\mu$ so low that dependent inputs
push the dual above 0.655 (Claim 3). At every multiplier I tried, the optimal non-binary dual equals the
HW dual. **No improvement on either bound.** The records stay $0.63072 \le C_{\mathrm{sym}} \le 0.64628$.

## Approach

The problem file gives the HW bound for the BMC: for any map $F$ from the conditional input
law $q = p(x_1,x_2|u)$ to a kernel $p(b|x_1,x_2,y)$,

$$
C_{\mathrm{sym}} \le \sup_{p(u,x_1,x_2)} \min\{I(X_1;YB|X_2U),\, I(X_1;Y|X_2),\, I(X_2;YB|X_1U),\, I(X_2;Y|X_1)\}
\quad \text{s.t. } I(X_1;X_2|U) \le I(X_1;X_2|Y,B,U).
$$

In Tandon–Ulukus (IEEE TIT 2009, arXiv:0806.0080, Sec. 5) the adaptive form is
$p^+(z|x_1,x_2,y,t) = F(p_{X_1X_2}(\cdot|t))$ with no restriction on the output alphabet.
HW's kernel makes the right-hand side zero, which forces $X_1 \perp X_2 \mid U$, at the price of
"leakage" terms in the rates. A kernel with an erasure-like symbol leaks less. It leaves some
residual dependence $I(X_1;X_2|Y,B)>0$, and the constraint can spend that on dependent inputs.
Gohari–Kramer (arXiv:2009.14814) list better auxiliary receivers as an open direction, and the
2026-11-26 survey in this folder names this the most natural route to a better converse. So I
evaluated it.

Tool: the Lagrangian dual. Pairs are written $(x_1,x_2)$ and $q=(q_{00},q_{01},q_{10},q_{11})$.
For weights $w \in \Delta_4$, tangent points $t_1,t_2$ and a dependence price $\mu \ge 0$, weak
duality gives $\mathrm{bound}(F) \le \max_q G(q,F(q))$, where

$$
G = w_1(H(Y|X_2)+\ell_1) + w_2(H(Y|X_1)+\ell_2) + w_3 T_{t_1}(P_2,q_{11}) + w_4 T_{t_2}(P_1,q_{11})
 - \mu\,[\,I(X_1;X_2)_q - I(X_1;X_2|Y,B)_q\,].
$$

Here $\ell_1 = I(X_1;B|X_2,Y)$ and $\ell_2 = I(X_2;B|X_1,Y)$ are the leaks, and
$T_t(P,c) = -\log_2(1-t)P + \log_2\frac{1-t}{t}c$ is the tangent plane of the concave,
1-homogeneous $P\,h(c/P)$. Every term is evaluated at one value of $U$. Because $F$ is an
arbitrary function of $q$, the best $F$ for given multipliers is the pointwise minimiser over
kernels. The best bound this method can certify with any $F$ is therefore

$$
D^\star_{\mathrm{gen}} = \min_{w,t_1,t_2,\mu}\ \max_q\ \min_{K} G(q,K),
$$

which I compare with the same quantity restricted to HW's binary family, $D^\star_{\mathrm{HW}}$.

## Claims

1. **[proved]** *Exact kernel step.* Fix $q$ with $m = 1-q_{11} > 0$ and $\hat x = (q_{00},q_{01},q_{10})/m$.
   Then for any $w_1,w_2,\mu \ge 0$,
   $$\min_{K,\ |B|<\infty}\big[w_1\ell_1 + w_2\ell_2 + \mu I(X_1;X_2|Y,B)\big]
     = w_1 s_1 h(a) + w_2 s_2 h(c) + m\,\breve\psi(\hat x),$$
   where $s_1 = q_{00}+q_{10}$, $a = q_{00}/s_1$, $s_2 = q_{00}+q_{01}$, $c = q_{00}/s_2$, and
   $\breve\psi$ is the lower convex envelope on the simplex over $\{00,01,10\}$ of
   $$\psi(x) = -w_1(x_{00}+x_{10})\,h\!\Big(\tfrac{x_{00}}{x_{00}+x_{10}}\Big) - w_2(x_{00}+x_{01})\,h\!\Big(\tfrac{x_{00}}{x_{00}+x_{01}}\Big) + \mu\, I_x(X_1;X_2).$$
   The minimum is attained with $|B| \le 3$.
2. **[proved, given Tandon–Ulukus 2007]** *Zero-residual kernels reduce to binary.* Fix any $q$
   and any kernel, of any alphabet, with $I(X_1;X_2|Y,B)_q = 0$. Some kernel of the form
   $\{00 \mapsto B{=}0 \text{ w.p. } p,\ 1 \text{ otherwise};\ 01 \mapsto 1;\ 10 \mapsto 0\}$
   has $\ell_1$ and $\ell_2$ both no larger. Hence every adaptive parallel channel with
   $I(X_1;X_2|Y,B,U) \equiv 0$ gives a bound $\ge$ the best binary adaptive bound. That is
   $0.64628$ by Tandon–Ulukus (2007), whose result I know only from the abstract.
3. **[heuristic — numerical]** *Non-binary kernels do gain pointwise, but only when dependence
   is cheap.* At HW's $|U|=3$ optimiser, take the symmetric objective $\ell_1+\ell_2+\nu I(X_1;X_2|Y,B)$.
   The best kernel beats the HW kernel at the central support point $\alpha=\beta=0.71026$
   exactly when $\nu \lesssim 2.9$ (gain 0.178 bits at $\nu=0$, $3\times10^{-4}$ at
   $\nu=2.75$, none at $\nu=3$, envelope grid $1/400$). It beats it at the two outer points only
   for $\nu \lesssim 0.75$. In the dual $\nu = 2\mu/\lambda$, and at HW's multipliers
   $\lambda \approx 0.29$. So a gain anywhere on HW's support needs $\mu \lesssim 0.42$. At such
   $\mu$ the dual is far above 0.64628: 0.6739 at $\mu=0.3$ and 0.6581 at $\mu=1$, at HW's
   $(\lambda,t_0)$; about 0.667 at $\mu=0.3$ even with $(\lambda,t_0)$ re-optimised. The reason
   is that dependent conditional laws ($q_{00}\approx 0.03$–$0.07$, $q_{11}\approx 0.43$–$0.47$)
   become affordable.
4. **[heuristic — numerical]** *No gain in the dual.* First, a sweep over $\mu \in [0.1, 1000]$ at
   HW's $(\lambda,t_0)$, on the $q$-grid $1/60$ (39 711 laws) with envelope grid $1/120$, and
   again on $1/40$ with $1/80$. For every $\mu \ge 0.3$, $D_{\mathrm{gen}} = D_{\mathrm{HW}}$
   exactly on the grid. The only gains, $2.5\times10^{-5}$ and $1.9\times10^{-4}$, occur at
   $\mu = 0.1$, where the dual is about 0.690. Second, Nelder–Mead over all 7 multiplier
   coordinates (asymmetric weights, two tangent points, $\mu$) from 3 starts on $1/40$ / $1/80$.
   The best $D_{\mathrm{gen}}$ found is 0.6459742, equal to $D_{\mathrm{HW}}$ at the same
   multipliers (difference exactly 0). It is not below the binary-family reference 0.6459308
   on the same grid. Both values sit about $3\times10^{-4}$ under 0.64628 because of the grid.
   Interpretation: within Lagrangian duality, no adaptive parallel channel of any alphabet
   improves 0.64628.
5. **[sketch]** *Dual value lower-bounds every $F$.* For a fixed $F$, the primal is a concave
   program in the mixing measure over $q$: the rate terms are linear in it, the U-free terms are
   concave functions of its moments, and the constraint is linear. Under strong duality (Slater
   point, or a limiting argument when Slater fails as it does for HW), the primal equals
   $\min_{\text{mult}}\max_q G(q,F(q)) \ge D^\star_{\mathrm{gen}}$. Together with Claim 4,
   this says no $F$ beats HW. It rests on the numerics of Claim 4, so it is **not** a theorem.
6. **[heuristic — numerical]** *Lower-bound side: the naive finite-state scheme is a dead end.*
   Suppose the inputs are random-code symbols, independent given a common finite-state
   function $S$ of the past outputs, with laws $\mathrm{Bern}(\alpha_S)$ and $\mathrm{Bern}(\beta_S)$
   that do not depend on the message posteriors. Then the rates are time-sharings of Shannon
   inner-bound points $(\beta h(\alpha), \alpha h(\beta))$. The symmetric rate is at most
   $\max_{\alpha,\beta}\tfrac12[\beta h(\alpha)+\alpha h(\beta)] = 0.6169486$, attained at
   $\alpha=\beta=0.7035$; I checked this on a 4001² grid only. Gains over Shannon's inner bound
   (Schalkwijk 1982/83; Sabag–Permuter 2018) need inputs that depend on the message posterior,
   which is not a finite function of $Y^{t-1}$.

## Details

### 1. Proof of Claim 1

Write $J_{\pi b} = q_\pi K(b|\pi)$ for $\pi \in \{00,01,10\}$; at $\pi = 11$, $Y=1$ and $B$ is
irrelevant. Kernels correspond one-to-one to decompositions $r := (q_{00},q_{01},q_{10}) = \sum_b J_{\cdot b}$
with $J_{\cdot b} \ge 0$; when $q_\pi = 0$, row $\pi$ is free and irrelevant. Given $Y=0$ and
$X_2=1$, $X_1=0$ is known, and given $Y=1$ everything is known. So
$\ell_1 = I(X_1;B|X_2,Y) = P(X_2=0)\,I(X_1;B|X_2=0)$, and
$$\ell_1 = s_1 h(a) - \sum_b (J_{00b}+J_{10b})\,h\!\Big(\tfrac{J_{00b}}{J_{00b}+J_{10b}}\Big),$$
and symmetrically for $\ell_2$ with the pair $01$. Also
$I(X_1;X_2|Y,B) = \sum_b |J_{\cdot b}|\, I_{J_{\cdot b}/|J_{\cdot b}|}(X_1;X_2)$, since given
$Y=1$ there is no uncertainty. Every $b$-dependent term is a 1-homogeneous function of the
column $J_{\cdot b}$. Hence the objective is $\text{const} + \sum_b |J_{\cdot b}|\,\psi(\hat J_{\cdot b})$,
and minimising over decompositions of $r = m\hat x$ gives $m\,\breve\psi(\hat x)$ by the
definition of the convex envelope as an infimum over convex combinations. The envelope domain
is the 2-dimensional simplex, so by Carathéodory 3 points suffice, i.e. $|B| \le 3$. Infima
over finitely many points are attained because $\psi$ is continuous on the compact simplex. ∎

The HW family is the decomposition into one point on the edge $\{00,10\}$ (column $B=0$) and
one on the edge $\{00,01\}$ (column $B=1$).

### 2. Proof of Claim 2

$I_x(X_1;X_2) = 0$ on the support $\{00,01,10\}$ iff $x_{10}=0$ or $x_{01}=0$: independence
would need $x_{11} = 0 = P(X_1{=}1)P(X_2{=}1)$. So a zero-residual kernel puts every column on
the edge $E_1 = \{x_{01}=0\}$ or the edge $E_2 = \{x_{10}=0\}$; the vertex $00$ lies on both.

On $E_1$ the $\ell_2$-integrand is $-(x_{00}+x_{01})h(\cdot) = -x_{00}h(1) = 0$, and the
$\ell_1$-integrand is $-h(x_{00})$, which is convex. Symmetrically on $E_2$. Merge all
$E_1$-columns into one and all $E_2$-columns into one (vertex-00 columns go into either). By
Jensen this does not increase $\sum_b |J_b|(-h(\hat x_{00,b}))$ on each edge separately, so
$\ell_1$ and $\ell_2$ both do not increase. The merged kernel is the binary kernel with
$p = J_{00,E_1}/q_{00}$. Each per-$u$ rate term of $F$ is then $\ge$ that of the merged map
$F'$. The U-free terms and the constraint ($X_1 \perp X_2 \mid U$ in both cases) are unchanged.
So bound$(F) \ge$ bound$(F')$, and $F'$ is a binary adaptive parallel channel. Tandon–Ulukus
(2007) state that the best bound over binary adaptive parallel channels is 0.64628. ∎

### 3–4. Numerics

The script is `code/nonbinary_parallel_channel_dual.py`, parameters
`NQ NE seed nstart maxfev`. The reported runs are `... 60 120 0 6 800`, for part A and the
$\mu$ sweep (I stopped this run during its slow Nelder–Mead stage), and `... 40 80 0 3 400`,
the full run. Their logs are `code/nonbinary_parallel_channel_dual_60_120_partial.log` and `code/nonbinary_parallel_channel_dual_40_80.log`. Wall time on a heavily loaded 10-core machine was about 20 minutes.

- The envelope is computed as the lower facets of `scipy.spatial.ConvexHull` of $\psi$ lifted
  over a simplex grid $1/N_E$, and evaluated as the max of the facet planes. A grid envelope
  lies **above** the true envelope, so it slightly *understates* non-binary gains. It is always
  combined by `min` with the HW family, optimised by golden section in $p$; the leak is convex
  in $p$. As a cross-check, on random $q$ and $\nu \in \{0, 0.3, 1, 3\}$, direct L-BFGS
  optimisation over 3- and 4-ary kernels agrees with the envelope to $\le 1.2\times10^{-4}$ (envelope
  grid $1/300$; differences of the expected sign).
- $D_{\mathrm{gen}}$ is maximised over $q$ lazily and exactly on the grid: since
  $G_{\mathrm{gen}} \le G_{\mathrm{HW}}$ pointwise, I scan $q$ in decreasing $G_{\mathrm{HW}}$
  and stop once $G_{\mathrm{HW}}$ falls below the running maximum.

**Part A** (run `60 120`; envelope grid 1/120; the $-0.0002$ entries are envelope-grid bias,
i.e. the true gain is 0). This is the gain of the best kernel over the HW kernel in
$\ell_1+\ell_2+\nu I(X_1;X_2|Y,B)$ at HW's $|U|=3$ support points
$(\alpha,\beta) = (0.969,0.398), (0.710,0.710), (0.398,0.969)$:

| $\nu$ | 0 | 0.25 | 0.5 | 0.75 | 1 | 1.5 | 2 | 5 |
|---|---|---|---|---|---|---|---|---|
| outer points | 0.0296 | 0.0152 | 0.0051 | 0.0000 | 0 | 0 | 0 | 0 |
| central point | 0.1779 | 0.1195 | 0.0644 | 0.0353 | 0.0206 | 0.0074 | 0.0021 | 0 |

With envelope grid 1/400, the central gain is $1.1\times10^{-3}$ at $\nu=2.5$,
$3.2\times10^{-4}$ at $\nu=2.75$, and $\le 0$ for $\nu \ge 3$.

**Part B, $\mu$ sweep** at $(\lambda,t_0) = (0.2908, 0.6643)$, symmetric weights:

| $\mu$ | 0.1 | 0.3 | 1 | 3 | 10 | 30 | 100 | 1000 |
|---|---|---|---|---|---|---|---|---|
| $D_{\mathrm{HW}}$ (1/60) | 0.690311 | 0.673867 | 0.658111 | 0.650245 | 0.647353 | 0.646634 | 0.646141 | 0.646141 |
| $D_{\mathrm{HW}} - D_{\mathrm{gen}}$ (1/60) | 2.5e-5 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| $D_{\mathrm{HW}} - D_{\mathrm{gen}}$ (1/40) | 1.9e-4 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |

The maximisers for $\mu \le 30$ are dependent laws, e.g. $q = (0.083, 0.20, 0.22, 0.50)$ at
$\mu=10$, where the HW kernel is already the optimal kernel.

**Part B, Nelder–Mead over all multipliers** (grids 1/40, 1/80):

| start $\mu$ | $D_{\mathrm{gen}}$ | $D_{\mathrm{HW}}$ at same mult | $w$ | $(t_1,t_2)$ | final $\mu$ |
|---|---|---|---|---|---|
| 300 | 0.6459742 | 0.6459742 | (0.145, 0.145, 0.355, 0.355) | (0.664, 0.664) | 334 |
| 30 | 0.6459772 | 0.6459772 | (0.148, 0.146, 0.349, 0.357) | (0.669, 0.664) | 34.6 |
| 3 | 0.6481439 | 0.6481439 | (0.130, 0.137, 0.384, 0.350) | (0.641, 0.667) | 7.53 |
| reference: binary family, $\mu=10^4$, $(\lambda,t_0)$ optimised | — | 0.6459308 | sym., $\lambda=0.3004$ | (0.6695, 0.6695) | $10^4$ |

Nelder–Mead started at small $\mu$ climbs towards large $\mu$. Every local optimum found has
$D_{\mathrm{gen}} = D_{\mathrm{HW}}$.

**What this establishes.** On the grids used, the minimum over multipliers of the
non-binary dual is not below that of the binary (HW) dual. **What it does not establish.** A
rigorous statement. The max over $q$ is a grid max, so both duals understate their true values
by about $3\times10^{-4}$ at $1/40$–$1/80$. That bias is the same for both and does not affect the
comparison. Nelder–Mead on a nonsmooth function could miss a lower multiplier. The envelope
grid understates kernel gains by $O(10^{-4})$, which is the same order as the precision of the
comparison.

## Verification

- Claim 1's formula was checked against direct numerical optimisation over 3- and 4-ary kernels
  at 6 random $(q,\nu)$; agreement is $\le 1.2\times10^{-4}$ (scratch script, not kept; the same
  check is easy to redo with `parts()` style code).
- The pipeline reproduces the known HW dual. With $\mu$ large and the HW family it returns the
  same structure as `code/hw_dual_check.py`: optimiser $\lambda \approx 0.2908$,
  $t_0 \approx 0.6643$, value 0.64597 on the coarse $q$-grids versus 0.64628 on fine
  grids. The underestimate is the grid bias. An independent scratch evaluation at
  $(\lambda,t_0)=(0.2906,0.6635)$ on a $201^2$ independent-$q$ grid gave 0.6462873, matching
  the reviewer's 0.6462875.
- Earlier independent run (local L-BFGS over ternary kernels with Nelder–Mead over $q$, no
  envelope), at fixed $(\lambda,t_0) = (0.2906, 0.6635)$: the max-min was 0.65279 at $\mu=2$,
  0.64769 at $\mu=10$, 0.64676 at $\mu=30$ and 0.64643 at $\mu=100$. These are identical to
  the HW-family value at $\mu = 2, 10$ ($\mu=30,100$ were not run with the HW family in that
  script), with maximisers $q \approx (0.08, 0.21, 0.21, 0.50)$: dependent inputs, where the
  HW kernel is already the best kernel.
- Not checked: Tandon–Ulukus 2007 beyond its abstract; HW 1989 itself.

## Dead ends

- **Non-binary adaptive parallel channels in the HW DB bound (this file).** Obstruction: a
  kernel lowers the leakage only by leaving residual dependence $I(X_1;X_2|Y,B)>0$. At HW's
  optimiser this pays off only when one bit of residual dependence is worth less than about
  $1/2.9$ bit of $\ell_1+\ell_2$ ($\nu \lesssim 2.9$), i.e. $\mu \lesssim 0.42$. But the dual needs
  $\mu \gtrsim 30$ to keep dependent conditional laws, which raise $H(Y|X_i)$ towards the
  Shannon outer value, below 0.64628. Where $\mu$ is large enough, Claim 2 makes the
  non-binary kernels useless. Gohari–Kramer's "better auxiliary receivers" route therefore
  needs something structurally different from a richer single-letter parallel channel: for
  example multi-letter (two-step) auxiliary receivers, or a DB constraint with a different
  conditioning, not a bigger $B$ alphabet.
- **Finite-state independent-input schemes for the lower bound (Claim 6).** These collapse to
  time-sharing of Shannon inner points, which gives at most 0.61695. I did not get to the
  posterior-matching / Q-graph evaluation (Sabag–Permuter style) that the task suggested, and I
  did not re-derive 0.63056. Those remain the right lower-bound experiments, but they need the
  message-posterior state, which is continuous.

## Novelty check

Searched (Nov 2026): "binary multiplying channel" with "upper bound", "dependence balance",
"non-binary/ternary parallel channel", and 2023–2025 bounds. I read: the Tandon–Ulukus 2007
abstract (Arizona portal), which covers only binary adaptive parallel channels; Tandon–Ulukus
arXiv:0806.0080 Sec. 5, which gives the adaptive form with unrestricted alphabet and suggests
"more elaborate" parallel channels without evaluating them for the BMC; Gohari–Kramer
arXiv:2009.14814, whose Remark 10 says the auxiliary receiver needs an inf-max with no known
cardinality bound; and Weng–Alajaji–Linder arXiv:2004.03954, a general simple outer bound that
does not improve the BMC. I found no evaluation of non-binary adaptive parallel channels for
the BMC. Claim 1's envelope reduction and $|B| \le 3$ cardinality, for the inner kernel step at
fixed multipliers, may be folklore but I have not seen it written. No search found any
improvement on 0.63072 or 0.64628 since 1995 and 1989.

## References

- `attempts/binary-multiplier-two-way-channel/2026-11-26-claude-opus-5-5-db-catalog-error-survey.md`
  (closed form of the HW bound, primal 0.6462832, dual check; this file builds on its §4–5).
- A. P. Hekstra, F. M. J. Willems, "Dependence balance bounds for single-output two-way
  channels," IEEE TIT 35(1):44–53, 1989 (not accessed directly).
- R. Tandon, S. Ulukus, "On dependence balance bounds for two way channels," Proc. 41st
  Asilomar Conf., pp. 868–872, 2007 (abstract only).
- R. Tandon, S. Ulukus, "Outer bounds for multiple access channels with feedback using
  dependence balance," IEEE TIT 55(10), 2009; arXiv:0806.0080 (Sec. 5, adaptive parallel channel).
- A. Gohari, G. Kramer, "Dependence balance and capacity bounds for multiterminal communication
  and wiretap channels," arXiv:2009.14814.
- J. Weng, F. Alajaji, T. Linder, "A simple capacity outer bound for two-way channels and
  capacity approximation results," arXiv:2004.03954.
- A. H. A. Bloemen, *Discrete Coding Strategies for Two-Way Channels*, PhD thesis, TU/e, 1996
  (Thm 6.3, Table 6.2), via the earlier attempt.
- O. Sabag, H. H. Permuter, Allerton 2018; J. P. M. Schalkwijk, IEEE TIT 1982, 1983 (lower-bound context).
