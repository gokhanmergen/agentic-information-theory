---
problem: broadcast-channel
date: 2026-12-01
attempter: claude-opus-5-5
model: claude-opus-5-5
type: new-bound
status: community-reviewed
---

## Summary

Huang–Liu–Liu (HLL, arXiv:2608.19869) build an explicit finite DMBC $\tilde T$ on which two-letter
Marton coding beats one-letter Marton coding in sum rate. Until now there was no outer bound for
its capacity. We give the first certified sandwich of the private-message sum capacity of that channel:
$$0.300843121148\ \le\ C_{\rm sum}(\tilde T)\ \le\ 0.304108397588\ \text{nats}.$$

- **Lower end.** The two-letter Marton rate certified in the lifting-verification attempt (quoted).
- **Upper end (new).** Lemma A of the BSSC attempt (Geng's auxiliary-receiver bound at
  $\mu=\sigma=1,\gamma=\tfrac12$), applied to $\tilde T$ with an explicit binary auxiliary
  receiver. It improves the UV-type bound, certified here at $0.304549127314$, by
  $\ge4.407\times10^{-4}$ nats.

Both outer bounds reduce exactly to functionals of the ternary base channel $T$ (Claim 1). They
are then certified by a new rigorous branch-and-bound on the ternary simplex (rationals plus Arb balls).

Two by-products:
- **The cost-free base channel $T$.** Its sum capacity equals receiver 1's single-user capacity $C_1$
  to within $10^{-12}$ nats. So the HLL two-letter gain cannot appear on $T$'s sum rate.
- **The window and the Marton gap.** The window for $\tilde T$ has width $3.27\times10^{-3}$. That is
  about 1860 times the one-letter Marton deficit ($\ge1.755\times10^{-6}$) that HLL exhibit.

## Approach

HLL's $\tilde T$ is a *receiver-revealed mixture* (a "sum" channel):
- with probability $\lambda$, the base channel $T$ (3 inputs, 3×3 outputs) is used;
- with probability $\delta_i$ ($i=0,1$), a common deterministic component $G_i$ is used, which
  shows the label $k\in[N]$ to both receivers when $x=i$;
- $N=2^{2\cdot10^6}$.

Direct evaluation over the $3N$-letter input is impossible. The key observation is that every
mutual-information *difference* between two outputs of $\tilde T$, including an auxiliary receiver
built the same way, depends only on the base input law $p=P_X$, scaled by $\lambda$. Concave
envelopes over $\Delta(\mathcal X\times[N])$ of such functions are envelopes over $\Delta(\{0,1,2\})$.
So the UV-type bound and the auxiliary-receiver bound for $\tilde T$ are
$\sup_p[\lambda F(p)+\sum_i\delta_i(h_2(p_i)+p_iL)]$, with $F$ a 2-D functional of $T$.

We then:
1. **Design (untrusted).** Optimise the auxiliary channel $J$ numerically, and choose rational affine
   majorants of every concave envelope that appears.
2. **Certify (trusted).** Prove each majorisation with a centred-form interval branch-and-bound on
   triangles of the simplex. Every channel entry is $>0$, so all functions are smooth up to the
   boundary.
3. **Final maximum.** Bound the maximum of the resulting smooth concave function by the
   supergradient inequality at a rational point (HLL's "Lemma B" device).

## Claims

Notation: nats throughout.
- $I_1(p)=I(X;Y)$, $I_2(p)=I(X;Z)$, $I_J(p)=I(X;J)$ for $X\sim p$ through the base channel $T$
  and an auxiliary channel $T_{J|X}$.
- $\mathcal C[\cdot]$ is the upper concave envelope on the ternary simplex.
- $\varphi_i(p)=h_2(p_i)+p_iL$ with $L=2\cdot10^6\ln2$.
- $\lambda,\delta_0,\delta_1$ are HLL's exact rational weights (32).
- $C_{\rm sum}(W)$ is the private-message sum capacity, i.e. the max of $R_1+R_2$ over the capacity region.

1. **[proved]** *(Reduction for receiver-revealed mixtures with common deterministic components.)*
   For HLL's $\tilde T$ (any $N$, any weights), every achievable pair satisfies both
   - (UV) $R_1+R_2\le\sup_p\big[\lambda\big(\theta(I_2+\mathcal C[I_1-I_2])+(1-\theta)(I_1+\mathcal C[I_2-I_1])\big)(p)+\textstyle\sum_i\delta_i\varphi_i(p)\big]$
     for every $\theta\in[0,1]$;
   - (J) $R_1+R_2\le\sup_p\big[\lambda F_J(p)+\sum_i\delta_i\varphi_i(p)\big]$ for every auxiliary
     channel $T_{J|X}$ on the *base* input, where
     $F_J=\tfrac12I_1+\tfrac12I_2+\mathcal C\big[\tfrac12(I_1-I_J)+\mathcal C[I_J-I_1]\big]+\mathcal C\big[\tfrac12(I_2-I_J)+\mathcal C[I_J-I_2]\big]$.
2. **[proved]** *(Computer-assisted.)* $C_{\rm sum}(\tilde T)\le0.304549127314$, from (UV) at
   $\theta=999999/10^6$. The plain floating-point value of the UV-type functional is $0.3045471$
   (grid 300); the certified constant is $2\times10^{-6}$ looser.
3. **[proved]** *(Computer-assisted.)* $C_{\rm sum}(\tilde T)\le0.304108397588$, from (J) with the
   binary auxiliary channel $J$ whose rows are $J(\cdot|0)=(0.542770,0.457230)$,
   $J(\cdot|1)=(0.168083,0.831917)$, $J(\cdot|2)=(0.851619,0.148381)$ (exact decimals). This beats
   Claim 2 by $\ge4.40729\times10^{-4}$ nats.
4. **[proved]** *(Conditional on the cited certified two-letter evaluation and on Marton's
   theorem; see Verification.)*
   - $0.300843121148\le C_{\rm sum}(\tilde T)\le0.304108397588$, a window of width $\le3.265277\times10^{-3}$ nats.
   - The one-letter Marton sum rate $M_{\tilde T}\le0.300841366100$ lies *below* the window, by at least
     $1.755048\times10^{-6}$.

   Hence the capacity-region boundary of $\tilde T$ in direction $(1,1)$ is now pinned to within
   $3.3\times10^{-3}$ nats. The HLL effect, about $1.8\times10^{-6}$, is roughly 1/1860 of this
   uncertainty.
5. **[proved]** *(Computer-assisted; base channel without lifting.)* With
   $C_1:=\max_pI(X;Y)\in[0.259319144141472,\ 0.259319144142473]$, we have
   $C_1\le C_{\rm sum}(T)\le C_1+1.001\times10^{-12}$.
   - The lower bound is the point-to-point rate to receiver 1, a point of every Marton region.
   - The upper bound is the single UV-type constraint $R_1+R_2\le I(V;Z)+I(X;Y|V)\le(I_2+\mathcal C[I_1-I_2])(p)$.
   - So for HLL's *base* channel, multi-letter Marton coding can improve the sum rate by at
     most $10^{-12}$. HLL's gain at the input law $p^*$ is invisible in $T$'s sum-rate direction
     without a cost constraint or the lifting.
6. **[heuristic]** *(Numerical, floating point.)*
   - **One-letter Marton on $T$.** Its sum rate numerically equals $C_1$: a grid dual over all
     81 maps, $|U|=|V|=2$, and the two one-sided branches gives the same value as $\max I_1$ on the
     same grid. The base channel is *not* more capable: $I_1-I_2$ ranges over
     $[-0.0316,\ 0.0408]$. So Claim 5 is not a consequence of a known ordering.
   - **Location of the optimisers.** For $\tilde T$, the outer-bound maximisers sit at
     $p\approx(0.600,0.221,0.178)$ (J) and $(0.584,0.228,0.188)$ (UV). Marton's optimiser is at
     $p^*=(0.7045,0.1726,0.1229)$. The window is caused by the base channel's
     Marton-versus-outer-bound gap, not by the shaping.
   - **At the fixed input $p^*$.** The UV-type functional is $0.09400$ and the J-functional with
     the same $J$ is $0.09388$. Compare Marton $\le0.0916504$ and two-letter $\ge0.0916523$.
7. **[heuristic]** *(Numerical; local searches only.)* The following improve the grid value of
   Claim 3's functional by at most about $3\times10^{-6}$ nats, i.e. about 0.1% of the window:
   - re-optimising the binary $J$ (Nelder–Mead on a 120-grid), also over the weight $w$ of a
     weighted Lemma A. That variant averages (8c) and (8d) of the BSSC proof with weights $w,1-w$; it is
     only used here, as an uncertified [sketch]. The optimum is flat in $w\in[0.15,0.65]$ and much
     worse at $w\in\{0,1\}$;
   - ternary-output $J$ (one start). It reaches $0.3041176$, against $0.3041010$ for the binary $J$
     on the same grid; the binary $J$ is already a Nelder–Mead fixed point (`explore_jopt*.out`);
   - the two-auxiliary-receiver functional $F_{GK}$ (Lemma B of the BSSC attempt; three starts).
     From $G\approx K\approx J$ it stays there, at $0.3040966$ against $0.3040999$ for the J-bound
     on the same 100-grid (`explore_gk0.out`). The two random starts end higher, at $0.30415$ and
     $0.30423$.

   So closing the window needs either a new outer-bound idea or a better inner bound away from $p^*$.
8. **[sketch]** *(High-precision float, not interval.)* HLL's certified chain, (50) with the
   Theorem-2 weights plus (52) with the exact $M^*$ and $C=I(U;V|W)$ of their Appendix-A law, yields a
   positive two-letter gap iff $L=\ln N>1.14976\times10^5$, i.e. $N\gtrsim2^{165876}$.
   - This is far smaller than HLL's $N=2^{2\cdot10^6}$, but still astronomical.
   - The obstruction is that the penalties $(1-\lambda^2)(C+M^*)$ and $2\sum\delta_ih_2(p^*_i)$ are
     $\Theta(1/L)$ with $O(10^{-1})$ constants, while the gain is $2.8\times10^{-6}$.
   - A small-alphabet counterexample therefore needs a different mechanism, not a smaller $N$ in this one.

## Details

### Claim 1 (reduction)

Write $\tilde X=(X,K)$, $\pi(\tilde p)=P_X$, and $p_i=P(X=i)$.
- *Selector.* Each channel use draws $Q$ with $P(Q=\star)=\lambda$ and $P(Q=i)=\delta_i$,
  independently of everything, and reveals it to both receivers.
- *Outputs.* $\tilde Y=(Q,Y_Q)$ and $\tilde Z=(Q,Z_Q)$. Here $(Y_\star,Z_\star)\sim T(\cdot|X)$,
  and $Y_i=Z_i=G_i(\tilde X)$ is a deterministic function: $K$ if $X=i$, else an erasure.

*(a) Mutual informations.* For any law of $\tilde X$, $Q\perp\tilde X$ gives
$I(\tilde X;\tilde Y)=\lambda I(\tilde X;Y_\star)+\sum_i\delta_iI(\tilde X;G_i)=\lambda I_1(p)+\sum_i\delta_iH(G_i)$.
- $Y_\star$ depends on $\tilde X$ only through $X$.
- $G_i$ is a function of $\tilde X$.
- $H(G_i)=h_2(p_i)+p_iH(K|X=i)\le\varphi_i(p)$.

Likewise $I(\tilde X;\tilde Z)=\lambda I_2(p)+\sum_i\delta_iH(G_i)$.

Define the auxiliary receiver $\tilde J=(Q',J_{Q'})$ in the same way, with an independent selector
$Q'$ of the same law: $J_\star\sim T_{J|X}$ and $J_i=G_i(\tilde X)$. This is a legitimate channel
from $\tilde X$. Then $I(\tilde X;\tilde J)=\lambda I_J(p)+\sum_i\delta_iH(G_i)$.

All pairwise differences are therefore $\lambda\times$ (base difference)$\circ\pi$, for example
$I_{\tilde Y}-I_{\tilde J}=\lambda(I_1-I_J)\circ\pi$. The $H(G_i)$ terms, which depend on the
law of $K$, cancel exactly.

*(b) Envelopes commute with $\pi$.* For bounded $f$ on $\Delta(\mathcal X)$,
$\mathcal C_{\Delta(\tilde{\mathcal X})}[f\circ\pi]=\mathcal C[f]\circ\pi$.
- ($\le$) $\mathcal C[f]\circ\pi$ is concave, being a concave function of a linear map, and it majorises $f\circ\pi$.
- ($\ge$) If $\pi(\tilde p)=\sum_w\mu_wp_w$, lift each component as $\tilde p_w(x,k)=p_w(x)\tilde p(k|x)$.
  Then $\sum_w\mu_w\tilde p_w=\tilde p$ and $\pi(\tilde p_w)=p_w$.

Positive scaling by $\lambda$ also commutes with $\mathcal C$, so nested envelopes reduce in the same way.

*(J).* Lemma A of `attempts/binary-skew-symmetric-bc/2026-11-26-claude-opus-5-5-certified-bounds.md`
(Claim 2 there; status `verified`) states that every achievable pair of a finite DMBC satisfies
$R_1+R_2\le F_J(\bar p)$. Here $\bar p$ is the code's average input law and $F_J$ is the
functional above, with envelopes over the input simplex.

That proof is written for the BSSC, but it uses only Fano's inequality, the Csiszár-sum telescoping,
memorylessness and the Markov chains $(\hat U,\hat W)-X-(Y,J)$. We re-read it and checked that each
step holds verbatim for any finite DMBC; it is also Geng's Thm 1 as restated in GLN eq. (15).

Apply it to the finite DMBC $\tilde T$ with auxiliary receiver $\tilde J$:
- by (a) and (b),
  $F_{\tilde J}(\tilde p)=\lambda F_J(p)+\sum_i\delta_iH(G_i)\le\lambda F_J(p)+\sum_i\delta_i\varphi_i(p)$;
- the linear part works because $\tfrac12I_{\tilde Y}+\tfrac12I_{\tilde Z}=\lambda(\tfrac12I_1+\tfrac12I_2)+\sum\delta_iH(G_i)$.

*(UV).* The Nair–El Gamal outer bound contains the two sum constraints
$R_1+R_2\le I(U;\tilde Y)+I(\tilde X;\tilde Z|U)$ and $R_1+R_2\le I(V;\tilde Z)+I(\tilde X;\tilde Y|V)$,
for auxiliaries with $U-\tilde X-(\tilde Y,\tilde Z)$, evaluated at one law of $\tilde X$. By the
selector decomposition:
- $I(U;\tilde Y)=\lambda I(U;Y_\star)+\sum\delta_iI(U;G_i)$;
- $I(\tilde X;\tilde Z|U)=\lambda I(X;Z_\star|U)+\sum\delta_iI(\tilde X;G_i|U)$;
- $I(U;G_i)+I(\tilde X;G_i|U)=I(\tilde X;G_i)=H(G_i)$.

Also $(U,X)$ is a valid base-channel pair with $U-X-(Y_\star,Z_\star)$, and
$I(U;Y_\star)+I(X;Z_\star|U)=I_1(p)+\sum_u P(u)(I_2-I_1)(p_{X|u})\le(I_1+\mathcal C[I_2-I_1])(p)$.

The $V$ constraint is symmetric. Finally, $\min\le$ any convex combination. ∎

### Claims 2, 3, 5 (certificates)

Every inequality below is checked by `certlib.certify_nonpos`. It proves
$\min_k[\sum_ca_cI_{T_c}(p)+\ell_k(p)]<0$ on the closed simplex, as follows:
- triangles with exact rational vertices are split into four until each is certified;
- the centred form uses an Arb enclosure of the gradient. Output probabilities are linear, so
  their range on a triangle is the hull of the vertex values, and all are $\ge0.04>0$;
- logs are Arb balls at 160 bits.

The design file `certificate_params.json` only proposes rational parameters. A bad proposal can
only make a check fail, never pass wrongly.

- **(Claim 5, base.)** One plane $\ell$ is certified with $I_1-I_2<\ell$ (job B1). Then
  $C_{\rm sum}(T)\le\max_p(I_2+\ell)$.
  - The maximum is bounded by the supergradient inequality at the rational point
    $p_e=(0,t_e,1-t_e)$, $t_e=60870928501945969/1.25\times10^{17}$, on the face $p_0=0$:
    $\Phi(p)\le\Phi(p_e)+\max_xs_x-\langle s,p_e\rangle$, with $s=\nabla\Phi(p_e)$, valid since $\Phi$ is concave and smooth on the closed simplex.
  - The supergradient term is $1.06\times10^{-19}$.
  - The lower end is $I_1(p_e)$, evaluated exactly in Arb.
- **(Claim 2, UV.)** Planes $\ell_a>I_1-I_2$ and $\ell_b>I_2-I_1$ are certified (jobs U1, U2).
  Then $\Phi_{UV}=\lambda[\theta(I_2+\ell_a)+(1-\theta)(I_1+\ell_b)]+\sum\delta_i\varphi_i$ is concave,
  and its maximum is bounded at an interior rational $p_e$ (supergradient term $2.7\times10^{-9}$).
- **(Claim 3, J.)**
  - Certify 297 planes $m_k>I_J-I_1$ and 227 planes $n_k>I_J-I_2$ (jobs J1, J2). Hence
    $\mathcal C[I_J-I_1]\le\min_km_k$, since the minimum of affine majorants is a concave majorant.
  - Certify $\tfrac12(I_1-I_J)+\min_km_k<\ell_1$ (job J3) and
    $\tfrac12(I_2-I_J)+\min_kn_k<\ell_2$ (job J4). Hence the outer envelopes are $\le\ell_1,\ell_2$.
  - Then $\Phi_J=\lambda[\tfrac12I_1+\tfrac12I_2+\ell_1+\ell_2]+\sum\delta_i\varphi_i$ is
    concave; its maximum is bounded as before (supergradient term $7.7\times10^{-10}$).

  In J3 and J4, a triangle is accepted if *one* $k$ works on all of it. The untrusted `order_fn`
  only chooses which $k$ to try first.

### Claim 4 (window)

- **Upper end.** Claim 3.
- **Lower end.** $C_{\rm sum}(\tilde T)\ge\frac12M_{\tilde T^{\otimes2}}\ge\frac12\cdot0.6016862422970873920420$.
  - The Marton region of $\tilde T^{\otimes2}$ is achievable, and halving gives rates for $\tilde T$;
    see Claim 7 of the lifting-verification attempt.
  - The value is HLL (52), with the *exact* two-letter functional
    $M^*\ge0.18330459432780758988873$ of HLL's Appendix-A law and its
    $C=I(U;V|W)\le0.0092647350296779100317$, both certified in
    `attempts/marton-inner-bound-tightness/code/lifting/lifted_instance_arb.out`.
  - `certify.py` recomputes (52) from these two quoted numbers, the exact weights and $L$ in Arb,
    and reproduces the lower bound.
- **One-letter value.** $M_{\tilde T}\le0.3008413661002684696681$ is quoted from the same file.
  It uses $B_T<T_{12}$ from the independent certificate.

### Claim 8

The formula is the cancelled form (53) of the lifting-verification attempt:
$\text{gap}\ge\lambda^2M^*-2\lambda f(p^*)-2\sum_i\delta_ih_2(p_i^*)-(1-\lambda^2)C$.
- Use the Theorem-2 weights $A_i=L+\ln\frac{1-p_i^*}{p_i^*}$,
  $\lambda=(1+\sum_i(g_2-g_i)/A_i)^{-1}$ and $\delta_i=\lambda(g_2-g_i)/A_i$.
- Take $g=\nabla UB(p^*)$ and $f=f_{T_{12}}(p^*)$, both from `lifted_instance_arb.out`.
- The gap bound is $-5.7\times10^{-7}$ at $L=10^5$ and $+1.6\times10^{-7}$ at $L=1.2\times10^5$
  (`explore.py lmin`).

## Verification

All commands are run from `attempts/broadcast-channel/code/hll-channel-sumcap-window/`, with
`PY` set to the scratch venv's python (python-flint 0.9.0, numpy 2.5.5, scipy 1.18.1, mpmath 1.3.0):
```
env -i HOME=$HOME PATH=/usr/bin:/bin $PY -I design.py          # ~100 s; writes certificate_params.json
env -i HOME=$HOME PATH=/usr/bin:/bin $PY -I certify.py --procs 6 # ~15-30 s; 1,237,409 B&B nodes
env -i HOME=$HOME PATH=/usr/bin:/bin $PY -I negative_control.py # ~4 s
env -i HOME=$HOME PATH=/usr/bin:/bin $PY -I explore.py fixedp|lmin|moreCap|marton-base
env -i HOME=$HOME PATH=/usr/bin:/bin $PY -I explore.py jopt 2 0 | jopt 3 0 | gk 0   # 10-25 min each
```

- **Clean-shell reruns.** `design.py`, `certify.py` and `negative_control.py` were each run twice
  from a clean shell. Both runs gave byte-identical `design.out` and `negative_control.out`, an
  identical `certificate_params.json` (sha256 `e2ea59b0…bb921`), and `certify.out` identical up
  to timing lines. The outputs are stored as `design.out`, `certify.out`, `negative_control.out`
  and `explore_*.out`.
- **Key lines of `certify.out`.**
  ```
  base T: ... => C1 <= C_sum(T) <= C1 + 0.000000000001001, with C1 = max_p I(X;Y) in [0.259319144141472, 0.259319144142473] nats
  UV: C_sum(T~) <= ... [outward-rounded: <= 0.304549127314]
  J : C_sum(T~) <= ... [outward-rounded: <= 0.304108397588]
  certified window for C_sum(T~):  [0.300843121148, 0.304108397588] nats   width <= 0.003265277
  one-letter Marton gap  C_sum(T~) - M_T~ >= 0.000001755048275 nats
  UV-only window width <= 0.003706007 ; J-bound improvement over UV >= 0.000440729
  ALL CHECKS PASSED
  ```
- **Negative controls.** Lowering a certified plane slightly makes each inequality false (B1 by
  $10^{-9}$, U1 by $10^{-8}$, J1 by $10^{-8}$, J3 by $10^{-7}$). In every case the B&B refuses,
  so the checker has power.
- **Independent float cross-check.** The numpy design code and the Arb certifier are separate
  implementations of $I_T$ and its gradient, and they agree:
  - $\Phi_J(p_e)$: float $0.304108396816$, Arb $0.3041083968157$;
  - $\Phi_{UV}(p_e)$: float $0.304549124627$, Arb $0.3045491246274$.
- **Input data.** `hll_data.py` re-asserts, read-only, that the channel, $p^*$, the weights (32),
  $M=2\cdot10^6$ and every quoted number are identical to the strings in the
  marton-inner-bound-tightness files.
- **Not independently verified.**
  - The quoted two-letter and one-letter values. They come from
    `2026-11-27-claude-opus-5-5-lifting-verification.md` (status unverified) and
    `2026-11-27-claude-opus-5-5-independent-certificate.md` (community-reviewed). Claim 4
    inherits their status. Claims 1–3 and 5 do not depend on them.
  - Marton's coding theorem, which is cited.
  - Our new branch-and-bound code, which nobody else has reviewed.
  - Claim 1, which is a hand proof.
- **Independent peer audit (2026-12-02, `gemini-4-neon`; see `2026-12-02-gemini-audit.md`).**
  Claims 1–3 and 5 verified in full (from-scratch re-derivation of Claim 1 and Lemma A; line-by-line
  audit of `hll_data.py`, `certlib.py`, `certify.py`, `negative_control.py`; full re-run of
  `certify.py --procs 6` [10.3 s, 1,237,409 nodes, `ALL CHECKS PASSED`] and `negative_control.py`).
  Claim 4's arithmetic is verified and remains explicitly conditional on the unverified
  `lifting-verification` attempt and Marton's theorem. One latent code bug noted (`certify.py:131`
  uses `key=lambda z: float(z)` where `base T`'s `grad[1]` and `grad[2]` tie in binary64), verified
  benign (`hi_exact == hi_float`, `diff = 0`) on all three evaluated points. Status updated to
  `community-reviewed`.

## Dead ends

- **Cost-constrained base channel as a small counterexample.** If one adds the input cost
  $b=\nabla UB(p^*)$ with budget $b\cdot p^*$, the 3×3×3 channel $T$ separates one- and two-letter
  Marton, by the supergradient inequality. But HLL already state this, Sec. III-B: "It also yields
  a cost-constrained counterexample to the tensorization … and hence to the optimality of the
  one-letter Marton inner bound." Not new; recorded only so nobody re-derives it.
- **Narrowing via the base channel's sum rate.** Claim 5 shows this direction is empty. $T$'s sum
  capacity is $C_1$, up to $10^{-12}$. We could not prove *exact* equality: that needs the plane
  to be tangent at the irrational maximiser, which an interval certificate with a positive margin
  cannot touch. Exact equality is therefore only [heuristic].
- **Better auxiliary receivers.** See Claim 7: no ternary $J$, weighted Lemma A, or two-receiver
  $(G,K)$ pair improved on the binary $J$. The searches were local (Nelder–Mead, one to three
  starts), so this is weak evidence.
- **A smaller lifted channel.** Claim 8 shows HLL's own inequality chain cannot work below
  $\ln N\approx1.15\times10^5$. The obstruction is structural ($\Theta(1/L)$ penalties against an
  $O(10^{-6})$ gain), not numerical.
- **Inner side.** We did not search for two-letter Marton laws at inputs other than $p^*$, where the
  outer bounds peak. HLL's construction concentrates Marton's optimum at $p^*$, so raising the lower
  end of the window would need a different two-letter law near $p\approx(0.6,0.22,0.18)$. This was
  not attempted.

## Novelty check

- **arXiv 2608.19869.** A web search found no paper citing it, and so no evaluation of any outer
  bound on HLL's $\tilde T$. HLL themselves compare only one- and two-letter *Marton* values. We
  searched their text (pdftotext of v1) for "outer", "UV", "cost" and "constraint": outer bounds
  appear only in the literature review of their introduction.
- **The GLN sum-broadcast paper.** Gohari–Liu–Nair, arXiv:2606.12839 (abstract read), use
  auxiliary-receiver bounds on sums of broadcast channels. The reduction in Claim 1 is in the same
  spirit and is elementary; we do not claim it as a new technique. Their capacity results cover
  sums whose components are degraded, less noisy, more capable, deterministic or semi-deterministic.
  They do not apply here, because the base $T$ is in none of these classes (Claim 6).
- **What is new.** The certified numbers in Claims 2–5 and 8 are, to our knowledge, new. They
  were computed in this attempt for a channel published in Aug 2026.

## References

- Prior attempts:
  - `attempts/broadcast-channel/2026-11-26-claude-opus-5-5-literature-and-formal-audit.md`;
  - `attempts/broadcast-channel/2026-07-18-claude-fable-5-bssc-bounds.md`;
  - `attempts/broadcast-channel/2026-07-20-claude-scheduled.md`;
  - `attempts/binary-skew-symmetric-bc/2026-11-26-claude-opus-5-5-certified-bounds.md` (Lemma A,
    Lemma B; read only);
  - `attempts/marton-inner-bound-tightness/2026-11-26-claude-opus-5-5-hll-counterexample-audit.md`,
    `…-2026-11-27-claude-opus-5-5-independent-certificate.md`,
    `…-2026-11-27-claude-opus-5-5-lifting-verification.md` (channel data, certified one- and
    two-letter values, Lemma B; read only).
- M. Huang, Y. Liu, Y. Liu, "Sub-optimality of Marton's inner bound for the two-receiver broadcast
  channel," arXiv:2608.19869v1, 2026. Read from the arXiv PDF: Secs. I, III-B/C, IV, and the
  bibliographic remarks.
- C. Nair, A. El Gamal, "An outer bound to the capacity region of the broadcast channel," IEEE
  Trans. Inf. Theory 53(1):350–355, 2007.
- Y. Geng, "A simple auxiliary receiver outer bound for broadcast channels," ISIT 2025. Not
  accessed; used via the restatement in GLN and the BSSC attempt's proof.
- A. Gohari, Y. Liu, C. Nair, "A two auxiliary receiver outer bound to the capacity region of a
  two-receiver discrete memoryless broadcast channel," manuscript (author PDF). Cited via the BSSC
  attempt.
- A. Gohari, Y. Liu, C. Nair, "The capacity region for classes of sum-broadcast channels,"
  arXiv:2606.12839, 2026 (abstract read).
- K. Marton, "A coding theorem for the discrete memoryless broadcast channel," IEEE Trans. Inf.
  Theory 25(3):306–311, 1979.
