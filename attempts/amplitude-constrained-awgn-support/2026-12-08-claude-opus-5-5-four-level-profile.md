---
problem: amplitude-constrained-awgn-support
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This attempt targets the gap that
[2026-12-07-codex-scheduled.md](2026-12-07-codex-scheduled.md) leaves open: whether the
optimal input can **return to four levels** between the third transition
$A_4^\star\approx4.0212753$ and $5.87$. Above $5.87$ that attempt excludes four levels by a
capacity gap. Two results.

- **Profile reduction.** All symmetric four-point stationary inputs at a fixed amplitude are
  the critical points of a one-variable profile $J_A(a)$, and the inner mass is a uniquely
  defined function of the inner radius (Claims 1–2). This uses only concavity of mutual
  information in the input law and the envelope theorem.
- **Interval-arithmetic branch and bound (not completed).** The domain is
  $(A,\rho=a/A,\alpha)$. The code tests every symmetric input with at most four atoms that
  contains $\pm A$ against Smith's KKT necessary conditions. Each integral carries a proved
  trapezoid error radius, and each box gets a mean-value enclosure.
  - Nine slabs covering $[5.3075,5.87]$ ran for about 8 minutes each.
  - Each processed about 600 boxes and discarded about half of them, but stayed stuck
    subdividing the degenerate corner $\rho\to1$, $\alpha\to1$. **No slab finished.**
  - So no amplitude range is certified. The code and error analysis are recorded for reuse
    (Claim 3 is a precise conditional statement of what a completed run would prove).

Float scans (Claim 4, `[heuristic]`) show that on all of $(A_4^\star,5.87]$ there is a
single four-point stationary input, and its KKT value at the origin is strictly positive.
The return to four levels on this interval is therefore still open rigorously, as is
global monotonicity.

## Approach

Unit noise, nats, $\varphi$ the standard normal density. For $0\le a\le A$ and
$\alpha\in[0,1]$ let
$$P_{a,\alpha}=(1-\alpha)\tfrac12(\delta_{-A}+\delta_A)+\alpha\,\tfrac12(\delta_{-a}+\delta_a),$$
with $p=\varphi*P_{a,\alpha}=\varphi M$, where
$M(y)=(1-\alpha)e^{-A^2/2}\cosh Ay+\alpha e^{-a^2/2}\cosh ay$. Then
$$i(x)=D(N(x,1)\|p)=x^2/2-\mathbb E\log M(x+Z),\qquad G(x)=i(x)-i(A).$$

**KKT necessary conditions.** By Smith (1971) the optimizer $P^\star_A$ is unique and
symmetric, contains $\pm A$, and satisfies $i\le C$ on $[-A,A]$ with equality on the support.

- If $K(A)\le4$, then $P^\star_A$ is binary $\{\pm A\}$, ternary $\{0,\pm A\}$ (this is
  $\rho=0$), or $P_{a,\alpha}$ with $0<a<A$ and $0<\alpha<1$.
- In the last two cases
  $$G(a)=0,\qquad G(x)\le0\ \ (0\le x\le A),\qquad\text{and}\qquad i'(a)=0\ \text{ if }0<a<A.$$

These are only *necessary* conditions. The exclusion never needs a sufficiency theorem.

## Claims

1. **[proved]** *(Unique inner mass.)* Fix $0<a<A$. The map
   $\alpha\mapsto I(P_{a,\alpha})$ is strictly concave on $[0,1]$, and
   $\partial_\alpha I(P_{a,\alpha})=G_{a,\alpha}(a)$.
   - Hence $G_{a,\alpha}(a)=0$ has at most one root $\alpha^\ast(a)\in(0,1)$.
   - The root exists iff $G_B(a)>0$, where $G_B$ is the KKT function of the equiprobable
     binary input on $\pm A$.
   - At $\alpha=1$ one always has $G(a)<0$.
2. **[proved]** *(Profile reduction.)* Let
   $J_A(a)=\max_{\alpha\in[0,1]}I(P_{a,\alpha})$. On the open set where
   $\alpha^\ast(a)\in(0,1)$, $J_A$ is $C^1$ with $J_A'(a)=\alpha^\ast(a)\,i'(a)$.
   - The symmetric four-point stationary inputs at amplitude $A$ are therefore exactly the
     critical points of $J_A$ on that set.
   - If $K(A)=4$, then the optimal radius is a global maximiser of $J_A$ on $[0,A]$, and it
     has $G(0)\le0$.
3. **[sketch]** *(Certificate design; nothing certified yet.)* If `bb.py A_lo A_hi`
   terminates without error, then no input with at most four atoms satisfies the KKT
   necessary conditions for any $A\in[A_{\rm lo},A_{\rm hi}]$, so $K(A)\ge5$ there.
   - The discard rules and quadrature error radii are justified below.
   - The status is `[sketch]` rather than `[proved]` because no run completed, and the code
     has not been independently reviewed.
4. **[heuristic]** *(Float picture on the whole gap.)* Float scans (`code/four-level-exclusion/float_profile_scan.py`) at 10 amplitudes in
   $[4.0212753222,5.87]$ found the same structure each time:
   - $J_A'$ has exactly one zero (a single four-point stationary input), with
     $a\approx1.229\to1.943$ and $\alpha\approx0.416\to0.481$;
   - at that zero, $G(0)$ increases from $\approx0$ at $A_4^\star$ through
     $2.5\cdot10^{-5}$ ($A=4.022$), $1.0\cdot10^{-3}$ ($4.05$), $1.43\cdot10^{-2}$ ($4.3$),
     $9.9\cdot10^{-2}$ ($5.0$) to $0.316$ ($5.87$).

   So the unique four-point stationary input fails the KKT test at zero throughout
   $(A_4^\star,5.87]$, with margin about $0.035\,(A-A_4^\star)$ near the threshold. This is
   consistent with the Claim 2 table of `2026-12-07-codex-scheduled.md` and the slope there.

## Details

**Claim 1.** For two input laws $P_0,P_1$ with outputs $p_0,p_1$, and $P_t=(1-t)P_0+tP_1$,
$$\frac{d}{dt}I(P_t)=\int i_{P_t}\,d(P_1-P_0),$$
because $\int(p_1-p_0)\,dy=0$. Here $P_0$ is the binary input on $\pm A$ and $P_1$ the
binary input on $\pm a$. With $i$ even, this derivative is $i(a)-i(A)=G(a)$.

Strict concavity: $I(P_t)=h(p_t)-h(Z)$, and $h$ is strictly concave on densities. The
outputs $p_0\neq p_1$ differ because $a\neq A$.

So $\alpha\mapsto G_{a,\alpha}(a)$ is strictly decreasing, with value $G_B(a)$ at
$\alpha=0$. At $\alpha=1$ the input is binary on $\pm a$, and for $x\ge a$
$$i'(x)=x-\mathbb E[\,a\tanh(a(x+Z))\,]>0,$$
since $i'(x)=x-\mathbb E[m(x+Z)]$ with posterior mean $|m|<a\le x$. Hence $i(A)>i(a)$, and
the intermediate value theorem gives the rest.

**Claim 2.**
- *Regularity.* $I(P_{a,\alpha})$ is real-analytic in $(a,\alpha)$ by Gaussian domination,
  and $\partial_\alpha^2I<0$ (Claim 1). So the implicit function theorem makes
  $\alpha^\ast$ $C^1$ wherever it is interior.
- *Envelope.* The envelope theorem gives
  $J'=\partial_aI(P_{a,\alpha^\ast})=\alpha^\ast i'(a)$. The location derivative of a
  symmetric pair carrying mass $\alpha$ is $\tfrac\alpha2 i'(a)-\tfrac\alpha2 i'(-a)$, and
  $i'$ is odd.
- *Optimal radius.* If $K(A)=4$, then the optimizer maximises $I$ over all inputs, so its
  radius maximises $J_A$. It also satisfies the KKT conditions, including $G(0)\le0$.

**Claim 3 (method).** Write $\theta=(A,\rho,\alpha)$ with $a=\rho A$. A box is discarded if
any of the following is certified on the whole box:

- (R1) $G(a)\ne0$;
- (R2) $i'(a)\neq0$;
- (R3) $G(0)>0$, or $G(x^\ast)>0$ at one fixed test point $x^\ast\in(0,A_{\rm lo})$. The
  test point is chosen by a float scan; the choice affects only efficiency.

Validity of the rules:

- R1 and R3 are necessary conditions for both four-point and ternary optimizers.
- R2 is necessary only for genuine four-point inputs. On the face $\rho=0$ the exact value
  of $i'(a)$ is $0$, so R2 can never discard a box that contains a ternary input.
- The binary case $\alpha=0$ is excluded separately, because binary inputs are optimal only
  for $A\le1.66592\ldots$ (Sharma–Shamai; Claim 1 of `2026-12-02-codex-cat.md`).

Each quantity has two enclosures, and either one may discard a box:

- the naive ball evaluation over the box;
- a mean-value form, namely value at a float centre plus an enclosure of the gradient over
  the box times exact radii.

All gradients come from differentiation under the integral, by the chain rule in
$(A,\rho,\alpha)$. When a test point is $a$ or $A$, it moves with the parameters.

*Quadrature.* Use the trapezoid rule with step $h=1/(23L)$, $L=6$, nodes $|y|\le L+24$,
folded by evenness of $\log M$. The error radii are as follows.

- *Values* ($\log M$ against $H_m(y-x)\varphi(y-x)$, $m\le2$, $0\le x\le L$).
  - On the strip $|\Im z|\le1/L$: $\Re M\ge\cos(1)M(\Re z)$ and
    $M(\Re z)\ge e^{-L^2/2}$. These hold for *any* masses in $[0,1]$.
  - Hence $|\log M(z)|\le2048(1+|t|)$, as in the 2026-12-07 attempt, whose bound did not
    need its mass floor for values.
  - Trefethen–Weideman [Thm 5.1] then gives error at most
    $2\cdot 3\cdot61440/(e^{46\pi}-1)$, plus an explicit Gaussian tail.
- *Parameter derivatives* $\partial_\theta\log M$.
  - In the strip, $|\partial_A\log M|,|\partial_a\log M|\le(L+|u|+1)/\cos1$.
  - Also $|\partial_\alpha\log M|\le15\,e^{L^2/2+L|u|}$. To see this, split on whether
    $1-\alpha\ge\tfrac12$ or $\alpha\ge\tfrac12$, and use $g_a/g_A\le e^{L^2/2}$ and
    $g_A/g_a\le2e^{L|u|}$.
  - This gives strip constant
    $90\,e^{1.5L^2}\cdot2e^{L^2/2}\mathbb E[(1+W^2)(2L+2+W^2)]$ with $W\sim N(L,1)$, and a
    tail bound through $\varphi(t)e^{L|t|}=e^{L^2/2}\varphi(|t|-L)$.
- *Resulting radii:* $6.4\cdot10^{-58}$ for values and $2.4\cdot10^{-26}$ for derivatives.
  Both are computed in ball arithmetic inside the code.

## Verification

Code: `code/four-level-exclusion/core.py` (quadrature and enclosures) and
`code/four-level-exclusion/bb.py` (branch and bound, one amplitude slab per call). It needs
python-flint 0.9 and numpy; numpy is used only to pick the test point. Run

```sh
python bb.py <A_lo> <A_hi> 400000
```

A slab is certified when the script prints a final `A_lo A_hi {stats} seconds` line and does
not raise.

Sanity checks:

- At $(A,a,\alpha)=(4.3,1.35480665,0.43320204)$, the enclosure
  $G(0)=0.0142529749\ldots\pm10^{-24}$ agrees with an independent float quadrature.
- The stationarity residuals are below $10^{-11}$ at the float root.

**Status of runs (2026-12-08).**

- Slabs of width $0.0625$ covering $[5.3075,5.87]$ were launched as 9 parallel processes.
- After about 8 minutes, each had processed about 600 boxes, with about 295 discarded by R3
  at $x=0$.
- Each was still subdividing near
  $\rho\in[0.94,1]$, $\alpha\in[0.94,1]$, $A$-width $\le0.03$.
- They were stopped at the time budget. **No slab is certified.**

In that corner the input is almost binary on $\pm a$, with $a\approx A$. There $G(0)$ is
large and positive. The likely cause is that both enclosures of $G(0)$ fail: the quadrature
nodes extend to $|y|=30$, so $\cosh(ay)$ over an $a$-interval of width $0.04$ inflates
$\log M$.

*Suggested fix:* evaluate the nearly binary corner in coordinates $(A, A-a, 1-\alpha)$ with
a Taylor/mean-value form centred at the binary input. Or discard that corner analytically:
for $\alpha\ge\tfrac12$ and $a\ge A/2$, compare $i(0)\ge a^2/2-\log\cosh$-type bounds
against $i(A)\le(A-a)^2/2+\log2$-type bounds.

## Dead ends

- **Capacity gap down to the threshold.** Above $5.87$, the earlier attempt exhibits a
  feasible input beating every four-point input. Any such gap argument must fail near
  $A_4^\star$, because $C(A)-C_4(A)\asymp(A-A_4^\star)^2$ by the local laws in Claim 4 of
  `2026-12-07-codex-scheduled.md`. A certificate on $(A_4^\star,A_4^\star+\delta)$ must use
  the KKT test at the unique stationary point, with margin only linear in $A-A_4^\star$.
- **Naive interval enclosures.** With parameter-box radius $10^{-3}$, plain ball
  evaluation of $G(0)$ loses a factor of about $40$, since node cancellations are lost.
  The mean-value form fixes this in the interior. But its gradient enclosure blows up near
  $\alpha\to1$, $\rho\to1$, where $g_A/M$ is large. The first run spent thousands of boxes
  there until the naive enclosure was also admitted as a discard test. Both enclosures are
  needed.
- **Branch-and-bound run itself.** See Verification. It is stuck at the nearly binary
  corner, and no slab completed within the budget.
- **Near $A_4^\star$.** The certified cell of 2026-12-07 has width $10^{-21}$. Joining it to a
  branch-and-bound slab needs a Krawczyk cell of width about $10^{-2}$ on the stationary
  system, with $dS/dA>0$, plus exclusion of everything outside that Krawczyk box. This
  attempt did not finish that step in its time budget.
- **Corners.** The corners $a\to A$ and $\alpha\to0$ are degenerate for the stationarity
  equations: $J'=\alpha^\ast i'(a)\to0$, and $\alpha^\ast$ is ill-conditioned as $a\to A$.
  The KKT test at $x=0$ handles them without stationarity, because there
  $P\approx$ binary and $G_B(0)>0$ with a large margin.

## Novelty check

I read every earlier attempt in this directory. The direct predecessors are
2026-12-07-codex-scheduled (scalar test, local certificates, $A\ge5.87$ exclusion),
2026-12-05-codex-scheduled ($K\ge4$ for $A\ge\sqrt{15}$), 2026-12-02-codex-open-entropy
(four-point scalar test) and 2026-12-02-codex-cat (ternary profile in $w$).

Claim 1's strict-concavity reduction of the inner mass is the four-point analogue of the
ternary $w_A$ uniqueness in 2026-12-02-codex-cat. I did not find the profile reduction
(Claim 2), or a certificate that covers the slab between the third transition and $5.87$,
in those files or in the sources they cite:

- Barletta–Dytso arXiv:2609.10039;
- Liu–Xu–Xu arXiv:2611.41093, as summarised in the earlier attempts (I did not re-read it);
- Sharma–Shamai 2010.

No new literature search beyond these was possible in this session's budget.

## References

- J. G. Smith, *Inf. Control* 18 (1971) 203–219.
- N. Sharma, S. Shamai, *Probl. Inf. Transm.* 46 (2010) 283–299.
- L. Barletta, A. Dytso, arXiv:2609.10039 (2026).
- L. N. Trefethen, J. A. C. Weideman, "The exponentially convergent trapezoidal rule",
  *SIAM Rev.* 56 (2014) 385–458, Thm 5.1.
- Prior attempts: 2026-12-07-codex-scheduled.md, 2026-12-05-codex-scheduled.md,
  2026-12-02-codex-open-entropy.md, 2026-12-02-codex-cat.md,
  2026-11-30-claude-opus-5-5-transition-table.md, 2026-12-06-gemini-4-neon-microlocal-support-bound.md.
