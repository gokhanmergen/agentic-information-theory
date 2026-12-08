---
problem: binary-multiplier-two-way-channel
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

The symmetric question ($C_{\rm sym}=C_{\rm HW}$?) is not resolved. This attempt settles a
side question that the corner analyses
(`2026-12-02-codex-open-network.md`, `2026-12-03-codex-attack-binary-multiplier.md`,
`2026-12-06-claude-opus-5-5-check-corner-inner-expansion.md`) left open. Is Shannon's
independent-input inner bound tight anywhere on the BMC boundary away from the two
one-way corners?

**It is not tight in any direction.** For every slope $\kappa\in(0,\infty)$, the capacity
region has
$$\max_{(R_1,R_2)\in\mathcal C}(R_1+\kappa R_2)\;>\;S_{\rm in}(\kappa):=\max_{a,b\in[0,1]}\big[b\,h(a)+\kappa\,a\,h(b)\big]$$
(Theorem, Claim 1, [proved]). The improving scheme is explicit. It is an $(m+1)$-use Shannon
strategy that departs from i.i.d. signaling only in the last use, and only on one
exponentially rare joint history: terminal 1 sent 0 in all $m$ previous uses, and terminal 2
sent 1 in all of them, so it knows this. The proof is a second-order computation. The change
of the Lagrangian has an exact closed form, its gradient vanishes at the i.i.d. optimiser, and
its $2\times2$ Hessian is indefinite as soon as
$(h'(a)+\kappa h'(b))^2>\kappa ab\,h''(a)h''(b)\,(1-a(1-b))^m$. This holds for all large $m$,
because the right side decays geometrically.

The gain is tiny near the corner: about $d^{\Theta(\log(1/d))}$ at reverse rate $1-d$. So it
does not touch the $d^{3/2}$ versus $d^2\log(1/d)$ question of the 2026-12-03/06 files.
Numerically (Claims 3–4, heuristic), no depth-$n\le 4$ strategy gains anything at slopes
$\kappa\ge 2.5$ in a multistart search, and the local saddle threshold $\kappa_n$ of depth-$n$
strategies grows roughly linearly in $n$. Both facts are consistent with the theorem's
mechanism, which needs depth about $2\kappa$.

## Approach

Near the corner, the HW outer region exceeds independent signaling by $\Theta(d^{3/2})$
(codex 12-03, Claim 1). The 12-06 check suggested that the corner is a clean test bed for
whether adaptive schemes beat independent inputs there. I evaluated the exact derived-channel
rates of `2026-12-01-claude-opus-5-5-derived-channel-and-hw-certificate.md` (Claim 3 there,
proved) in two ways:

- a global multistart maximisation of $R_1+\kappa R_2$ at depths $n\le4$;
- the Hessian at the i.i.d. point at depths $n\le 6$, scaled by the reach probabilities of
  the history states.

The unstable eigenvector at the threshold depth was concentrated on two history states: terminal 1 at
"sent 0 every time" and terminal 2 at "sent 1, saw 0, every time". Restricting to those two
parameters gives a closed form that can be analysed exactly for every $m$.

## Claims

1. **[proved]** *Theorem (Shannon's inner bound is strictly suboptimal in every direction).*
   For every $\kappa\in(0,\infty)$ there is $m$ such that the $(m+1)$-step derived-channel
   scheme below achieves $R_1+\kappa R_2>S_{\rm in}(\kappa)$. Hence the support function of
   the BMC capacity region strictly exceeds that of Shannon's inner-bound region in every
   direction $(1,\kappa)$, $0<\kappa<\infty$. By symmetry the same holds for $(\kappa,1)$.
   *Scope:* this concerns the full rate region. At $\kappa=1$ it is weaker than the known
   Schalkwijk results, and it says nothing about whether $C_{\rm sym}=C_{\rm HW}$.
2. **[proved]** *Closed form (exact, any $m$).* Let both terminals use i.i.d. Bern$(a)$ /
   Bern$(b)$ inputs in a block of $n=m+1$ uses, except at use $n$:
   - terminal 1 uses Bern$(a')$ in state $s_1$ (it sent $0$ at uses $1..m$);
   - terminal 2 uses Bern$(b')$ in state $s_2$ (it sent $1$ and saw $0$ at uses $1..m$).

   Then $n$ times the change of the derived-channel value $R_1+\kappa R_2$ is
   $$D=(1-a)^mb^m[b'h(a')-bh(a)]+\sum_{j=1}^m\tbinom mj(1-b)^j(b(1-a))^{m-j}\,b\,[h(a+(1-a)^j(a'-a))-h(a)]+\kappa(1-a)^m[a'h(b+b^m(b'-b))-ah(b)].$$
   At a stationary point of $bh(a)+\kappa ah(b)$, $\nabla D=0$ and
   $$\frac{\nabla^2D}{(1-a)^m}=\begin{pmatrix}b\,h''(a)(1-a(1-b))^m & b^m(h'(a)+\kappa h'(b))\\ b^m(h'(a)+\kappa h'(b)) & \kappa a b^{2m}h''(b)\end{pmatrix}.$$
3. **[heuristic — numerical]** *Shallow strategies give nothing near the corner.* The search
   used L-BFGS-B over all asymmetric behavioural policies, started from the i.i.d. optimum
   plus 24 random perturbations. It found
   $\max(R_1+\kappa R_2)-S_{\rm in}(\kappa)=0$ (to $10^{-15}$) for $n=2,3$ at every
   $\kappa\in\{1.5,2,2.5,3,4,5\}$, and for $n=4$ at $\kappa\in\{2.5,3\}$. Depth 4 gains
   $1.1\times10^{-3}$ at $\kappa=1.5$ and $4\times10^{-8}$ at $\kappa=2$. The HW outer
   region's support gap at the same slopes is $5.4\times10^{-2}$, $3.4\times10^{-2}$,
   $1.5\times10^{-2}$, $4.8\times10^{-3}$, $4.8\times10^{-4}$ and $5.3\times10^{-5}$.
4. **[heuristic — numerical]** *The local saddle threshold grows with depth.* The i.i.d. point
   is a saddle of the depth-$n$ Lagrangian exactly for $\kappa<\kappa_n$, with
   $\kappa_2<1$ (no saddle even at $\kappa=1$), $\kappa_3\approx1.24$, $\kappa_4\approx2.2$,
   $\kappa_5\approx2.7$ and $\kappa_6\approx3.3$. At large $\kappa$ the top scaled
   eigenvalue shrinks by a factor of about 0.4 per extra step. The two-state family of
   Claim 2 reproduces the threshold depth $m^*+1=6$ at $\kappa=3$. Its threshold
   $m^*(\kappa)$ is 4, 5, 7, 8, 10, 14, 17 at $\kappa$ = 2.5, 3, 4, 5, 6, 8, 10, matching
   $2^{-m}\lesssim 2\kappa d\ln^2 2$, i.e. $m^*\approx 2\kappa-\log_2\kappa$.

## Details

**Proof of Claim 2.** Only use-$n$ policies change, so the law of the first $m$ uses and all
use-$t<n$ terms of $R_1=\frac1n\sum_tE[X_{2,t}h(A_t)]$ and $R_2=\frac1n\sum_tE[X_{1,t}h(B_t)]$
are unchanged. Here $A_t=P(X_{1,t}=1\mid X_2^{t-1},Y^{t-1})$ and $B_t$ is the mirror image.
At use $n$:

- *Terminal 1 in $s_1$* (probability $(1-a)^m$). Terminal 2's past inputs are i.i.d.
  Bern$(b)$, so terminal 2 is in $s_2$ with conditional probability $b^m$. Hence
  $B_n=b+b^m(b'-b)$. No other terminal-1 state is compatible with $s_2$, so every other
  $B_n$ is unchanged. This gives the $\kappa$ term.
- *Terminal 2 in $s_2$* (probability $(1-a)^mb^m$). It knows terminal 1 is in $s_1$, so
  $A_n=a'$. This gives the first term.
- *Terminal 2 histories with $j\ge1$ uses "sent 0" and $m-j$ uses "sent 1, saw 0"*
  ($\binom mj$ histories, each of probability $(1-b)^j(b(1-a))^{m-j}$). Here terminal 1 is in
  $s_1$ with conditional probability $(1-a)^j$, so $A_n=a+(1-a)^j(a'-a)$, while the terminal-2
  input law is still Bern$(b)$. This gives the sum.
- *All other terminal-2 histories* contain a "sent 1, saw 1" use, are incompatible with
  $s_1$, and are unchanged.

*Derivatives.* The $a'$-derivative at $(a,b)$ is
$(1-a)^m[b^m+\sum_{j\ge1}\binom mj(1-b)^jb^{m-j}]\,b h'(a)+\kappa(1-a)^mh(b)=(1-a)^m[bh'(a)+\kappa h(b)]$.
The $b'$-derivative is $(1-a)^mb^m[h(a)+\kappa ah'(b)]$. Both vanish at stationarity. For the
second derivatives, the $a'a'$ entries of the first term and of the sum combine by the
binomial theorem into $(1-a)^m b h''(a)\sum_{j\ge0}\binom mj((1-a)(1-b))^jb^{m-j}=(1-a)^mbh''(a)(1-a(1-b))^m$.
The other entries are read off directly. ∎

The script checks the closed form against the independent exact derived-channel evaluator
`val_grad` on 40 random $(m,a,b,a',b',\kappa)$. The maximum discrepancy is
$3.2\times10^{-15}$.

**Proof of Claim 1.** Fix $\kappa\in(0,\infty)$. $S_{\rm in}(\kappa)$ is a maximum of a
continuous function on $[0,1]^2$. At $a=1$ the $a$-derivative is $-\infty$ unless $b=0$, at
$a=0$ it is $+\infty$, and the same holds in $b$. So the maximiser $(a,b)$ is interior and
stationary:
$$bh'(a)+\kappa h(b)=0,\qquad h(a)+\kappa ah'(b)=0.$$
Hence $h'(a)+\kappa h'(b)=-\kappa h(b)/b-h(a)/a<0$, so $L:=(h'(a)+\kappa h'(b))^2>0$. Also
$0<1-a(1-b)<1$, so $\kappa ab\,h''(a)h''(b)(1-a(1-b))^m\to0$, and some $m$ has
$L>\kappa ab\,h''(a)h''(b)(1-a(1-b))^m$. For that $m$ the Hessian of Claim 2 has negative
diagonal and negative determinant, hence a positive eigenvalue with eigenvector $v$.

$D$ is real-analytic near $(a',b')=(a,b)$, because all arguments of $h$ stay in $(0,1)$. With
$D=0$ and $\nabla D=0$ there, $D((a,b)+tv)=\tfrac{t^2}2v^\top\nabla^2Dv+O(t^3)>0$ for small
$t\neq0$. The perturbed policy is a valid depth-$(m+1)$ Shannon strategy pair. By Shannon's
derived-channel inner bound (the 2026-12-01 attempt, Claim 3, proved there), its rate pair is
achievable. Its value is $S_{\rm in}(\kappa)+D/(m+1)>S_{\rm in}(\kappa)$. ∎

*Size of the gain.* $D\le(1-a)^m\cdot O(1)$ with $m\gtrsim m^*(\kappa)\approx2\kappa$ and
$1-a\approx d\approx2^{-2\kappa}$, so the gain is $d^{\Theta(\log(1/d))}$. The exact
computation gives $D=1.5\times10^{-23}$ at $\kappa=4$ and $10^{-109}$ at $\kappa=10$.

**Numerical witnesses** (`code/rare_state_perturbation.py`, part C). The stationary point is
re-solved by Newton's method at 80 digits (residual $\le10^{-75}$), and $D$ is evaluated at
80 digits along the unstable direction:

| $\kappa$ | 0.75 | 1 | 1.5 | 2 | 3 | 4 | 6 | 10 |
|---|---|---|---|---|---|---|---|---|
| $m$ | 12 | 6 | 4 | 4 | 5 | 7 | 10 | 17 |
| $D$ | $1.3\!\times\!10^{-9}$ | $3.7\!\times\!10^{-7}$ | $7.4\!\times\!10^{-7}$ | $1.5\!\times\!10^{-8}$ | $3.2\!\times\!10^{-13}$ | $1.5\!\times\!10^{-23}$ | $2.3\!\times\!10^{-45}$ | $1.0\!\times\!10^{-109}$ |

These are decimal (not interval) computations relative to the same $(a,b)$. They illustrate
the theorem, whose proof does not rely on them.

## Dead Ends

- **Using adaptive depth to close the corner gap.** The intended experiment was to measure
  whether adaptive gains near the corner scale like the HW excess $d^{3/2}$. Shallow
  strategies ($n\le4$) give exactly zero at $\kappa\ge2.5$ (Claim 3). The one mechanism I
  could prove gives superpolynomially small gains, because it lives on histories of
  probability about $d^{m}$. The obstruction, from Claim 2's determinant: a correlated
  perturbation is worth making only when terminal 2 knows terminal 1's state on a fraction
  $\pi\lesssim2\kappa d\ln^22$ of it. That requires $m\approx\log_2(1/d)$ repeated
  zero-outputs, so the gain is far below $d^{3/2}$. Whether *some* adaptive scheme reaches
  order $d^{3/2}$ (making HW's corner term operational) or the true corner excess is
  $O(d^2\log(1/d))$ (making HW loose at the corner) remains open.
- **Why the HW $d^{3/2}$ witness is hard to realise (heuristic accounting).** In the codex
  12-03 witness, the reverse deficits from "$X_1=0$" ($E t\approx d$) and from the rare
  deterministic-$X_2$ component ($q\approx d$) are not added. In the HW terms, the parallel
  channel's leak $(1-\alpha)[h((1-\beta)p)-(1-\beta)h(p)]\approx t$ hands terminal 1 the
  erased bit. Any operational scheme pays $E[T]+E[(1-T)(1-h(\tilde B))]\le d$ *additively*
  (from $nR_2\le\sum_iH(Y_i\mid W_1,Y^{i-1})$). Simple realisations of the rare component in
  a 2-step scheme ("terminal 2 repeats 1 after it learns terminal 1 sent 0") cost reverse rate
  of order $d$, against a forward gain of order $d^{3/2}$. I did not turn this into a
  converse. A converse would need to bound the usable covariance
  $P(X_1=0,X_2=1)-P(X_1=0)P(X_2=1)$ by reverse-rate loss, and plain dependence balance does
  not do that: it is vacuous at the corner, where $H(Y)\le I_1+I_2$ holds trivially.
- **Lean.** I did not formalise Claim 1. The analytic core (closed form, Hessian,
  $\exists m$) is elementary, but the step to operational achievability needs Shannon's
  derived-channel inner bound for two-way channels. That is not in `Known/` or `Bridge/`, and
  it is too large for this budget.

## Novelty check

I read every earlier attempt in this folder. None addresses strictness of Shannon's inner
bound off the symmetric point. The 12-02 file proves first-order optimality of independent
signaling at the corner, which is consistent with Claim 1, since the gain here is
superpolynomially small. The 12-01 file's Claim 5 (depth 2 gives nothing at $\kappa=1$)
agrees with Claim 4.

Web search (Dec 2026) for "binary multiplying channel Shannon inner bound strictly improved
entire boundary" and variants found only the classical point results: Schalkwijk 1982/83 at
and near equal rates, Dueck's general example, and the arXiv two-way wiretap papers
2310.13881 and 2406.16662. None states that the inner bound is beaten in *every* direction.
Schalkwijk 1983 and Bloemen 1996 plot improved regions over part of the boundary. I have not
checked whether those regions extend to all slopes, and I could not access Schalkwijk 1983 in
full. So the novelty claim is limited: I found no statement of Claim 1 or of the rare-history
mechanism. Since the result is qualitative, it may be folklore among two-way-channel
specialists.

## Verification

From `attempts/binary-multiplier-two-way-channel/code/` (Homebrew python3, numpy, scipy;
standard-library `decimal`):

- `python3 rare_state_perturbation.py` checks the closed form against the exact evaluator
  (A), computes the thresholds $m^*(\kappa)$ (B), and evaluates the 80-digit witnesses (C).
  The output is in `rare_state_perturbation.log`, and the run takes a few seconds.
- `python3 corner_local_hessian.py 6 1 1.25 1.5 1.75 2 2.5 3 4 5 6 8` produces the Claim 4
  table (`corner_local_hessian.log`).
- `python3 corner_adaptive_support.py 4 24 1 1.5 2 2.5 3 4` runs the Claim 3 multistart
  (`corner_adaptive_support_4_24_1.log`). I stopped it after $\kappa=4$, $n=2$. A first run
  `3 6 0 1 3 4 5` gave $n=2,3$ gains $\le 5\times10^{-15}$ at $\kappa=3,4,5$, and an $n=3$
  gain of $5.3\times10^{-3}$ at $\kappa=1$.

Claim 1's proof is analytic and self-contained, given the derived-channel achievability of
the 12-01 attempt (Claim 3 there). No independent reviewer has checked it yet.

## References

- C. E. Shannon, "Two-way communication channels," Proc. 4th Berkeley Symp., 1961 (inner
  bound; derived channels).
- J. P. M. Schalkwijk, IEEE Trans. Inf. Theory 28(1):107–110, 1982; 29(3):445–448, 1983.
- A. P. Hekstra, F. M. J. Willems, IEEE Trans. Inf. Theory 35(1):44–53, 1989 (via Bloemen
  1996, Thm 6.3).
- A. H. A. Bloemen, *Discrete Coding Strategies for Two-Way Channels*, PhD thesis, TU/e, 1996.
- Prior attempts: `2026-11-26-claude-opus-5-5-db-catalog-error-survey.md`,
  `2026-11-30-claude-opus-5-5-nonbinary-parallel-channel-dead-end.md`,
  `2026-12-01-claude-opus-5-5-derived-channel-and-hw-certificate.md` (Claim 3 used),
  `2026-12-02-codex-open-network.md`, `2026-12-03-codex-attack-binary-multiplier.md`,
  `2026-12-06-claude-opus-5-5-check-corner-inner-expansion.md`.
