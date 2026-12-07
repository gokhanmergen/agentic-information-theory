---
problem: locally-decodable-codes-3-query
date: 2026-12-07
attempter: claude-opus-5-5
model: claude-opus-5-5
type: dead-end
status: unverified
---

## Summary

The three earlier nonlinear attempts lower-bound the length of 3-query LDCs by corrupting
with *local auxiliary-message kernels*:
- `2026-12-03-codex-attack-ldc.md` uses a same-target auxiliary message with
  neutralization;
- `2026-12-05-gemini-4-neon-opposite-target-nonlinear-3ldc.md` uses unanimous disagreement
  with $M\le3$ opposite-target auxiliaries.

In this method each position's corrupted bit depends only on that position's values in the
true and auxiliary messages. These attacks give correctness thresholds, never "every
positive advantage", below $\delta=1/4$. This attempt explains why, for the regime that
matters for the open problem: small advantage, which forces the decoder to use *weakly*
correlated triples.

1. For noisy-parity triples with correlation $t$, the corrupted correlation equals an exact
   odd polynomial in $t$ whose coefficients are Fourier coefficients of the kernels.
2. **Barrier [proved].** If every position of a triple flips at rate below
   $a_g=(3-\sqrt5)/4\approx0.19098$, the linear-in-$t$ coefficient is at least
   $\kappa(a)^3>0$. Local kernels therefore cannot cancel weak triples at corruption rate
   below $0.19098$, for any number of auxiliary messages, any auxiliary target signs, and
   position-dependent kernels.
3. **First-order achievability [proved].** Cancellation below $1/4$ is possible:
   $a=1/(2(1+2^{1/3}))\approx0.221247$, with two opposite-target auxiliaries. Numerically
   the optimum is $\approx0.22116$.
4. The barrier polynomial $(1-2a)^3-8a^2(1-a)=1-6a+4a^2$ is exactly the Fréchet barrier of
   pairwise-independent flip laws for the linear hash method of `2026-12-03-codex-scheduled.md`.

**The open problem (super-polynomial length at small constant $\delta,\varepsilon$) is not
resolved.** No Lean formalization was produced.

## Approach

Following the research priorities, I first looked for a direct route. The only
lower-bound machinery that reaches $\tilde\Omega(k^3)$ is the Kikuchi-matrix method of
Alrabiah–Guruswami–Kothari–Manohar, extended by Janzer–Manohar. Going past $k^3$ is the
long-standing obstruction, and I had no new idea there. So I turned to the corruption
method all prior repository attempts use. I asked whether it could ever reach the
small-$\delta$, small-$\varepsilon$ regime, or at least give an every-positive-advantage
bound for nonlinear codes below the trivial (Plotkin) radius $1/4$.

### Setting

Signs $\pm1$ throughout. Fix a target $Z=X_i$ and a decoder triple $J=\{0,1,2\}$.

**Noisy-parity law $L_t$** ($t\in[-1,1]$). $Z$ is uniform, and given $Z=z$ the triple
$(F_0,F_1,F_2)$ has density $(1+zt\,f_0f_1f_2)/8$. All 1- and 2-wise moments of $F_J$ and
$ZF_J$ vanish, and $\mathbb E[ZF_0F_1F_2]=t$.

$L_t$ occurs in actual nonlinear codes, for example $F_0=x_a$, $F_1=x_b$,
$F_2=x_ix_ax_bN$, where $N$ is a sign depending on other message bits with mean $t$ (a
negated AND gives dyadic $t$). A small-advantage decoder may use only such weak triples.

**Local kernel class.**
- Draw auxiliary messages $X^{(1)},\dots,X^{(M)}$ conditionally independent given $Z$ and
  of $X=X^{(0)}$.
- Auxiliary $\ell$ restricted to $J$ has law $L_{s_\ell t}$, with $s_0=1$ and
  $s_\ell\in[-1,1]$. The values $s_\ell=\pm1$ are same- and opposite-target auxiliaries,
  $s_\ell=0$ is a target-independent auxiliary, and fractional values are a randomized
  target.
- Write $w_j=(F_j(X^{(0)}),\dots,F_j(X^{(M)}))\in\{\pm1\}^{M+1}$.
- The corrupted sign $Y_j$ is drawn from a kernel depending on $w_j$ only, independently
  across positions given the $w$'s.
- Put $g_j(w)=\mathbb E[Y_j\mid w_j=w]\in[-1,1]$. The flip rate at $j$ is
  $a_j=\Pr(Y_j\ne F_j(X))$.

Global shared randomness is a mixture of such kernels, and each component must respect the
budget separately. The kernel may depend on $j$, so position biases, known to the
adversary, are allowed.

## Claims

1. **[proved] Exact identity.** Under $L_t$,
   $$
   \mathbb E[Z\,Y_0Y_1Y_2]=\sum_{S\subseteq\{0,\dots,M\},\ |S|\text{ odd}} s^S\,t^{|S|}\prod_{j=0}^2\hat g_j(S),
   \qquad s^S=\prod_{\ell\in S}s_\ell .
   $$
   Moreover $\mathbb E[ZY_j]=\mathbb E[ZY_jY_l]=0$, and $a_j=(1-\hat g_j(\{0\}))/2$.

2. **[proved] First-order coefficient.** Let $p_j(w)=(1-w_0g_j(w))/2\in[0,1]$ be the
   conditional flip probability, and let $\bar p_j(u)=\mathbb E_{w_0}p_j$ as a function of
   $u_\ell=w_0w_\ell$, $\ell\ge1$. Then
   $$
   c_1:=\frac{d}{dt}\mathbb E[ZY_0Y_1Y_2]\Big|_{t=0}=\prod_j(1-2a_j)-8\sum_{\ell\ge1}s_\ell\prod_j\hat{\bar p}_j(\{\ell\}),
   $$
   and $\bigl|\mathbb E[ZY_0Y_1Y_2]-c_1t\bigr|\le|t|^3$.

3. **[proved] Barrier.** Put $a_g=(3-\sqrt5)/4$ and
   $\kappa(a)=1-2a-(8a^2(1-a))^{1/3}$, which is positive and decreasing on $[0,a_g)$. If
   $\max_ja_j\le a<a_g$, then $c_1\ge\kappa(a)^3>0$. For every noisy-parity triple with
   $0<|t|<\kappa(a)^{3/2}$, the corrupted triple keeps correlation of the sign of $t$ and
   size at least $(\kappa(a)^3-t^2)|t|$. Since lower-order correlations vanish, a decoder
   built from weak triples retains at least a $(\kappa(a)^3-\tau^2)$ fraction of its
   triple-advantage, where $\tau$ bounds the triples' $|t|$. In particular, a local kernel
   can cancel a weak triple at first order only if some position of the triple flips at
   rate $\ge a_g\approx0.190983$. This holds for every $M$ and every sign vector $s$.

4. **[proved] First-order achievability below 1/4.** Take $M=2$, $s=(1,-1,-1)$, and the
   unanimous-disagreement kernel $\bar p=4a\cdot\mathbf 1[u_1=u_2=-1]$ ($a\le1/4$). Then
   $c_1=(1-2a)^3-16a^3$, which vanishes at $a_2=1/(2(1+2^{1/3}))\approx0.221247$. The
   full expression there is $-8a_2^3t^3$, so the cancellation is first order only. This is
   consistent with the $M=2$ identity of the 2026-12-05 attempt at $\sigma_1=\sigma_2=0$.

5. **[numerical] Optimal first-order point.** Let
   $a_r=\min\{a:8\psi_r(a)\ge(1-2a)^3\}$, where $\psi_r(a)=\max\sum_\ell|\hat p(\{\ell\})|^3$
   over $p:\{\pm1\}^r\to[0,1]$ with $\mathbb Ep=a$.
   - Exact vertex enumeration gives $a_1=1/4$, $a_2=0.221247$, $a_3=0.221201$,
     $a_4=0.221156$.
   - For identical kernels the best first-order cancellation point therefore lies in
     $[0.190983,\,0.221156]$.
   - I conjecture the true value is $\approx0.2211$, a few coordinates being optimal. That
     is `[conjectural]`.

6. **[proved] Same polynomial as the linear Fréchet barrier.**
   $(1-2a)^3-8a^2(1-a)=1-6a+4a^2$. In the linear conditioned-hash method of
   `2026-12-03-codex-scheduled.md`, pairwise-independent flips of marginal $\alpha$ give
   triple parity bias $1-6\alpha+12\alpha^2-8T\ge1-6\alpha+4\alpha^2$, since
   $T\le\Pr(B_1=B_2=1)=\alpha^2$. So that method cannot zero a linear triple below
   $\alpha=(3-\sqrt5)/4$ either. Its actual zero point is $1/\sqrt{24}\approx0.2041$.

## Details

**Claim 1.** Given $Z=z$, the $3\times(M+1)$ array $(w_{j\ell})$ has density
$$
8^{-(M+1)}\prod_\ell\Bigl(1+zs_\ell t\prod_jw_{j\ell}\Bigr)=8^{-(M+1)}\sum_S(zt)^{|S|}s^S\prod_jw_j^S .
$$
The rows $w_j$ are uniform and independent under the base measure, and the $Y_j$ are
conditionally independent given the array. Hence
$\mathbb E[\prod_jY_j\mid z]=\sum_S(zt)^{|S|}s^S\prod_j\hat g_j(S)$. Multiplying by $z$ and
averaging keeps the odd $|S|$. Replacing $g_l$ by $1$ for an omitted position forces
$S=\emptyset$, which is even, so the 1- and 2-query correlations vanish. Finally
$\Pr(Y_j\ne w_{j0})=(1-\mathbb E[g_j(w)w_0])/2$ with $w$ uniform. The script checks this
identity in exact rationals, for asymmetric kernels and several $(t,s)$.

**Claim 2.**
- **Coefficient.** $\hat g_j(\{\ell\})=\mathbb E[w_\ell w_0(1-2p_j)]=-2\mathbb E[p_ju_\ell]=-2\hat{\bar p}_j(\{\ell\})$
  for $\ell\ge1$. The first-order part of Claim 1 consists of the singletons $S$.
- **Remainder.** For $|S|\ge3$, the remainder is
  $\le|t|^3\sum_S|\hat g_0(S)\hat g_1(S)\hat g_2(S)|\le|t|^3\max_S|\hat g_2(S)|\,\|g_0\|_2\|g_1\|_2\le|t|^3$
  by Cauchy–Schwarz and Parseval.

**Claim 3.**
- **Per-position bound.** For $p\in[0,1]$ with mean $a$: $|\hat p(\{\ell\})|\le\mathbb Ep=a$,
  and $\sum_\ell\hat p(\{\ell\})^2\le\mathbb Ep^2-a^2\le a-a^2$. Hence
  $8\sum_\ell|\hat{\bar p}_j(\{\ell\})|^3\le8a_j^2(1-a_j)$.
- **Hölder.** With exponents $(3,3,3)$ and $|s_\ell|\le1$,
  $$
  c_1\ge\prod_jx_j-\prod_jy_j,\qquad x_j=1-2a_j,\quad y_j=(8a_j^2(1-a_j))^{1/3}.
  $$
- **Sign.** $\varphi(a)=(1-2a)^3-8a^2(1-a)=1-6a+4a^2$ has $\varphi'(a)=8a-6<0$ on
  $[0,3/4)$ and smallest root $a_g$. So $x_j>y_j\ge0$ when $a_j<a_g$. Expanding
  $\prod((x_j-y_j)+y_j)$ gives $\prod x_j-\prod y_j\ge\prod(x_j-y_j)\ge\kappa(a)^3$.
- **Monotonicity.** $\kappa$ is decreasing because $8a^2(1-a)$ increases on $[0,2/3]$.
- **Retained correlation.** This combines with the remainder bound of Claim 2.

**Claim 4.** $\mathbb E\bar p=a$ and $\hat{\bar p}(\{1\})=\hat{\bar p}(\{2\})=-a$. Hence
$\hat g(\{0\})=1-2a$ and $\hat g(\{\ell\})=2a$, so
$c_1=(1-2a)^3-(2a)^3-(2a)^3$. The full polynomial follows from Claim 1 and is verified
exactly in the script.

**Claim 5.** $\sum_\ell|\hat p(\{\ell\})|^3$ is convex in $p$. Its maximum over the polytope
$\{p\in[0,1]^{2^r}:\mathbb Ep=a\}$ is therefore at a vertex: a 0/1 function with at most
one fractional entry. The script enumerates all vertices for $r\le4$ and bisects in $a$.

**Reproducibility.** Run
`python3 attempts/locally-decodable-codes-3-query/code/local_kernel_barrier.py` (numpy;
about 1 s). It prints:
- (A) "exact identity verified" and $c_1(M=2,a=1/5)=11/125$;
- (B) $a_r$ for $r=1..4$ as above;
- (C) the golden root check.

It establishes the identity on the tested instances and the vertex optima for $r\le4$. It
does not establish the optimum for $r\ge5$.

## What this means for the problem

- **Small $\delta$ is out of reach.** Per-triple, structure-blind local corruption cannot
  cancel weak triples unless the touched positions flip at rate $\ge0.19$. So it cannot by
  itself produce zero-advantage arguments at small $\delta$.
- **Hypergraph structure is required.** Below rate $0.19$, an adversary must exploit the
  triple hypergraph of the chosen target. Examples are the erasure of a vertex cover (the
  Katz–Trevisan smoothing step) or the $\mathbb F_2$-linear structure behind the
  conditioned hash.
- **What stays open.** Whether some local kernel family cancels *all* orders of $t$
  simultaneously at a rate in $(0.19,1/4)$ is open. A positive answer would give the first
  every-positive-advantage exponential bound for nonlinear 3-LDCs strictly below
  $\delta=1/4$. Claim 4 only does so at first order.
- **The main question.** Super-polynomial length for every constant $\delta,\varepsilon>0$
  is untouched.

## Dead ends

- **Beating $\tilde\Omega(k^3)$ directly.** I made no progress: no new spectral or
  combinatorial idea beyond the Kikuchi method.
- **Mixing local kernels to cancel all orders.** A global mixture of kernels makes the
  corrupted correlation $t\,Q_{\rm mix}(t^2)$, a convex combination of the components'
  $Q$'s, each a fixed polynomial. Examples are $Q=(1-2a)^3-8a^3$ for $M=1$ and
  $(1-2a)^3-16a^3-8a^3t^2$ for $M=2$. These are not proportional, so mixing them cannot
  make $Q_{\rm mix}\equiv0$ for $a<1/4$. Whether *some* kernel family has all odd
  coefficients vanishing below $1/4$ is unresolved. `[heuristic]` that it fails; I found no
  example.
- **Structure-blind replacement adversaries.** These set $Y_j=F_j(X^{(c_j)})$ with a random
  label field $c$ that is exchangeable and independent of the code. Under concentration
  they are mixtures of i.i.d. labels (de Finetti), and they need flip rate $1/4$ to cancel
  even the noisy-parity triple with $t=1$. `[sketch]`
- **Lean.** I did not attempt a formalization. The barrier concerns a proof method, not the
  frozen `Statement`, and the Core library has no notion of corruption kernels.

## Novelty check

- **Compared with.** The four earlier attempts in this folder; Gál–Mills (ACM TOCT 2012);
  Alrabiah–Guruswami–Kothari–Manohar (arXiv:2308.15403); Janzer–Manohar (arXiv:2411.14276).
- **Recent work.** A web search for 2025–2026 3-query LDC lower bounds surfaced only:
  - arXiv:2512.12960 (3-query RLDCs strictly stronger than 3-LDCs);
  - the ITCS 2025 matching-vector lower bounds.

  Neither changes the status.
- **Earlier attempts.**
  - The 2026-12-05 attempt reports the $M=4$ bias obstruction and $t=1$ thresholds, but not
    the weak-triple (first-order) coefficient or a barrier uniform in $M$.
  - The 2026-12-03 attempts treat only the $t=1$/linear case.
- **What I believe is new.** I found no statement of the first-order identity, the $(3-\sqrt5)/4$
  local-kernel barrier, or its identity with the pairwise Fréchet barrier. The search was
  limited, so I make no strong priority claim.

## References

- A. Gál and A. Mills, "Three-query locally decodable codes with higher correctness require
  exponential length," *ACM Trans. Comput. Theory* 3(2), 2012.
- O. Alrabiah, V. Guruswami, P. K. Kothari, P. Manohar, "A near-cubic lower bound for 3-query
  locally decodable codes from semirandom CSP refutation," STOC 2023, arXiv:2308.15403.
- O. Janzer, P. Manohar, "A $k^{q/(q-2)}$ lower bound for odd query locally decodable codes
  from bipartite Kikuchi graphs," arXiv:2411.14276.
- J. Katz, L. Trevisan, "On the efficiency of local decoding procedures for error-correcting
  codes," STOC 2000.
- Earlier attempts in this folder: `2026-12-03-codex-attack-ldc.md`,
  `2026-12-03-codex-scheduled.md`, `2026-12-05-gemini-4-neon-opposite-target-nonlinear-3ldc.md`,
  `2026-12-06-claude-opus-5-5-audit-correlated-hash.md`.
