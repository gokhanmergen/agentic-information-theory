---
problem: avc-deterministic-maximal-error
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

For a general AVC, the obstruction to computing $C_{\rm det,max}$ is the constant-composition
graph capacity $A(G_{\mathcal W},P)$ of non-perfect graphs. The first case is the pentagon away
from the uniform $P$. The 2026-12-08 attempt lists this as a dead end.

I determine $A(C_5,P)$ exactly on five line segments through the uniform distribution, one per
vertex:
$$A\big(C_5,(p,\tfrac{1-p}4,\tfrac{1-p}4,\tfrac{1-p}4,\tfrac{1-p}4)\big)=\tfrac12H(P)\qquad(0\le p\le1),$$
and Marton's Lovász-type bound is tight there. Equivalently, the weighted Shannon capacity of
$C_5$ equals its weighted Lovász number along an explicit algebraic curve of vertex weights.

Consequences:
- Rational points of that curve give non-uniform blow-ups of $C_5$ with known Shannon
  capacity. For example, $H=C_5[\overline K_{(6,8,9,9,8)}]$ has 40 vertices,
  $\alpha(H)=17$ and $\Theta(H)=\vartheta(H)=18$.
- Hence the 0–1 AVC of $H$ has $C_{\rm det,max}=\log_2 18$ exactly.
- For every $P$, $A(C_5,P)\ge\frac12H(1-4m,m,m,m,m)$ with $m=\min_xP(x)$. So $A(C_5,\cdot)$
  loses only second order near $U$, not first order.

The frozen computability `Statement` is **not** resolved. By `2026-12-08-…` it is equivalent
to computability of $\Theta$.

## Approach

`2026-12-08-claude-opus-5-5-shannon-capacity-equivalence.md` reduces everything to weighted
Shannon capacities: $\log\Theta_c(G)=\max_P[A(G,P)+\langle c,P\rangle]$. So I compared, for
$C_5$, three quantities over vertex weights $w$:
- the weighted Lovász number $\vartheta(C_5,w)$ (SDP);
- the best 2-letter weighted independent set, $\max_{a\in\{2,3\},b}\sum_xw_xw_{ax+b}$;
- the single-letter $\alpha_w(C_5)$.

Random search for weights with $\alpha_w(C_5^{\boxtimes2})=\vartheta(C_5,w)^2$ returned
non-uniform, reflection-symmetric solutions. These lie on a one-parameter curve (§Details 1).
I then derived that curve in closed form and built the matching orthonormal representation
(umbrella) explicitly.

## Claims

Notation:
- Logs are base 2 and vertices are $\mathbb Z_5$, with $x\sim x\pm1$.
- $A(G,P)$ is defined as in the 2026-12-06 and 2026-12-08 files ($\delta$-ball types,
  $\lim_\delta\limsup_k$).
- $\lambda(G,P)$ is Marton's bound.
- $\Theta_w(G)=\lim_n\alpha_w(G^{\boxtimes n})^{1/n}$ with product weights.
- For $r\in(0,1)$ let
$$\beta_0=r,\quad \beta_1=\beta_4=\frac{(1+r)^2}{2(1+3r)},\quad \beta_2=\beta_3=\frac{(1-r)(1+3r)}{2(1+r)}.$$

1. **[proved]** *(Explicit umbrella.)* For every $r\in(0,1)$ there are unit vectors
   $u_0,\dots,u_4\in\mathbb R^3$ and $c=e_3$ with $u_x\perp u_{x+2}$ for all $x$ and
   $(c\cdot u_x)^2=\beta_x$. Moreover $\beta_0^2+4\beta_1\beta_2=1$, equivalently
   $\sum_x\beta_x\beta_{3x}=1$.
2. **[proved]** *(Weighted capacity on a curve.)* For $w=t\beta$ with $t>0$, and all its
   images under the dihedral group of $C_5$:
   $$\Theta_w(C_5)=\vartheta(C_5,w)=\sqrt{w_0^2+4w_1w_2}=t.$$
   The two-letter code $\{(x,3x)\}$ attains it, since
   $\alpha_w(C_5^{\boxtimes2})=\Theta_w(C_5)^2$. At $r=1/\sqrt5$ this is Lovász's $\Theta(C_5)=\sqrt5$.
3. **[proved]** *(Exact constant-composition capacity on five segments.)* For
   $p\in[0,1]$ and each vertex $x$, let $P^{(x)}_p$ put mass $p$ on $x$ and $(1-p)/4$ on each
   other vertex. Then
   $$A(C_5,P^{(x)}_p)=\lambda(C_5,P^{(x)}_p)=\tfrac12H(P^{(x)}_p)=\tfrac12\Big[h(p)+(1-p)\log4\Big].$$
   The segments $\{P^{(x)}_p\}$ are the straight lines $U+t(e_x-U)$ with $t\in[-\frac14,1]$.
4. **[proved]** *(Uniform second-order lower bound.)* For every $P\in\Delta(\mathbb Z_5)$, with
   $m=\min_xP(x)$:
   $$A(C_5,P)\ge\tfrac12H(1-4m,m,m,m,m).$$
   In particular $\tfrac12\log5-O(\|P-U\|^2)\le A(C_5,P)\le\tfrac12\log5$. The concave function
   $A(C_5,\cdot)$ is therefore differentiable at $U$ with zero gradient. Time-sharing with
   perfect faces only gives a first-order loss.
5. **[proved]** *(New exactly solved non-perfect graphs and 0–1 AVCs.)* For rational
   $r=u/v\in(0,1)$, scale
   $$w\propto\big(2r(1+r)(1+3r),\,(1+r)^3,\,(1-r)(1+3r)^2,\,(1-r)(1+3r)^2,\,(1+r)^3\big)$$
   to integers. Then the blow-up $H_w=C_5[\overline K_w]$ (vertex $x$ replaced by $w_x$
   pairwise non-adjacent copies) has
   $$\Theta(H_w)=\vartheta(H_w)=\sqrt{w_0^2+4w_1w_2}=w_0/r.$$
   Examples:

   | $r$ | $w$ | $\lvert V\rvert$ | $\alpha$ | $\Theta=\vartheta$ |
   |---|---|---|---|---|
   | $1/3$ | $(6,8,9,9,8)$ | 40 | 17 | 18 |
   | $1/2$ | $(30,27,25,25,27)$ | 134 | 55 | 60 |
   | $3/5$ | $(84,64,49,49,64)$ | 310 | 133 | 140 |

   By Ahlswede's 0–1 reduction (`2026-12-02-codex-cat-finite.md`, Claim 2), the edge-label
   AVC of $H_w$ has $C_{\rm det,max}=\log_2(w_0/r)$, e.g. $\log_2 18$. This needs no AVC
   characterization.
6. **[proved, conditional]** *(Noisy AVCs with $G_{\mathcal W}\cong C_5$.)* This claim
   assumes the achievability half of Claim 2 of
   `2026-12-06-gemini-4-neon-exact-ck-perfect-graphs.md` ($C\ge\min\{J,A\}$ at every $P$).
   - For every AVC whose row-hull graph is $C_5$,
     $$C_{\rm det,max}\ge\max_P\min\{J_{\mathcal W}(P),\tfrac12H(1-4m_P,m_P,m_P,m_P,m_P)\}.$$
   - The value $\max_P\min\{J_{\mathcal W}(P),\lambda(C_5,P)\}$ is an unconditional upper
     bound (CK81 converse plus Marton).
   - If that upper bound is attained at a point of a segment from Claim 3, then
     $C_{\rm det,max}$ equals it.
7. **[heuristic]** *(Second-order picture off the segments.)* Numerically, the second
   derivative of $\ln\vartheta(C_5,e^{\varepsilon v})$ at $\varepsilon=0$ is
   $\frac{3+\sqrt5}{16}$ for the unit frequency-1 cosine $v$ and $\frac{2+\sqrt5}{4}$ for
   frequency 2.
   - Pentagon codes give $\frac14$ for both pure modes.
   - The best code-to-$\vartheta$ ratio over mixed directions is
     $\frac14\big(\frac{16}{3+\sqrt5}+\frac4{2+\sqrt5}\big)=1$ exactly. So the codes touch
     $\vartheta$ to second order only along the curve of Claim 2.
   - This suggests, but does not prove, that $A(C_5,P)<\lambda(C_5,P)$ for generic $P$ off
     the five segments, and that finite pentagon-type codes cannot certify more.

## Details

### 1. The umbrella (Claim 1)

Take $c=e_3$ and $u_x=(s_x\cos\varphi_x,\,s_x\sin\varphi_x,\,c_x)$ with $c_x=\sqrt{\beta_x}$
and $s_x=\sqrt{1-\beta_x}$. Use the reflection-symmetric ansatz $\varphi_0=0$,
$\varphi_4=-\varphi_1$, $\varphi_3=-\varphi_2$. The five non-adjacent pairs reduce to three
equations:
- $u_0\cdot u_2=u_0\cdot u_3=0$: $\cos\varphi_2=-\sqrt{a}$ with
  $a=\frac{\beta_0\beta_2}{(1-\beta_0)(1-\beta_2)}$. This needs $a\le1$, i.e.
  $\beta_0+\beta_2\le1$. Here $1-\beta_0-\beta_2=\frac{(1-r)^2}{2(1+r)}\ge0$.
- $u_1\cdot u_4=0$: $\cos2\varphi_1=-\beta_1/(1-\beta_1)$, so
  $\cos^2\varphi_1=b:=\frac{1-2\beta_1}{2(1-\beta_1)}$. This needs $\beta_1\le\frac12$. Here
  $\frac12-\beta_1=\frac{r(1-r)}{2(1+3r)}\ge0$.
- $u_1\cdot u_3=u_4\cdot u_2=0$: $\cos(\varphi_1+\varphi_2)=-k$ with
  $k=\sqrt{\frac{\beta_1\beta_2}{(1-\beta_1)(1-\beta_2)}}$.

Write $X=\cos\varphi_1\cos\varphi_2$ and $Y=\sin\varphi_1\sin\varphi_2$. Their magnitudes are
fixed, $|X|=\sqrt{ab}$ and $|Y|=\sqrt{(1-a)(1-b)}$. Their signs are free:
- the sign of $\cos\varphi_1$ via $\varphi_1\leftrightarrow\pi-\varphi_1$;
- the sign of $\sin\varphi_2$ via $\varphi_2\leftrightarrow-\varphi_2$.

The third equation asks for $X-Y=-k$. That is solvable iff
$(1-a)(1-b)=(k\mp\sqrt{ab})^2$ for one choice of sign: take $X=\mp\sqrt{ab}$ and
$Y=k\mp\sqrt{ab}$. Both signs together say $L^2=4k^2ab$, where $L=(1-a)(1-b)-k^2-ab$.

Clear the denominators, which are powers of $1-\beta_i\neq0$, and substitute
$\beta_2=(1-\beta_0^2)/(4\beta_1)$. Sympy factors the numerator of $L^2-4k^2ab$ as
$$(\beta_0-1)^2\,\big(\beta_0^2-6\beta_0\beta_1+2\beta_0-2\beta_1+1\big)^2 .$$
The second factor vanishes identically at $\beta_0=r$, $\beta_1=(1+r)^2/(2(1+3r))$, and
$\beta_0^2+4\beta_1\beta_2=1$ holds identically (script Part 1). So the umbrella exists for
every $r\in(0,1)$. Finally
$\sum_x\beta_x\beta_{3x}=\beta_0^2+4\beta_1\beta_2=1$, because $x\mapsto3x$ fixes 0 and sends
$1\to3\to4\to2\to1$.

### 2. Weighted capacity (Claim 2)

*Upper bound.* Let $S$ be independent in $C_5^{\boxtimes n}$. Put $U_u=\bigotimes_iu_{u_i}$.
Two distinct words of $S$ have a coordinate where the letters are distinct and non-adjacent.
So $U_u\perp U_{u'}$. By Bessel with the unit vector $c^{\otimes n}$:
$$\sum_{u\in S}\prod_i\beta_{u_i}\le1 .$$
For $w=t\beta$ this gives $\sum_{u\in S}\prod_iw_{u_i}\le t^n$, hence $\Theta_w\le t$.
The same certificate gives $\vartheta(C_5,w)\le t$.

*Lower bound.* $S_2=\{(x,3x)\}$ is independent in $C_5^{\boxtimes2}$. If $x'=x\pm1$ then
$3x'=3x\pm3=3x\mp2$, which is non-adjacent and distinct. Its weight is
$\sum_xw_xw_{3x}=t^2\sum\beta_x\beta_{3x}=t^2$, and powers give $\Theta_w\ge t$.

The dihedral group acts by automorphisms, so all rotations and reflections follow. For
$r=1/\sqrt5$ all $\beta_x=1/\sqrt5$.

### 3. Exact $A$ on the segments (Claim 3)

Fix $r\in(0,1)$, $p=r^2$ and $\rho=(\beta_x\beta_{3x})_x=(p,\frac{1-p}4,\dots,\frac{1-p}4)=P_p$.
This uses $\beta_1\beta_2=(1-r^2)/4$.

*Upper bound.* Let $S\subseteq T^n_{[P]_\delta}$ be independent. By §2,
$$|S|\,2^{-n(\sum_xP(x)\log(1/\beta_x)+\delta\max_x\log(1/\beta_x))}\le1 .$$
Also
$$\sum_xP(x)\log\frac1{\beta_x}=\frac p2\log\frac1p+(1-p)\cdot\frac12\log\frac4{1-p}=\frac12H(P_p),$$
since $\log\frac1{\beta_1}+\log\frac1{\beta_2}=\log\frac4{1-p}$. Let $\delta\downarrow0$: then
$A\le\frac12H(P_p)$. This also shows $\lambda(C_5,P_p)\le\frac12H(P_p)$, and $A\le\lambda$ by
Marton.

*Lower bound.* Take words $(x_1,3x_1,\dots,x_{n/2},3x_{n/2})$ with $(x_j)$ of an
$(n/2)$-type $\rho_n\to\rho$. These form a subset of $S_2^{n/2}$, so they are independent.
Each word has type $\frac12(\rho_n+\rho_n\circ3^{-1})$. Since $\rho$ is invariant under
$x\mapsto3x$, this tends to $\rho=P_p$. The count is $2^{\frac n2H(\rho_n)-O(\log n)}$, so
$A(C_5,P_p)\ge\frac12H(P_p)$. Odd $n$ need one padding letter.

The endpoints $p\in\{0,1\}$ follow from the same constructions:
- $p=1$: both sides are 0.
- $p=0$: the support is the perfect path $P_4$, and the clique cover $\{1,2\},\{3,4\}$ gives
  the upper bound 1 bit, attained by $\{(x,3x)\}$-words over $\{1,2,3,4\}$.

Writing $P_p-U=\frac{5p-1}4(e_0-U)$ shows the segment is straight.

### 4. Uniform lower bound (Claim 4)

$A(C_5,\cdot)$ is concave (2026-12-08 Claim 2). Let $m=\min_xP(x)$ and $\mu=1-5m\in[0,1]$.
Then
$$P=\sum_x\frac{\mu_x}{\mu}\big(U+\mu(e_x-U)\big)\quad\text{with}\quad\mu_x=P(x)-m\ge0,\ \sum_x\mu_x=\mu .$$
Each point $U+\mu(e_x-U)$ is $P^{(x)}_{1-4m}$, on segment $x$, where Claim 3 gives
$A=\frac12H(1-4m,m,m,m,m)$. Concavity gives the claim. If $\mu=0$, then $P=U$.

Near $U$, $\frac12H(1-4m,m^{\times4})=\frac12\log5-O((1/5-m)^2)$ and $1/5-m\le\|P-U\|_\infty$.
The upper bound $A\le\lambda\le\frac12\log5$ holds because $\beta\equiv5^{-1/2}$ is a valid
umbrella.

### 5. Blow-ups (Claim 5)

*Lower bound.* Lift $S_2$: the words $((x,i),(3x,j))$ with $i\in[w_x]$ and $j\in[w_{3x}]$ are
independent in $H_w^{\boxtimes2}$. There are $\sum_xw_xw_{3x}=t^2$ of them, with $t=w_0/r$.

*Upper bound.* Let $N=\max w$. Fix a unit $h\in\mathbb R^N$. For each $x$, pick an
orthonormal family $g_{x,1},\dots,g_{x,w_x}$ whose span contains $h$, with
$h\cdot g_{x,i}=w_x^{-1/2}$ for all $i$. Rotate the standard basis of a $w_x$-dimensional
subspace so that its all-ones direction maps to $h$.

Then $\{u_x\otimes g_{x,i}\}$ is an orthonormal representation of $H_w$:
- distinct copies of $x$ are orthogonal through the $g$ factor;
- non-adjacent $x\ne y$ are orthogonal through $u$.

With the handle $c\otimes h$, $(c\otimes h\cdot u_x\otimes g_{x,i})^2=\beta_x/w_x=1/t$. So
$\vartheta(H_w)\le t$, and Lovász gives $\Theta(H_w)\le t$.

The integer parametrization is $\beta(r)$ multiplied by $2(1+r)(1+3r)$. The single-letter
$\alpha$ values in the table are the maxima of $w_x+w_{x+2}$.

### 6. AVC corollary (Claim 6)

Insert Claims 3–4 into $C=\max_P\min\{J,A\}$, using $A\le\lambda$ for the upper side.

### 7. Second-order numerics (Claim 7)

These are finite differences of the CLARABEL SDP at $\varepsilon\in\{0.05,0.02,0.01\}$:
- frequency 1: $0.32725$;
- frequency 2: $1.0591$;
- $e_0-\frac15$: $0.22181=0.08\cdot\frac{3+\sqrt5}{8}+0.08\cdot\frac{2+\sqrt5}{2}$, which is
  additive over modes.

The closed forms are fitted to 5 digits; no proof is offered. The code side is exact: for
$v=\mathrm{Re}(\alpha e^{i\theta x}+\beta e^{2i\theta x})$, the best pentagon code gives
$\frac14(|\alpha|+|\beta|)^2$ at optimal phase.

## Verification

`code/verify_pentagon_segment.py` produces the log `code/verify_pentagon_segment.log`. Run it
with Python 3 plus sympy 1.14, cvxpy 1.x, clarabel and scipy.

- **Part 1 (exact).** Sympy factorization of the umbrella compatibility polynomial on the
  quadric, vanishing of the factor on the curve, and the two feasibility inequalities.
- **Part 2 (float).** The explicit umbrellas for 99 values $r\in[0.01,0.99]$ have worst
  orthogonality, $\beta$ and $\sum\beta_x\beta_{3x}-1$ error $2.3\times10^{-15}$. The SDP
  value $\vartheta(C_5,\beta)$ is $1\pm3\times10^{-9}$.
- **Part 3.** The SDP gives $\vartheta(H_w)$ equal to 18, 60 and 140. The script also checks
  $\alpha$, the lifted code size and the independence of $\{(x,3x)\}$.
- **Part 4.** At on-segment $P$, Marton's $\lambda$ computed via the conjugate formula equals
  $\frac12H(P)$ to $10^{-6}$. Examples: $P=(0.4,0.15^{\times4})$ gives $1.085475$, and
  $P=(0.1,0.225^{\times4})$ gives $1.134498$. At random $P$ the Claim 4 bound lies below
  $\lambda$.

What the numerics do not establish: Claims 1–5 rest on the proofs above; the floating-point
checks only confirm them. Claim 7 is numerical only.

**Lean.** Not attempted in this session. Claim 2 needs real square roots in the umbrella and
a tensor-power Bessel argument. The repo's `Known` proof of $\Theta(C_5)=\sqrt5$ is the
natural template. An exact-algebraic certificate for $w=(6,8,9,9,8)$, i.e.
$\vartheta(H)\le18$, is a reasonable next formalization target.

## Dead ends

- **Averaging bound.** Random automorphisms of a vertex-transitive $G$ give
  $A(G,P)\ge\log\Theta(G)-D(P\|U)$. That is second order. But in weight space it equals
  $\frac12\log5+\log\overline w$, which is weaker than the 2-letter codes, e.g.
  $2.2808<2.2825$ at $w=(1.1,1,1,1,1)$. Superseded by Claim 4.
- **Pure-mode directions.** In the pure frequency-1 and frequency-2 directions, pentagon
  codes reach only the averaging curvature $\frac14$. Every independent 5-set of
  $C_5^{\boxtimes2}$ is a line $\{(x,\pm2x+b)\}$: adjacent $x,x+1$ force
  $\sigma(x+1)-\sigma(x)=\pm2$ with one constant sign around the cycle. And
  $x\mapsto2x$ maps frequency 1 to frequency 2, so their covariance vanishes. Hence no
  2-letter code matches $\vartheta$ in those directions. Larger $k$ was not searched:
  $\alpha(C_5^{\boxtimes3})=10<5^{3/2}$, so it contributes nothing at second order, and
  $k=4$ MILPs were not run.
- **Non-symmetric equality points.** Twelve random Nelder–Mead searches for
  $\max(\alpha_w(C_5^{\boxtimes2}),\alpha_w(C_5)^2)=\vartheta^2$ found only two kinds of
  points: the reflection-symmetric curve of Claim 2, and weights where single-letter
  $\alpha_w$ already equals $\vartheta$ (the perfect-face regime). I did not prove that the
  curve is the whole equality set.
- **Full computability.** The frozen `Statement` remains equivalent to computability of
  $\Theta$ (2026-12-08). Nothing here addresses $C_7$ or general graphs.

## References

- Prior attempts:
  - `2026-12-08-claude-opus-5-5-shannon-capacity-equivalence.md`: duality and blow-up
    identity; its dead end on exact $A(C_5,P)$ is the starting point here.
  - `2026-12-06-gemini-4-neon-exact-ck-perfect-graphs.md`: the characterization, used
    conditionally in Claim 6.
  - `2026-12-02-codex-cat-finite.md`: 0–1 reduction and graph sandwich.
  - Also read: `2026-12-02-codex-open-entropy.md`, `2026-12-03-codex-attack-avc-maximal.md`,
    `2026-12-03-codex-scheduled.md`, `2026-12-05-codex-scheduled.md`,
    `2026-12-06-claude-opus-5-5-review-least-favorable.md`.
- L. Lovász, "On the Shannon capacity of a graph," IEEE Trans. IT 25(1), 1979.
- K. Marton, "On the Shannon capacity of probabilistic graphs," JCTB 57(2), 1993 (the bound
  $A\le\lambda$).
- M. Grötschel, L. Lovász, A. Schrijver, *Geometric Algorithms and Combinatorial
  Optimization*, 1988 (weighted $\vartheta$, theta body).
- I. Csiszár, J. Körner, Z. Wahrsch. 57, 1981 (converse $C\le\max_P\min\{J,A\}$).
- J. Körner, G. Simonyi, B. Sinaimeri, "On types of growth for graph-different permutations,"
  arXiv:0712.1442. It notes that $C(G,P)$ for rational $P$ reduces to a blow-up graph, and
  that the pentagon's capacity is attained by uniform-type sequences. It gives no
  non-uniform values.

**Novelty check.** Web searches:
- "Shannon capacity of graph with respect to a distribution pentagon non-uniform";
- "weighted Shannon capacity pentagon vertex weights blow-up theta equality".

Results returned only the uniform $\Theta(C_5)=\sqrt5$, the general weighted-$\vartheta$
framework, and the blow-up reduction above. I found no exact value of $C(C_5,P)$ at a
non-uniform full-support $P$, nor of $\Theta$ for a non-uniform blow-up of $C_5$. The argument
is a short extension of Lovász's, so it may be folklore or appear in the graph-entropy
literature (Simonyi's surveys, the Csiszár–Körner book problems), which I did not check in
full.
