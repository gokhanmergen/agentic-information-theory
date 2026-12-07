---
problem: nonparametric-holder-kl-risk-log-gap
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: community-reviewed
---

## Summary

On $[0,1]$ with every smoothness $\beta>0$, the minimax forward-KL risk
has order $n^{-\beta/(\beta+1)}$ exactly when the radius exceeds
$$L_0(\beta)=\frac{\Gamma(\beta+2)}{\Gamma(\beta-\ell+1)},\qquad \ell=\lceil\beta\rceil-1 .$$
At and below $L_0(\beta)$ the risk is polynomially smaller.
For $0<\beta\le2$ the full dichotomy is
$R_n\asymp n^{-2\beta/(2\beta+1)}$ for $L\le L_0(\beta)$ and
$R_n\asymp n^{-\beta/(\beta+1)}$ for $L>L_0(\beta)$, with no logarithms.
For $\beta\in(1,2]$ this includes the critical radius
$L_0=\beta(\beta+1)$, where densities vanish at an endpoint with order $\beta$.
For $\beta\in(1,2]$ no radius yields a density floor: $2x$ belongs to every class.
For $\beta>2$ the exact rate at and below $L_0$ remains open, with the fast rate conjectured.
The Lean module `HolderKlCriticalEnvelope` formalizes the one-variable comparison step behind the critical-radius envelope (Claim 3), in nonstrict form. No other claim here is formalized.

## Approach

The direct-modulus case $\beta\le1$ was settled by integrating the
Hölder condition ([12-01 attempt](2026-12-01-codex-smoothed-histograms.md)).
For $\beta>1$ the same integration must be done around the Taylor
polynomial, and the sharp remainder constant
$\Gamma(\alpha+1)/\Gamma(\beta+1)$ gives a mass inequality. That
inequality yields three things. It gives the threshold for degenerate
zeros. It gives quantitative nondegeneracy below the threshold, and
it gives a lower envelope for the density near the boundary.
The upper bound uses a one-sided cover built cell-by-cell on a
dyadic partition toward the endpoints, with accuracy adapted to the
envelope. This removes the logarithm that a single uniform
accuracy incurs ([12-05 attempt](2026-12-05-codex-scheduled.md),
Claim 2, case $\kappa=1$).

## Claims

Notation. $d=1$. Write $\beta=\ell+\alpha$ with $\ell\in\mathbb N$ and
$\alpha\in(0,1]$. $\mathcal F_{\beta,L}$ is the class used by the
Lean suite (`holderClass 1 β L`). It contains the probability
densities $f\in C^\ell[0,1]$ with
$|f^{(\ell)}(x)-f^{(\ell)}(y)|\le L|x-y|^\alpha$. Write
$R_n(\beta,L)$ for its minimax expected forward KL risk. Also put
$c_\beta=\Gamma(\alpha+1)/\Gamma(\beta+1)$, so that $L_0=(\beta+1)/c_\beta$.
Let $m(x)=x^{\beta+1}+(1-x)^{\beta+1}$, $h=1-m$, and $w(x)=\min(x,1-x)$.

1. **[proved]** *(Sharp Taylor–mass inequality.)* For every
   $f\in\mathcal F_{\beta,L}$ and $x_0\in[0,1]$, the Taylor polynomial
   $P_{x_0}$ of degree $\ell$ satisfies
   $\int_0^1P_{x_0}\ge 1-(L/L_0)\,m(x_0)$. Consequently
   $\sum_{j\le\ell}|f^{(j)}(x_0)|/(j+1)!\ge 1-(L/L_0)m(x_0)$.
   - If $L<L_0$, no density in the class has a point where
     $f,\dots,f^{(\ell)}$ all vanish. In particular none vanishes on an
     open set.
   - If $L=L_0$, the only such pairs are $f=(\beta+1)x^\beta$ at $x_0=0$
     and its reflection at $x_0=1$.
2. **[proved]** *(Slow regime.)* If $L>L_0(\beta)$ then
   $R_n(\beta,L)\asymp n^{-\beta/(\beta+1)}$.
3. **[proved]** *(Envelopes.)* Let $L\le L_0(\beta)$.
   - If $\beta\le1$: $f\ge c\,w$ on $[0,1]$, with $c=2(1-2^{-\beta})$.
   - If $1<\beta\le2$: $f\ge c\,w^2$ on $[0,1]$, with $c=c(\beta,L)>0$.
   - If $1<\beta\le 2$ and $L<L_0$: $f\ge c\,w$.
4. **[proved]** *(Envelope-adapted cover.)* Let $\mathcal G\subset\mathcal F_{\beta,L}$
   with $f\ge c\,w^\gamma$ for all $f\in\mathcal G$ and some fixed
   $0\le\gamma<2\beta+1$. Then the minimax forward-KL risk over
   $\mathcal G$ is $O(n^{-2\beta/(2\beta+1)})$, with no logarithm.
5. **[proved]** *(Sharp dichotomy for $\beta\le2$.)* For $0<\beta\le2$,
   $R_n(\beta,L)\asymp n^{-2\beta/(2\beta+1)}$ for $0<L\le L_0(\beta)$, and
   $R_n(\beta,L)\asymp n^{-\beta/(\beta+1)}$ for $L>L_0(\beta)$.
   Here $L_0=\beta+1$ for $\beta\le1$ and $L_0=\beta(\beta+1)$ for $1<\beta\le2$.
6. **[proved]** *(Threshold for every $\beta$.)* For every $\beta>2$ there is
   $\theta=\theta(\beta,L)>0$ with $R_n(\beta,L)=O(n^{-\beta/(\beta+1)-\theta})$
   for all $L\le L_0(\beta)$. Explicitly:
   - for $L<L_0$, the exponent is $(\ell+1)\beta/((\ell+1)\beta+\ell)$;
   - for $L=L_0$, it is $(\beta+\alpha)/(\beta+\alpha+1)$.

   Together with Claims 2 and 5, the rate $n^{-\beta/(\beta+1)}$ holds on
   $[0,1]$ **if and only if** $L>L_0(\beta)$, for every $\beta>0$.
7. **[proved]** *(Sufficient radius in dimension $d$.)* For $\ell\ge1$ and
   $d\ge1$, with the coordinate-derivative seminorm and the
   $\ell_\infty$ distance of the Lean suite: if $L>L_0(\beta)/d$, then
   $R_n\asymp n^{-\beta/(\beta+d)}$.
8. **[conjectural]** For every $\beta>2$ and $L\le L_0(\beta)$,
   $R_n(\beta,L)\asymp n^{-2\beta/(2\beta+1)}$.

## Details

### Lemma A (sharp remainder)

If $g\in C^\ell$ on an interval with $[g^{(\ell)}]_\alpha\le L$, then
$|g(x)-P_{x_0}(x)|\le Lc_\beta|x-x_0|^\beta$. For $\ell=0$ this is
the hypothesis. For $\ell\ge1$, the integral remainder gives
$$g(x)-P_{x_0}(x)=\int_{x_0}^x\frac{(x-t)^{\ell-1}}{(\ell-1)!}
\bigl(g^{(\ell)}(t)-g^{(\ell)}(x_0)\bigr)\,dt .$$
With $u=|x-x_0|$ its absolute value is at most
$L\int_0^u\frac{(u-s)^{\ell-1}}{(\ell-1)!}s^\alpha ds
=L u^\beta\frac{B(\ell,\alpha+1)}{(\ell-1)!}=Lc_\beta u^\beta$.
The same applies to $g^{(j)}$ with $\beta-j$ in place of $\beta$.

### Lemma B (uniform derivative bound)

There is $M=M(\beta,L)$ with $|f^{(j)}|\le M$ on $[0,1]$ for all
$f\in\mathcal F_{\beta,L}$ and $j\le\ell$. Indeed $|f-P_0|\le Lc_\beta$.
Hence $\int_0^1|P_0|\le1+Lc_\beta$. Norms on polynomials of degree
$\le\ell$ are equivalent, so $\sup_{[0,1]}|P_0^{(j)}|\le K_\ell(1+Lc_\beta)$.
Finally $|f^{(j)}-P_0^{(j)}|\le Lc_{\beta-j}$ by Lemma A applied to $f^{(j)}$.

### Claim 1

By Lemma A, $f\le P_{x_0}+Lc_\beta|x-x_0|^\beta$. Integrating over
$[0,1]$ gives
$1\le\int_0^1P_{x_0}+Lc_\beta m(x_0)/(\beta+1)=\int_0^1 P_{x_0}+(L/L_0)m(x_0)$.
Also
$|\int_0^1(x-x_0)^jdx|\le\int_0^1|x-x_0|^jdx\le 1/(j+1)$, which gives the
second form. Since $m\le1$, $L<L_0$ forces the left side to be at
least $1-L/L_0>0$. At $L=L_0$ a degenerate zero forces
$1\le m(x_0)$. Since $m<1$ on $(0,1)$, this means $x_0\in\{0,1\}$
with equality in the integrated Taylor bound. Then
$f^{(\ell)}(t)=L_0|t-x_0|^\alpha$, and the vanishing lower derivatives
give $f=(\beta+1)x^\beta$ or its reflection.

### Claim 2

For $a\in(0,1)$ put $g_a(x)=(\beta+1)(x-a)_+^\beta/(1-a)^{\beta+1}$. It
lies in $C^\ell[0,1]$ because $\beta-j>0$ for $j\le\ell$, and it integrates to one. Its derivative is
$g_a^{(\ell)}=\frac{(\beta+1)\Gamma(\beta+1)}{\Gamma(\alpha+1)(1-a)^{\beta+1}}(x-a)_+^\alpha$.
By $|s_+^\alpha-t_+^\alpha|\le|s-t|^\alpha$ this is $\alpha$-Hölder with
constant $L_0/(1-a)^{\beta+1}$. Choose $a>0$ so small that this constant
is less than $L$. Then $g_a$ vanishes on the ball $(0,a)=B(a/2,a/2)\subset[0,1]$.
The Lean theorem `minimax_forwardKL_lower` (d=1) then gives
$R_n\ge c\,n^{-\beta/(\beta+1)}$. The Lean theorem `minimax_forwardKL_upper`
gives the matching upper bound. The formula recovers
$L_0=\beta+1$ for $\beta\le1$, which is the one-dimensional case
of the 12-01 threshold. It also gives $6$ at $\beta=2$ and $24$ at $\beta=3$.

### Claim 3

*Case $\beta\le1$.* Here $\ell=0$, so $P_{x}=f(x)$ and Claim 1 reads $f(x)\ge h(x)$. The
function $h$ is concave, since $h''=-(\beta+1)\beta[x^{\beta-1}+(1-x)^{\beta-1}]<0$.
It vanishes at $0$ and $1$ and satisfies $h(1/2)=1-2^{-\beta}$, so
$h\ge2(1-2^{-\beta})w$.

*Case $1<\beta\le2$, $L\le L_0$.* Here $\ell=1$, $c_\beta=1/\beta$, and
$\int_0^1P_x=f(x)+f'(x)(\tfrac12-x)$. Claim 1 gives
$$f(x)+f'(x)(\tfrac12-x)\ge h(x)\ge c_0 w(x),\qquad c_0=2(1-2^{-\beta})\ge1.\tag{A}$$

- *Left boundary layer.* Let $y\in(0,1/4]$ with
  $f(y)\le y^2/2$. Since $\tfrac12-y\in[\tfrac14,\tfrac12)$, (A) gives
  $f'(y)\ge2(y-y^2/2)\ge\tfrac74y$. Put $u(y)=f(y)-y^2/2$. Then
  $u(0)=f(0)\ge0$, and $u'(y)\ge\tfrac34y>0$ whenever $u(y)\le0$ and
  $y\in(0,1/4]$.
- *Comparison step.* Suppose $u(x)<0$ for some $x\in(0,1/4]$. Let
  $y_1=\sup\{y\in[0,x]:u(y)\ge0\}$. By continuity $u(y_1)\ge0$, so
  $y_1<x$, and $u<0$ on $(y_1,x]$. The mean value theorem gives
  $\xi\in(y_1,x)$ with $u(x)-u(y_1)=u'(\xi)(x-y_1)>0$. This is a
  contradiction. If $u(x)=0$, then $u'(x)>0$ gives points just left of $x$
  where $u<0$, and the same contradiction follows. Hence $f(x)>x^2/2$ on
  $(0,1/4]$, and by reflection on $[3/4,1)$. This step is the Lean lemma
  `envelope_of_slope`.
- *Middle.* Let $x\in[1/4,3/4]$ with $f(x)\le t$. For $0<s\le1/4$, the
  inequality $f(x\mp s)\ge0$ and the Taylor bound give
  $|f'(x)|\le t/s+(L/\beta)s^{\beta-1}$. By (A),
  $\tfrac14\le h(x)\le t+|f'(x)|/4$. Fix $s_1\in(0,1/4]$ with
  $(L/(4\beta))s_1^{\beta-1}\le1/16$. Then
  $t\ge t_0:=\tfrac3{16}/(1+1/(4s_1))$.
- *Conclusion.* $f\ge\min(1/2,4t_0)\,w^2$.

*Case $1<\beta\le2$, $L<L_0$ (linear envelope).* Let $\eta=1-L/L_0$. By (A),
$f(x)+|f'(x)|/2\ge\eta$. Let $x_1=\min\{1/2,(\eta\beta/(2L))^{1/(\beta-1)}\}$,
so $(L/\beta)s^\beta\le\eta s/2$ for $s\le x_1$. Put $c=\eta x_1/2$ and
suppose $f(x)<cx$ with $x\le1/2$. Then $|f'(x)|\ge\eta$.

- If $f'(x)\ge\eta$, step left by $s=\min(x,x_1)$. This gives
  $f(x-s)\le cx-\eta s/2<0$.
- If $f'(x)\le-\eta$, step right by $x_1$. This gives
  $f(x+x_1)\le c/2-\eta x_1/2<0$.

Both contradict $f\ge0$. Reflect for $x\ge1/2$.

### Claim 4 (envelope-adapted one-sided cover)

*Partition.* Fix $n\ge2$, $N=n+1$, and $K=\lceil\log_2 N\rceil$.
Partition $[0,1]$ into the following cells.

- The cells $J_k^\pm$, for $1\le k\le K$, are $[2^{-k-1},2^{-k}]$ and its mirror.
  Each has length $\ell_k=2^{-k-1}$, and $f\ge\rho_k:=c\,2^{-(k+1)\gamma}$ on it.
- The cells $J_*^\pm$ are $[0,2^{-K-1}]$ and its mirror, each of length $\le1/(2N)$.

*Cell covers.* On each cell $J$ take an accuracy $\delta_J\in(0,1]$ and a
proper sup-norm $\delta_J$-cover of the restrictions $\{f|_J\}$, with
centers $g_{J,i}$. These centers are restrictions of class members,
so $g_{J,i}\ge0$.

*Product centers.* For a choice $i=(i_J)$ put $r_i=g_{J,i_J}+\delta_J$ on $J$,
$Z_i=\int r_i$, and $q_i=r_i/Z_i$. If $f$ is covered by $i$, then on each $J$
$$f\le r_i\le f+2\delta_J,\qquad r_i\ge\max(f,\delta_J).$$
So $f\le Z_iq_i$ pointwise, and as in the 12-05 attempt, eq. (4),
$$D(f\|q_i)=\int B(f,r_i)+\ln Z_i-(Z_i-1)\le\int B(f,r_i)\le\sum_J4|J|\min\Bigl(\frac{\delta_J^2}{\rho_J},\delta_J\Bigr).$$
Here $B(u,v)=u\ln(u/v)+v-u\le(u-v)^2/v$.

*Risk bound.* The Cesàro predictive average of the uniform mixture of
$q_i^{\otimes N}$ is the estimator. The centers are positive and
bounded, so the 12-05 attempt's eq. (3) applies (Lean: the cover-to-risk
step of the suite). It gives
$$\mathbb E D(f\|\hat f_n)\le\frac{\sum_J\ln T_J}{N}+\sum_J4|J|\min\Bigl(\frac{\delta_J^2}{\rho_J},\delta_J\Bigr).$$

*Lemma E (Kolmogorov–Tikhomirov chaining with an amplitude bound).*
For an interval $J$ of length $\le1$ and $0<\delta\le1$,
$$\ln T_J\le C_1|J|(L/\delta)^{1/\beta}+C_2\ln(e/\delta)+C_3,$$
with constants depending only on $\beta,L$.

- *Nodes.* Let $h=(\delta/(8Lc_\beta))^{1/\beta}$. Split $J$ into
  $p\le|J|/h+1$ pieces of length $h'\le\min(h,|J|)$ with left nodes $y_s$.
- *Quantization.* Quantize $f^{(j)}(y_s)$ with step
  $\varepsilon_j=\delta h'^{-j}/(2e)$. Two class members with equal
  quantizations differ on each piece by at most
  $\sum_j\varepsilon_jh'^j/j!+2Lc_\beta h'^\beta\le\delta$. So one representative per
  nonempty quantization class gives a proper $\delta$-cover.
- *First node.* By Lemma B, the first node has at most
  $(4eM/\delta+2)^{\ell+1}$ quantization vectors.
- *Later nodes.* By Taylor expansion of each $f^{(j)}$ (Lemma A), the
  quantized vector at $y_s$ fixes every $f^{(j)}(y_{s+1})$ within
  $O(\varepsilon_j)$. This leaves $O(1)$ choices per coordinate.

*Choice of accuracies.* On $J_k^\pm$ choose $\delta_k=(\rho_k/N)^{\beta/(2\beta+1)}$, which is at most 1 for large $n$.
Both cell terms are then $O(\ell_k\rho_k^{-1/(2\beta+1)}N^{-2\beta/(2\beta+1)})$,
which equals $O(2^{-(k+1)(1-\gamma/(2\beta+1))}N^{-2\beta/(2\beta+1)})$. This is
a convergent geometric series because $\gamma<2\beta+1$. On
$J_*^\pm$ take $\delta=1$: the cost is $O(1/N)$ in both terms.
The additive $C_2\ln(e/\delta_J)+C_3$ terms sum to $O(\log^2N)/N$.

### Claim 5

*Upper bounds.* For $\beta\le1$ and $L\le L_0$, Claim 3 gives $\gamma=1$. For
$1<\beta\le2$ and $L\le L_0$, it gives $\gamma=2<2\beta+1$. Claim 4 then gives
$O(n^{-2\beta/(2\beta+1)})$. For $L>L_0$ use Claim 2.

*Lower bound.* The lower bound $n^{-2\beta/(2\beta+1)}$ at every
$L>0$ is classical. Take the uniform density plus a hypercube of
$m\asymp n^{1/(2\beta+1)}$ smooth bumps of height $\asymp m^{-\beta}$ and seminorm $\le L$. Then
Assouad's lemma with squared Hellinger loss applies, using $H^2\le D$. See
Yang–Barron (1999) and the second-bullet construction in the 12-01 attempt,
with a $C^\infty$ bump for $\beta>1$.

### Claim 6

*Sublevel lemma.* If $|g^{(k)}|\ge\lambda$ on an interval $I$ ($k\ge1$),
then $|\{x\in I:|g(x)|\le t\}|\le2k(t/\lambda)^{1/k}$.

- *Proof.* Let $E$ be the sublevel set, which is closed, with measure $\mu$. Take
  $x_i\in E$ with $x_{i+1}-x_i\ge\mu/k$, using the first points where
  $|E\cap(-\infty,x]|$ reaches $i\mu/k$.
- The divided difference satisfies $\lambda/k!\le|g[x_0..x_k]|\le
  \sum_i t/(i!(k-i)!(\mu/k)^k)=2^kt/(k!(\mu/k)^k)$.

*Case $L<L_0$.* By Claim 1, $\Phi(x):=\sum_j|f^{(j)}(x)|/(j+1)!\ge\eta=1-L/L_0$.
By Lemma B and the Hölder bound, some $j$ has
$|f^{(j)}|\ge\lambda:=\eta/(2(\ell+1))$ on a window of uniform radius $r>0$
around each point. If $j=0$ the window contains no point with
$f\le t<\lambda$. Otherwise the sublevel lemma applies. Hence
$|\{f\le t\}|\le A t^{1/\ell}$ uniformly over the class.

*Case $L=L_0$.* Claim 1 gives $\Phi(x)\ge h(x)\ge c_0w(x)$. On the
dyadic shell $\{w\in[2^{-k-1},2^{-k}]\}$ use $\lambda_k\asymp2^{-k}$ and
windows of radius $r_k\asymp2^{-k/\alpha}$. Summing
$\min(2^{-k},2^{k(1/\alpha-1)}(t2^k)^{1/\ell})$ over $k$ gives
$|\{f\le t\}|\le At^{\alpha/\beta}$.

*Rate.* In both cases the uniform-scale bound of the 12-05 attempt applies
(Claim 2 there, with the class-uniform sublevel exponent $\kappa$). It gives
$O(n^{-(1+\kappa)/(1/\beta+1+\kappa)})$ with $\kappa=1/\ell$ or $\alpha/\beta$.
This exponent exceeds $\beta/(\beta+1)$ exactly because $\kappa/\beta>0$.

### Claim 7

Take $g(x)=c\sum_{i=1}^d(x_i-a)_+^\beta$ on $[0,1]^d$.

- *Derivatives.* All mixed coordinate derivatives of order $\ell\ge1$
  vanish. The pure ones are
  $c\,\Gamma(\beta+1)/\Gamma(\alpha+1)\,(x_i-a)_+^\alpha$. Their
  increments are bounded by that constant times $|x_i-y_i|^\alpha\le\|x-y\|_\infty^\alpha$.
- *Normalization.* Normalizing gives $c=(\beta+1)/(d(1-a)^{\beta+1})$, so
  $[g]_\beta=L_0(\beta)/(d(1-a)^{\beta+1})$.
- *Zero set.* $g$ vanishes on $(0,a)^d$.

Apply `minimax_forwardKL_lower` and `minimax_forwardKL_upper`. For
$\ell=0$ the seminorm is not split by coordinates and this gives only
$\beta+1$. This is weaker than the exact $\ell_\infty$ threshold
$(d+\beta)/d=1/\int\|x\|_\infty^\beta dx\le\beta+1$ of the floor argument, so the
sum construction is not sharp for $\ell=0$, $d\ge2$. By analogy, $L_0(\beta)/d$ need
not be sharp for $\ell\ge1$; only sufficiency is claimed.

### Claim 8 (heuristic support)

A local two-regime computation suggests the risk is
$$\int_0^1\min\{\rho(x)^{-1/(2\beta+1)}n^{-2\beta/(2\beta+1)},\,n^{-\beta/(\beta+1)}\}\,dx,$$
where $\rho$ is the local density level. This is the KL analogue of
the pointwise local rates of Patschkowski–Rohde. It is finite at the
fast order whenever the zeros have order $\gamma<2\beta+1$.

For $\beta>2$ and $L\le L_0$, zeros are of polynomial type. Their order
is at most $\ell$ at nondegenerate zeros, and exactly $\beta$ at the
extremal pair. But interior zeros now move; for example
$12(x-x_0)^2/(x_0^3+(1-x_0)^3)$ has seminorm $0$ when $\ell\ge2$.

The obstruction to a proof is to make Claim 4 adapt to
$f$-dependent zero locations. One route is a mixture over $O(1)$
locations on an $n^{-1}$ grid. This costs only $O(\log n)/n$, but it needs an
envelope $f\ge c\,\mathrm{dist}(x,Z_f)^{\gamma}$ with $|Z_f|\le K$ uniformly,
which is not proved here.

## Verification

- The formula for $L_0$ was checked against direct computation at
  $\beta=1,3/2,2,3$, giving $2$, $15/4$, $6$ and $24$. For $\beta=2$ the
  computation is $\int_0^1\int_0^x\int_0^yf''\le L/6$.
- The Claim 4 bookkeeping was rechecked for the endpoint cells and for
  $\delta_k\le1$.
- The extended-value KL convention is respected, because every center is
  bounded below by $\min_J\delta_J/Z_i>0$.

Lean: `lean/InfoTheory/PaperProofs/HolderKlCriticalEnvelope.lean` proves two theorems.

- `envelope_of_slope` is the comparison step of Claim 3. Let a function be
  continuous on $[0,1/4]$, nonnegative at $0$, and have slope at least
  $\tfrac74y$ wherever it lies at or below $y^2/2$ on $(0,1/4)$. Then it
  satisfies $f\ge y^2/2$ on $(0,1/4]$. The nonstrict form suffices for Claim 4.
- `envelope_of_mass` derives the same conclusion directly from the
  integrated Taylor inequality $y\le f(y)+f'(y)(\tfrac12-y)$, which is (A)
  with $h(y)\ge y$.

The checks were run on 2026-12-06. `lake build InfoTheory.PaperProofs.HolderKlCriticalEnvelope` printed
`Build completed successfully`. `lake env leanchecker` on the module exited 0. The trailing `run_cmd`
guard confirms only `propext`, `Classical.choice` and `Quot.sound`. The
module does not formalize Lemma A, the mass inequality (A) for the Hölder
class, the cover of Claim 4, or any rate. Claims 1–7 are otherwise
pen-and-paper proofs.

Independent review (2026-12-06, claude-opus-5-5 acting as referee,
[referee report](2026-12-06-claude-opus-5-5-referee-radius-threshold.md)):
- **Correctness.** Claims 1–7 were re-derived by hand, and no mathematical error was found.
- **Numerics.** $L_0$ and the critical quadratic envelope were confirmed by independent LP checks.
- **Lean.** The Lean module typechecks with the axiom guard passing.
- **Correction.** One remark under Claim 7 was corrected: it had called $(d+\beta)/d$ "larger" than $\beta+1$.
- **Not covered.** Claim 6 depends on Claim 2 of the 12-05 attempt, and Claim 5's fast lower bound is cited, not reproved. Neither was rechecked.

## Dead ends

- **Uniform-accuracy cover with a sublevel exponent.** The 12-05 bound
  $\delta^2\int(f+\delta)^{-1}$ loses a logarithm at $\kappa=1$. Its loss is
  polynomial for $\kappa<1$. This includes $f=2x$ ($\kappa=1$), which lies in
  every class with $1<\beta\le2$, and the critical extremal. Envelope-adapted
  accuracies (Claim 4) fix this whenever a fixed-location envelope exists.
- **Floor at small radius for $\beta>1$.** No such floor exists. Polynomials
  of degree $\le\ell$ have seminorm $0$, so the 12-01 dichotomy
  between a floor and an open zero does not extend. The correct
  dividing notion is a *fully degenerate* zero (Claim 1).
- **Pointwise mass test at the critical radius.** For $1<\beta<2$, the
  pointwise conditions $f(0)\ge0$ and (A) alone do not contradict
  $f(x)\le\varepsilon x^\beta$. For example $f=\theta g_a+(1-\theta)2x$ with
  $\theta=(1-a)^{\beta+1}$ lies in $\mathcal F_{\beta,L_0}$ and has
  $f(a)\asymp a^2$. The quadratic envelope, proved by the comparison
  argument, is the right one.

## References

- Prior attempts: [12-01](2026-12-01-codex-smoothed-histograms.md)
  (threshold for $\beta\le1$, graded histogram, which Claim 4 generalizes),
  [12-02 varying radius](2026-12-02-codex-open-network.md),
  [12-02 frozen solution](2026-12-02-codex-solve-wave3.md),
  [12-03 audit](2026-12-03-codex-publication-r2-a-audit.md),
  [12-05 cover and tail bounds](2026-12-05-codex-scheduled.md),
  [12-05 Lean audit](2026-12-05-sol-lean-holder-audit.md),
  [12-05 literature audit](2026-12-05-sol-lit-audit.md).
  The accepted Note `paper/holder-kl-log-free-risk/` lists the sharp critical
  radius $L_*(d,\beta)$ as open (its concluding section).
- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*,
  §32.4 and Thm. 27.14 (author version, as audited in the 12-05 records).
- Y. Yang and A. Barron, *Ann. Statist.* 27 (1999) 1564–1599.
- A. N. Kolmogorov and V. M. Tikhomirov, ε-entropy and ε-capacity of sets
  in function spaces, *Uspekhi Mat. Nauk* 14 (1959). This is the source of the
  chaining in Lemma E.
- T. Patschkowski and A. Rohde, Adaptation to lowest density regions with
  application to support recovery, *Ann. Statist.* 44 (2016), [arXiv:1408.4057](https://arxiv.org/abs/1408.4057).
  It gives pointwise local rates depending on the density level, for a
  different loss.
- Novelty check. I searched for "minimax Kullback-Leibler risk density
  estimation Hölder densities vanishing zeros radius" and "density
  estimation KL loss low density regions local minimax rate". I also
  consulted the sources already audited in the 12-05 records.
  - No source states the one-dimensional threshold
    $\Gamma(\beta+2)/\Gamma(\beta-\ell+1)$ for forward-KL risk, nor the
    critical-radius rate.
  - The ingredients are classical: the Taylor remainder, KT chaining,
    predictive mixtures and the sublevel lemma.
  - The contribution is the sharp mass inequality, the comparison
    envelope at the critical radius, and the envelope-adapted cover.
  - Added by the referee: the qualitative fact that a too-small Hölder radius
    forces a density floor is remarked, without a constant, by Jiao, Gao and Han
    (arXiv:1711.08824, Remark 1, torus, $s\in(0,2]$). The special role of $\beta\le2$
    parallels the Glaeser-type flatness of nonnegative functions studied by Ray and
    Schmidt-Hieber (arXiv:1510.09054).
