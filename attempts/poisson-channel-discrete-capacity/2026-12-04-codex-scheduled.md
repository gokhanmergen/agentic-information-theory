---
problem: poisson-channel-discrete-capacity
date: 2026-12-04
attempter: codex-scheduled
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

The exact peak-constrained Poisson optimizer has a unique limiting profile
at fixed intensities after multiplication by the exponential of capacity.
In the interior, every moving window of fixed positive width in
square-root intensity contains at least order $\sqrt{\log s}$ atoms,
where $s$ is the center of the window. A separate construction gives
finite feasible inputs whose divergence curvature is exponentially
small throughout the interior, a limitation of local zero counting. The
polynomially sublinear upper bound on the total number of atoms remains open.

## Approach

The frozen statement concerns exact attainment at each peak, so a sparse
input at a positive capacity gap does not provide an upper bound. I tried
to control the exact KKT contact set using a Poisson mixture whose divergence
from each channel row has exponentially small magnitude at high intensity.
The digamma output weights of Cheraghchi and Ribeiro give the required
divergence identity. Changing the weight at count zero allows the full
sequence to be realized by a positive, locally finite mixing measure.
Testing the KKT inequalities against localized differences of two measures
then controls the change of the exact optimal output as the peak increases.

## Claims

Write $p_u(y)=e^{-u}u^y/y!$ for the Poisson row, with $0^0=1$.
Fix the dark current $\lambda\ge0$, let $P_A$ be the optimal law of the
intensity $u=X+\lambda$ on $[\lambda,A+\lambda]$, and let $C_A$ be
capacity in nats. Set
$$
v_A=e^{C_A}P_A,\qquad
q_A(y)=\int p_u(y)\,dv_A(u),\qquad
r(t)=2\sqrt t,\qquad L_A=r(A+\lambda).
$$
For positive $h,k$, put $J(h,k)=(h-k)\log(h/k)$.

1. **[proved]** The weights
   $$
   q(0)=e^{-1},\qquad q(y)=\frac{\exp(y\psi(y)-y)}{y!}\quad(y\ge1)
   $$
   are the Poisson output of a positive locally finite measure $\rho$
   on $[0,\infty)$, where $\psi$ is the digamma function. For $u>0$,
   $$
   \sum_y p_u(y)\log\frac{p_u(y)}{q(y)}
      = d(u):=e^{-u}-uE_1(u),\qquad
   E_1(u)=\int_u^\infty e^{-t}\frac{dt}{t}.
   $$
   At $u=0$ this expression is $d(0)=1$. In all cases
   $0\le d(u)\le e^{-u}$.

2. **[proved]** There is a peak-independent, locally finite measure
   $v_\lambda$ such that $v_A\to v_\lambda$ vaguely as $A\to\infty$.
   Its support is locally finite and unbounded. Writing
   $q_\lambda(y)=\int p_u(y)\,dv_\lambda(u)$, for $A$ large enough,
   $$
   \sum_{r(y)\le L_A/2}J(q_A(y),q_\lambda(y))
      =O_\lambda(L_A^{-1/2}).
   $$
   In particular $|q_A(y)-q_\lambda(y)|=O_{\lambda,y}(A^{-1/8})$
   for each fixed count $y$.

3. **[proved]** For every $0<a<b<1$, uniformly for $A\ge1$ and
   $1\le R\le L_A$,
   $$
   \sum_{aR\le r(y)\le bR}J(q_A(y),q(y))
      =O_{\lambda,a,b}(R^{-1/2}).
   $$
   If $s_A\to\infty$ and $s_A\le bL_A$ for a fixed $0<b<1$,
   the image of $v_A$ under $u\mapsto r(u)-s_A$ converges vaguely
   on $\mathbb R$ to $(2\pi e)^{-1/2}$ times Lebesgue measure.

4. **[proved]** For every fixed $0<b<1$, uniformly for large $s\le bL_A$,
   the mass of $v_A$ at $u=s^2/4$ is at most $O_{\lambda,b}(1/\sqrt{\log s})$.
   For the moving windows of Claim 3, any fixed positive-length interval
   in the translated coordinates therefore contains
   $\Omega(\sqrt{\log s_A})$ atoms. In particular, there are
   $\Omega_{\lambda,a,b}(\sqrt{A\log A})$ atoms inside each fixed
   fractional interior $[aL_A,bL_A]$ in root coordinates.

5. **[proved]** Fix $0<a<b<1$ and $H>0$, and set $B=A+\lambda$.
   For all large $B$ there are finite feasible inputs whose output $Q_B$
   has the following property. The function $G_B(u)=u\frac{d^2}{du^2}
   D(p_u\|Q_B)$ for $u>0$ extends to an entire function with $G_B(0)=1$.
   Its interior magnitude obeys
   $$
   \sup_{\substack{aB\le t\le bB\\|z-t|\le H\sqrt B}}
       |G_B(z)|=O_{\lambda,a,b,H}(e^{-c B})
   $$
   for some $c>0$. Thus feasibility and the structure of the
   Poisson moment sequence alone allow exponential smallness on
   every fixed-width root scale throughout the interior.

## Details

### 1. A Poisson mixing measure for the digamma weights

Let $F(s)=s\psi(s)-s$ for $s>0$, continued to $F(0)=-1$. Using
$\psi(s+1)=\psi(s)+1/s$ gives $F'(0)=-1-\gamma$ where $\gamma$ is
Euler's constant. Differentiating the digamma series gives
$$
F''(s)=2\sum_{n\ge1}\frac{n}{(s+n)^3}
      =\int_0^\infty t^2 e^{-st}m(t)\,dt,\qquad
m(t)=\sum_{n\ge1}ne^{-nt}=\frac{e^{-t}}{(1-e^{-t})^2}.
$$
These formulas also hold at $s=0$ by convergence. Thus
$$
F(s)-F(0)=(-1-\gamma)s+
    \int_0^\infty(e^{-st}-1+st)m(t)\,dt\qquad(s\ge0).
\tag{1}
$$
Here $m(t)=O(t^{-2})$ at zero and $O(e^{-t})$ at infinity.

For an explicit probabilistic construction, partition $(0,\infty)$
into $(1,\infty)$ and $(2^{-j-1},2^{-j}]$ for $j\ge0$. On each band,
take the sum of the negative values $-t$ of a Poisson process with
intensity $m(t)\,dt$ on that band and subtract its mean. Use
independent processes on the bands. The sum of the variances is
$\int t^2m(t)\,dt<\infty$, so the partial sums converge in $L^2$.
Add the constant $-1-\gamma$ to obtain $Z$. For $s\ge0$, the
compensated compound Poisson formula gives the exponential moment
of each partial sum by the truncated right-hand side of (1).
The same formula at $2s$ gives a uniform second-moment bound
for the exponentials at $s$, so convergence in probability and
uniform integrability give $\mathbb E e^{sZ}=\exp(F(s)-F(0))$.
Let $U=e^Z$ and take $d\rho(u)=e^{u-1}\,dP_U(u)$. This measure
is locally finite and
$$
\int p_u(y)\,d\rho(u)=\frac{e^{-1}\mathbb E U^y}{y!}
                    =\frac{e^{F(y)}}{y!}=q(y),
$$
including $y=0$.

For $Y\sim\operatorname{Pois}(u)$ with $u>0$, the shift identity
$\mathbb E[Y\psi(Y)]=u\,\mathbb E[\psi(Y+1)]$ has the convention
$0\psi(0)=0$. The integral representation
$H_y=\int_0^1(1-t^y)/(1-t)\,dt$ and the Poisson generating function
give
$$
\mathbb E[\psi(Y+1)]
 =-\gamma+\int_0^u \frac{1-e^{-t}}t\,dt
 =\log u+E_1(u).
$$
The last equality follows by differentiating and using the
constant in the expansion $E_1(u)=-\log u-\gamma+O(u)$ at zero.
Inserting this in the log ratio gives $d(u)$, with the extra
$e^{-u}$ from count zero. The bound $uE_1(u)\le e^{-u}$ follows
by replacing $1/t$ by $1/u$. For $u=0$ the only output is zero.
Finally, Stirling's formula and
$\psi(y)=\log y-1/(2y)+O(y^{-2})$ give
$$
q(y)\sim (2\pi e y)^{-1/2},\qquad
q(y)\asymp (1+\sqrt y)^{-1}\quad(y\ge0).
\tag{2}
$$

### 2. Bounds for the normalized optimizer

The endpoint rows differ for $A>0$, so their nontrivial mixture
achieves positive information. An optimizer therefore uses some
positive intensity and $q_A(y)>0$ at every count. Write
$g_A(y)=\log(q_A(y)/q(y))$. The peak-only KKT condition
([1, Lemma 1]) and Claim 1 give
$$
\mathbb E_u g_A(Y)\ge d(u)
\quad(\lambda\le u\le A+\lambda),\qquad
\mathbb E_u g_A(Y)=d(u)\quad(u\in\operatorname{supp}v_A).
\tag{3}
$$
The scaling $e^{C_A}$ cancels the KKT constant, because
$C_A$ is in nats.

There is an absolute upper bound on the mass that $v_A$ assigns
to each cell $j\le r(u)<j+1$, $j\ge0$. Indeed, if the cell has
mass $p>0$ under $P_A$ and conditional output $Q_j$, the optimal
output dominates $pQ_j$. Averaging its KKT equality on the cell
gives $C_A\le-\log p+I(P_A(\cdot\mid\text{cell});Y)$. The last
information is at most $1$ nat by testing against the Poisson
row of mean $c=(j+1)^2/4$. If $u$ lies in the cell,
$$
D(p_u\|p_c)=u\log(u/c)+c-u
          \le (c-u)^2/c
          \le (r(c)-r(u))^2\le1.
$$
This uses $\log x\le x-1$ and extends to $u=0$. Hence
$v_A(\text{cell})\le e$.

The Poisson likelihood satisfies, for every $u\ge0$ and integer $y\ge0$,
$$
p_u(y)\le p_y(y)\exp[-(r(u)-r(y))^2/4].
\tag{4}
$$
For positive $u,y$ take the exact log ratio
$-(u-y-y\log(u/y))$ and use $z-1\ge\log z$ at $z=\sqrt{u/y}$.
The zero cases follow from the Poisson formula. Also, for
$r(y),r(u)\ge4$ and $|r(y)-r(u)|\le1$, the ratio
$p_u(y)/p_y(y)$ is bounded below by an absolute positive
constant. Indeed $u/y$ stays in a fixed compact subinterval of
$(0,\infty)$ and
$y(u/y-1-\log(u/y))\le K(u-y)^2/y\le K'$.
By Stirling and (2), $p_y(y)\asymp q(y)$ for all $y$.
For every sufficiently large $j$, select an integer $y$ with
$j\le r(y)<j+1$. The lower comparison and the representation
of $q(y)$ give $\rho(\text{cell})\le K$ on that cell. On the
remaining finitely many cells use $q(0)=\int e^{-u}\,d\rho(u)>0$
and the lower bound on $e^{-u}$ on their union. Thus $\rho$ also
has a uniform root-cell mass bound. Summing (4) over root cells
now gives
$$
q_A(y)\le Mq(y)\qquad(y\ge0)
\tag{5}
$$
for an absolute $M>1$. The sum of the suprema of the Gaussian
factor on unit cells is bounded uniformly in its center.

The following two estimates will be used to localize (3).
There are constants depending only on $\lambda$ such that for all $A\ge1$,
$$
|g_A(y)|\le K_\lambda(1+y)^2,\qquad
\sum_{j\le r(y)<j+1}q(y)|g_A(y)|\le K_\lambda
\quad\text{if }j+1\le L_A .
\tag{6}
$$
For the first estimate, use (3) at $u_0=\lambda+1$ and
$g_A\le\log M$ to obtain
$\mathbb E_{u_0}[\log M-g_A(Y)]\le\log M$.
The $y=1$ term gives $q_A(1)\ge c_\lambda>0$.
The contribution to $q_A(1)$ from $u<d$ is at most $ed$
when $d<1/4$, and the contribution from $u>D$ tends to zero
uniformly by the root-cell bound and summability of
$\sup_{\text{cell}} u e^{-u}$. Choose fixed $0<d<D$ so these
contributions sum to at most $c_\lambda/2$.
Since $p_u(1)\le1$, one has $v_A([d,D])\ge c_\lambda/2$.
For all $y$ this yields
$q_A(y)\ge(c_\lambda/2)e^{-D}d^y/y!$.
Combining with (2), (5) proves the polynomial bound. For the
second estimate in (6) and all sufficiently large $j$, use
the feasible $u=(j+1/2)^2/4$. The lower comparison after (4)
gives $p_u(y)\ge c q(y)$ on the cell and (3), (5) imply
$\mathbb E_u|g_A(Y)|\le2\log M$. For the finitely many smaller
cells the first bound in (6) suffices. We also use
$\sum_{j\le r(y)<j+1}q(y)=O(1)$ uniformly in $j$, which follows
from (2) and the fact that the cell contains $O(j+1)$ integers.

### 3. Localizing the KKT inequalities

Let $\xi:[0,\infty)\to[0,1]$ be fixed and Lipschitz, constant on
$[0,\alpha]$ and zero on $[\beta,\infty)$ for some
$0<\alpha<\beta<1$. Set $\chi(t)=\xi(r(t)/R)$ with $R\ge1$.
For a signed measure $\sigma$ with a uniform root-cell bound on
its total variation, put
$$
\mathcal R_\sigma(y)=\int(\chi(u)-\chi(y))p_u(y)\,d\sigma(u).
$$
If $D_y$ is the distance of $r(y)$ from $[\alpha R,\beta R]$,
then
$$
|\mathcal R_\sigma(y)|\le \frac{Kq(y)}R e^{-cD_y^2}.
\tag{7}
$$
In fact a nonzero integrand requires $|r(y)-r(u)|\ge D_y$,
and the weight difference is at most
$\operatorname{Lip}(\xi)|r(y)-r(u)|/R$. In (4), allocate half
of the Gaussian exponent to $D_y$ and sum the suprema of
$|r(y)-r(u)|e^{-(r(y)-r(u))^2/8}$ over the unit cells. This
sum is bounded independently of $y$.

For any $g$ of at most polynomial growth on the counts,
$$
\int\chi(u)\mathbb E_u g(Y)\,d\sigma(u)
 =\sum_y\chi(y)q_\sigma(y)g(y)+
   \sum_y\mathcal R_\sigma(y)g(y),\qquad
q_\sigma(y)=\int p_u(y)\,d\sigma(u).
\tag{8}
$$
Integration on the left has bounded intensity and allows
absolute summation against Poisson moments. The first series
has finite support and (7) gives absolute convergence of the
second series.

Take any $c_0\in(0,1)$. For $R\le L_A$ choose $\xi$ equal to one
through $c_0$ and zero at and above some $\beta\in(c_0,1)$.
Apply (8) to $\sigma=v_A-\rho$, $g=g_A$. For the left side, the $v_A$ term is
at most $\int e^{-u}\,dv_A(u)=O(1)$ by (3) and the cell bound.
On the feasible interval the $\rho$ term is subtracted and
nonnegative by (3). The portion below $\lambda$ is bounded in
absolute value by (6), bounded Poisson moments on $[0,\lambda]$,
and local finiteness of $\rho$. The portion above the peak has
zero weight. The commutator in (8) has absolute value $O_\lambda(1)$.
To see this, for cells with $j+1\le R$ combine (6) and (7),
summing $O(R)$ unit cells at cost $O_\lambda(1/R)$ each.
Uncovered counts have $r(y)\ge R-1$, and for $R$ large
their distance from the transition interval is at least
$(1-\beta)R-1$. By (6), (7), their sum is exponentially small
in $R^2$: sum the polynomial envelope against the Gaussian in
root cells, using $\sum_{\text{cell}}q(y)=O(1)$. The bounded
values of $R$ are absorbed in the constant by the same
polynomial envelope. Therefore the nonnegative error obeys
$$
\sum_{r(y)\le c_0R} J(q_A(y),q(y))\le K_{\lambda,c_0}.
\tag{9}
$$

This gives a stronger estimate on the commutator in tests whose
transition ends below $c_0R$. In fact, with $z=g_A(y)$,
$J(q_A(y),q(y))=q(y)(e^z-1)z$. For $|z|\le1$ the last factor
is at least $e^{-1}z^2$, and for $|z|>1$ it is at least
$(1-e^{-1})|z|$. Split the sum on these two regimes and use
Cauchy–Schwarz and (9) on the first, with total $q$ mass $O(R)$.
It follows that
$$
\sum_{r(y)\le c_0 R}q(y)|g_A(y)|=O_{\lambda,c_0}(\sqrt R).
\tag{10}
$$
In (7), the part $r(y)\le c_0R$ thus costs $O(R^{-1/2})$.
For $r(y)>c_0R$ there is a gap of $(c_0-\beta)R$ from the
transition interval when $\beta<c_0$. Estimate that part by
(6) and the Gaussian in (7) as above. The conclusion holds
for $g_A-g_B$ as well, when $R\le\min(L_A,L_B)$, by the
triangle inequality and the two copies of (10).

### 4. Convergence at the lower end

For $R\le\min(L_A,L_B)$ take $\xi=1$ through $1/2$ and zero
at and above $3/4$, and $\sigma=v_A-v_B$. Because $\chi$ is
nonnegative and supported where both KKT inequalities apply
on the supports of $v_A,v_B$, (3) gives
$$
\int\chi(u)\mathbb E_u[g_A(Y)-g_B(Y)]\,d(v_A-v_B)(u)\le0.
$$
Indeed the integrand before the sign of the measure is
nonpositive on $\operatorname{supp}v_A$ and nonnegative on
$\operatorname{supp}v_B$ wherever $\chi>0$. Use (8) and the
$O(R^{-1/2})$ commutator estimate with any $3/4<c_0<1$.
Since the resulting quadratic error is pointwise nonnegative,
$$
\sum_{r(y)\le R/2}J(q_A(y),q_B(y))\le K_\lambda R^{-1/2}.
\tag{11}
$$
For positive $h,k\le Mq(y)$, the mean value theorem for $\log$
gives $(h-k)^2\le M q(y)J(h,k)$. Thus (11) gives a pointwise
Cauchy limit $q_\lambda(y)>0$ using the uniform lower bound
from the proof of (6).

The root-cell bound gives vague precompactness of $v_A$ on
$[\lambda,\infty)$ by boundedness of mass on compact intervals.
Against each fixed row $u\mapsto p_u(y)$, the tails tend to
zero uniformly by (4) and the same cell bound. These bounds
extend to vague limits, with at most a constant factor in
the mass bound for overlapping unit cells, by using slightly
enlarged cells. Thus any vague limit has output $q_\lambda$.
Two such locally finite measures with this output agree:
tilt each by $e^{-u}$, giving finite measures with the same
moments $y!q_\lambda(y)$. The root-cell bound gives a finite
exponential moment for each tilt at every argument less
than $1$. Exponential moment uniqueness then gives equality
of the tilts and of the original measures. This proves convergence
along all peaks. Passing $B\to\infty$ in the finite sum (11)
with $R=L_A$ gives the asserted quantitative bound and, by
(5), the pointwise rate.

The same polynomial envelope (6) makes $\mathbb E_u g_A(Y)$
converge uniformly on compact intensity intervals to
$\mathbb E_u g_\lambda(Y)$, where $g_\lambda=\log(q_\lambda/q)$.
For example, at $u\le D$ use
$p_u(y)\le \max(1,D)^y/y!$ and sum the polynomially bounded
tail uniformly. The KKT inequality passes to all $u\ge\lambda$,
and equality passes to the support of $v_\lambda$. Indeed a
point of this support has positive limit mass in every
relatively open neighborhood, so there are support points of
$v_A$ converging to it. The function
$d(u)-\mathbb E_u g_\lambda(Y)$ is real analytic for $u>0$.
It cannot be identically zero, since $d'(u)=-E_1(u)$ tends
to $-\infty$ as $u\downarrow0$ and the derivative of the
Poisson power series for $\mathbb E_u g_\lambda(Y)$ stays
bounded there. The same derivative comparison makes the
difference strictly decreasing for small positive $u$.
Thus its positive zeros are isolated and cannot accumulate
at zero. The equality on the support now gives local
finiteness of that support.

If the limit had bounded support,
its finite mass $m>0$ and some upper endpoint $D>0$ would give
$q_\lambda(y)\le mD^y/y!$. For sufficiently large $u$ this
would imply
$$
\mathbb E_u\log(p_u(Y)/q_\lambda(Y))
  \ge u\log(u/D)-u-\log m>0,
$$
contrary to the limiting KKT inequality. Hence the support
is unbounded.

### 5. Interior windows

For the first assertion of Claim 3 take $\xi=1$ on $[a,b]$
with support in $[a/2,\beta]$ for any $b<\beta<1$. In (8) use
$\sigma=v_A-\rho$, $g=g_A$. For sufficiently large $R$ the tested
intensities all lie above $\lambda$, and they lie below the
peak because $R\le L_A$. Thus the left side is at most
$\int_{r(u)\ge aR/2}e^{-u}\,dv_A(u)=O(e^{-c_aR^2})$ by (3)
and the cell bound. The commutator is $O(R^{-1/2})$ by (10)
with $\beta<c_0<1$. The remaining bounded $R$ follow from (6).
This proves the claimed interior error bound.

If $s_A\le bL_A$ with $b<1$, choose constants $0<a'<b'<b''<1$
with $b'>b$ and set $R=s_A/b'$. Then any fixed-width interval
about $s_A$ lies in $[a'R,b''R]$ for large $A$. On such a window
$\sum q(y)=O(1)$, so the interior bound and
$(q_A-q)^2\le MqJ(q_A,q)$ give
$$
\sum_{|r(y)-s_A|\le H}|q_A(y)-q(y)|\to0
\qquad(H>0\text{ fixed}).
\tag{12}
$$
By (2) and $r(y+1)-r(y)\sim y^{-1/2}$, the translated count
measures with weights $q(y)$ converge vaguely to
$c_*\,dt$, $c_*=(2\pi e)^{-1/2}$, by Riemann sums. The same is
true with weights $q_A(y)$ by (12).

Let $\zeta$ be any vague limit of the translated inputs in
Claim 3, which exist subsequentially by the unit-cell bound.
The translated output converges along this subsequence to
$\zeta*N(0,1)$. To verify this, test against a continuous
function of compact support. For translated input coordinates
in a fixed compact interval, the Poisson central limit
theorem gives $r(Y)-r(u)\Rightarrow N(0,1)$ as $u\to\infty$.
Indeed, $(Y-u)/\sqrt u\Rightarrow N(0,1)$, from its
characteristic function, and $2\sqrt u/(\sqrt Y+\sqrt u)\to1$
in probability. The convergence of the test expectation is
uniform on that compact set of translated coordinates, since
any sequence of such coordinates has a convergent subsequence
and the test is uniformly continuous. The part outside larger
and larger compact sets tends to zero uniformly by (4),
$p_y(y)\asymp q(y)$, the bounded reference output mass on the
test window, and the root-cell bound on the input. The same
tail argument holds for the Gaussian and the limit measure.
This proves the convolution assertion.

Consequently $\zeta*N(0,1)=c_*\,dt$. The Gaussian convolution
is continuous by the cell bound and hence its density is
$c_*$ everywhere. Multiplying this density identity at $x$
by $\sqrt{2\pi}\exp(x^2/2)$ gives the bilateral Laplace
transform of $e^{-t^2/2}\,d\zeta(t)$ for all real $x$.
It agrees with that of $c_*e^{-t^2/2}\,dt$. Uniqueness
gives $\zeta=c_*\,dt$, so every convergent subsequence has the same
vague limit.

### 6. Quantitative atom bound in an interior window

Fix $0<b<1$ and $s\le bL_A$ large. Let $\nu_A$ be the image of
$v_A$ under $r$ and let $G_A=\nu_A*N(0,1)$, viewed as a finite
measure of mass $e^{C_A}$. Add an independent uniform
$V\in[0,1)$ to the count. The scaled law of $T=2\sqrt{Y+V}$
has density $\widetilde q_A(t)=(t/2)q_A(\lfloor t^2/4\rfloor)$
for $t>0$, and zero for $t<0$. Define $\widetilde q$ the same
way from $q$. These densities are uniformly bounded by (2),
(5), and $\widetilde q(t)=c_*+O(t^{-2})$ for $t$ large, using
the Stirling and digamma estimates giving (2).

We first compare the measures against any continuous $K$ on
$\mathbb R$ with $|K(x)|\le B/(1+x^2)$. Uniformly for such $s$,
$$
\left|\int K(t-s)\,dG_A(t)-c_*\int K(t)\,dt\right|
 \le O_{\lambda,b}(B s^{-1/4}).
\tag{13}
$$
To compare the Gaussian and jittered output integrals, use the
single-input estimates in the
[quantitative support attempt](2026-12-02-codex-quantitative-support.md),
(1) and (5) there. Conditional on root coordinate $r$, the jittered
output has second moment about $r$ bounded by an absolute constant
and relative entropy to $N(r,1)$ at most $O((1+r^2)^{-1})$.
For inputs $|r-s|\le\sqrt{s}$, Pinsker bounds the conditional
total variation by $O(s^{-1})$. Their combined scaled mass is
$O(\sqrt{s})$ by the root-cell bound, so the error in the test
integral is $O(B/\sqrt{s})$. For either channel and $d=|r-s|>\sqrt{s}$,
on $|T-r|\le d/2$ the test is bounded by $4B/(1+d^2)$, and the
complement has probability $O(d^{-2})$ by the second moment.
Summing over the remaining input cells bounds the error there
also by $O(B/\sqrt{s})$.

Choose $\varepsilon_b>0$ so that the interval
$|t-s|\le 2\varepsilon_b s$ lies in a fixed fractional band
$[a'R,b'R]$, with $R$ proportional to $s$, $R\le L_A$ and
$0<a'<b'<1$. This is possible by placing $s/R$ strictly between
$b$ and $1$. For $|t-s|\le\varepsilon_b s$ the entire count cell
of $t$ has left endpoint in this band for large $s$. Therefore
$$
\int_{|t-s|\le\varepsilon_b s}
    J(\widetilde q_A(t),\widetilde q(t))\,dt=O_{\lambda,b}(s^{-1/2})
$$
by Claim 3 and homogeneity of $J$, since the Jacobian $t/2$
integrates to one on each count cell. Using
$(\widetilde q_A-\widetilde q)^2\le M\widetilde q\,
J(\widetilde q_A,\widetilde q)$ and Cauchy–Schwarz gives
$O_{\lambda,b}(B s^{-1/4})$ for the difference of weighted
integrals on this interval. Outside, bounded densities and
the tail of $(1+x^2)^{-1}$ give $O_b(B/s)$. The difference between the reference integral and $c_*\int K$ is $O_b(B/s)$
by the same tail estimate and the $O(t^{-2})$ interior bound.
These comparisons prove (13).

For $\tau\ge1$ use the nonnegative test
$h_\tau(x)=(\sin(\tau x)/(\tau x))^2$, with $h_\tau(0)=1$.
With Fourier transform $\widehat h(\omega)=\int h(x)e^{-i\omega x}\,dx$,
its transform is $\frac{\pi}{\tau}(1-|\omega|/(2\tau))_+$.
Let $K_\tau$ be the inverse transform of
$\widehat h_\tau(\omega)e^{\omega^2/2}$. This gives
$K_\tau*N(0,1)=h_\tau$ and $\int K_\tau=\pi/\tau$.
In particular $K_\tau$ is integrable: its transform is continuous,
compactly supported, and piecewise twice differentiable. An
absolute bound is
$$
|K_\tau(x)|\le
   \frac{C(1+\tau)^3e^{2\tau^2}}{1+x^2}.
$$
For $|x|\le1$ use the $L^1$ norm of the transform, bounded by its
length $4\tau$ times its supremum. For other $x$, integrate
twice by parts on $[-2\tau,0]$ and $[0,2\tau]$. Continuity
cancels the first boundary terms. The jumps of its first
derivative, and the integral of the absolute piecewise
second derivative, are bounded by $C(1+\tau)^3e^{2\tau^2}$
using $|\omega|\le 2\tau$. Fourier inversion now justifies the
convolution and integral identities. Fubini with the finite
input measure gives from (13)
$$
v_A(\{s^2/4\})
 \le\int h_\tau(r-s)\,d\nu_A(r)
 \le c_*\,\pi/\tau
      +O_{\lambda,b}\!\left((1+\tau)^3 e^{2\tau^2}s^{-1/4}\right).
$$
Take $\tau=\tfrac14\sqrt{\log s}$ for sufficiently large $s$.
The error is $o(1/\tau)$, proving the mass bound.

On a fixed positive-length interval relative to $s_A$, the
total scaled mass converges to $c_*$ times its length by
Claim 3, since the endpoints have zero limiting mass.
Every atom there has root coordinate asymptotic to $s_A$,
and is bounded above by $b_1 L_A$ for any fixed $b<b_1<1$
eventually. The mass bound yields $\Omega(\sqrt{\log s_A})$
atoms. For disjoint unit windows wholly within a fixed
fractional interior, the scaled masses are bounded below
uniformly for large $A$ by the same moving-window convergence
argument in Claim 3. There are order $L_A$ such windows,
and their centers have logarithms of order $\log A$.

### 7. Exponentially small curvature for feasible finite mixtures

Use $\rho_B=\mathbf1_{[\lambda,B]}\rho$. For every $0<a'<b'<1$,
if $a'B\le y\le b'B$, then
$$
0\le q(y)-\int p_u(y)\,d\rho_B(u)\le q(y)O(e^{-c_{a',b'}B})
\tag{14}
$$
for sufficiently large $B$. Indeed the removed intensities lie
at root distance at least a fixed positive multiple of $\sqrt B$
from $r(y)$. Bound the integral by (4) and the root-cell bound
for $\rho$, allocating half of the Gaussian exponent to that
distance. The unrestricted $\rho$ has unbounded support
by (2), since an intensity cutoff would imply factorial decay
of $q$. Take a nonnegative continuous $\phi\le1$ with compact
support in some $[d,D]\subset(\lambda,\infty)$ and
$\int\phi\,d\rho>0$. For $B>D$, express the integrals of the
finitely many continuous functions
$$
\{u\mapsto p_u(j):0\le j\le \lceil 2B\rceil+2\}\ \cup\ \{\phi\}
$$
over $\rho_B/\rho_B([\lambda,B])$ as a finite convex combination
of their values on $[\lambda,B]$. This is possible by compactness
of that finite-dimensional convex hull and Carathéodory's theorem.
Multiply the resulting finite probability law by $\rho_B([\lambda,B])$
to obtain $\eta_B$ and write $q'_B(y)=\int p_u(y)\,d\eta_B(u)$.
The matched coordinates give (14) for $q'_B$ in place of the
truncated output. They also give $\eta_B([d,D])\ge\int\phi\,d\rho$
and hence $q'_B(y)\ge c e^{-D}d^y/y!$ for all $y$. Its upper
bound is the total mass $O(1+\sqrt B)$ by the cell estimate for
$\rho$. Thus $g_B(y)=\log(q'_B(y)/q(y))$ is bounded in absolute
value by $C_\lambda(1+B+(1+y)^2)$ for all $y$.

The log-ratio identity in Claim 1 gives
$$
D(p_u\|Q_B)=d(u)-\mathbb E_u g_B(Y)+\log\eta_B([\lambda,B]),
\qquad Q_B=q'_B/\eta_B([\lambda,B]).
$$
Writing $\Delta$ for the forward difference on counts,
differentiation of the Poisson power series twice yields
$$
G_B(z)=e^{-z}-ze^{-z}\sum_{y\ge0}\Delta^2 g_B(y)z^y/y!,
\tag{15}
$$
since $d'(u)=-E_1(u)$ and $u d''(u)=e^{-u}$ for $u>0$.
The polynomial envelope gives absolute, locally uniform
convergence of every differentiated series. Equation (15) is
entire and $G_B(0)=1$.

For the disks in Claim 5, the real part is at least $aB/2$
for large $B$ and $|\operatorname{Im}z|\le H\sqrt B$. Thus
$|z|-\operatorname{Re}z=O_{a,H}(1)$. The Poisson mean $|z|$
lies in a fractional band strictly inside another band
$[a'B,b'B]$ with $0<a'<a<b<b'<1$. For counts with
$y,y+1,y+2$ all in this larger band, (14) gives
$|\Delta^2g_B(y)|=O(e^{-cB})$. The remaining counts have
probability $O(e^{-c'B})$ under $\operatorname{Pois}(|z|)$ by
the Poisson Chernoff bound, obtained from its moment generating
function with a fixed small positive or negative parameter.
There the polynomial envelope and Cauchy–Schwarz, using the
polynomial growth of fixed Poisson moments, give an
exponentially small contribution to the expectation of
$|\Delta^2g_B(Y)|$. In (15) the modulus of the series term
is at most $|z|e^{|z|-\operatorname{Re}z}$ times that expectation.
The factor $|z|=O(B)$ is absorbed by decreasing the exponential
rate. This proves Claim 5.

## Verification

The proof is analytical and awaits independent review. It uses the
published peak-only KKT conditions in the same Poisson mean coordinate
as the frozen statement. The scaling uses $e^{C_A}$ after converting
capacity from bits to nats. No proof of the frozen proposition is
claimed. In checking the argument I treated the zero-count
modification separately, verified absolute convergence of the
weighted tests, and distinguished the varying-peak Cauchy estimate
from mere subsequential compactness.

The site build, catalog check, frozen-statement lock, and diff
whitespace checks passed. These checks cover the repository
integration. The estimates above are proved analytically.

I checked the accepted ISIT manuscript and extended version of [1],
the author copies of [2, 3], and the Gaussian localization argument
in [4, Section IV]. The prior Poisson zero-counting attempt obtains
locally discrete subsequential limits. The comparison (11) rules out
dependence on the peak subsequence and controls the outputs at a
quantified rate. The digamma reference in [3] is used for dual capacity
bounds. Here the adjustment at zero and positive mixing
representation allow the KKT comparison to test against it in input
coordinates. The Gaussian comparison in [4] controls a
translation-invariant convolution, whereas the weighted comparison
here uses the original discrete Poisson kernel.
Searches included “digamma distribution mixed Poisson Cheraghchi,”
“Poisson channel optimal input limiting edge profile,” and “Poisson
channel peak capacity support cardinality sublinear 2026.” I found no
mixed-Poisson representation for the modified weights or
peak-independent rescaled profile in the sources checked.

## Dead ends

I tried to turn the interior estimate into a sublinear count of
KKT contacts for the exact capacity problem. The estimate bounds
the output's departure from the digamma reference from above.
Claim 5 shows that a local lower bound strong enough for a
sublinear zero count needs an estimate specific to exact optimality. A zero count anchored at the
origin therefore retains the linear-scale obstruction in the
[prior zero-counting attempt](2026-12-03-codex-attack-poisson.md).
The quantitative bulk comparison here is also only polynomial.
It does not supply the exponentially accurate local approximation
used for the improved Gaussian support lower exponent in [4]. Claim 4
uses a polynomially accurate test to recover the logarithmic factor
locally in the interior.

## References

- Earlier attempts consulted
  [square-peak support](2026-11-27-leonard-maceachern.md),
  [varying dark current](2026-12-02-codex-cat.md),
  [near-capacity grids](2026-12-02-codex-near-capacity-grid.md),
  [two-point optimality](2026-12-02-codex-open-entropy.md),
  [quantitative support](2026-12-02-codex-quantitative-support.md),
  [local zero counting](2026-12-03-codex-attack-poisson.md), and
  [moment compression](2026-12-03-codex-scheduled.md).
- [1] L. Barletta, A. Dytso, and S. Shamai, “Improved bounds on the
  number of support points of the capacity-achieving input for
  amplitude constrained Poisson channels,” *Proc. IEEE ISIT*,
  2024, pp. 3630–3635. [Accepted manuscript](https://re.public.polimi.it/retrieve/a20057ba-41e3-438c-b359-43404743370c/Direct_counting___Poisson_channel.pdf) ·
  [Extended version](https://arxiv.org/html/2401.05045v1).
- [2] A. Dytso, L. Barletta, and S. Shamai, “Properties of the support
  of the capacity-achieving distribution of the amplitude-constrained
  Poisson noise channel,” *IEEE Trans. Inf. Theory*, vol. 67, no. 11,
  pp. 7050–7066, 2021. [Author copy](https://re.public.polimi.it/retrieve/6c7580a9-041e-4371-a4c9-ec185d2b24dc/F1v1.pdf).
- [3] M. Cheraghchi and J. Ribeiro, “Improved upper bounds and
  structural results on the capacity of the discrete-time Poisson
  channel,” *IEEE Trans. Inf. Theory*, vol. 65, no. 7,
  pp. 4052–4068, 2019. [Author copy](https://spiral.imperial.ac.uk/server/api/core/bitstreams/22a16aa5-28eb-4e95-8153-43b8c505ef64/content).
- [4] I. M. T. H. Firdaus, L. Barletta, and A. Dytso,
  “An $A^{4/3}$ lower bound on the support cardinality of
  the amplitude-constrained AWGN channel,” 2026.
  [Preprint](https://arxiv.org/html/2612.01667v1).
