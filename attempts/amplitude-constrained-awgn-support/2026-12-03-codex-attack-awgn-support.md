---
problem: amplitude-constrained-awgn-support
date: 2026-12-03
attempter: codex-attack-awgn-support
model: gpt-6.2-sol
type: new-bound
status: unverified
---

## Summary

The leading constant in the new $A^{4/3}$ lower bound on the
support of the exact unit-noise AWGN optimizer can be raised to
$\tfrac14(\pi/4)^{1/3}$, about $0.231$, from the published preprint
value of about $0.163$. The proof also gives an $A^{4/3}$ lower
bound for inputs with stretched-exponentially small capacity
gaps. A derivative formula reduces the orientation of an
ordinary simple support transition to a signed Gaussian integral.
Its sign, and global monotonicity, remain open.

## Approach

I first varied the noise variance with normalized amplitude
held fixed, and differentiated the stationary transition
equations. The heat equation expresses the resulting
derivative by a single integral, but did not give a global
sign. For the quantitative result, I revisited the Gaussian
conjugation profiles in Firdaus–Barletta–Dytso. If the
weighted approximation error were large, the optimality
conditions would force those profiles to have an asymptotically
nonpositive inner product. The profiles cannot rotate far
enough in $L^2$ to do so at the new weighting rate.

Use unit noise, and measure information in nats. Write $P_A^\star$
for the unique optimal input on $[-A,A]$, $f_A^\star$ for its
output density, $c_A=e^{-C(A)-h(Z)}$, and define
$$
\alpha_*=(\pi/4)^{2/3}.
$$

## Claims

1. **[proved]** For every fixed $0<\alpha<\alpha_*$, as
   $A\to\infty$,
   $$
   \int_{-A}^A e^{\alpha A^{2/3}(1-y^2/A^2)}
          (f_A^\star(y)-c_A)^2\,dy
      =O_\alpha\!\left(c_A^2(1+A^{1/3+2\alpha}\ln A)\right).
   $$
2. **[proved]** Fix $0<\beta\le\infty$. For any family of
   finite inputs $P_A$ on $[-A,A]$ with
   $C(A)-I(P_A)\le e^{-\beta A^{2/3}}$, with zero gap when
   $\beta=\infty$, their numbers of atoms satisfy
   $$
   \liminf_{A\to\infty}\frac{|\operatorname{supp}P_A|}{A^{4/3}}
     \ge \frac{1}{2\pi}\int_{-1}^{1}
           \sqrt{\min\{\alpha_*(1-u^2),\,\beta\}}\,du .
   $$
   In particular the exact optimizer satisfies
   $\liminf K(A)/A^{4/3}\ge \tfrac14(\pi/4)^{1/3}$.
3. **[proved]** In the analytic local transition coordinates
   of the [prior local analysis](2026-12-02-codex-scheduled.md),
   normalize the input interval to $[-1,1]$ and take noise
   variance $v=A^{-2}$. Let $F(v,u,t)$ be the information
   objective, with $t$ the transition coordinate and $u$
   the ordinary coordinates. At a candidate transition
   $(v_0,u_0,0)$, let $f$ be the output density,
   $H=F_{uu}$, and $\dot f=f_t-f_u H^{-1}F_{ut}$, with the
   correction omitted if there are no ordinary coordinates.
   Then the derivative of the transition function with
   respect to the original amplitude is
   $$
   \frac{2}{A_0^3}\int_{\mathbb R}
          \left((\ln f)''+\frac12((\ln f)')^2\right)\dot f\,dy .
   $$
   At a simple transition a positive integral gives an
   increase in support size as the amplitude grows.

## Details

### 1. Improving the exponential flatness estimate

Write $c=c_A$, $f=f_A^\star$, $g=\ln(f/c)$,
$\Lambda=\alpha A^{2/3}$, and $\chi(y)=\exp(\Lambda(1-y^2/A^2))$.
Use the KKT conditions and bounds in Firdaus–Barletta–Dytso [1,
Lemmas 1–4]. In particular $g\le1$ on the whole line,
$g\ge-b_0$ on $[-A,A]$, $c\sim (2A)^{-1}$, and
$f(\pm(A+r))\le c e^{1-r^2/2}$ for $r\ge0$.
Set $W=[-A,A]$ and
$$
E=\int_W \chi(f-c)g,\qquad
d\mu=c\mathbf1_W\,dx-dP_A^\star,\qquad
Q_A(y)=Q(A-y)+Q(A+y),
$$
where $Q$ is the standard Gaussian upper-tail function.
Their KKT calculation [1, Lemma 10] applies since
$\chi(y)\le e^{A-|y|}$ on $W$ for sufficiently large $A$.
With $\varphi$ the standard Gaussian density, set
$$
V_-=\chi^{1/2}(\varphi*\mu),\qquad
V_+=\chi^{-1/2}(\varphi*(\chi\mu)).
$$
The estimate and the Gaussian-tail comparison in that lemma
give
$$
E\le O(c)+\langle\chi^{1/2}g,V_+-V_-\rangle_W,\qquad
\|\chi^{1/2}Q_A\|_{2,W}=O(1),\qquad
V_-=\chi^{1/2}(c-f-cQ_A)\text{ on }W.
\tag{1}
$$
Here $\langle\cdot,\cdot\rangle_W$ is the real $L^2(W)$
inner product.

**Use the initial estimate in the bulk.** Let
$w=A^{1/3}\ln A$ and let $W^{\rm core}=[-A+w,A-w]$.
Define
$$
\rho_A=1+\int_{W\setminus W^{\rm core}}\chi(y)\,dy
    \le 1+2w A^{2\alpha}.
$$
Indeed $\Lambda(1-y^2/A^2)\le 2\Lambda w/A$ on these
two strips. Apply [1, Theorem 1] at a fixed admissible
$\alpha_0>0$ to the slightly larger interval whose
distance from the boundary is at least $w-1$. The minimum
of its original exponential weight on that interval tends
to infinity, so the $L^2$ norm of $f/c-1$ over the enlarged
core tends to zero. By [1, Lemma 2, Eq. (39)],
$|g'|\le\sqrt{2(1-g)}$ on $W$. Hence $f/c$ is uniformly
Lipschitz there. If $|f/c-1|$ exceeded any fixed positive
constant at some point of $W^{\rm core}$, it would remain
bounded below on an interval of fixed positive length in
the enlarged core. This contradicts the $L^2$ bound.
Consequently $g=o(1)$ uniformly on $W^{\rm core}$.

Assume for contradiction that along some diverging sequence
of $A$,
$$
\|V_-\|_{2,W}/(c\sqrt{\rho_A})\longrightarrow\infty .
\tag{2}
$$
On the core, $g=e^g-1+o(1)|e^g-1|$ in the sense of a
uniform bound on the absolute error. On the strips both
$g$ and $e^g$ are bounded. By (1) it follows that along
this sequence
$$
\left\|\chi^{1/2}g+c^{-1}V_-\right\|_{2,W}
   =o(\|V_-\|_{2,W}/c),\qquad
E=(1+o(1))\,\|V_-\|_{2,W}^2/c.
\tag{3}
$$
For the first estimate the error is
$\chi^{1/2}(g-(e^g-1)-Q_A)$, whose norm is at most
$o(1)\|\chi^{1/2}(e^g-1)\|_{2,W}+O(\sqrt{\rho_A})$.
For the second, pair $\chi^{1/2}g$ with
$\chi^{1/2}(f-c)=-V_--c\chi^{1/2}Q_A$ and use the first
estimate.

**Control the angle between the two Gaussian profiles.** Set
$\gamma=\Lambda/(2A^2)$ and
$\tau_\pm=(1\pm2\gamma)^{-1}$, and let
$$
d\nu(x)=\chi^{1/2}(x)d\mu(x),\qquad
H_\tau=\varphi_{\sqrt{\tau}}*\nu,\qquad
G_\tau(y)=\sqrt{\tau}e^{2\gamma^2\tau y^2}H_\tau(\tau y).
$$
Here $\varphi_{\sqrt{\tau}}$ has variance $\tau$.
By completing the square as in [1, Appendix A],
$G_{\tau_\pm}=V_\pm$ and
$$
G_\tau(y)=\int_W
  e^{(1/\tau-1)(y^2-x^2)/2}\varphi(y-x)\,d\nu(x).
\tag{4}
$$
For the remainder of this proof take
$\tau\in[\tau_+,\tau_-]$, uniformly in $\tau$.
On $|y|>A$, $y^2-x^2\ge0$ and
$(1/\tau-1)/2\le\gamma$. Thus $|G_\tau(y)|$ is at most
$\chi^{-1/2}(y)\int_W \varphi(y-x)\chi(x)
(c\,dx+dP_A^\star(x))$. For $y=A+r$ with $r\ge0$, use
$\chi(x)\le e^{A-x}$ and complete the square again.
The integral before multiplication by $\chi^{-1/2}(y)$
is at most
$$
e^{1/2-r}\big(c\,Q(r-1)+f(A+r-1)\big)
  \le O(c)e^{-r-(r-1)_+^2/2}.
$$
The same holds on the left by symmetry. Multiplication
by $\chi^{-1/2}(A+r)=\exp((\Lambda/A)r+
(\Lambda/(2A^2))r^2)$ leaves an $L^2$ tail of size $O(c)$,
since both displayed coefficients tend to zero. Hence
$\|G_\tau\|_{2,\mathbb R\setminus W}=O(c)$.
On $W$ the multiplier $e^{2\gamma^2\tau y^2}$ is $1+o(1)$
uniformly.

Put $M=\|H_{\tau_-}\|_{2,\mathbb R}$. Along (2),
$M\ge(1-o(1))\|V_-\|_{2,W}\gg c$, since dilation by
$\tau_-$ with the prefactor $\sqrt{\tau_-}$ is unitary.
A Fourier cutoff $\Omega^2=\Lambda+8\ln A$ gives, for
$j=0,1,2$,
$$
\|\partial_y^j H_\tau\|_2
 \le (1+o(1))\Lambda^{j/2}M+O(A^{-3})\|\mu\|_{\rm TV}.
\tag{5}
$$
This is the frequency split in [1, Appendix A]: on
$|\omega|\le\Omega$, use
$\exp((\tau_--\tau)\Omega^2)=1+o(1)$ in the squared
Plancherel integral. On the complement, use
$|\widehat\nu(\omega)|\le e^{\Lambda/2}\|\mu\|_{\rm TV}$
and the Gaussian tail in the integral for
$\omega^{2j}e^{-\tau\omega^2}$. Since
$\tau_+\Omega^2=\Lambda+8\ln A+o(1)$ and
$\Omega^{2j}=O(A^{4/3})$, this contributes $O(A^{-6})$
to the squared bound after dividing by
$\|\mu\|_{\rm TV}^2$. Also $\|\mu\|_{\rm TV}\le1+2Ac=O(1)$.
For $j=0$ the lower bound $\|H_\tau\|_2\ge M$ follows
directly by monotonicity of the Gaussian Fourier multiplier.
The exterior bound for $G_\tau$ also bounds the exterior
norm of the unweighted dilation $\sqrt\tau H_\tau(\tau y)$
because its multiplier is at least one. We conclude that
$$
\|G_\tau\|_{2,W}=(1+o(1))M.
\tag{6}
$$

Differentiate $G_\tau$ using
$\partial_\tau H_\tau=H_\tau''/2$ and the same inside
multiplier bound. The norm of the derivative on $W$ is at
most
$$
(1+o(1))\left[
 (1/2+o(1))\|H_\tau\|_2
       +\tfrac12\|H_\tau''\|_2 + A\|H_\tau'\|_2\right]
 \le (1+o(1))A\sqrt{\Lambda}\, M.
$$
The last term dominates by (5) and $\Lambda=O(A^{2/3})$.
Thus, by (6), the path $G_\tau/\|G_\tau\|_{2,W}$ on
the real Hilbert-space unit sphere has length at most
$$
(1+o(1))(\tau_- -\tau_+) A\sqrt{\Lambda}
     = 2\alpha^{3/2}+o(1).
$$
For a differentiable unit-vector path the angle between its
endpoints is at most its length. This follows by
differentiating the inner product with the initial unit
vector, applying Cauchy–Schwarz to its component orthogonal
to the current unit vector, and integrating the derivative
bound on the angle. Since $2\alpha^{3/2}<\pi/2$, we obtain
$$
\langle V_-,V_+\rangle_W
       \ge \big(\cos(2\alpha^{3/2})-o(1)\big)\|V_-\|_{2,W}^2 .
\tag{7}
$$

On the other hand, substitute (3) into (1). By (6) the two
profile norms are comparable, so the error in replacing
$\chi^{1/2}g$ by $-V_-/c$ contributes
$o(\|V_-\|_{2,W}^2/c)$. Cancel the leading diagonal term
to get $\langle V_-,V_+\rangle_W\le o(\|V_-\|_{2,W}^2)$,
contrary to (7). Therefore (2) is impossible, and
$\|V_-\|_{2,W}=O_\alpha(c\sqrt{\rho_A})$. The identity for
$V_-$ in (1) yields Claim 1.

### 2. From output flatness to exact and near-optimal support bounds

Let $f_A$ be the output density of an input $P_A$ in Claim 2.
The KKT inequality and the divergence decomposition give
$D(f_A\|f_A^\star)\le C(A)-I(P_A)$.
Both Gaussian convolutions have densities bounded by
$\varphi(0)$, so the squared $L^2$ difference is at most
$4\varphi(0)$ times their squared Hellinger distance, which
is at most the relative entropy. Thus
$\|f_A-f_A^\star\|_2=O(e^{-\beta A^{2/3}/2})$ in the finite
$\beta$ case and is zero for an exact optimizer.

Fix $\alpha<\alpha_*$, $0<\delta<1$, and $0<\eta<1$.
For each $t$ with $|t|\le(1-\delta)A$ put $r=A^{1/2}$ and
$$
m(t)=\min\{\alpha(1-(t/A)^2),\beta\},\qquad
T_t=A^{1/3}\sqrt{(1-\eta)m(t)}.
$$
The weight in Claim 1 is at least
$\exp(\alpha A^{2/3}(1-(t/A)^2)-O(A^{1/6}))$ over
$[t-r,t+r]$. Combining Claim 1 and the $L^2$ difference
between the two outputs gives, uniformly in $t$,
$$
\|f_A-c_A\|_{2,[t-r,t+r]}
      \le \exp(-\tfrac12m(t)A^{2/3}+o(A^{2/3})).
$$
Apply [1, Lemma 6] with $a_0=c_A$, the above $r,T_t$,
and a fixed $\sigma>1$ large enough that
$\sigma^2(1-\eta)/(\sigma^2-1)<1$. The bound
$f_A\le\varphi(0)$ allows the lemma's bound $M$ on
$f_A/a_0$ to grow as $O(A)$, which only contributes a
polynomial factor. Its first error term is exponentially
small because of the strict slack in $T_t^2$. The Gaussian
tail at $r/\sqrt{\sigma^2-1}$ in its second error term
decays exponentially in $A$. Uniformly over this core,
both errors are $o(c_A/A^{1/3})$. Therefore
$$
P_A(\{t\})\le (1+o(1))\,2\pi c_A/T_t .
\tag{8}
$$

By [1, Lemma 8] the exact optimizer scaled by $1/A$ tends
weakly to uniform on $[-1,1]$. The same holds for $P_A$:
Pinsker's inequality gives convergence in total variation
of its output to the optimal output, and unit noise divided
by $A$ converges to zero. Sum (8) over the core atoms in
the form
$1\ge (1-o(1))P_A(\{t\})T_t/(2\pi c_A)$. Since
$c_A\sim1/(2A)$, weak convergence gives the lower bound
$$
\frac{\sqrt{1-\eta}}{2\pi}
  \int_{-1+\delta}^{1-\delta}
    \sqrt{\min\{\alpha(1-u^2),\beta\}}\,du
$$
for the limit inferior in Claim 2. The interval endpoints
are continuity points for the uniform law. Let
$\eta,\delta\downarrow0$ and $\alpha\uparrow\alpha_*$.
For $\beta=\infty$, use
$\int_{-1}^1\sqrt{1-u^2}\,du=\pi/2$.

### 3. Attempt at orienting transitions

The linear normalization $X\mapsto X/A$ of the input
and output preserves mutual information and gives noise
variance $v=A^{-2}$. Use the local charts of the
[prior analytic branch rule](2026-12-02-codex-scheduled.md)
with this normalization. If $U(v)$ optimizes the ordinary
stationary coordinates at $t=0$, the transition function is
$s(v)=F_t(v,U(v),0)$. Differentiating $F_u=0$ and then $s$
gives $s_v=F_{tv}-F_{tu}H^{-1}F_{uv}$ at the transition.

For each chart coordinate $j$ the Gaussian mixture output
satisfies $\partial_v f=f''/2$ and
$\partial_v f_j=f_j''/2$, even in the squared-radius
chart at $t=0$ by its Gaussian power-series expression.
Since $F_j=-\int (\ln f) f_j$, differentiating and
integrating by parts twice gives
$$
F_{jv}
 =-\tfrac12\int_{\mathbb R}
             \big(f''/f+(\ln f)''\big) f_j\,dy
 =-\int_{\mathbb R}
             \big((\ln f)''+\tfrac12((\ln f)')^2\big)f_j\,dy .
$$
The Gaussian tails of the finitely many rows and their
derivatives, together with the positive endpoint masses,
justify differentiation and remove boundary terms. Inserting
this derivative and $dv/dA=-2A^{-3}$ proves Claim 3. The
analytic branch rule gives the larger support side by the
sign of $s$, so the derivative's sign orients simple
transitions.

## Verification

The proof is analytical and uses the KKT characterization
and exact finite support after normalization. It has no
Lean formalization. I checked [1, Lemmas 1–6, 8, and 10 and
Appendix A], including the completion-of-square identities,
the conjugation norms on the exterior, and the polynomial
loss at the boundary strips. The new admissible
$\alpha_*=(\pi/4)^{2/3}$ exceeds the bound
$(c_1/(4c_2))^{1/3}$ in [1, Theorem 1], and the
deconvolution step converts that improvement to the
leading constant in Claim 2. The polynomial prefactor
does not affect the coefficient.

I read the four previous attempts in this directory,
[2] on local unoriented changes, [3] on the first three
scalar transitions, and [4] on near-capacity support size.
Searches for “AWGN support cardinality December 2026
exponential flatness,” “capacity achieving AWGN optimizer
weighted Gaussian commutator,” and “AWGN support transition
monotonicity heat equation” did not locate the angular
bound or the stretched-exponential near-capacity
coefficient above. The earlier catalog grid argument
concerns larger, polynomial-size tolerances.

## Dead ends

The normalized-noise derivative in Claim 3 still pairs a
signed tangent density with an expression involving the
output score. The Gaussian KKT inequality gives the sign
of the transition correction at a given peak after
estimating that tangent, and supplies no sign for this
mixed derivative. It also does not eliminate
higher-order amplitude zeros. Thus the formula does not
prove global monotonicity, the assertion in the frozen
statement. The weighted \(L^2\) path bound is also limited
to angles below $\pi/2$. It improves the constant in the
support growth bound while leaving the growth exponent
gap open.

## References

- Earlier attempts consulted
  [transition table](2026-11-30-claude-opus-5-5-transition-table.md),
  [ternary criterion](2026-12-02-codex-cat.md),
  [four-point criterion](2026-12-02-codex-open-entropy.md), and
  [analytic local branches and near-capacity grids](2026-12-02-codex-scheduled.md).
- [1] I M. T. H. Firdaus, L. Barletta, and A. Dytso,
  “An $A^{4/3}$ lower bound on the support cardinality of
  the amplitude-constrained AWGN channel.”
  [arXiv:2612.01667v1](https://arxiv.org/html/2612.01667v1).
- [2] L. Barletta and A. Dytso, “On the evolution of the
  capacity-achieving input support for the amplitude-constrained
  AWGN channel.” [arXiv:2609.10039](https://arxiv.org/html/2609.10039v1).
- [3] G. Liu, G. Xu, and G. Xu, “Support transitions of
  the amplitude-constrained Gaussian channel: location,
  splitting law, and second-order capacity behavior.”
  [arXiv:2611.41093v1](https://arxiv.org/html/2611.41093v1).
- [4] L. Barletta and A. Dytso, “Support size of
  $\varepsilon$-capacity-achieving inputs for the amplitude-constrained
  AWGN channel,” *Entropy*, vol. 28, no. 5, 500, 2026.
  [Published version](https://doi.org/10.3390/e28050500).
