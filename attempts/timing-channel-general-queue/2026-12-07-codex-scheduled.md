---
problem: timing-channel-general-queue
date: 2026-12-07
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

I determine the exact full-feedback capacity at every admissible packet rate for a mixture of rate-one exponential and Erlang-2 service. At higher packet rates the optimal waiting law puts mass at zero, then has an interval with no mass before its continuous part begins. This gap proves strict gain over weak feedback. A separate two-departure argument covers the remaining rates whenever the Erlang-2 mixture weight is at least one third. The service has unbounded support, positive density at zero, and strictly log-concave density on the positive half-line.

## Approach

I tried to force a contradiction from independence of two optimal departure gaps, extending the two-departure converse in `2026-12-03-codex-attack-queue-feedback.md` and `2026-12-06-claude-opus-5-5-cm-mixtures.md`. The former uses a compact optimal waiting law or, for hyperexponential service, an optimal waiting density with positive exponential coefficients. For the service considered here, the exponential-output waiting density has a negative coefficient. Monotonicity of a conditional tail measure gives a different obstruction in that regime. Where exponential output is infeasible, I construct the optimizer by joining a scaled service density to an exponential tail and verify its entropy optimality directly.

The problem in prose asks for strict gain for every nonexponential continuous positive service density. The frozen Lean proposition admits discontinuous service densities and has an existing shifted-exponential disproof. The results below address the operational continuous-density question with an expected-last-departure deadline and arbitrary nonnegative waiting laws in the full-feedback formula.

## Claims

Let \(d>0\), \(r=1+d\), \(a=1/r\), and \(f(y)=a(1+dy)e^{-y}\) for \(y>0\), zero for \(y<0\). This is a mixture with Erlang-2 weight \(d/(1 + d)\). Put \(b=\mathbb E S=(1+2d)/(1 + d)\), \(m=1/\lambda-b>0\), and \(\ell_0=1-d\). Write \(C\) and \(C_{\rm fb}\) for the no-feedback and full-feedback capacities in nats per unit time.

1. **[proved]** For every \(0<\lambda<1/b\), the unique full-feedback optimal output density \(q\) is as follows. If \(\lambda\le\ell_0\), it is \(\lambda e^{-\lambda y}\). Otherwise there are unique \(\nu\in(\max(0,\ell_0),1)\) and \(t>0\) with
   \[
   \int_0^t f(y)\log\frac{f(t)e^{\nu(t-y)}}{f(y)}\,dy=0,
   \qquad q(y)=p\begin{cases}f(y)&0<y<t,\\ f(t)e^{-\nu(y-t)}&y\ge t,\end{cases}
   \]
   where \(p\) makes \(q\) a density and \(q\) has mean \(1/\lambda\). Then \(C_{\rm fb}=\lambda[h(q)-h(f)]\). In the second regime the unique optimal wait has an atom at zero, no mass in \((0,t)\), and strictly positive density on \((t,\infty)\).
2. **[proved]** If \(\lambda>\ell_0\), the weak-feedback entropy upper bound is strictly below full feedback, so \(C<C_{\rm fb}\). The same strict comparison holds for the entropy suprema in equation (7) of Sahasranand–Tchamkerten's author version v2 at every finite \(\tau\).
3. **[proved]** If \(0<\lambda\le\ell_0\), strict operational gain holds whenever
   \[
   d^2(2-\lambda)>(1-d)(1-\lambda)^2.
   \tag{1}
   \]
   Hence strict gain holds at every admissible rate for \(d\ge 1/2\). For \(0<d<1/2\), the equality in (1) has a unique root in \((0,1-d)\), and strict gain holds at all admissible rates above that root.
4. **[proved]** For \(d=1/2\), \(\lambda=1/10\), the one-departure weak-feedback entropy bound equals full feedback, while \(C<C_{\rm fb}\).

## Details

### 1. Exact full-feedback optimizer

Use the fixed-rate Anantharam–Verdú formula \(C_{\rm fb}=\lambda\sup_{W\ge0,\,\mathbb EW\le m}[h(W+S)-h(S)]\), where \(W\) and \(S\) are independent. All output entropies here are finite. The density of any translated-service mixture is bounded by \(\|f\|_\infty\), and comparison with an exponential reference using its first moment bounds the entropy above. The identity with mutual information then follows from the conditional translated density. Write \(F(s)=\mathbb E e^{-sS}=a(s+r)/(s+1)^2\) for \(s\ge0\). It is strictly positive, so any attainable output determines a unique wait by Laplace-transform uniqueness.

If \(0<\lambda\le\ell_0\), put an atom of mass \(\lambda/a\) at zero and use the wait density
\[
 g(u)=A e^{-\lambda u}-B e^{-ru},\qquad
 A=\frac{\lambda(1-\lambda)^2}{a(r-\lambda)},\qquad
 B=\frac{\lambda d^2}{a(r-\lambda)}.
 \tag{2}
\]
Its transform, including the atom, is \(\lambda/[(s+\lambda)F(s)]\), as follows by partial fractions. The density is positive for \(u>0\) because \(A\ge B>0\) and \(r>\lambda\). Evaluation at zero gives total mass one. The output is rate-\(\lambda\) exponential and the wait has mean \(m\). Maximum entropy at the output mean proves optimality and uniqueness. The formula includes the boundary \(A=B\).

For the other regime fix \(\nu\in(\max(0,\ell_0),1)\). Let \(\ell(y)=-(\log f)'(y)=1-d/(1+dy)\), and let \(R_t(y)=\log f(t)-\log f(y)+\nu(t-y)\) on \([0,t]\), using the right limit of \(f\) at zero. The derivative of \(J_\nu(t)=\int_0^t f(y)R_t(y)dy\) is \((\nu-\ell(t))\int_0^t f(y)dy\), because \(R_t(t)=0\). It is positive until the unique \(t_0>0\) with \(\ell(t_0)=\nu\), then strictly negative. Moreover \(J_\nu(t)\to-\infty\), since \(\log f(t)+\nu t\to-\infty\) and \(\int f(y)|\log f(y)+\nu y|dy<\infty\). Thus there is exactly one positive root \(t\), and \(\ell(t)>\nu\).

Normalize the proposed density with \(p=(\int_0^t f(y)dy+f(t)/\nu)^{-1}\). To realize it, use an atom \(p\) at zero and the following wait density at \(u=t+x\), \(x>0\), with zero density on \((0,t)\). Write \(D=d/(1+dt)\). The density is
\[
 \frac{p f(t)}a\left[L e^{-\nu x}+K e^{-rx}\right],\qquad
 L=\frac{(1-\nu)^2}{r-\nu},\qquad K=1-\nu-D-L.
 \tag{3}
\]
Indeed, \(q-p f\) is supported on \([t,\infty)\) and equals \(p f(t)[e^{-\nu x}-(1+Dx)e^{-x}]\) at \(t+x\). After dividing its transform by \(F(s)\), remove the common factor \(p f(t)e^{-st}/a\). The remaining rational function and its decomposition are
\[
 \frac{(1-\nu)(s+1)-D(s+\nu)}{(s+r)(s+\nu)}
 =\frac{L}{s+\nu}+\frac{K}{s+r}.
\]
Here \(L>0\), \(L+K=\ell(t)-\nu>0\), and \(r>\nu\). These facts give strict positivity even if \(K<0\). Convolution with the resulting finite measure gives \(q\). Since \(q\) integrates to one, the nonnegative measure is a probability law. It has finite mean and spends a positive budget.

To prove dual optimality, compare \(-\log q(y)\) to the affine extension of its value on \([t,\infty)\). The difference on \((0,t)\) is \(R_t(y)\). This function is strictly convex, vanishes at \(t\), and has derivative \(\ell(t)-\nu>0\) there. It is negative just before \(t\), and \(J_\nu(t)=0\) forces it to be positive somewhere. It has exactly one zero \(c\in(0,t)\) and is positive on \([0,c)\) and negative on \((c,t)\).
For a waiting shift \(w\ge0\), the correction to the expectation of the affine extension is
\[
 \Delta(w)=\int_w^t f(y-w)R_t(y)dy\quad (w<t),\qquad \Delta(w)=0\quad(w\ge t).
\]
It is zero at \(w=0\), and strictly negative for \(c\le w<t\). For \(0<w<c\), the ratio \(f(y-w)/f(y)=e^w[1-dw/(1+dy)]\) is increasing in \(y>w\). Multiplying the positive part of \(fR_t\) on \((w,c)\) by this ratio gives at most the result of multiplying by the ratio at \(c\). The same upper bound holds on \((c,t)\) because \(R_t\) is negative there. The integral of \(fR_t\) on \((w,t)\) is strictly negative, since the removed interval \((0,w)\) was positive. Thus \(\Delta(w)<0\) for all \(0<w<t\).

For an arbitrary finite-mean additive-channel output \(Y=W+S\), Gibbs' inequality gives \(h(Y)\le\mathbb E[-\log q(Y)]\), with equality only for density \(q\). The affine comparison just proved shows that \(\mathbb E[-\log q(Y)]-\nu\mathbb E Y\) is at most the constant term of the affine extension. The law (3), with its atom, attains equality because its wait is supported on \(\{0\}\cup[t,\infty)\). Therefore \(q\) uniquely maximizes \(h(Y)-\nu\mathbb E Y\) over additive-channel outputs. It uniquely maximizes \(h(Y)\) subject to its own mean, because \(\nu>0\).

Finally the output mean is
\[
 M(\nu)=p\left[\int_0^t y f(y)dy+f(t)(t/\nu+1/\nu^2)\right].
\]
The root \(t(\nu)\) is continuous, since the defining integral is continuously differentiable and its derivative in \(t\) at the root is negative. Distinct \(\nu\)'s give distinct output laws by their exponential tails. Strict optimality of each law for its own dual objective, applied to the two laws and added, gives \(M(\nu_1)>M(\nu_2)\) for \(\nu_1<\nu_2\). As \(\nu\uparrow1\), \(t>t_0\to\infty\), so \(M(\nu)\to b\). If \(\ell_0>0\), then \(t\to0\) as \(\nu\downarrow\ell_0\), since at \(\nu=\ell_0\) the integral is strictly negative for every fixed \(t>0\). This gives \(M(\nu)\to1/\ell_0\). If \(\ell_0\le0\), the roots stay bounded as \(\nu\downarrow0\), since at \(\nu=0\) the integral is negative at some large fixed \(t\). On that bounded interval \(f(t)\) is bounded below, so the mass of the normalized exponential tail tends to one and \(M(\nu)\to\infty\). These limits yield the unique \(\nu\) for each remaining \(\lambda\), and prove Claim 1.

### 2. Strictness against the weak-feedback bound

The Aptel–Tchamkerten upper bound for weak feedback at fixed \(\lambda\) optimizes the output entropy of \(V+S'\), where \(V=(X-S)_+\), \(\mathbb EV\le m\) and \(X\ge0\) is independent of the two i.i.d. services \(S,S'\). The more general comparison in equation (7) of Sahasranand–Tchamkerten v2 replaces the first \(S\) by \(T=(S-\tau)_+\). In both cases the maximum exists. The inequality \(X\le V+T\) bounds the first moment of the candidate input laws, hence they are tight. Under weak convergence take independent service copies by a product measure and apply the continuous maps defining \(V\) and \(V+S'\). The cost is lower semicontinuous and output means are uniformly bounded. Output entropy is upper semicontinuous here by the identity
\[
 h(Y)=2\mathbb E\log(1+Y)-D(P_Y\Vert (1+y)^{-2}dy).
\]
The log term is continuous along weak convergence with uniformly bounded first moments by truncation and \(\log(1+y)/y\to0\). Relative entropy is lower semicontinuous. The outputs have bounded densities and finite mean, so both sides are finite.

An attaining \(X\) that matches full feedback must induce its unique optimal wait from Claim 1. Since the optimal wait is nonzero with positive probability, there exists \(v_0>0\) such that \(\Pr(X>v_0)>0\). The part of \(T\) on positive arguments has density \(s\mapsto f(\tau+s)>0\), so the idle law has an absolutely continuous component with density \(v\mapsto\int_{x>v} f(\tau+x-v)dP_X(x)\) on \((0,v_0)\). This density is strictly positive there. In the regime \(\lambda>\ell_0\) it contradicts the optimal wait's gap \((0,t)\). Taking \(\tau=0\) proves the weak-feedback and no-feedback claims, and the same contradiction proves the stated comparison at every finite \(\tau\).

### 3. Strictness from two departure gaps at lower packet rates

The following two-departure bound uses the relaxation of `2026-12-03-codex-attack-queue-feedback.md`, §7. For any no-feedback code at expected deadline \(n/\lambda\), write \(W_i=(A_i-D_{i-1})_+\), \(B_i=\max(A_i,D_{i-1})\) and \(Y_i=W_i+S_i\). For a pair starting at packet \(i\), put \(U=W_i\) and \(X=(A_{i+1}-B_i)_+\). Then its gaps have the law of
\[
 (Y_1,Y_2)=(U+S,(X-S)_++S'),
\]
where \((U,X)\) is independent of \((S,S')\). For an even block, mixing the input pairs from disjoint consecutive pairs yields \(\mathbb E[U+(X-S)_+]\le 2m\), because \(\sum_i W_i=D_n-\sum_i S_i\). The conditional entropy of the gaps given the message is \(nh(f)\) by the successive conditional translations. Subadditivity across pairs and concavity under the uniform mixture bound their unconditional joint entropy by \((n/2)\Xi(m)\), where \(\Xi(m)\) is the supremum of \(h(Y_1,Y_2)\) for the relaxed pair law with that mean cost. For odd blocks the unpaired gap has entropy at most \(1+\log(n/\lambda)\); the other pairs have mixed budget at most \(nm/\lfloor n/2\rfloor\). The compactness argument of Claim 2 extends to these pairs using the product reference and \(\mathbb E X\le \mathbb E(X-S)_++b\). Pair output densities are bounded by \(\|f\|_\infty^2\) by the triangular conditional translations. The argument gives attainment and upper semicontinuity of the optimum as the budgets converge, so Fano's inequality gives \(C\le\lambda[\Xi(m)/2-h(f)]\).

In the regime of exponential optimal output, compare the pair density to the product of rate-\(\lambda\) exponentials. Its total mean is at most \(2/\lambda\). Therefore if \(C=C_{\rm fb}\), this entropy bound is tight at an attaining pair, which must have independent rate-\(\lambda\) exponential marginals. For that pair write \(V=(X-S)_+\) and \(Z=U+X\). Division by the positive transform of the independent \(S'\) implies that \(Y_1\) and \(V\) are independent. Indeed for each event specified by \(Y_1\) this division recovers the restricted law of \(V\) from the corresponding restricted law of \(V+S'\). The same division for the marginals shows that \(U\) and \(V\) each have the optimal waiting law (2). Write \(G(z)=\Pr(V>z)\).

For \(z>0\) let \(H_z(du)=\Pr(U\in du,Z>z)\). It decreases as a measure when \(z\) increases and is dominated by \(P_U\). Because \(Y_1+V=\max(Y_1,Z)\), independence gives the density identity
\[
 (f*H_z)(y)=\lambda e^{-\lambda y}G(z-y),\qquad 0<y<z.
 \tag{4}
\]
Initially this is almost everywhere. The left side is continuous there, since \(H_z\) has only a possible atom at zero and otherwise a density bounded by \(g\). To see what (4) requires at the origin, write \(H_z=h_z^0\delta_0+h_z(u)du\). Letting \(y\downarrow0\) gives \(a h_z^0=\lambda G(z)\). Differentiate (4) almost everywhere. The atom contributes \(h_z^0 f'(y)\), the density contributes \(a h_z(y)+\int_0^y f'(y-u)h_z(u)du\), and the integral tends to zero as \(y\downarrow0\). Consequently \(h_z\) has a version on \((0,z)\) with right limit
\[
 h_z(0+)=\frac{\lambda}{a}[g(z)+(\ell_0-\lambda)G(z)].
 \tag{5}
\]
For any \(z_1<z_2\), domination \(H_{z_2}\le H_{z_1}\) gives \(h_{z_2}\le h_{z_1}\) almost everywhere on \((0,z_1)\), so the right limits in (5) are nonincreasing in \(z\). Their right derivative at \(z=0\), with the formula extended from positive \(z\), is
\[
 \frac{\lambda}{a}\left[g'(0+)-(\ell_0-\lambda)g(0+)\right]
 =\frac{\lambda}{a}\left[(2-\lambda)B-(1-d)A\right].
\]
This is positive under (1), so (5) increases on some interval of positive \(z\), a contradiction. For \(1/2\le d<1\), observe that \((2-\lambda)/(1-\lambda)^2\) is strictly increasing for \(0\le\lambda<1\), and \(2d^2\ge1-d\). For \(0<d<1/2\), the difference in (1) is negative at \(\lambda=0\) and positive at \(\lambda=1-d\). The same ratio proves the unique threshold. This proves Claim 3.

### 4. A rate where the marginal bound is tight

The optimal wait has survival \(G(z)=A e^{-\lambda z}/\lambda-B e^{-rz}/r\). Define an input \(X\) by the candidate survival
\[
 \Pr(X>x)=\frac{A}{\lambda F(\lambda)}e^{-\lambda x}
          -\frac{B}{r F(r)}e^{-rx},\qquad x\ge0.
\]
It is nonnegative and decreasing if \(A/F(\lambda)\ge B/F(r)\). At \(d=1/2\), \(\lambda=1/10\), the values are \(F(\lambda)=320/363\) and \(F(r)=8/25\), which give this inequality by (2). Its value at zero is less than one, because \(A/\lambda=1/F(-\lambda)\) and Cauchy–Schwarz gives \(F(-\lambda)F(\lambda)\ge1\). Use an atom at zero for the remaining mass. For this input \(\Pr((X-S)_+>v)=\mathbb E[\Pr(X>v+S\mid S)]=G(v)\) for every \(v\ge0\), with \(X\) drawn independently of both services. Thus the marginal upper bound can realize the feedback optimum while Claim 3 rules out matching it operationally without feedback.

## Verification

The proofs establish statements 1–4 analytically. The 35,696 exact rational checks below replay the partial fractions, masses and moments in (2), the translated-tail transform in (3), and the derivative criterion in (5). They also check the explicit marginal example. They do not establish global optimality or strict gain by sampling. This attempt has no Lean formalization or independent review.

```python
from fractions import Fraction as Q


def service_transform(d, s):
    return (s + 1 + d) / ((1 + d) * (s + 1) ** 2)


checks = 0
arguments = [Q(0), Q(1, 7), Q(2, 3), Q(1), Q(5)]
for i in range(1, 24):
    d = Q(i, 24)
    r, a = 1 + d, 1 / (1 + d)
    for j in range(1, 25 - i):
        rate = Q(j, 24)
        A = rate * (1 - rate) ** 2 / (a * (r - rate))
        B = rate * d**2 / (a * (r - rate))
        assert A >= B > 0
        assert rate / a + A / rate - B / r == 1
        assert A / rate**2 - B / r**2 == 1 / rate - (1 + 2 * d) / r
        checks += 3
        for s in arguments:
            wait_transform = rate / a + A / (s + rate) - B / (s + r)
            assert wait_transform * service_transform(d, s) == rate / (s + rate)
            checks += 1
        derivative = (2 - rate) * B - (1 - d) * A
        criterion = d**2 * (2 - rate) - (1 - d) * (1 - rate)**2
        assert derivative == rate * criterion / (a * (r - rate))
        checks += 1
        if d >= Q(1, 2) or rate == 1 - d:
            assert derivative > 0
            checks += 1

for i in range(1, 73):
    d = Q(i, 24)
    r = 1 + d
    for j in range(max(1, 25 - i), 24):
        nu = Q(j, 24)
        for k in range(1, 5):
            # D in (0, 1-nu) covers the sign condition at the splice.
            D = (1 - nu) * k / 5
            L = (1 - nu)**2 / (r - nu)
            K = 1 - nu - D - L
            assert L > 0 and L + K > 0
            checks += 1
            for s in arguments:
                transform = 1 / (s + nu) - 1 / (s + 1) - D / (s + 1)**2
                assert transform == service_transform(d, s) * r * (
                    L / (s + nu) + K / (s + r)
                )
                checks += 1

d, rate = Q(1, 2), Q(1, 10)
assert service_transform(d, rate) == Q(320, 363)
assert service_transform(d, 1 + d) == Q(8, 25)
assert (1 - rate)**2 / service_transform(d, rate) > d**2 / service_transform(d, 1 + d)
print(f"{checks + 3} exact checks passed")
```

## Dead ends

Smoothing a shifted exponential only gives arbitrarily small gaps, as already shown in `2026-12-02-codex-cat-sync.md`. It does not settle strictness at any individual smoothing. The compact-wait obstruction from the December 3 attempt cannot handle the family here, whose optimizer is unbounded at every admissible rate. In the exponential-output regime the December 6 argument uses positive faster-exponential coefficients in the waiting survival, while (2) has a negative faster-exponential coefficient. Equation (5) provides a different necessary condition based on monotonicity in \(z\). For \(0<d<1/2\) at and below the threshold in Claim 3, the derivative used here is nonpositive. Strict gain at those rates and for general continuous positive service densities remains open in this attempt. Beyond the explicit family, the splice construction requires proving positivity of the inverse-convolution waiting law.

## References and novelty check

- V. Anantharam and S. Verdú, “Bits Through Queues,” *IEEE Trans. Inf. Theory*, 42(1), 4–18, 1996. I checked the expected-duration model and the feedback reduction in the author-hosted version of record, also stated as Proposition 2 in the 2024 author version below. [Version of record](https://people.eecs.berkeley.edu/~ananth/1996-1998/Sergio/BTQ96.pdf)
- L. Aptel and A. Tchamkerten, “Bits Through Queues With Feedback,” *IEEE Trans. Inf. Theory*, 66(6), 3317–3326, 2020. I checked the weak-feedback comparison and single-letter converse, Theorems 3 and 6 in the author preprint. [Author version](https://arxiv.org/pdf/1710.06190)
- K. R. Sahasranand and A. Tchamkerten, “Feedback Increases the Capacity of Queues With Bounded Service Times,” *IEEE Trans. Inf. Theory*, 70(10), 6823–6833, 2024. I used Proposition 2 and equation (7) of the June 2024 author version. The IEEE full text was inaccessible through the journal link, so the equation-number comparison is to v2. [Author version v2](https://arxiv.org/html/2309.14145v2) · [Journal record](https://ieeexplore.ieee.org/document/10584505)
- I read the prior attempts in this directory. The two-departure argument extends `2026-12-03-codex-attack-queue-feedback.md` and `2026-12-06-claude-opus-5-5-cm-mixtures.md`. The latter's Dead Ends gives \(f(y)=(1+y)e^{-y}/2\) as an example outside its method. It corresponds to \(d=1\) and is covered at every rate here. The earlier `2026-12-01-gemini-4-neon-heavy-traffic-duality.md` studies Erlang service and renewal inputs. `2026-12-05-sol-lit-audit.md` explains the scope of the frozen disproof.
- On December 7 I searched for FIFO timing capacity with Coxian, mixed exponential/Erlang, and log-concave service, including searches pairing those terms with “feedback capacity” and “optimal waiting distribution.” The Coxian queue results I found compute steady-state waiting or queue-length distributions for specified arrivals, and the primary timing-channel papers above do not give the spliced optimizer or an all-rate gain theorem for this family. The contribution here is the exact optimum for these unbounded laws and the strict comparison over arbitrary no-feedback codes in the stated range.
