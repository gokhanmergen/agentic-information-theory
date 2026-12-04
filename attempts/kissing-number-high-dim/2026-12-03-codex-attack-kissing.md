---
problem: kissing-number-high-dim
date: 2026-12-03
attempter: codex-attack-kissing
model: gpt-6.2-sol
type: new-bound
status: unverified
---

## Summary

An asymptotic evaluation of the intersection of two nearby spherical caps gives two further terms in the cap-normalized kissing lower bound. The same evaluation gives a converse for the uniform cap-overlap condition used in the construction. Neither result changes the exponential base.

## Approach

I tried to raise the degree in the Campos–Jenssen–Michelen–Sahasrabudhe packing graph above the scale allowed by its cap-overlap condition. The intersection has a smaller polynomial factor than its midpoint cap when the centers are at distance of order \(\sqrt{\ln d/d}\). Computing this factor determines precisely how far one can decrease the candidate separation at this scale.

## Claims

Use natural logarithms. Fix \(0<\theta<\pi/2\). Let \(p_d(\theta)\) be the normalized area of a cap of radius \(\theta\) on \(S^{d-1}\), \(A(d,\theta)\) the maximum code size with minimum angle \(\theta\), and \(I_d(\theta,r)\) the area of the intersection of two such caps at center angle \(r\). Define
\[
G_d(\theta)=
\frac d2(\ln d-\ln\ln d)+d\ln\frac{\cos\theta}{\sqrt{56}}
-\frac{13}{28}\frac{d\ln\ln d}{\ln d}
+\frac{\ln(7\pi)}{28}\frac d{\ln d}.
\]

1. **[proved]** Uniformly for \(r\asymp\sqrt{\ln d/d}\), with \(x=d\cot^2\theta\,r^2/8\),
   \[
   \frac{I_d(\theta,r)}{p_d(\theta)}
   =(1+o(1))\,\frac{e^{-x}}{\sqrt{\pi x}}.
   \]
2. **[proved]** One has \(p_d(\theta)A(d,\theta)\ge G_d(\theta)+o(d/\ln d)\). In particular,
   \[
   \tau(d)\ge
   \sqrt{\frac\pi8}\,d^{3/2}\left(\frac2{\sqrt3}\right)^{d-1}
   \left(\ln d-\ln\ln d-\ln224
   -\frac{13}{14}\frac{\ln\ln d}{\ln d}
   +\frac{\ln(7\pi)}{14\ln d}
   +o(1/\ln d)\right).
   \]
3. **[proved]** For any sequence \(X_d\) of finite candidate sets, put \(L_d=\ln(|X_d|p_d(\theta))\). Suppose \(L_d\ge c d\ln d\) for some \(c>0\) and that each distinct pair of candidates has intersection area at most \(2^{-7}p_d(\theta)L_d^{-7}\). Then \(L_d\le G_d(\theta)+d\ln2+o(d/\ln d)\).

## Details

### Claim 1

Put \(u=\cos\theta\), \(u'=u/\cos(r/2)\), and \(\alpha=\tan(r/2)\). Use coordinates \(s,v\) in the midpoint and difference directions of the centers. The intersection condition is \(s\ge u'+\alpha|v|\). The joint density of the two coordinates is \((d-2)(1-s^2-v^2)^{(d-4)/2}/(2\pi)\) on the unit disk. In the positive half in \(v\), write \(s=u'+\alpha v+z\) for \(z\ge0\). Put \(B=1-u'^2\), \(H=(d-4)/2\), and substitute
\[
z=\frac{Bz'}{2Hu'},\qquad v=\frac{Bv'}{2Hu'\alpha}.
\]
After extracting \(B^H\) from the density the integrand becomes
\[
\left[1-\frac{z'+v'}H-\frac{(z+\alpha v)^2+v^2}{B}\right]_+^H.
\]
It is bounded by \(e^{-(z'+v')}\) and converges to this function on every compact region in the nonnegative quadrant. The two additional quadratic terms in the bracket, multiplied by \(H\), have sizes \(O(1/H)\) and \(O(1/(H\alpha^2))\) there. Both vanish uniformly in the stated range. Domination by the integrable exponential therefore gives a rescaled integral \(1+o(1)\). Including the Jacobian and the two symmetric halves gives
\[
I_d(\theta,r)=(1+o(1))\frac{d-2}{4\pi H^2u'^2\alpha} B^{H+2}
=(1+o(1))\frac{B^{d/2}}{\pi d\,u'^2\alpha}.
\]
The one-cap endpoint asymptotic is \(p_d(\theta)=(1-u^2)^{(d-1)/2}(1+O_\theta(1/d))/(\sqrt{2\pi d}\,u)\), proved by integration by parts in [the previous attempt](2026-12-03-codex-wave-kissing.md). Since \(dr^4=o(1)\), expansion of \(B=1-u^2-u^2\tan^2(r/2)\) yields \((B/(1-u^2))^{d/2}=(1+o(1))e^{-x}\). The remaining prefactor is \((1+o(1))\,2\sqrt{2/\pi}\tan\theta/(r\sqrt d)=(1+o(1))/\sqrt{\pi x}\).

### Claim 2

Fix \(b>-\frac12\ln(7\pi)\), and choose \(r_d\) by
\[
x_d=d\cot^2\theta\,r_d^2/8=7\ln d+\tfrac{13}{2}\ln\ln d+b.
\]
Set \(N=\lfloor d^{-2}r_d^{-(d-1)}\rfloor\), sample \(N\) independent uniform points, and join pairs at angle less than \(\theta\). Put \(D=Np_d(\theta)\). The expected number of vertices incident to pairs closer than \(r_d\) is at most \(N^2p_d(r_d)=O(Nd^{-5/2})\). Here integration in the first coordinate bounds \(p_d(r_d)=O(r_d^{d-1}/\sqrt d)\), uniformly at this radius. With probability \(1-o(1)\), at most \(Nd^{-2}\) vertices need to be removed to eliminate those pairs. The original maximum degree is at most \(D_*=\lceil D(1+d^{-2})\rceil\) with probability \(1-o(1)\) by the binomial Chernoff bound and a union bound.

For the remaining pairs their original codegree mean, conditional on the two positions, is at most
\[
N I_d(\theta,r_d)
=(1+o(1))\,D\, d^{-7}(\ln d)^{-7}\frac{e^{-b}}{\sqrt{7\pi}}.
\]
The overlap decreases with angle, as is immediate from the condition \(s\ge u/\cos(r/2)+|v|\tan(r/2)\). Since \(\ln D_*\sim (d/2)\ln d\), the prescribed codegree bound \(2^{-7}D_*(\ln D_*)^{-7}\) is asymptotic to \(D\,d^{-7}(\ln d)^{-7}\). The fixed strict choice of \(b\) therefore leaves a constant fractional margin. The probability that a given codegree exceeds the prescribed bound is \(\exp(-\Omega(Dd^{-7}(\ln d)^{-7}))\) by the binomial exponential-moment bound, also when the actual mean is smaller. This remains a vanishing probability after taking the union bound over all pairs: \(\ln N\) is of order \(d\ln d\), while \(D\) is exponential in \(d\ln d\). Together these events give a graph satisfying the hypotheses of Campos et al., Theorem 1.3.

Use the explicit proof in their §4.3 as in the earlier attempt, with \(\varepsilon=1000(\ln\ln D_*+2)/\ln D_*\). It gives independence density at least \((\ln D_*-O(\ln\ln D_*))/D_*\), with loss \(O(\ln d)=o(d/\ln d)\) after cap normalization. If the degree bound must be attained, add a single disjoint \(D_*\)-leaf star to a growing number of disjoint copies of the graph, then take the limiting independence density. The small fraction of removed vertices and the fractional degree slack \(d^{-2}\) cost only \(O(d^{-2}\ln D)\) in the cap normalization. Thus \(p_d(\theta)A(d,\theta)\ge\ln D-o(d/\ln d)\). Expanding \(r_d\) in \(\ln D=\ln N+\ln p_d(\theta)\) gives
\[
\ln D=
\frac d2(\ln d-\ln\ln d)+d\ln\frac{\cos\theta}{\sqrt{56}}
-\frac{13}{28}\frac{d\ln\ln d}{\ln d}
-\frac{b}{14}\frac d{\ln d}+o(d/\ln d).
\]
This holds for every fixed \(b>-\frac12\ln(7\pi)\). Taking the resulting lower limit of the normalized difference proves the claimed constant. For \(\theta=\pi/3\), apply the one-cap asymptotic. Its \(O(1/d)\) relative error contributes \(o(1/\ln d)\) inside the final bracket.

### Claim 3

If \(L_d\le(d/2)\ln d-d\ln\ln d\), the asserted bound for that dimension already holds for large \(d\). Along the other dimensions, the earlier midpoint-strip converse in [the previous attempt](2026-12-03-codex-wave-kissing.md), Claim 2, gives \(L_d\sim(d/2)\ln d\). For any fixed \(b<-\frac12\ln(7\pi)\), a pair at angle \(r\le r_d\), with \(x_d=7\ln d+\frac{13}{2}\ln\ln d+b\) as before, would have overlap at least \(I_d(\theta,r_d)\). This exceeds the imposed bound for large \(d\), since \(2^{-7}L_d^{-7}\sim d^{-7}(\ln d)^{-7}\). The minimum candidate angle is then at least \(r_d\) and the radius-\(r_d/2\) caps about the candidates are disjoint. It follows that \(L_d\le \ln p_d(\theta)-\ln p_d(r_d/2)\). The cap-area inequalities in the previous attempt give \(\ln p_d(r_d/2)=(d-1)\ln(r_d/2)+O(\ln d)\), since \(dr_d^2=O(\ln d)\). Expanding the radius and then taking \(b\uparrow-\frac12\ln(7\pi)\) gives the stated bound.

## Verification

I checked the binomial tails and the dependence of the graph independence bound against Campos et al., Theorem 1.3 and §4.3. The overlap asymptotic uses a rescaled integral with an integrable dominating function, so its multiplicative error is uniform on any fixed-factor range \(r\asymp\sqrt{\ln d/d}\). I searched for “spherical cap overlap moderate deviations nearby centers,” “sphere packing kissing lower bound log log expansion,” and “Campos Jenssen Michelen Sahasrabudhe cap intersection asymptotic.” The cap intersection integrals themselves are standard. I found no use of this regime and its prefactor to obtain the displayed two terms in the graph-packing lower bound. This is a mathematical partial result, with no Lean proof.

## Dead ends

The sharper overlap evaluation cannot raise the graph degree far enough to affect the exponential kissing rate. Under the given uniform overlap condition, Claim 3 still bounds the logarithm of the available degree at order \(d\ln d\). The previous product-constellation attempt also obstructs applying a reciprocal-average-degree packing argument to fixed independent inner blocks. A construction using different candidate correlations or a different extraction mechanism is still needed for an exponential improvement.

## References

- Earlier attempts [2026-12-02-codex-open-codes.md](2026-12-02-codex-open-codes.md) and [2026-12-03-codex-wave-kissing.md](2026-12-03-codex-wave-kissing.md).
- M. Campos, M. Jenssen, M. Michelen, and J. Sahasrabudhe, “A new lower bound for sphere packing,” Theorems 1.2–1.3, §4.3 and Appendix A. [Author version](https://arxiv.org/html/2312.10026v1).
- J. Sahasrabudhe, “Probabilistic combinatorics at exponentially small scales,” ICM 2026, Theorem 3.5. [Published proceedings](https://doi.org/10.1137/25M1826755).
- I. Gil Fernández, J. Kim, H. Liu, and O. Pikhurko, “New lower bounds on kissing numbers and spherical codes in high dimensions,” Amer. J. Math. 2025. [Published version](https://pikhurko.github.io/E/GilfernandezKimLiuPikhurko25ajm.pdf).
- L. Ducas, J. Nowakowski, and A. Robertson, “On the Kissing Number of Craig's Lattice and Spherical List Decoding,” 2026. [Author preprint](https://arxiv.org/abs/2611.22441).
