---
problem: awgn-reliability-low-rate
date: 2026-12-03
attempter: codex-attack-awgn-reliability
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

At sufficiently low positive rates, the optimal AWGN error exponent equals the exponent of a spherical Gaussian pair energy, with separate liminf and limsup statements. The complete spherical Delsarte relaxation of that energy misses the expurgated exponent by order $\sqrt R$ at fixed power as $R\downarrow0$. The obstruction follows from classical hard-distance LP bounds. Salmon's 2026 rate formula also gives the leading smaller-order loss of the relaxation itself.

## Approach

I tried to certify the expurgated exponent by minimizing a Gaussian pair energy over all feasible spherical spectra. To test whether this would give an operational converse, I first compared that energy to optimal decoding error at the exact message count. The comparison uses a gap for the intersection of two Gaussian decoding halfspaces. I then transferred hard-distance LP bounds to the relaxed Gaussian energy and found a gap to the exponent the converse would need.

## Claims

Write $M_n=\lceil e^{nR}\rceil$ and $F_n=-n^{-1}\ln P_e^*(n,M_n,P)$ for the power-ball code model in the problem. Superscripts $-$ and $+$ refer to the liminf and limsup over $n$. In particular $F^-$ is the exponent in the frozen statement. For an indexed codebook $C=(x_1,\ldots,x_M)$ define
$$
S(C)=\frac1M\sum_{i\ne j}\exp(-\|x_i-x_j\|^2/8).
$$
Let $G_n$ be $-n^{-1}$ times the logarithm of the minimum of $S(C)$ on the sphere of radius $\sqrt{nP}$, with $M=M_n$. All exponents and rates are in nats.

1. **[proved]** For every fixed $P,R>0$,
   $$
   G^\pm\le F^\pm
   \le G^\pm+(R-F^\pm/4)_+ .
   \tag{1}
   $$
   In particular, equality holds on each branch for which $F^\pm\ge4R$. Gallager's expurgated lower bound puts both branches in that regime at every sufficiently small positive rate for each $P>0$.

2. **[proved]** Let $a=P/4$ and let $G_{\rm LP}^\pm$ be the exponents obtained by minimizing the same energy over nonnegative spherical pair spectra of mass $M_n-1$ with every Gegenbauer moment constraint, including the unit mass for the self-pair as described below. Put $u_R=\sqrt{R/\ln(1/R)}$. At fixed $P>0$,
   $$
   2a\le
   \liminf_{R\downarrow0}\frac{a-G_{\rm LP}^\pm(P,R)}{u_R}
   \le
   \limsup_{R\downarrow0}\frac{a-G_{\rm LP}^\pm(P,R)}{u_R}
   \le 2\sqrt2\,a .
   \tag{2}
   $$
   Thus $G_{\rm LP}^\pm-E_{\rm ex}(R,P)=a\sqrt{2R}(1+o(1))$. Even the full pair-spectrum energy relaxation cannot prove the expurgated value through (1) in this range.

3. **[proved]** Using Salmon's Theorem 1.1, the bounds in (2) have the common leading value $2a$. More precisely the two energy-relaxation branches at small $R$ lie between $a(1-s_D(R))-R$ and $a(1-s_D(R))$, where $s_D$ is the local inverse of Salmon's exact spherical Delsarte rate. As $R\downarrow0$, $s_D(R)\sim 2u_R$.

## Details

### 1. Gaussian intersections and the optimized energy

Fix an indexed code in the ball of radius $\sqrt{nP}$. Given transmission of $x_i$, let $B_{ij}$ be the event that $x_j$ is at least as close as $x_i$ to the received point. Put $w_{ij}=\exp(-\|x_i-x_j\|^2/8)$, $N_i=\sum_{j\ne i}{\bf1}_{B_{ij}}$, and $\Delta=\min_{j\ne k}\|x_j-x_k\|^2$. For distinct points, $\Pr(B_{ij})=Q(\|x_i-x_j\|/2)$ where $Q$ is the standard Gaussian tail. With coincident points the event has probability one. In both cases
$$
c_n w_{ij}\ \le\ \Pr(B_{ij})\ \le\ w_{ij},
\qquad c_n=\frac{e^{-3/2}}{\sqrt{2\pi}(1+\sqrt{nP})}.
$$
The lower bound follows by integrating the standard normal density on $[t,t+1/(1+t)]$, with $t=\|x_i-x_j\|/2\le\sqrt{nP}$.

For two distinct competitors $j,k$, put $u=x_j-x_i$, $v=x_k-x_i$, $A=\|u\|^2$, $B=\|v\|^2$, and $D=\|u-v\|^2$. On $B_{ij}\cap B_{ik}$ the Gaussian noise $Z$ satisfies $Z\cdot(u+v)\ge(A+B)/2$. Applying exponential Markov at parameter $1/4$ and using $\|u+v\|^2=2(A+B)-D$ gives
$$
\Pr(B_{ij}\cap B_{ik})
\le \exp(-(A+B)/16-D/32)
\le e^{-\Delta/32}\sqrt{w_{ij}w_{ik}}.
\tag{3}
$$
The argument also covers degenerate pairs. Using $2\sqrt{w_{ij}w_{ik}}\le w_{ij}+w_{ik}$, the second moment of $N_i$ is at most $[1+(M-2)e^{-\Delta/32}]\sum_{j\ne i}w_{ij}$. Cauchy–Schwarz bounds $\Pr(N_i>0)$ below by $(\mathbb E N_i)^2/\mathbb E N_i^2$. On $N_i>0$ a maximum-likelihood decoder that breaks ties uniformly errs with conditional probability at least $1/2$. Its average error equals that of any deterministic maximum-likelihood tie rule, since all maximizers have the same posterior probability given the output. Averaging over $i$ gives
$$
P_e(C)\ge \frac{c_n^2}{2}\frac{S(C)}{1+(M-2)e^{-\Delta/32}}.
\tag{4}
$$
The opposite inequality $P_e(C)\le S(C)$ follows by the union bound. In particular $F_n\ge G_n$.

For each $n$, take a code and decoder of average error at most $2P_e^*(n,M_n,P)$, and retain a set $C'$ consisting of at least half the messages whose conditional error is at most twice this average. The infimum is positive by a two-hypothesis Gaussian test between any two messages in the power ball, so the factor-two approximation is available. The same binary test within $C'$ gives $\Delta(C')\ge 8nF_n-O_P(\ln(n+1))$: convert the original decoder to a two-label rule for any two retained labels, then apply the preceding Gaussian tail lower bound. The original average error is at least $P_e(C')/2$, since on the retained messages the subcode optimum is at most their mean error under the original rule with excluded outputs reassigned. Using (4), this bounds $F_n$ above by $-n^{-1}\ln S(C')+(R-F_n/4)_++O_{P,R}(\ln(n+1)/n)$.

The exact message count in the spherical comparison can be recovered by the fixed-dimensional shortening from the [earlier distance attempt](2026-12-02-codex-scheduled.md). In detail, lift the rescaled ball points to unit vectors in dimension $n+1$ by adding the square root of their unused squared radius. Choose $k=\lceil(\ln 8)/R\rceil$ and remove $k+1$ coordinates whose mean energy over the retained messages is at most $(k+1)/(n+1)$. Keep at least half of the remaining messages whose energy on those coordinates is at most $\alpha=2(k+1)/(n+1)$. Project them off the chosen coordinates and renormalize the projections. The squared distance of a pair can decrease by at most $4\alpha+\alpha^2$, in unit-radius units. The first term bounds the norm of the difference on the removed coordinates, and the second bounds the square of the difference in projected norms. Normalizing the projected directions only increases the angular contribution to their squared distance. The surviving count is at least $M_n/4\ge M_{n-k}$. Keep exactly $M_{n-k}$ codewords, then scale the new points to radius $\sqrt{(n-k)P}$. Each original squared distance decreases by at most $nP(4\alpha+\alpha^2)+4kP=O_{P,R}(1)$. The normalization by message count in $S(C)$ changes by at most $M_n/M_{n-k}\le 2e^{kR}$. Consequently the new energy is at most a constant multiple of $S(C')$. Combining the comparisons yields
$$
F_n\le G_{n-k}+(R-F_n/4)_+ + O_{P,R}(\ln(n+1)/n).
\tag{5}
$$
For the limsup, use a subsequence with $F_n\to F^+$. For the liminf, $F_n\ge F^--\varepsilon$ eventually, so the correction term in (5) is at most $(R-(F^--\varepsilon)/4)_+$ in that tail. Taking the liminf and then $\varepsilon\downarrow0$ proves (1). This argument does not require the blocklength limit to exist.

### 2. Hard-distance certificates and the soft relaxation

Normalize the Gegenbauer polynomial $p_j$ of degree $j$ by $p_j(1)=1$. The addition formula implies $p_j(t)\le1$ and $\tfrac1M\sum_{i,k}p_j(\langle v_i,v_k\rangle)\ge0$ for unit vectors $v_i$. Define a spectrum as a nonnegative measure $\nu$ of total mass $M-1$ on $[-1,1]$ satisfying $1+\int p_j\,d\nu\ge0$ for every $j\ge1$. The code spectrum corresponds to $\tfrac1M\sum_{i\ne k}\delta_{\langle v_i,v_k\rangle}$, and its energy is $\int e^{-na(1-t)}\,d\nu(t)$. Define $G_{{\rm LP},n}$ by using the minimum over these measures at $M=M_n$. In particular $G_{{\rm LP},n}\ge G_n$.

For $n\ge3$, let $D(n,s)$ be the maximal total mass $1+\nu([-1,s])$ subject to the same sign constraints and $\nu$ supported on $[-1,s]$. This is the hard spherical Delsarte value. To see the equality with its usual polynomial form, first impose the first $k$ moment constraints. Cone duality for this finite set of constraints gives the minimization of $f(1)$ over $f=1+\sum_{j=1}^k b_j p_j$ with $b_j\ge0$ and $f\le0$ on $[-1,s]$. Indeed the positive-measure cone has a strictly feasible point $\nu=0$ for the moment inequalities. Once $k$ includes the degree of one feasible polynomial the mass is bounded, and optimization over bounded positive measures on the interval attains the maximum by weak compactness. A feasible polynomial exists by the classical spherical LP bound for $s<1$. Taking weak limit points of maximizing measures as $k$ grows recovers every moment inequality and the limit of the masses. Taking the infimum over degrees on the polynomial side gives the same value. Allowing summable coefficient sequences gives the same infimum by weak duality, since $|p_j|\le1$ permits termwise integration against any feasible measure.

For an energy spectrum let $L_s=\nu((s,1])$. Removing that mass and dividing the rest by $1+L_s$ leaves a hard spectrum of total mass $M/(1+L_s)$, because $p_j(t)\le1$ implies
$$
1+L_s+\int_{[-1,s]}p_j(t)\,d\nu(t)
   \ge 1+\int_{[-1,1]}p_j(t)\,d\nu(t)\ge0.
$$
Thus any such relaxed energy is at least $e^{-na(1-s)}[M/D(n,s)-1]$ when that bracket is positive. Conversely if $M\le D(n,s)$, scale down the off-diagonal measure of a hard optimum to total mass $M-1$. The sign constraints are preserved and its energy is at most $(M-1)e^{-na(1-s)}$.

For acute angle $\theta=\arccos s$, write $U(s)$ for the Kabatiansky–Levenshtein upper exponent and $J(s)=-\tfrac12\ln(1-s^2)$ for the Shannon cap exponent. Samorodnitsky's Corollary 1.3 bounds the hard LP exponent below by $(U+J)/2$. The KL formula is $U=(1+v)\ln(1+v)-v\ln v$ for $v=(1/\sqrt{1-s^2}-1)/2$. Hence $U(s)\sim (s^2/2)\ln(1/s)$ near zero, while $J(s)=O(s^2)$. For $s=b u_R$ with fixed $0<b<2$, $U(s)<R$ for small $R$. The lower bound on relaxed energy then gives $G_{\rm LP}^+\le a(1-s)+U(s)-R\le a(1-s)$. For fixed $b>2\sqrt2$, $(U(s)+J(s))/2>R$ for small $R$, so the hard construction gives $G_{\rm LP}^-\ge a(1-s)-R$. Since $R=o(u_R)$, sending $b$ to the two thresholds proves (2). The expurgated loss from $a$ is $a\sqrt{1-e^{-2R}}\sim a\sqrt{2R}$, giving the asserted strict gap.

### 3. The coefficient from the exact hard LP rate

Salmon's Theorem 1.1 gives $\lim_{n\to\infty}n^{-1}\ln D(n,s)=F_{\mathrm S}(s)$ for every fixed $0<s<1$. In his notation, $s=(K-E)/(\kappa K)$, where $K=K(\kappa)$ and $E=E(\kappa)$ are complete elliptic integrals. With $\ell=\ln(4/\kappa)$, their ordinary and complementary expansions [6] give
$$
s=\kappa/2+O(\kappa^3),\qquad
F_{\mathrm S}(s(\kappa))=\frac{\kappa^2}{8}\ell+\frac{\kappa^2}{16}
                       +O(\kappa^4\ell).
$$
In the rate formula the constant terms cancel between $\tfrac12+\tfrac12\ln(K/\pi)+\tfrac14\ln\kappa$ and $K[(1+\kappa^2)K'-2E']/(2\pi)$. The latter product is $(\ell-2)/4+\kappa^2(2\ell-1)/16+O(\kappa^4\ell)$, where prime denotes complementary modulus. The convergent expansions have termwise derivatives for $0<\kappa<1$ and imply $F_{\mathrm S}$ is strictly increasing near $s=0$. Thus it has the local inverse $s_D(R)$ with $s_D(R)\sim 2u_R$, since $F_{\mathrm S}(s)\sim (s^2/4)\ln(1/s^2)$. Taking hard thresholds $s$ below and above $s_D(R)$ in the two spectral comparisons, then sending $s$ to $s_D(R)$, gives Claim 3.

## Verification

The proof is analytical. I checked the factor-two convention for ordered pairs, tie handling for repeated words, the dimension shift at exact message count, the relaxation direction, and the use of opposite strict rate inequalities on the two sides of the hard threshold. Claim 2 uses only the classical hard LP bounds. Claim 3 uses Salmon's unrefereed exact-rate formula. All three claims concern a mathematical reduction and its relaxation. The original Lean statement remains open.

I searched “Gaussian union bound exact exponent sufficiently low rates,” “spherical code soft packing energy optimal reliability,” and “spherical Delsarte rate Shannon expurgated obstruction.” Burnashev and Barg–McGregor [1, 2] already use additive pair-error estimates in parameter regions determined by distance distributions. The contribution in (1) is a direct optimized energy comparison using only the reliability value and a minimum-distance condition after expurgation, with both blocklength conventions. Zlatanov [3] compares optimized Gaussian soft energy to the exact error prefactor at fixed dimension and message count as SNR tends to infinity. The present limit has fixed SNR and exponentially growing message count. Samorodnitsky and Salmon [4, 5] treat hard spherical spectra. The deletion of high-inner-product mass above transfers their bounds to this soft optimization. The related [binary LP attempt](../bsc-reliability-function/2026-12-02-codex-solve-wave3.md) uses an analogous hard/soft comparison for the Hamming scheme.

## Dead ends

- **Exactness by spherical pair moments.** At each fixed positive power and sufficiently small positive rate, the operational exponent equals the optimal Gaussian energy exponent, while the unrestricted pair-moment relaxation admits synthetic spectra with strictly lower energy than the expurgated target. A converse via that relaxation needs extra restrictions on realizable spectra.
- **Turning a synthetic spectrum into an achievability proof.** The LP constraints certify nonnegative harmonic moments. They do not supply a configuration of $M_n$ spherical points with those pair frequencies. The strict LP gap therefore leaves the original expurgated conjecture open.

## References

- [1] M. V. Burnashev, “Code spectrum and reliability function: Gaussian channel,” *Probl. Inf. Transm.*, 43(2), 69–88, 2007. [Author version](https://arxiv.org/abs/0706.0682).
- [2] A. Barg and A. McGregor, “Distance distribution of binary codes and the error probability of decoding,” *IEEE Trans. Inf. Theory*, 51(12), 4237–4246, 2005, Section V. [Published author copy](https://people.cs.umass.edu/~mcgregor/papers/05-ieeetrans.pdf).
- [3] N. Zlatanov, “Beyond minimum distance: The optimal leading coefficient in the high-SNR error-probability expansion for AWGN spherical codes,” arXiv:2608.25805, 2026. [Preprint](https://arxiv.org/abs/2608.25805).
- [4] A. Samorodnitsky, “On linear programming bounds for spherical codes and designs,” *Discrete Comput. Geom.*, 31, 385–394, 2004, Corollary 1.3. [Published version](https://doi.org/10.1007/s00454-003-2858-0) · [Author version](https://arxiv.org/abs/math/0203059).
- [5] A. Salmon, “The rate of the Delsarte bound for binary codes and spheres,” arXiv:2610.21263v1, 2026, Theorem 1.1. [Preprint](https://arxiv.org/html/2610.21263v1).
- [6] NIST *Digital Library of Mathematical Functions*, §§19.5 and 19.12. [Maclaurin expansions](https://dlmf.nist.gov/19.5) · [Complementary-modulus expansions](https://dlmf.nist.gov/19.12).
- Prior attempts: [spherical distance reduction](2026-12-02-codex-scheduled.md) and [joint low-power and low-rate limit](2026-12-02-codex-open-entropy.md).
