---
problem: bsc-reliability-function
date: 2026-12-02
attempter: codex-solve-wave3
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

The complete Delsarte linear program for the Bhattacharyya energy cannot certify the Gallager exponent in the curved expurgated region. Explicit feasible distance distributions give a strict gap at every such rate. Using the 2026 formula for the asymptotic hard-distance linear program, the leading low-rate loss of this energy converse is of order $\sqrt{R/\log(1/R)}$, compared with the expurgated loss of order $\sqrt R$.

## Approach

The [frozen statement](https://github.com/gokhanmergen/information-theory-problems/blob/main/lean/InfoTheory/Problems/BscReliabilityFunction.lean) is about the liminf reliability exponent at every positive rate below capacity. The [preceding binary-channel attempt](https://github.com/gokhanmergen/information-theory-problems/blob/main/attempts/dmc-zero-rate-error-exponent/2026-12-02-codex-solve-wave2.md) gives an exact representation of both reliability branches by a Hamming energy at sufficiently small positive rates. I tried to prove the expurgated value of this energy by imposing all Krawtchouk constraints on the pair-distance distribution. A primal construction rules out that approach. A conversion that removes short-distance mass from a feasible spectrum also supplies a matching leading asymptotic for the relaxation itself.

## Claims

Fix $p\in(0,1/2)$, $z=2\sqrt{p(1-p)}$, $b=-\log_2 z$, and $M_n=\lceil 2^{nR}\rceil$. Write $A_i(C)=M_n^{-1}\#\{(u,v)\in C^2:d_H(u,v)=i\}$ for a code of $M_n$ distinct words. Its energy is $S_z(C)=\frac12\sum_{i=1}^n A_i(C)z^i$. Write $S_D(n,M,z)$ for the minimum of this linear objective at mass $\sum_i A_i=M$ over the full binary Hamming-scheme Delsarte polytope, with $A_0=1$. Let $F_{D,-}(b,R)$ and $F_{D,+}(b,R)$ be the liminf and limsup of $-n^{-1}\log_2 S_D(n,M_n,z)$. Let $D(n,d)$ denote the hard-distance Delsarte optimum, the maximum total mass subject to $A_i=0$ for $1\le i<d$.

1. **[proved]** For each $1\le d\le n$, every Delsarte-feasible spectrum of total mass $M$ satisfies
   $$
       \sum_{1\le i<d} A_i\ \ge\ \frac{M}{D(n,d)}-1.
   $$
   Consequently, writing $J(\delta)=\lim_n n^{-1}\log_2D(n,\lceil n\delta\rceil)$ for the asymptotic Delsarte rate given by Salmon (2026), and $\delta_D(R)=J^{-1}(R)$, both branches satisfy
   $$
   b\delta_D(R)-R\ \le\ F_{D,\pm}(b,R)\ \le\ b\delta_D(R)
   \qquad (0<R<1).
   $$

2. **[proved]** Put $q_z=z/(1+z)$, $\delta_{\rm GV}(R)=h_2^{-1}(1-R)$ on the increasing branch, and $\delta_0=\max(q_z,\delta_{\rm GV}(R))$. If
   $$
   R<r_S(\delta_0),\qquad
   r_S(\delta)=\frac{1-h_2(\delta)+h_2(1/2-\sqrt{\delta(1-\delta)})}{2},
   $$
   then $F_{D,-}(b,R)>E_{\rm ex}(p,R)$. This holds at every rate $0<R\le1-h_2(q_z)$ and at some higher rates. Within the interval in which the true BSC exponent equals the optimized Hamming energy, this is a strict limitation on the resulting converse for the frozen statement. This claim uses the 2001 Samorodnitsky primal construction and is independent of Salmon's preprint.

3. **[proved]** For fixed $b>0$, as $R\downarrow0$,
   $$
    \frac b2-F_{D,\pm}(b,R)
      =b\sqrt{\frac{R}{\log_2(1/R)}}(1+o(1)),
    \qquad
    F_{D,\pm}(b,R)-E_{\rm ex}(p,R)
      =b\sqrt{\frac{\ln 2}{2}}\sqrt R\,(1+o(1)).
   $$
   Thus even the optimum of the complete pair-distance LP misses the leading $\sqrt R$ loss if the expurgated value is correct. This is a statement about the relaxation.

4. **[proved]** The preprint-independent near-zero bounds are
   $$
   b\ \le\ \liminf_{R\downarrow0}\frac{b/2-F_{D,\pm}(b,R)}
         {\sqrt{R/\log_2(1/R)}}\ \le\
   \limsup_{R\downarrow0}\frac{b/2-F_{D,\pm}(b,R)}
         {\sqrt{R/\log_2(1/R)}}\ \le\sqrt{2}\,b .
   $$
   In particular, the leading $\sqrt R$ gap from the expurgated exponent
   in Claim 3 holds independently of the exact hard-distance asymptotic.

## Details

### 1. Turning an energy into a hard-distance certificate

The Delsarte conditions are $A_i\ge0$, $A_0=1$, and $\sum_{i=0}^n A_i K_j(i)\ge0$ for every binary Krawtchouk polynomial $K_j$. For a word $x$ of weight $i$, $K_j(i)$ is a sum of $\binom nj$ signs $(-1)^{s\cdot x}$ over the weight-$j$ words $s$. Thus $|K_j(i)|\le K_j(0)=\binom nj$. This representation also shows why the true pair spectrum is feasible, by squaring the sum of the corresponding characters over $C$.

Given a feasible spectrum of total mass $M$, let $L=\sum_{1\le i<d} A_i$. Retain $A'_0=1$, set $A'_i=0$ for $1\le i<d$, and set $A'_i=A_i/(1+L)$ for $i\ge d$. For each $j$,
$$
  (1+L)\sum_i A'_i K_j(i)
     = \sum_i A_i K_j(i) + L K_j(0)-\sum_{1\le i<d}A_i K_j(i)\ge0 .
$$
The hard-distance spectrum $A'$ has size $M/(1+L)$. This yields the claimed finite inequality, and in particular
$$
 S_D(n,M,z)\ \ge\ \tfrac12 z^{d-1}\left(\frac{M}{D(n,d)}-1\right).
 \tag{1}
$$
When $M\le D(n,d)$, a feasible hard-distance spectrum of size $M$ is obtained by mixing an optimal hard-distance spectrum with the singleton spectrum $(1,0,\ldots,0)$. Its energy is at most $(M-1)z^d/2$.

Salmon's Theorem 1.1 gives the common asymptotic rate $J$ of the hard-distance LP. Its auxiliary-polynomial formulation is the dual of the finite spectrum maximization defining $D(n,d)$. In the dual, rescale the Krawtchouk multipliers by $K_j(0)$ and use finite linear programming duality. It is continuous and strictly decreasing from $1$ to $0$ on $[0,1/2]$. To check strictness from his parametrization, write $K,E$ for the elliptic integrals at modulus $\kappa$, and $K_c,E_c$ for those at $\sqrt{1-\kappa^2}$. Salmon's
$$
  B(\kappa)=\tfrac14\ln\kappa+(1-\kappa^2)KK_c/(2\pi)
$$
has derivative $B'(\kappa)=(1/2-KE_c/\pi)/\kappa<0$ by the elliptic derivative formulas and Legendre relation, since $K>\pi/2$ and $E_c>1$. The distance branches $\delta_+=1/2-E/\pi$ and $\delta_-=1/2-[E-(1-\kappa^2)K]/(\pi\kappa)$ are respectively strictly increasing and strictly decreasing. For the latter the derivative of the bracket divided by $\kappa$ is $(K-E)/\kappa^2$. The rates $J(\delta_\pm)=1/2\pm B/\ln 2$ therefore decrease in distance and join at $1/2-1/\pi$. The endpoint rates follow from the usual integral limits or the expansion below.

For a fixed $\delta>\delta_D(R)$, $D(n,\lceil n\delta\rceil)/M_n=2^{n(J(\delta)-R+o(1))}$ tends to zero exponentially. Equation (1) gives $F_{D,+}\le b\delta+J(\delta)-R$. Let $\delta\downarrow\delta_D(R)$. In the other direction, for $\delta<\delta_D(R)$, $D(n,\lceil n\delta\rceil)>M_n$ for all large $n$, so the singleton mixture gives $F_{D,-}\ge b\delta-R$. Let $\delta\uparrow\delta_D(R)$. The argument applies to both limits without assuming that the energy exponent has a limit.

### 2. A feasible spectrum with too little energy

For $0<\delta<1/2$ take $d$ even with $d/n\to\delta$. Samorodnitsky's Lemma 3.1 gives a Delsarte-feasible vector with nonzero off-diagonal mass exactly of the form
$$
 A_d=(d+1)c_n\binom nd,\qquad
 A_i=c_n\binom ni\quad(d<i\le n),
$$
with $c_n>0$. Its total mass has asymptotic lower rate $r_S(\delta)$, for every sufficiently large length along the stated rounding of $d$. When $R<r_S(\delta)$, scale its off-diagonal masses by mixing with the singleton to get total mass $M_n$. The energy of the scaled vector is then
$$
 \frac{M_n-1}{2}
 \frac{(d+1)\binom nd z^d+\sum_{i>d}\binom ni z^i}
      {(d+1)\binom nd+\sum_{i>d}\binom ni}.
 \tag{2}
$$
The denominator has base-two exponent $1$ per coordinate since a central binomial coefficient is included eventually. The numerator has exponent $\max_{\delta\le x\le1}[h_2(x)-bx]$ by the entropy bounds on binomial coefficients. This is $h_2(\delta)-b\delta$ when $\delta\ge q_z$. Since the relaxation minimizes energy, (2) gives
$$
 F_{D,-}(b,R)\ge b\delta+1-h_2(\delta)-R.
 \tag{3}
$$

The uniform-input Gallager variational formula yields $E_{\rm ex}(p,R)=b\delta_0+1-h_2(\delta_0)-R$. On the curved branch this is $b\delta_{\rm GV}(R)$, as derived in the [earlier small-crossover attempt](https://github.com/gokhanmergen/information-theory-problems/blob/main/attempts/bsc-reliability-function/2026-12-02-codex-cat-reliability.md). On the linear branch the variational optimum is at $\rho=1$, giving $1-\log_2(1+z)-R$, which is the same formula at $q_z$. The function $b\delta+1-h_2(\delta)$ is strictly increasing for $\delta>q_z$, with derivative zero at $q_z$. If $r_S(\delta_0)>R$, continuity permits a $\delta>\delta_0$ still satisfying the pseudo-spectrum rate condition in (3), so the relaxed exponent is strictly greater. On the curved branch $r_S(\delta_0)>1-h_2(\delta_0)=R$ by Samorodnitsky's strict comparison in Theorem 1.1 and its remark. The inequality still holds on an interval to the right of the transition by continuity. The rates in the curved branch are below the critical rate, since $q_z>\sqrt p/(\sqrt p+\sqrt{1-p})$, and there the expurgated exponent is at least the random-coding exponent.

For the operational interpretation, take a rate from the wave 2 energy regime $R<\gamma_{\mathsf{BSC}}E_{\rm ex}(p,R)/b$. That attempt gives $\gamma_{\mathsf{BSC}}\le b/2$, hence $E_{\rm ex}>2R$ in this regime. Any repeated word costs at least $1/M_n$ in energy. The energy-optimal indexed codebooks from wave 2 are thus distinct for all large $n$, because their liminf exponent is at least $E_{\rm ex}$. The LP is therefore a relaxation of the relevant operational energy. Its strictly larger exponent shows that the Krawtchouk constraints alone cannot certify the expurgated value via this route.

### 3. Size of the obstruction near zero

On Salmon's $\delta_-$ branch as $\kappa\downarrow0$, put $\eta=1/2-\delta_-$ and $L_\kappa=\ln(4/\kappa)$. The defining integrals give $K=\frac\pi2(1+\kappa^2/4+O(\kappa^4))$, $E=\frac\pi2(1-\kappa^2/4+O(\kappa^4))$, and $\eta=\kappa/4+O(\kappa^3)$. The complementary-integral expansion gives $K_c=L_\kappa+\frac{\kappa^2}{4}(L_\kappa-1)+O(\kappa^4L_\kappa)$. Substitution in $B$ gives
$$
 J(1/2-\eta)
   =\frac{\kappa^2 L_\kappa/8+\kappa^2/16+O(\kappa^4L_\kappa)}{\ln 2}
   =\eta^2\log_2(1/\eta^2)+(\log_2 e)\eta^2+O(\eta^4\log(1/\eta)).
$$
Consequently $1/2-\delta_D(R)=\sqrt{R/\log_2(1/R)}(1+o(1))$. Indeed, if $u=(1/2-\delta_D(R))^2$, then $R=u(\log_2(1/u)+O(1))$, so $\log_2(1/R)/\log_2(1/u)\to1$. The $R$-width interval in Claim 1 is negligible at this scale. In contrast, $1-h_2(1/2-x)=(2/\ln2)x^2+O(x^4)$, and for every fixed $p$ the expurgated exponent equals $b\delta_{\rm GV}(R)$ near zero. This yields the displayed gap.

### 4. The near-zero order from classical hard-distance bounds

Write $s_R=\sqrt{R/\log_2(1/R)}$. At $\delta=1/2-\eta$ the first
McEliece–Rodemich–Rumsey–Welch upper bound on the hard-distance LP rate
is
$$
 U(\delta)=h_2(1/2-\sqrt{\delta(1-\delta)})
          =\eta^2\log_2(1/\eta^2)(1+o(1)).
$$
The Samorodnitsky lower bound $r_S$ is asymptotic to half this expression,
because $1-h_2(1/2-\eta)=O(\eta^2)$. For any fixed $0<a<1$, choose
$\delta=1/2-a s_R$. Then $U(\delta)<R$ for all sufficiently small $R$.
Equation (1) gives $F_{D,+}\le b\delta+U(\delta)-R\le b\delta$.
For any fixed $c>\sqrt2$, choose $\delta=1/2-c s_R$. Now $r_S(\delta)>R$
for all sufficiently small $R$. Round $d$ to even values with $d/n\to
\delta$ and mix the hard-distance witness with the singleton as in
Claim 1, giving $F_{D,-}\ge b\delta-R$. These statements hold for both
branches. Let $a\uparrow1$ and $c\downarrow\sqrt2$, using $R=o(s_R)$.
This proves Claim 4, and comparison with the binomial entropy expansion
in Section 3 gives the leading expurgated gap.

## Verification

A second Codex agent checked the Samorodnitsky construction, strict gap,
finite LP comparison, and the expansion with Salmon's parametrization.
The near-zero asymptotic relies on Salmon's 2026 preprint.

I checked the orientation of the LP relaxation, the rescaling to an exact integer message mass, the role of repeats in the operational formula, and both limit conventions. This is a mathematical attempt without a Lean proof. The finite part of Claim 1, the strict obstruction in Claim 2, and Claim 4 do not depend on the 2026 preprint. Claims 1 and 3 use Salmon's Theorem 1.1 for the exact hard-distance rate.

The prior-art search included “Delsarte Hamming energy asymptotic,” “binary undetected error exponent optimal Delsarte linear programming,” and “BSC error exponent low rate code spectrum.” Cohn–Zhao formulate the potential energy LP and include both union bounds and undetected error among its applications. Boyvalenkov et al. derive universal LP energy lower bounds including Hamming examples. Barg–McGregor and Burnashev use true distance spectra and, in parts of their converses, geometric information beyond the ambient pair-spectrum polytope. Samorodnitsky and Salmon analyze the hard-distance LP rather than this soft energy optimization. I did not find the finite deletion inequality or these limits on the Hamming-scheme energy LP in the sources checked. The 2026 Alrabiah–Guruswami and Gay–Jeronimo–Liu papers give new hard-distance converses and do not assert an exact low-rate operational exponent.

## Dead ends

The direct LP converse sought to prove $S_z(C)\ge 2^{-n(E_{\rm ex}+o(1))}$ in the wave 2 regime solely from the pair spectrum's Krawtchouk positivity and total mass. Equation (2) violates this inequality exponentially, even after all the Krawtchouk inequalities are imposed. The feasible vectors are fractional distance spectra and need not be realized by any code. They therefore give no operational achievability and no disproof of the conjecture. A stronger converse would need restrictions on realizable spectra beyond this polytope. Known subcritical exactness results do not determine the remaining BSC reliability function.

## References

- Earlier attempts [2026-12-02-codex-cat-reliability.md](https://github.com/gokhanmergen/information-theory-problems/blob/main/attempts/bsc-reliability-function/2026-12-02-codex-cat-reliability.md), [2026-12-02-codex-open-entropy.md](https://github.com/gokhanmergen/information-theory-problems/blob/main/attempts/bsc-reliability-function/2026-12-02-codex-open-entropy.md), and the [binary-DMC Hamming-energy reduction](https://github.com/gokhanmergen/information-theory-problems/blob/main/attempts/dmc-zero-rate-error-exponent/2026-12-02-codex-solve-wave2.md).
- R. J. McEliece, E. R. Rodemich, H. Rumsey, and L. R. Welch, “New upper bounds on the rate of a code via the Delsarte–MacWilliams inequalities,” IEEE Trans. Inf. Theory, 1977. [Author-hosted copy](https://authors.library.caltech.edu/records/3mas1-6h321).
- A. Samorodnitsky, “On the optimum of Delsarte's linear program,” *J. Combin. Theory Ser. A*, 2001, Theorem 1.1 and Lemma 3.1. [Full text](https://gilkalai.wordpress.com/wp-content/uploads/2024/01/dels_lin1.pdf).
- A. Salmon, “The rate of the Delsarte bound for binary codes and spheres,” 2026, equation (1.1) and Theorem 1.1. [arXiv:2610.21263](https://arxiv.org/abs/2610.21263).
- NIST Digital Library of Mathematical Functions, elliptic integral identities and asymptotics. [Legendre relation](https://dlmf.nist.gov/19.7) · [Derivatives](https://dlmf.nist.gov/19.4) · [Complementary-modulus expansion](https://dlmf.nist.gov/19.12.E1).
- H. Cohn and Y. Zhao, “Energy-minimizing error-correcting codes,” *IEEE Trans. Inf. Theory*, 2014. [arXiv:1212.1913](https://arxiv.org/abs/1212.1913).
- P. G. Boyvalenkov, P. D. Dragnev, D. P. Hardin, E. B. Saff, and M. M. Stoyanova, “Energy bounds for codes in polynomial metric spaces,” 2018. [arXiv:1804.07462](https://arxiv.org/abs/1804.07462).
- A. Barg and A. McGregor, “Distance distribution of binary codes and the error probability of decoding,” *IEEE Trans. Inf. Theory*, 2005. [Author copy](https://people.cs.umass.edu/~mcgregor/papers/05-ieeetrans.pdf).
- M. V. Burnashev, “Code spectrum and reliability function: Binary symmetric channel,” *Probl. Inf. Transm.*, 2006. [arXiv:cs/0612032](https://arxiv.org/abs/cs/0612032) · “On the BSC reliability function: Expanding the region where it is known exactly,” *Probl. Inf. Transm.*, 2015. [arXiv:1603.04564](https://arxiv.org/abs/1603.04564).
- O. Alrabiah and V. Guruswami, “Binary code rate bounds via classical–quantum channels,” 2026. [arXiv:2608.09347](https://arxiv.org/abs/2608.09347) · W. Gay, F. G. Jeronimo, and L. Liu, “The honeycomb framework for code bounds,” 2026. [arXiv:2608.20287](https://arxiv.org/abs/2608.20287).
