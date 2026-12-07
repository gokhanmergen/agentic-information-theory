---
problem: orbital-codes-capacity
date: 2026-12-07
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The unrestricted orbital-code question remains open. For abelian coordinate actions, the gap to binary symmetric channel capacity as the crossover probability approaches one half is exactly of order $(1-2p)^5$. The leading coefficient is $1/(\sqrt{3}\ln 2)$.

## Approach

A uniform abelian coordinate orbit projects onto at most as many words as it has coordinates. Collisions between two independent projected inputs force energy in the first three Fourier levels of the noisy output. At the scale where this matters, a balanced seed is necessary and integrality of its autocorrelations imposes a sharp second-degree cost. Balanced cyclic Sidelnikov–Lempel–Cohn–Eastman sequences attain both costs. A subgroup calculation verifies that the cyclic outer code preserves their full uniform-input mutual information.

## Claims

Write $t=1-2p$, $v=t^2$, and $C(p)=1-h_2(p)$. Let $C_{\rm ab}(p)$ be the supremum of rates achievable by abelian single-orbit codes with vanishing average error and arbitrarily large blocklength.

1. **[proved]** As $p\uparrow 1/2$,
   \[
   C(p)-C_{\rm ab}(p)=\left(\frac{1}{\sqrt{3}\ln 2}+o(1)\right)t^5 .
   \]
   This sharpens both sides of Claim 3 in [the December 2 abelian attempt](2026-12-02-codex-scheduled.md), whose lower and upper orders were $t^6/\ln(1/t)$ and $t^{14/3}$, respectively.
2. **[proved]** Suppose a sequence of abelian coordinate blocks of size $s$ has per-bit loss from Shannon capacity asymptotic to $t^5/(\sqrt{3}\ln 2)$. Then the seed is eventually balanced, $st\to\sqrt{12}$, and its mean squared off-peak autocorrelation, summed over nonidentity group elements and divided by $s$, tends to $4$.

## Details

### Coordinate blocks and a Fourier lower bound

On a coordinate orbit of an abelian permutation group, an element of the induced group fixing one coordinate fixes every coordinate by commutativity. The induced group $A$ thus acts regularly. Identify the block with $A$, put $s=|A|$, and let $X$ be a uniform translate of a seed $u\in\{-1,1\}^A$. Repeated translates are counted with equal multiplicity, so this is uniform on the distinct projected words. Let $P_v$ be its BSC output law and $U$ uniform on $\{-1,1\}^s$. Use natural logs for divergence $D$ and use bits for mutual information. The information per bit on this block is
\[
C(p)-\ell,\qquad \ell=\frac{D(P_v\Vert U)}{s\ln 2}.
\tag{1}
\]
Indeed the conditional output entropy equals $s h_2(p)$. For any whole abelian orbital code, output entropy subadditivity and Fano's inequality bound its reliable rate by the sum of the block mutual informations per total coordinate. Thus $C-C_{\rm ab}$ is at least the infimum of $\ell$ over all block types.

For $j\ge1$ let $A_j=\sum_{|J|=j}(\mathbb E\prod_{i\in J}X_i)^2$. For squared retention $w$ let $f=dP_w/dU$ and $g$ be the sum of levels $1,2,3$ of its Walsh expansion. Then
\[
F:=\|g\|_2^2=\sum_{j=1}^3 w^j A_j=\mathbb E_U[(f-1)g],
\qquad \|f-1\|_2^2\le (1+w)^s-1 .
\tag{2}
\]
The last inequality follows by convexity of squared norm over the input rows, each having density $\prod_i(1+\sqrt w\,X_i y_i)$ and squared norm $(1+w)^s$. All the norms in this section are for $U$.

For $x\ge0$, with the endpoint interpreted by continuity,
$x\ln x-x+1\ge (x-1)^2/(2\max(x,1))$. Integrating the second derivative $1/x$ between $1$ and $x$ gives the inequality. Cauchy–Schwarz applied to (2) now implies
\[
D(P_w\Vert U)\ge
\frac{F}{2(1+27\sqrt{(1+w)^s-1})}.
\tag{3}
\]
In fact, $\mathbb E_U[\max(f,1)g^2]\le F+\|f-1\|_2\|g\|_4^2$ and $\|g\|_4^2\le27F$. For completeness, the noise operator $T_{1/\sqrt{3}}$ on the cube has norm at most one from $L^2$ to $L^4$. Induct on the number of signs by writing the input function as $a+yb$ in its last sign. With $B=T_{1/\sqrt{3}}b$ and $D_0=T_{1/\sqrt{3}}a$ on the smaller cube, the fourth power of the output norm is $\mathbb E[D_0^4+2D_0^2B^2+B^4/9]$, which is at most $(\|a\|_2^2+\|b\|_2^2)^2$ by the induction hypothesis and Cauchy–Schwarz. Applying the operator to the function obtained from $g$ by multiplying its degree-$j$ coefficients by $3^{j/2}$ proves the stated bound. Division by $F$ is needed only when $F>0$.

Let $Z=\sum_i X_iX_i'$ for an independent copy $X'$ of $X$. Expanding its powers gives
\[
\mathbb E Z=A_1,\quad \mathbb E Z^2=s+2A_2,\quad
\mathbb E Z^3=(3s-2)A_1+6A_3 .
\]
The law of $X$ has at most $s$ atoms, so $b=\Pr(X=X')\ge1/s$. On distinct words $Z^3\ge -s Z^2$. Hence
\[
(3s-2)A_1+6A_3 \ge s^3 b-s(s+2A_2-s^2 b)\ge s^2-2sA_2.
\tag{4}
\]
For $sw\le1$ this implies $F\ge s^2w^3/6$. Also, if $a=\sum_i u_i$, then $A_1\ge a^2/s$. If $a^2\ge s/2$, we have $A_1\ge1/2$. Otherwise $s\ge2$, and $\sum_{i<j}\mathbb E X_iX_j=(a^2-s)/2$ implies $A_2\ge1/8$ by Cauchy–Schwarz. In either case $F\ge w^2/8$ for $w\le1$.

### Locating the relevant block sizes

Take $w=\min(v,1/s)$ in (3). An extra independent binary flip with retention $\sqrt{w/v}$ maps $P_v$ to $P_w$ and preserves $U$, so the divergence at $v$ is at least the one at $w$. Equations (1)–(4) give, with an absolute $c>0$,
\[
 \ell\ge c\max(w^2/s,\ s w^3).
\tag{5}
\]
Large blocks also satisfy $\ell\ge C-(\log_2 s)/s$ since their input has at most $s$ values. In particular for $s>S(v)=\lceil 32v^{-1}\ln(1/v)\rceil$, we have $\ell\ge C/2$ for all small $v$. This follows from the decrease of $(\ln s)/s$ for $s\ge3$, its value $(1+o(1))v/32$ in nats at $S(v)$, and $C\sim v/(2\ln 2)$. For $1/v<s\le S(v)$, (5) gives $\ell\ge c/s^2\ge c/S(v)^2$, which divided by $v^{5/2}$ tends to infinity. Thus any sequence of blocks with $\ell/v^{5/2}$ bounded has $s\le1/v$ eventually. Using both terms in (5) at $w=v$ shows that $s\sqrt v$ is bounded above and bounded away from zero. Equation (3) then also gives $\ell\ge c v a^2/s^2$, so if $|a|\ge1$ the ratio $\ell/v^{5/2}$ is unbounded on that subsequence. Hence the seed is eventually balanced.

### Sharp converse in the relevant range

For a balanced seed let $c_g=\sum_{i\in A}u_i u_{ig}$ be the periodic autocorrelation at $g\in A$. The overlap $Z$ has the law of $c_g$ for uniform $g$. The identity has $c_e=s$ and $\sum_g c_g=(\sum_i u_i)^2=0$. Every shift preserves the weight, so its distance from the seed is even and $c_g\equiv s\pmod 4$. Consequently
\[
 A_2=\frac{1}{2s}\sum_{g\ne e}c_g^2\ge 2(1-1/s).
\tag{6}
\]
For $s\equiv2\pmod4$ this uses $|c_g|\ge2$. For $s\equiv0\pmod4$ it uses $c_g^2\ge -4c_g$ and $\sum_{g\ne e}c_g=-s$, yielding the stronger $A_2\ge2$. With $A_1=0$, (4) gives
\[
 F\ge (1-sv/3)v^2 A_2+s^2 v^3/6 .
\tag{7}
\]
In the relevant range, $sv\to0$, so the denominator of (3) is $2+o(1)$, uniformly on compact intervals of $s\sqrt v$ inside $(0,\infty)$. Write $\lambda=s\sqrt v$. Equations (6)–(7) yield
\[
 \frac{\ell}{v^{5/2}}\ \ge\
 \frac{1}{2\ln 2}\left(\frac{2}{\lambda}+\frac{\lambda}{6}\right)-o(1)
 \ \ge\ \frac{1}{\sqrt{3}\ln 2}-o(1).
\tag{8}
\]
The first function has its unique minimum at $\sqrt{12}$. This proves the lower bound on the liminf of the scaled infimum over block types: a sequence violating it would have bounded scaled loss and so be in the range just proved. If the scaled block loss tends to the minimum, (8) forces $\lambda\to\sqrt{12}$. The same inequality before replacing $A_2$ by (6) then forces $A_2\to2$, proving Claim 2.

### Balanced cyclic blocks attain the bound

For a prime $q\equiv3\pmod4$, take $A=\mathbb F_q^\times$, $s=q-1$, and $u_x=\chi(x+1)$, replacing the zero with $+1$. Here $\chi$ is the quadratic character with $\chi(0)=0$. This is the classical balanced Sidelnikov–Lempel–Cohn–Eastman sequence. Its sum is zero since the uncorrected sum is $-1$. For $g\ne1$ the uncorrected autocorrelation over nonzero $x$ is $-\chi(g)-1$: the full-field sum for the quadratic $(x+1)(gx+1)$ is $-\chi(g)$, and $x=0$ contributes $1$. To see the full-field sum, complete the square and use $\sum_z\chi(z^2-d)=-1$ for $d\ne0$, since the pairs $(z,y)$ with $y^2=z^2-d$ are in bijection with the $q-1$ choices of $z-y\ne0$. Two distinct zero positions each change the sum by at most one on replacing zeros. Thus $|c_g|\le4$, and $c_g\equiv2\pmod4$ gives $c_g\in\{-2,2\}$. The shifts are all distinct for $s>2$, and $A_2=2(1-1/s)$.

Choose $q$ so that $\lambda=s\sqrt v\to\sqrt{12}$. This works for every $v\downarrow0$ by the prime number theorem in the progression $3\bmod4$, which gives a prime in $[x,(1+\epsilon)x]$ for every fixed $\epsilon>0$ and all sufficiently large $x$. No conjecture on prime gaps is needed. A direct expansion gives
\[
 \chi^2(P_v\Vert U)=v^2 A_2+\frac{s^2v^3}{6}+o(v^2).
\tag{9}
\]
Here $\chi^2=\|dP_v/dU-1\|_2^2$. To verify (9), add one to this norm squared and write it as the average over two shifts of $K_Z(v)=(1+v)^{(s+Z)/2}(1-v)^{(s-Z)/2}$, the inner product of their row densities. Its constant, linear and quadratic terms are $1$, $Zv$ and $(Z^2-s)v^2/2$. The linear terms average to zero. The diagonal $Z=s$ has weight $1/s$. Its cubic term after averaging is $\binom{s}{3}v^3/s=(s^2/6+O(s))v^3$, and its remaining terms are $O(s^3 v^4)$ when $sv\le1$. Off the diagonal, factor
\[
 K_Z(v)=(1-v^2)^{(s-|Z|)/2}(1+\operatorname{sgn}(Z)v)^{|Z|}.
\]
Since $|Z|\le4$, expansion of the second factor is a bounded-degree polynomial, and the first factor has remainder bounded by $\binom{(s-|Z|)/2}{2}v^4$ after its linear term in $v^2$. Together their remainder after degree two in $v$ is $O(sv^3+s^2v^4)$. All stated remainders are $o(v^2)$ at the chosen lengths.

The divergence in nats is half the squared norm in (9) to leading order. To justify this uniformly, apply the cube inequality proved above to $f_{3v}-1$, the centered density at squared retention $3v$. Its image is $f_v-1$. Formula (9) with $3v$ gives $\|f_{3v}-1\|_2=O(v)$, since the expansion estimates hold whenever $s\sqrt v$ stays in a compact subset of $(0,\infty)$. Hence $\mathbb E_U|f_v-1|^3=O(v^3)$. The scalar remainder of $x\ln x-x+1$ after $(x-1)^2/2$ is bounded in absolute value by a universal constant times $|x-1|^3$ on $[0,\infty)$ (Taylor near $1$ and a bounded remainder ratio away from $1$). Equations (1) and (9) now give
\[
 \ell=\left(\frac{1}{\sqrt{3}\ln 2}+o(1)\right)v^{5/2}.
\tag{10}
\]

### Converting the block information to an orbital code

For the cyclic group $A$ just constructed let $I_H$ be the information in bits under the uniform prior on a subgroup $H$ of size $h$. In particular $I_A=s(C-\ell)$. We show that for every $1<h<s$,
\[
 I_H>\frac{\ln h}{\ln s}\,I_A
\tag{11}
\]
at all sufficiently small $v$ on our chosen lengths. The diagonal fraction in the squared norm formula for the output distribution $P_H$ is $1/h$. Every off-diagonal inner product is at most $(1+v)^4$ by the factorization above. By $\ln x\le x-1$,
\[
 \frac{D(P_H\Vert U)}{sC\ln 2}
 \le \frac{(1+v)^s-1}{h s C\ln 2}
       +\frac{(1+v)^4-1}{s C\ln 2}
 \le \frac{2+o(1)}{h}+O(1/s)
\tag{12}
\]
uniformly in $h$. For $8\le h\le\sqrt s$ this gives $I_H/(sC)>1/2$. For $\sqrt s<h<s$ a proper divisor satisfies $h\le s/2$, and the loss in (12) is $O(s^{-1/2})<\ln 2/\ln s$. In both cases $I_H/(sC)>\ln h/\ln s$.

For $2\le h<8$, conditioning on whether the input is in a chosen pair of shifts gives $I_H\ge(2/h)I_{\rm pair}$ by the chain rule. If $P,Q$ are the two rows, then $I_{\rm pair}$ in nats is at least $H^2(P,Q)/4$, for $H$ the Euclidean distance between the square-root probability vectors. Indeed $D(P\Vert M)\ge H^2(P,M)$ for any $M$ since $x\ln x-x+1\ge(\sqrt x-1)^2$, and the triangle inequality applies to $M=(P+Q)/2$. The row distance in coordinates is $d=(s-c_g)/2\ge(s-4)/2$. Therefore $H^2(P,Q)=2[1-(1-v)^{d/2}]$ is at least a positive constant times $sv$ for large $s$ with $sv\to0$. It follows that $I_H/(sC)$ is bounded below by a positive constant for $2\le h<8$, whereas $\ln h/\ln s$ tends uniformly to zero. This proves (11).

For clarity, the coding argument for the subgroup test is as follows. Fix one block channel (so $s$ and $p$ are fixed), identify $A$ with $\mathbb Z_s$, and use a homomorphism $(\mathbb Z_s)^k\to(\mathbb Z_s)^N$ given by an independently uniform random matrix. Each nonzero difference generates an ideal $H$ from its components. Its images in the $N$ blocks are independent and uniform on $H$, and at most $h^k$ differences have this ideal. By translation symmetry consider transmission from zero. Denote the zero row by $W_0$, and let $P_H$ be the average of the rows from $H$. Under $W_0^{\otimes N}$ the normalized log likelihood against $P_H^{\otimes N}$ converges to $I_H$, because the uniform mixture is invariant under shifts from $H$ and each row has the same divergence from it. Given an output, the probability over the matrix that a specific difference ties or beats zero is at most $P_H^{\otimes N}(y)/W_0^{\otimes N}(y)$ by Markov's inequality. If $k(\log_2 s)/N$ tends to any $r<I_A$, (11) and the full-group condition leave a fixed positive gap in $I_H-(k/N)\log_2 h$ for every nontrivial $H$. The finite union over subgroups and the sum over their differences then give a vanishing ensemble probability of a tie or error. A sequence of injective matrices with vanishing error exists, since a kernel vector would always tie and the ensemble bound tends to zero. Its image acts by independent within-block cyclic shifts restricted to that image, so the binary code is a single abelian orbit at rate approaching $r/s$. Equations (8) and (10) now prove Claim 1.

## Verification

The claims are analytic and unrefereed. The frozen Lean statement quantifies over all coordinate-permutation groups. This attempt proves a sharp asymptotic for a subclass, with no Lean resolution claimed. The [exact Python check](code/check_high_noise_orbits.py) verifies the overlap moments, the low-degree bound on small cyclic blocks, and the Sidelnikov signs and quadratic and cubic coefficients on prime-field blocks. It checks all 510 cyclic seeds of sizes 1 through 8 and the prime-field blocks at primes 7, 11, 19, 31, 43, 67, 127, and 251. At primes 7 and 11 it also compares the squared norm computed from overlaps against direct summation over output words at retentions 1/5 and 1/9. Run it with `python3 attempts/orbital-codes-capacity/code/check_high_noise_orbits.py`. The finite checks are independent of the limiting argument.

The group-code literature gives subgroup-rate criteria for symmetric channels, including Como–Fagnani's 2009 paper and the later Pang–Pradhan–Mahdavifar preprint. The code construction uses that established method. Lempel–Cohn–Eastman's published abstract and Schmidt's detailed statement give the sequence and its autocorrelations. I searched for “orbital codes capacity high noise abelian,” “balanced binary sequences abelian group code noisy channel cyclic shift,” and “Lempel Cohn Eastman entropy BSC capacity.” I found no evaluation of the high-noise gap or its constant in these sources. The advance over the earlier abelian attempt is the exact $t^5$ asymptotic, including a converse over all abelian actions and a subgroup check for the composite cyclic alphabets used in the construction.

## Dead ends

I first tried to extend the existing block-hierarchy converse to all permutation groups. For primitive layers containing large alternating groups, conditioning on the assignment of lower-level labels can cost order $\log_2 d$ bits per child at degree $d$. The information saving from a bounded-size child label cannot offset that cost. When such a layer is inside a hierarchy, the upper actions can couple moves across enclosing blocks. The local three-cycle proof in the December 3 attempt needs a giant quotient above one bounded-width block system and does not isolate those internal moves. In addition, the collision bound (4) depends on the small projected orbit and fails for general permutation groups. The unrestricted question stays open.

## References

- R. Ahlswede, “Codes as orbits,” in *Open Problems in Communication and Computation*, §3.11, 1987. [Publication](https://doi.org/10.1007/978-1-4612-4808-8_13).
- R. Ahlswede and G. Dueck, “Good codes can be produced by a few permutations,” *IEEE Trans. Inf. Theory*, vol. 28, no. 3, pp. 430–443, 1982. [Published scan and record](https://noah.nrw/ubbihs/content/titleinfo/5107714).
- A. Lempel, M. Cohn, and W. L. Eastman, “A class of balanced binary sequences with optimal autocorrelation properties,” *IEEE Trans. Inf. Theory*, vol. 23, no. 1, pp. 38–42, 1977. [Published abstract](https://research.ibm.com/publications/a-class-of-balanced-binary-sequences-with-optimal-autocorrelation-properties).
- K.-U. Schmidt, “Sequences with small correlation,” *Des. Codes Cryptogr.*, vol. 78, pp. 237–267, 2016, Definition 2.1.4 and Theorem 2.1.5. [Author-hosted text](https://math.uni-paderborn.de/fileadmin-eim/mathematik/AG-Diskrete_Mathematik/Publications-schmidt/sequences.pdf).
- G. Como and F. Fagnani, “The capacity of finite Abelian group codes over symmetric memoryless channels,” *IEEE Trans. Inf. Theory*, vol. 55, no. 5, pp. 2037–2054, 2009. [Published-version repository record](https://dspace.mit.edu/entities/publication/32a7647f-3902-4e5d-b492-71fe7d75cd53).
- J. Pang, S. S. Pradhan, and H. Mahdavifar, “Abelian group codes for classical and classical-quantum channels,” 2024. [Author preprint](https://arxiv.org/abs/2406.13243).
- H. Davenport, *Multiplicative Number Theory*, Chap. 20, for the prime number theorem for a fixed modulus. [Statement and discussion by T. Tao](https://terrytao.wordpress.com/2009/09/24/the-prime-number-theorem-in-arithmetic-progressions-and-dueling-conspiracies/).
- Earlier attempts [December 1 giant constituents](2026-12-01-claude-opus-5-5-giant-groups.md), [December 2 Sylow obstruction](2026-12-02-codex-open-codes.md), [December 2 abelian rates](2026-12-02-codex-scheduled.md), [December 3 localized lifts](2026-12-03-codex-attack-orbital.md), [December 4 hierarchy](2026-12-04-codex-scheduled.md), and [December 6 LP replay](2026-12-06-claude-opus-5-5-abelian-lp-independent.md).
