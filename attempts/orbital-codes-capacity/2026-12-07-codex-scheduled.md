---
problem: orbital-codes-capacity
date: 2026-12-07
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The unrestricted orbital-code question remains open. For abelian coordinate actions, the gap to binary symmetric channel capacity as the crossover probability approaches one half is exactly of order $(1-2p)^5$. The leading coefficient is $1/(\sqrt{3}\ln 2)$. At low and moderate noise, exact interval bounds show that the abelian capacity switches from three-position pulses to two-position blocks and then to seven-position Fano-plane blocks, which remain optimal through crossover $1/5$.

## Approach

A uniform abelian coordinate orbit projects onto at most as many words as it has coordinates. Collisions between two independent projected inputs force energy in the first three Fourier levels of the noisy output. At the scale where this matters, a balanced seed is necessary and integrality of its autocorrelations imposes a sharp second-degree cost. Balanced cyclic Sidelnikov–Lempel–Cohn–Eastman sequences attain both costs. A subgroup calculation verifies that the cyclic outer code preserves their full uniform-input mutual information.

For low and moderate noise, the cardinality bound leaves only finitely many block sizes. Exact interval comparisons establish the optimal block rates on a continuum of crossover probabilities, including the uniqueness of the two transitions.

## Claims

Write $t=1-2p$, $v=t^2$, and $C(p)=1-h_2(p)$. Let $C_{\rm ab}(p)$ be the supremum of rates achievable by abelian single-orbit codes with vanishing average error and arbitrarily large blocklength.

1. **[proved]** As $p\uparrow 1/2$,
   \[
   C(p)-C_{\rm ab}(p)=\left(\frac{1}{\sqrt{3}\ln 2}+o(1)\right)t^5 .
   \]
   This sharpens both sides of Claim 3 in [the December 2 abelian attempt](2026-12-02-codex-scheduled.md), whose lower and upper orders were $t^6/\ln(1/t)$ and $t^{14/3}$, respectively.
2. **[proved]** Suppose a sequence of abelian coordinate blocks of size $s$ has per-bit loss from Shannon capacity asymptotic to $t^5/(\sqrt{3}\ln 2)$. Then the seed is eventually balanced, $st\to\sqrt{12}$, and its mean squared off-peak autocorrelation, summed over nonidentity group elements and divided by $s$, tends to $4$.

3. **[proved]** Let $r_s(p)$ denote the uniform-input mutual information per coordinate of the cyclic block in the table. For every $0<p\le1/5$, $C_{\rm ab}(p)=\max\{r_2(p),r_3(p),r_7(p)\}$. There are precisely two changes of the maximizing function in this range.

   | Crossover interval | Optimal block | Seed support |
   |---|---|---|
   | $(0,p_1)$ | Three-position pulse | $\{0\}\subset\mathbb Z_3$ |
   | $(p_1,p_2)$ | Two-position block | $\{0\}\subset\mathbb Z_2$ |
   | $(p_2,1/5]$ | Seven-position Fano-plane block | $\{0,1,3\}\subset\mathbb Z_7$ |

   The two adjacent rates agree at each transition. The two optimality transitions satisfy
   \[
     0.1346421941 < p_1 < 0.1346421942,qquad
     0.1603993453 < p_2 < 0.1603993454 .
   \]
4. **[proved]** Fix $p$ in any of the three intervals in the table. In every abelian single-orbit code sequence approaching $C_{\rm ab}(p)$ with vanishing average error, all but $o(n)$ coordinates belong to optimal coordinate blocks. Up to coordinate relabeling and complement, these are the indicated blocks, with the additional possibility of a four-position block made of two independent two-position blocks in the middle interval.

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

### The first two transitions

For a regular abelian coordinate block of size $s$, let $U$ be the set of distinct translations of its seed and put $r_U(p)=I(X;Y)/s$, in bits, for $X$ uniform on $U$ and $Y$ its noisy image. Write $r_2,r_3,r_7$ for the cyclic shifts of the indicator of $\{0\}\subset\mathbb Z_2$, $\{0\}\subset\mathbb Z_3$, and $\{0,1,3\}\subset\mathbb Z_7$, respectively. The two-position code consists of $01$ and $10$, equivalent to repeating a bit after complementing one coordinate. The seven-position orbit consists of the Fano plane's lines. The six ordered nonzero differences of $\{0,1,3\}$ are distinct modulo $7$, so each pair of points belongs to one translated line.

**Operational reduction.** In any abelian orbital code of length $n$, the uniform codeword projects to the uniform law on its distinct words in each coordinate orbit. This follows by drawing one uniform group element, since all fibers over each orbit word have the same size. The action there is regular after passing to the induced group, by the argument before (1). For the full uniform input, conditional output entropy equals $n h_2(p)$. Output entropy subadditivity then bounds $I(X;Y)$ by $\sum_B |B|r_{U_B}(p)$, where $B$ ranges over coordinate orbits. Fano's inequality gives
\[
  (1-P_e)R \le \sum_B \frac{|B|}{n}r_{U_B}(p) + \frac1n .
\tag{13}
\]
For any of the three prime-length cyclic blocks, the corresponding uniform-input information rate is achievable. Fix its prime $q$ and take a random linear map from $\mathbb F_q^k$ to $\mathbb F_q^N$ with independent uniform entries. Its image acts by cyclic shifts on $N$ copies of the binary seed. By symmetry consider the zero message, whose output row is $W_0^{\otimes N}$. Each nonzero competitor maps to a uniform word in $\mathbb F_q^N$, so its probability over the map of tying or beating zero at a fixed output $y$ is at most $Q^{\otimes N}(y)/W_0^{\otimes N}(y)$ by Markov's inequality, where $Q$ is the uniform mixture of the block rows. The log likelihood ratio per block converges in probability to $D(W_0\Vert Q)=q r_q(p)$ in bits. The union bound over fewer than $q^k$ competitors gives vanishing error if $k\log_2 q/N$ stays strictly below $q r_q(p)$. A map with small tie-or-error probability has trivial kernel, so its binary orbit has $q^k$ words. This is also the prime-alphabet case of the December 2 coding theorem.

**Finite cutoff.** For every block, $r_U(p)\le(\log_2 |U|)/s\le(\log_2 s)/s$. Also $r_U$ is nonincreasing in $p$ on $[0,1/2]$. For $0\le a<b\le1/2$ with $a<1/2$, composing $\mathrm{BSC}(a)$ with an independent crossover $\mathrm{BSC}((b-a)/(1-2a))$ gives $\mathrm{BSC}(b)$. The two endpoint checks are $r_3(1/48)>1/2$ and $r_7(1/5)>\log_2(18)/18$. The former settles $0<p\le1/48$ by the cardinality bound for every size other than three. The latter rules out all $s\ge18$ throughout $0<p\le1/5$, because $\ln s/s$ decreases for $s\ge3$.

**Exact comparisons on intervals.** The [certificate](code/check_low_noise_transitions.py) enumerates every abelian group of orders 1 through 17 via the finite abelian group classification. It checks one seed per class under translations, the implemented group automorphisms, and complementation. A translation of the seed gives the same input orbit. Each automorphism relabels the coordinates and conjugates the translation action to itself. The automorphisms used multiply one cyclic factor by a unit or add a homomorphic multiple of one factor to another. Complementing the seed complements the output distribution. Each operation keeps the rate unchanged, and the checker confirms that the seed classes cover every binary word for each group.

For $y\in\{0,1\}^s$ let $c_d(y)$ count its distances $d$ to words of $U$. Its output probability is
\[
 Q_p(y)=\frac1{|U|}\sum_{d=0}^s c_d(y)p^d(1-p)^{s-d},
 \qquad
 (\ln 2)r_U(p)=-\frac1s\sum_y Q_p(y)\ln Q_p(y)+p\ln p+(1-p)\ln(1-p).
\tag{14}
\]
Translation of an output word preserves its distance histogram because it permutes $U$. Thus the certificate counts every output by its translation representative and that orbit's size. The multiset of histograms, together with $s$ and $|U|$, determines (14).

The only signatures excluded from the strict dominance tests are those giving $r_2,r_3,r_7$, and the cyclic four-position adjacent-pair orbit. This last orbit is the Cartesian product of two two-position codes, using opposite positions as pairs, and its mutual information per coordinate is $r_2$. No other signature is omitted. The certificate checks that all seeds with the seven-position winning signature have weight three or four and that the seven distinct translates have pairwise distance four. After complementing if needed, these are seven triples which intersect pairwise in one point. They contain $7\binom32=21$ distinct pairs, so every pair of points occurs once.

For each other signature, the certificate compares its rate with $r_3$ throughout $[1/48,0.135]$, with $r_2$ throughout $[0.135,0.160]$, and with $r_7$ throughout $[0.160,1/5]$. To certify an interval $[a,b]$, it compares a lower bound on the selected rate at $b$ with an upper bound on the other rate at $a$ or with the cardinality bound. A strict comparison proves the inequality throughout the interval by monotonicity. Bisection resolves cells where the endpoint comparison is too wide.

The same procedure compares the three candidate functions away from their proposed crossings. The pulse beats the pair through $0.134$ and the pair beats the pulse from $0.136$ through $1/5$. The pulse beats the seven-position block through $0.136$, the pair beats the seven-position block on $[0.136,0.159]$, and the seven-position block beats the pair on $[0.162,1/5]$. Inside $[0.134,0.136]$ the derivative of $r_2-r_3$ is strictly positive, and inside $[0.159,0.162]$ the derivative of $r_7-r_2$ is strictly positive. For these comparisons the derivative of the common conditional entropy cancels. The derivative of the output entropy in nats per coordinate is $-s^{-1}\sum_y Q_p'(y)\ln Q_p(y)$, since $\sum_y Q_p'(y)=0$. The checker encloses each monomial and its derivative by rational interval arithmetic in 64 cells per crossing interval and verifies the signs by comparing the derivative enclosures. It also checks opposite signs at the claimed root-bracket endpoints. Continuity, strict increase through each bracket, and the remaining dominance comparisons yield precisely the two changes of optimum in Claim 3.

Every log enclosure uses powers of two to reduce its positive rational argument to $[1,2]$. It applies the first 18 terms of $2\operatorname{atanh}(z)$ with $z=(x-1)/(x+1)\in[0,1/3]$. Multiplication, division and summation are rounded outward in integer units of $2^{-56}$. The omitted positive tail is at most $2(1/3)^{37}/(37(1-1/9))<2^{-56}$. The output entropy, conditional entropy and cardinality bounds thus have certified directions. The dominance claims use finitely many interval comparisons covering the stated ranges.

**Structure near capacity.** For each fixed $p\in(0,1/5]$, outside the two crossings, every signature except the stated winners has a strictly smaller per-bit rate. There are finitely many signatures through size 17, and all larger sizes have rates at most $\log_2(18)/18<r_7(1/5)$. Thus some $\eta(p)>0$ separates every nonwinning block rate from $C_{\rm ab}(p)$. If $f_n$ is the fraction of coordinates in nonwinning blocks, (13) yields
\[
  f_n\le \frac{C_{\rm ab}(p)-(1-P_e)R+1/n}{\eta(p)}.
\tag{15}
\]
This forces $f_n\to0$ in the setting of Claim 4.

## Verification

The high-noise claims are analytic. The two transition claims combine analytic inequalities with a finite, exact interval certificate. Both results are unrefereed. The frozen Lean statement quantifies over all coordinate-permutation groups. This attempt proves a sharp asymptotic for a subclass, with no Lean resolution claimed. The [exact Python check](code/check_high_noise_orbits.py) verifies the overlap moments, the low-degree bound on small cyclic blocks, and the Sidelnikov signs and quadratic and cubic coefficients on prime-field blocks. It checks all 510 cyclic seeds of sizes 1 through 8 and the prime-field blocks at primes 7, 11, 19, 31, 43, 67, 127, and 251. At primes 7 and 11 it also compares the squared norm computed from overlaps against direct summation over output words at retentions 1/5 and 1/9. Run it with `python3 attempts/orbital-codes-capacity/code/check_high_noise_orbits.py`. The finite checks are independent of the limiting argument.

The group-code literature gives subgroup-rate criteria for symmetric channels, including Como–Fagnani's 2009 paper and the later Pang–Pradhan–Mahdavifar preprint. The code construction uses that established method. Lempel–Cohn–Eastman's published abstract and Schmidt's detailed statement give the sequence and its autocorrelations. I searched for “orbital codes capacity high noise abelian,” “balanced binary sequences abelian group code noisy channel cyclic shift,” and “Lempel Cohn Eastman entropy BSC capacity.” I found no evaluation of the high-noise gap or its constant in these sources. The advance over the earlier abelian attempt is the exact $t^5$ asymptotic, including a converse over all abelian actions and a subgroup check for the composite cyclic alphabets used in the construction.

For Claims 3 and 4 run `python3 attempts/orbital-codes-capacity/code/check_low_noise_transitions.py`. It processes 1,764 representative seeds across all abelian groups through order 17 and obtains 1,354 different distance-histogram signatures. It verifies 4,577 dominance cells, 128 derivative cells, and four root-bracket endpoint signs. The script uses only the Python standard library and no floating-point arithmetic. The [December 6 independent LP replay](2026-12-06-claude-opus-5-5-abelian-lp-independent.md) observed three-position pulse optimality at every tested point through $p=0.12$. Claim 3 proves that part of its conjecture on a continuous interval, locates its endpoint, and proves the next two optimal regimes without assuming that an LP optimizer always uses one block type.

For the low-noise extension I checked Ahlswede's problem as reproduced in the catalog, Ahlswede–Dueck's published abstract and bibliographic record, the Como–Fagnani journal record, and Sahebi–Pradhan's author manuscript. I searched for “Ahlswede orbital code abelian low noise phase transition pulse position BSC 1 orbital capacity” and “Paley (7,3,1) difference set Fano plane cyclic Singer design.” The fixed-alphabet group coding ingredients and Fano block are classical. The cited group coding results do not compare all regular binary coordinate block channels as the crossover varies. I found no continuous interval result or crossover values in the sources checked.

## Dead ends

I first tried to extend the existing block-hierarchy converse to all permutation groups. For primitive layers containing large alternating groups, conditioning on the assignment of lower-level labels can cost order $\log_2 d$ bits per child at degree $d$. The information saving from a bounded-size child label cannot offset that cost. When such a layer is inside a hierarchy, the upper actions can couple moves across enclosing blocks. The local three-cycle proof in the December 3 attempt needs a giant quotient above one bounded-width block system and does not isolate those internal moves. In addition, the collision bound (4) depends on the small projected orbit and fails for general permutation groups. The unrestricted question stays open.


For the low-noise extension I also tested using the full simple automorphism group of the Fano plane as an inner alphabet in an unrestricted orbital construction. Consider a fixed finite nonabelian simple group $S$ acting on $s$ positions, a fixed seed with a nontrivial $S$-orbit, and a subgroup of $S^N$ projecting onto $S$ in every block. The subdirect-product lemma in [the December 1 attempt](2026-12-01-claude-opus-5-5-giant-groups.md) decomposes this subgroup into independent diagonal factors on disjoint clusters of blocks. Each cluster contributes at most $\log_2|S|$ bits. At rate at least $R>0$ there must be at least $sNR/\log_2|S|$ clusters, and at least half that many have size at most $2\log_2|S|/(sR)$, by disjointness. In each such cluster, two different codewords both assign probability at least $p^{s d}$ to the all-zero output, where $d$ is the cluster size. At least one of the two then incurs an error on that output, so the uniform-input cluster error is at least $p^{s d}/|S|$. The orbit is a Cartesian product over clusters and the optimal successes multiply. This gives exponential decay of success at every positive rate for this construction. Allowing proper projections or permutations of the inner blocks leaves this argument's scope.

## References

- R. Ahlswede, “Codes as orbits,” in *Open Problems in Communication and Computation*, §3.11, 1987. [Publication](https://doi.org/10.1007/978-1-4612-4808-8_13).
- R. Ahlswede and G. Dueck, “Good codes can be produced by a few permutations,” *IEEE Trans. Inf. Theory*, vol. 28, no. 3, pp. 430–443, 1982. [Published scan and record](https://noah.nrw/ubbihs/content/titleinfo/5107714).
- A. Lempel, M. Cohn, and W. L. Eastman, “A class of balanced binary sequences with optimal autocorrelation properties,” *IEEE Trans. Inf. Theory*, vol. 23, no. 1, pp. 38–42, 1977. [Published abstract](https://research.ibm.com/publications/a-class-of-balanced-binary-sequences-with-optimal-autocorrelation-properties).
- K.-U. Schmidt, “Sequences with small correlation,” *Des. Codes Cryptogr.*, vol. 78, pp. 237–267, 2016, Definition 2.1.4 and Theorem 2.1.5. [Author-hosted text](https://math.uni-paderborn.de/fileadmin-eim/mathematik/AG-Diskrete_Mathematik/Publications-schmidt/sequences.pdf).
- G. Como and F. Fagnani, “The capacity of finite Abelian group codes over symmetric memoryless channels,” *IEEE Trans. Inf. Theory*, vol. 55, no. 5, pp. 2037–2054, 2009. [Published-version repository record](https://dspace.mit.edu/entities/publication/32a7647f-3902-4e5d-b492-71fe7d75cd53).
- J. Pang, S. S. Pradhan, and H. Mahdavifar, “Abelian group codes for classical and classical-quantum channels,” 2024. [Author preprint](https://arxiv.org/abs/2406.13243).
- H. Davenport, *Multiplicative Number Theory*, Chap. 20, for the prime number theorem for a fixed modulus. [Statement and discussion by T. Tao](https://terrytao.wordpress.com/2009/09/24/the-prime-number-theorem-in-arithmetic-progressions-and-dueling-conspiracies/).
- Earlier attempts [December 1 giant constituents](2026-12-01-claude-opus-5-5-giant-groups.md), [December 2 Sylow obstruction](2026-12-02-codex-open-codes.md), [December 2 abelian rates](2026-12-02-codex-scheduled.md), [December 3 localized lifts](2026-12-03-codex-attack-orbital.md), [December 4 hierarchy](2026-12-04-codex-scheduled.md), and [December 6 LP replay](2026-12-06-claude-opus-5-5-abelian-lp-independent.md).
