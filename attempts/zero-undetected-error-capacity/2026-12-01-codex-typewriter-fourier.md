---
problem: zero-undetected-error-capacity
date: 2026-12-01
attempter: codex
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The ternary cyclic triangle has zero-undetected-error capacity strictly
above $\log_2(3/2)$ at every interior crossover probability other than
$1/2$. The optimized one-letter LM bound equals $\log_2(3/2)$ throughout
$[7/20,13/20]$, so strict multi-letter improvement holds on that whole
punctured interval. For any fixed number of letters, the optimized LM
bound stays at $\log_2(3/2)$ sufficiently close to $1/2$.

## Approach

Bias the distribution of the sum of the input symbols modulo the alphabet
size, keeping it uniform on each class of that sum. The true channel and
the channel that is uniform on the same support rotate this perturbation
by different angles. Tensor powers accumulate their relative phase, which
gives an explicit gain in Forney's bound. A feasible auxiliary channel
bounds the one-letter LM expression from above, and a local joint-law
perturbation handles each fixed blocklength near $1/2$.

## Claims

1. **[proved]** Let $W_\varepsilon$ on $\mathbb Z_q$ send $x$ to $x$
   with probability $1-\varepsilon$ and to $x+1$ with probability
   $\varepsilon$. For every $q\ge3$ and $0<\varepsilon<1$ with
   $\varepsilon\ne 1/2$, put
   $$
   n=\left\lceil\frac{\pi}
    {2|\arctan((2\varepsilon-1)\tan(\pi/q))|}\right\rceil.
   $$
   Then Forney's $n$-letter bound, in bits per channel use, gives
   $$
   C_{0u}(W_\varepsilon)\ \ge\
   \log_2(q/2)+\frac{\cos^{2n}(\pi/q)}{72n\ln 2}.
   $$
2. **[proved]** For $q=3$ and $\varepsilon\in[7/20,13/20]$, the
   optimized one-letter LM bound is exactly $\log_2(3/2)$. The uniform
   input is the unique maximizer. In conjunction with Claim 1, the
   one-letter LM bound is strictly below capacity at every
   $\varepsilon\ne1/2$ in this interval.
3. **[proved]** For every odd $q\ge3$ and every fixed $n\ge1$ there is a
   neighborhood of $\varepsilon=1/2$ on which the optimized $n$-letter
   LM bound per use is exactly $\log_2(q/2)$. Consequently, as
   $\varepsilon\to1/2$ through asymmetric channels, the least
   blocklength whose optimized LM bound exceeds $\log_2(q/2)$ tends
   to infinity.

## Details

All logarithms, divergences, and information quantities in the proofs
are in nats. Write $L=W_{1/2}$, $W_n=W_\varepsilon^{\otimes n}$,
$L_n=L^{\otimes n}$, and let $U$ be uniform on $\mathbb Z_q^n$. For
input $P$, define the LM expression by
$$
J_n(P,\varepsilon)=
  \min_{\substack{Q_X=P,\ Q_Y=PW_n\\
                  \operatorname{supp} Q\subseteq\operatorname{supp} W_n}}
  I_Q(X;Y).
$$
Here $\operatorname{supp} W_n$ is the set of compatible input-output
pairs. The optimized LM bound is $\sup_P J_n(P,\varepsilon)/(n\ln 2)$.
The $n$-letter Forney and LM bounds are given in [1, Eqs. (8)–(10)].

Let $Q_0(x,y)=U(x)L_n(y|x)$. It is uniform on the $q^n2^n$
compatible pairs, and its two marginals are $U$. For a feasible $Q$ the
entropy identity
$$
I_Q(X;Y)=n\ln(q/2)+D(Q\|Q_0)-D(P\|U)-D(PW_n\|U)
\tag{1}
$$
follows by expanding the divergences. In particular the uniform
input gives $J_n(U,\varepsilon)=n\ln(q/2)$ for all $\varepsilon$
under consideration, because $UW_n=U$ and $Q_0$ is feasible.

### Claim 1. Strict excess from a Fourier character

Let $A_y$ be the set of inputs compatible with $y$. Since
$L_n(y|x)=2^{-n}$ for $x\in A_y$, Forney's bound for any positive $P$
is
$$
F_n(P,\varepsilon)
 :=-\sum_y(PW_n)(y)\ln P(A_y)
 =n\ln(q/2)-\sum_y(PW_n)(y)\ln\frac{(PL_n)(y)}{U(y)} .
\tag{2}
$$
Also $J_n(P,\varepsilon)\ge F_n(P,\varepsilon)$. Indeed,
$D(Q\|Q_0)=D(P\|U)+D(Q\|P L_n(\cdot|\cdot))$ in (1), where the
second reference is the joint law with input $P$ and conditional
law $L_n$. Marginalization to $Y$ bounds the last divergence below
by $D(PW_n\|PL_n)$, giving (2).

Put $\chi(x)=\exp(2\pi i\sum_j x_j/q)$, $f=\Re\chi$ and
$P=U(1+f/2)$. The backward convolution on densities by
$W_\eta^{\otimes n}$ takes $\chi$ to $a_\eta^n\chi$, with
$a_\eta=1-\eta+\eta e^{-2\pi i/q}$. Set
$$
k=\tfrac12\Re(a_{1/2}^{\,n}\chi),\qquad
g=\tfrac12\Re(a_\varepsilon^{\,n}\chi).
$$
Then $PL_n=U(1+k)$, $PW_n=U(1+g)$, and $|k|,|g|\le1/2$.
By character orthogonality, $\mathbb E_U k=0$ and
$$
\mathbb E_U(gk)=\tfrac18\Re\!\left(a_\varepsilon^n\overline{a_{1/2}^n}\right),
\qquad
\mathbb E_U k^2=\tfrac18 |a_{1/2}|^{2n}.
$$
The condition $q\ge3$ gives $\mathbb E_U\chi^2=0$ in these identities.
Moreover
$$
\frac{a_\varepsilon}{a_{1/2}}
 =1-i(2\varepsilon-1)\tan(\pi/q).
$$
For the stated $n$, the magnitude of $n$ times the argument of this
ratio lies in $[\pi/2,\pi)$, so $\mathbb E_U(gk)\le0$. On
$[-1/2,1/2]$ the second derivative of $-\ln(1+x)$ is at least $4/9$.
Consequently
$$
\begin{aligned}
F_n(P,\varepsilon)-n\ln(q/2)
 &= -\mathbb E_U[(1+g)\ln(1+k)]\\
 &\ge -\mathbb E_U(gk)+\tfrac29\mathbb E_U[(1+g)k^2]\\
 &\ge \tfrac19\mathbb E_U k^2
  = \frac{\cos^{2n}(\pi/q)}{72}.
\end{aligned}
$$
Applying Forney's bound to the product channel and dividing by $n\ln2$
proves the claim. It also gives a blocklength of order at most
$|\varepsilon-1/2|^{-1}$ for a strict LM excess at any fixed $q\ge3$.

### Claim 2. Global one-letter upper bound for the ternary channel

Write $P=(p_0,p_1,p_2)$, $R=PW_\varepsilon$, and
$\delta=\varepsilon-1/2$. Define
$\beta=3/(\sum_i 1/p_i)$ if all $p_i>0$, and $\beta=0$ otherwise.
The compatible joint law with forward-edge mass
$$
Q(i,i+1)=p_i/2+\delta(p_i-\beta)
$$
and complementary diagonal mass has marginals $P,R$. In fact it
changes the true forward-edge mass $\varepsilon p_i$ by the same
amount $-\delta\beta$ at each $i$, so the loss on one edge is canceled
by the gain on the other edge entering each column. For $p_i>0$
one has $0\le \beta/p_i\le3$, and hence the conditional forward
probability $1/2+\delta(1-\beta/p_i)$ lies in $[1/5,4/5]$ throughout
the claimed interval. Zero rows have zero mass. Thus
$$
J_1(P,\varepsilon)
\le I_Q
=\ln(3/2)-D(R\|U)
+\sum_{i:p_i>0}p_iD\!\left(\mathrm{Bern}\big(1/2+\delta(1-\beta/p_i)\big)
                         \middle\|\mathrm{Bern}(1/2)\right).
\tag{3}
$$

Two uniform estimates control (3).
First, Pinsker's inequality in nats gives
$D(R\|U)\ge \tfrac12\|R-U\|_1^2\ge\|R-U\|_2^2$, with ordinary
unweighted norms. The second step holds for any zero-sum vector
since its positive and negative parts have the same sum. Both
nonconstant Fourier modes of the ternary channel have squared
multiplier $1/4+3\delta^2$, so
$$
D(R\|U)\ge(1/4+3\delta^2)\|P-U\|_2^2 .
$$
Second, the even power series of the binary divergence satisfies
$$
D(\mathrm{Bern}(1/2+v)\|\mathrm{Bern}(1/2))
 =\sum_{j\ge1}\frac{(2v)^{2j}}{(2j)(2j-1)}
 \le 2v^2+\frac{4v^4}{3(1-4v^2)}
 \le \frac{35}{16}v^2\qquad(|v|\le3/10).
$$
The quadratic statistic of the chosen conditional probabilities
has the bound
$$
\sum_{i:p_i>0}p_i(1-\beta/p_i)^2\le 6\|P-U\|_2^2.
\tag{4}
$$
To prove this, for full support set
$s_2=p_0p_1+p_1p_2+p_2p_0$ and $s_3=p_0p_1p_2$.
The left side of (4) is $1-9s_3/s_2$, so (4) is equivalent
to $3s_3\ge (4s_2-1)s_2$. Fix $m=\min_i p_i$ and let $v$ be the
product of the other two coordinates. Then $s_2=m(1-m)+v$,
$s_3=mv$, and $3s_3-(4s_2-1)s_2$ is concave in $v$. The endpoints
of its domain are $m(1-2m)$ and $(1-m)^2/4$, where two coordinates
coincide. On $(x,(1-x)/2,(1-x)/2)$ the expression is
$x(1-x)(1-3x)^2/4\ge0$. This proves the inequality on the whole
domain. If $P$ has a zero coordinate, the left side of (4) is 1
and $\|P-U\|_2^2\ge1/6$.

Using these estimates in (3) and $|\delta|\le3/20$ yields
$$
J_1(P,\varepsilon)
 \le \ln(3/2)-\left(\tfrac14-\tfrac{81}{8}\delta^2\right)\|P-U\|_2^2
 \le \ln(3/2)-\tfrac{71}{3200}\|P-U\|_2^2.
$$
The uniform value from (1) attains the bound.

### Claim 3. Flatness of each fixed blocklength

Fix $n$ and odd $q$. In this proof use the $L^2(U)$ norm.
Use $L_n$ also for the operator that takes a function of $Y$ to
its conditional expectation given $X$ under $Q_0$. Its adjoint
$L_n^*$ is the corresponding conditional expectation given $Y$.
Both nonconstant single-coordinate characters and their products
have multipliers of modulus less than 1 whenever at least one
coordinate is nonconstant. In fact for frequency $j\ne0$ the
one-coordinate modulus is $|\cos(\pi j/q)|$. Thus
$I-L_n^*L_n$ is invertible on the mean-zero space, and for
odd $q$ so is $L_n^*$ there.

Write $P=U(1+f)$, $PW_n=U(1+g)$. The mean-zero output
perturbation $g$ depends linearly on $f$ and continuously on
$\varepsilon$. A joint perturbation with precisely these two
marginals can be constructed by setting
$$
v=(I-L_n^*L_n)^{-1}(g-L_n^*f),\qquad
h(x,y)=f(x)+v(y)-(L_n v)(x).
$$
Indeed $\mathbb E_{Q_0}[h\mid X]=f$ and
$\mathbb E_{Q_0}[h\mid Y]=L_n^* f+(I-L_n^*L_n)v=g$.
For $\|f\|$ small, $Q=Q_0(1+h)$ is nonnegative on the
compatibility set because the spaces are finite-dimensional and
$h$ is linear in $f$ with locally bounded operator norm. This
choice in (1) gives
$$
J_n(P,\varepsilon)
\le n\ln(q/2)+
  \tfrac12\big(\|h\|_{L^2(Q_0)}^2-\|f\|^2-\|g\|^2\big)
  +O(\|f\|^3),
\tag{5}
$$
by Taylor expansion, uniformly for $\varepsilon$ near $1/2$.

At $\varepsilon=1/2$ one has $g=L_n^*f$, $v=0$ and
$\|h\|_{L^2(Q_0)}=\|f\|$. The quadratic term is
$-\|L_n^*f\|^2/2$, strictly negative definite by oddness of $q$.
Continuity of the quadratic form in $\varepsilon$ preserves a
uniform negative bound on the mean-zero unit sphere near $1/2$.
Then (5) gives $J_n(P,\varepsilon)<n\ln(q/2)$ in a fixed punctured
neighborhood of $U$ for all such $\varepsilon$.

Away from that neighborhood, the true joint law is a feasible
choice and $J_n(P,\varepsilon)\le I(P,W_n)$. At $\varepsilon=1/2$,
$$
I(P,L_n)=n\ln(q/2)-D(PL_n\|U)
$$
is strictly below $n\ln(q/2)$ unless $P=U$, since $L_n^*$ is
invertible. Compactness of the remaining part of the simplex and
continuity of $I(P,W_n)$ preserve a strict gap for all
$\varepsilon$ in a sufficiently small neighborhood of $1/2$.
The uniform value attains the resulting global upper bound.
This holds for every fixed $n$, so for each finite list of
blocklengths their neighborhoods can be intersected. Claim 1
ensures that a strict LM excess nevertheless exists for every
asymmetric channel in this intersection.

## Verification

Claims 1–3 are analytic and do not depend on numerical optimization.
For examples from the same family, the sum $\sum_j X_j\bmod 3$
has law $(1/2,1/4,1/4)$ and the input is uniform within each sum
class. The output is also uniform within each sum class. Its three
class masses are obtained by $n$ convolutions of this ternary law
with Bernoulli noise of parameter $\varepsilon$ for the true channel,
and $1/2$ for the reference channel in (2).

Run the following from the repository root with python-flint 0.9.0.

```sh
python3 -B attempts/zero-undetected-error-capacity/code/typewriter-fourier/check_forney.py
```

The script computes the class masses as exact fractions and encloses
the three logarithms in (2) using 256-bit Arb. It certifies excesses
over the symmetric benchmark of more than $10^{-5}$ bits per use at
$(\varepsilon,n)=(2/5,4)$, $10^{-8}$ at $(9/20,8)$, and $10^{-25}$
at $(49/100,34)$. These examples check specific achievable rates.
The proofs leave the exact capacity and its general computability open.

The previous attempt reported numerical evidence of strict multi-letter
LM gain, with a rigorous lower bound and a grid estimate for the
one-letter maximum. Its search through four letters found no gain at
$\varepsilon=0.45$. The primary sources [1–4] give the lower bounds,
their product-space characterization, and the cyclic-triangle
low-noise analysis. I searched for “cyclic triangle zero-undetected
log 3/2 asymmetric crossover capacity,” “ternary typewriter
zero-undetected-error asymmetric capacity LM superadditivity,” and
Fourier analyses of the product-space rate. I found no proof of the
all-asymmetry bound, the exact one-letter interval, or the fixed-length
flatness result. The scanned text of [4] did not allow me to identify
its numerical channel example reliably, so I make no priority claim
about individual small-block examples. The proofs here await
independent review.

## Dead ends

The feasible one-letter law $Q=P W_\varepsilon$ only gives the
ordinary mutual information upper bound. At uniform input that bound
is $\ln3-H(\mathrm{Bern}(\varepsilon))$, strictly above the intended
one-letter value for asymmetric noise. The common flow adjustment in
(3) gives a quadratic bound that vanishes at the uniform input,
as required for a global comparison to its exact LM value.

## References

- [2026-12-01-claude-opus-5-5-lsc-and-ternary-typewriter.md](2026-12-01-claude-opus-5-5-lsc-and-ternary-typewriter.md).
- [1] C. Bunte, A. Lapidoth, and A. Samorodnitsky, “The zero-undetected-error capacity approaches the Sperner capacity,” IEEE Trans. Inf. Theory, 2014. [arXiv:1309.4930](https://arxiv.org/abs/1309.4930)
- [2] C. Bunte, A. Lapidoth, and A. Samorodnitsky, “The zero-undetected-error capacity of the low-noise cyclic triangle channel,” ISIT, 2013. [Author copy](https://www.isiweb.ee.ethz.ch/papers/docu/buch-alap-2013-3.pdf)
- [3] I. Csiszár and P. Narayan, “Channel capacity for a given decoding metric,” IEEE Trans. Inf. Theory, 1995. [Author copy](https://user.eng.umd.edu/~prakash/Csiszar%20%26%20Narayan-IT%201995.pdf)
- [4] R. Ahlswede, N. Cai, and Z. Zhang, “Erasure, list, and detection zero-error capacities for low noise and a relation to identification,” IEEE Trans. Inf. Theory, 1996. [Author copy](https://www.math.uni-bielefeld.de/ahlswede/homepage/public/107.pdf)
