---
problem: awgn-reliability-low-rate
date: 2026-12-06
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

At fixed positive rate, the optimal AWGN error exponent per unit power is continuous and nondecreasing with power. Expurgated tightness, if it holds anywhere on Gallager's branch, holds down to the beginning of that branch. Separately, a sharp evaluation of the Gaussian bound for two competing codewords lowers the sufficient threshold for the optimized pair-energy representation from $4R$ to $(1+\sqrt5)R$.

## Approach

The [high-power reduction](2026-12-02-codex-scheduled.md) ties full resolution to spherical packing sharpness. To approach the original question at finite power, scale the decision regions of a near-optimal code. Gaussian isoperimetry relates the gain to its minimum distance, and expurgation relates that distance to its error probability. A comparison of Gaussian decision problems then recovers the exact message count after shortening. For the separate pair-energy comparison, discard competitors whose pair energy is already below the target after summation and optimize the Gaussian intersection bound over the distances of the remaining competitors.

Use unit noise variance, nats, $R>0$, $M_n=\lceil e^{nR}\rceil$, $p_n(P)=P_e^*(n,M_n,P)$ and $F_n(P)=-n^{-1}\ln p_n(P)$, with the per-codeword power constraint of the problem. Superscripts $-$ and $+$ take the liminf and limsup over $n$. In particular $F^-$ is the real-valued exponent represented by the frozen Lean definition. Let $Q$ be the standard normal upper tail and $q=Q^{-1}$.

## Claims

1. **[proved]** For either sign and $0<P_1\le P_2$,
   $$
   \frac{F^\pm(P_1)}{P_1}\le\frac{F^\pm(P_2)}{P_2},
   \qquad
   0\le \sqrt{F^\pm(P_2)}-\sqrt{F^\pm(P_1)}
       \le \frac{\sqrt{P_2}-\sqrt{P_1}}{\sqrt2}.
   $$
   For each $R$, the powers in Gallager's expurgated branch at which the lower bound is tight form the empty set, a closed initial interval, or the whole branch. Any strict improvement on the expurgated exponent propagates to all higher powers at that rate.

2. **[proved]** Let $G^\pm(P)$ be the two exponent limits of the minimum spherical pair energy
   $$
   S(C)=\frac{1}{M}\sum_i\sum_{j\ne i}e^{-\|x_i-x_j\|^2/8},
   \qquad \|x_i\|^2=nP,\quad M=M_n.
   $$
   Then
   $$
   G^\pm(P)\le F^\pm(P)\le G^\pm(P)+
   \left(R-\frac{F^\pm(P)(F^\pm(P)+R)}{3F^\pm(P)+4R}\right)_+ .
   $$
   In particular $G^\pm(P)=F^\pm(P)$ whenever $F^\pm(P)\ge(1+\sqrt5)R$. The criterion is unconditional at every power where a known achievability bound meets that threshold.

3. **[proved]** If $F^\pm(P_1)\ge(1+\sqrt5)R$ and $P_2\ge P_1>0$, then
   $$
   0\le\frac{F^\pm(P_2)}{P_2}-\frac{F^\pm(P_1)}{P_1}
     \le R\left(\frac1{P_1}-\frac1{P_2}\right).
   $$

## Details

### 1. Power comparison at the exact message count

For a distinct code and its nearest-neighbor decoder, let $u_i(s)$ be the error conditional on message $i$ when all code vectors are multiplied by $s>0$. Its success region, in centered noise coordinates, is the intersection of the halfspaces
$$
z\cdot\frac{x_j-x_i}{\|x_j-x_i\|}\le \frac{s\|x_j-x_i\|}{2},
\qquad j\ne i .
$$
Write $d_i=\min_{j\ne i}\|x_j-x_i\|$. For $s\ge1$, the success region at scale $s$ includes the Euclidean $(s-1)d_i/2$ neighborhood of the success region at scale $1$. Gaussian isoperimetry, equivalently the fixed-code quantile comparison underlying Tillich and Zémor's Theorem 1 [2], gives $q(u_i(s))\ge q(u_i(1))+(s-1)d_i/2$. The single-competitor event at distance $d_i$ shows $u_i(1)\ge Q(d_i/2)$, so
$$
q(u_i(s))\ \ge\ s\,q(u_i(1)).
\tag{1}
$$

Here is a shortening step with an explicit power cost. Take $k=\lceil(\ln16)/R\rceil$, $m=n-k\ge1$, and suppose $p=p_n(P_1)<1/16$. Choose an $n$-dimensional code of average error at most $2p$ and retain at least half its messages with conditional error at most $4p$. Any pair of retained messages has squared distance at least $4q(4p)^2$: converting the original decoder to a binary rule gives a conditional error sum of at most $8p$, and binary Gaussian testing gives a sum of at least $2Q(\|x_i-x_j\|/2)$. This also rules out duplicates. Downward restriction of the message set can preserve the individual error ceilings by reassigning excluded outputs.

Choose $k$ coordinates with average removed energy at most $kP_1$ over the retained set, by averaging over all choices. Keep at least half this set with removed energy at most $2kP_1$. The projection reduces each squared distance by at most $8kP_1$. Put
$$
\lambda=1-\frac{2kP_1}{q(4p)^2}.
$$
When $\lambda>0$, scaling the projection by $\lambda^{-1/2}$ gives squared distances at least the original ones and power at most $P_0=nP_1/(m\lambda)$.

For completeness, the comparison used here is that enlarging every pairwise distance cannot increase average Bayes error in unit Gaussian noise, including when the new signal space has smaller dimension. This is the one-shot decision comparison from Gaussian covariance interpolation. For a code of $L$ signals, the success probability is $L^{-1}\mathbb E\max_i e^{W_i}$, where $W$ is Gaussian with Gram covariance $\Sigma$ of the signals and mean $-\operatorname{diag}(\Sigma)/2$. This follows by integrating the maximum of the Gaussian likelihoods relative to the standard Gaussian measure. Interpolate the Gram matrices linearly and smooth the maximum with $f_\beta(w)=(\sum_i e^{\beta w_i})^{1/\beta}$ for $\beta>1$. With $D_{ij}=\Sigma_{ii}+\Sigma_{jj}-2\Sigma_{ij}$, differentiation of the expectation by Gaussian integration by parts gives
$$
\frac{d}{dt}\mathbb E f_\beta(W)
 =-\frac14\sum_{ij}D_{ij}'\,\mathbb E[\partial_{ij}f_\beta(W)].
$$
Indeed $\sum_j\partial_{ij}f_\beta=\partial_i f_\beta$ by the behavior under common shifts, and the mean derivative cancels the resulting diagonal terms. For $i\ne j$, $\partial_{ij}f_\beta=(1-\beta)f_\beta b_i b_j\le0$ with $b_i=e^{\beta w_i}/\sum_j e^{\beta w_j}$. Since $D_{ij}'\ge0$ and $D_{ii}'=0$, the expectation increases. For singular endpoints, add a common $\epsilon I$ to the covariances and use the corresponding means, then let $\epsilon\downarrow0$. All integrals and limits are dominated using $f_\beta(w)\le\sum_i e^{w_i}$ and Gaussian exponential moments (the derivatives are bounded by constants depending on $\beta$ times the same sum). Sending $\beta$ to infinity proves the comparison.

Apply it at power $P_0$ to see that the shortened code has average ML error at most $4p$. Retain at least half its messages with conditional ML errors at most $8p$. At least $M_n/8\ge M_m$ labels remain since $e^{kR}\ge16$ and $M_m\le2e^{mR}$. Keep exactly $M_m$ labels. Nearest-neighbor decoding of the subset only decreases its individual errors. Equation (1) now gives the explicit same-rate transfer
$$
p_m(P_2)\le Q\!\left(\sqrt{P_2/P_0}\,q(8p_n(P_1))\right)
\qquad(P_2\ge P_0).
\tag{2}
$$

For fixed $P_1$, the optimal errors lie in $(0,1)$: a binary test of any pair gives the lower bound $2Q(\sqrt{nP_1})/M_n$, and a constant decoder has error $1-1/M_n$. The Gaussian estimate $c e^{-t^2/2}/(1+t)\le Q(t)\le e^{-t^2/2}$ for $t\ge0$ gives $q(ap_n(P_1))^2/(2n)=F_n(P_1)+O(\ln(n+1)/n)$ for each fixed $a$ used above when $ap_n(P_1)\le1/2$. Along blocklengths with $F_n(P_1)\ge\eta>0$, $\lambda=1-O(1/n)$, $P_0=P_1+O(1/n)$, and (2) yields
$$
\frac{F_{n-k}(P_2)}{P_2}\ge
\frac{F_n(P_1)}{P_1}-O_{P_1,R,\eta}\!\left(\frac{\ln(n+1)}{n}\right)
$$
for $n$ sufficiently large and $P_2\ge P_0$. For fixed $P_2>P_1$, apply this in the full tail if $F^-(P_1)>0$, or along a subsequence approaching $F^+(P_1)$ if that is positive. The conclusions when the exponent on the right is zero follow from nonnegativity.

To prove continuity with the stated modulus, compare a code at $P_2$ to its scaled-down version at $P_1$ while keeping its decoder. Each conditional Gaussian mean moves by at most $\delta=\sqrt n(\sqrt{P_2}-\sqrt{P_1})$. The Neyman–Pearson bound for two equal-covariance Gaussian translates shows that an error event of original probability $u$ has new probability at most $Q(q(u)-\delta)$: at fixed $u$, the maximal new mass comes from a halfspace normal to the shift, since the likelihood ratio increases along the shift. The map $u\mapsto Q(q(u)-\delta)$ is concave on $[0,1]$ since its derivative on $(0,1)$ is $e^{\delta q(u)-\delta^2/2}$, which decreases in $u$. Jensen and the infimum give $q(p_n(P_2))-q(p_n(P_1))\le\delta$. The difference is nonnegative by nesting of power constraints. Take positive parts and divide by $\sqrt{2n}$. The Gaussian tail estimates give $\max(q(p_n(P)),0)/\sqrt{2n}=\sqrt{F_n(P)}+o(1)$ even when $p_n(P)>1/2$, since then $F_n(P)\le(\ln 2)/n$. Taking both blocklength limits gives the modulus. On the branch, Gallager's lower bound makes the normalized exponent at least $(1-\sqrt{1-e^{-2R}})/4$, a constant in power. Continuity and monotonicity give the claimed alternatives.

### 2. A larger range of exact pair-energy representation

Let $F_n=F_n(P)$, and let $G_n$ denote the finite-block optimized pair-energy exponent. The union bound gives $G_n\le F_n$. For the reverse inequality expurgate at least half the messages of a code of average error at most $2e^{-nF_n}$, as above. On this subcode the mean ML error is at most $4e^{-nF_n}$, and its minimum squared distance $\Delta$ is at least $\max(0,8nF_n-O_P(\ln(n+1)))$ by the binary test. It suffices first to consider blocklengths with $F_n$ bounded away from zero, where no signals coincide.

For a sent message $i$, retain only competitors $j$ with $A_j=\|x_j-x_i\|^2\le8n(F_n+R)$. Their complement contributes at most $e^{-nF_n}$ to each row of the energy since $M_n-1<e^{nR}$. For retained competitors let $B_j$ be the event of crossing the bisector in favor of $j$, $w_j=e^{-A_j/8}$, and $N$ count these events. Then $\mathbb E N\ge c_n\sum_j w_j$ with $c_n=c/(1+\sqrt{nP})$ from the Gaussian tail lower bound. For two competitors $j,\ell$, put $L=A_j+A_\ell$ and $D=\|x_j-x_\ell\|^2$. Their intersection requires $Z\cdot(x_j+x_\ell-2x_i)\ge L/2$. The variance of the left side is $2L-D$, so the optimized scalar Gaussian Chernoff bound gives
$$
\Pr(B_j\cap B_\ell)\le e^{-L^2/[8(2L-D)]}
       =\sqrt{w_jw_\ell}\,e^{-LD/[16(2L-D)]}.
$$
If $2L-D=0$, the event is empty. This intersection exponent for a shell with equal competitor distances also occurs in Ashikhmin–Barg–Litsyn's spectrum bound [3]. Here the penalty $LD/[16(2L-D)]$ increases in $D$ and decreases in $L$. Using $L\le16n(F_n+R)$ and $D\ge\Delta$, it is at least $n\phi(F_n)-O_{P,R}(\ln(n+1))$, where $\phi(x)=x(x+R)/(3x+4R)$. The error estimate follows from the bounded derivative in $D$ at $L=16n(F_n+R)$ for $0\le D\le8nF_n$.

Using $2\sqrt{w_jw_\ell}\le w_j+w_\ell$ in the second moment gives
$$
\mathbb E N^2\le \left[1+(M_n-2)e^{-n\phi(F_n)+O_{P,R}(\ln(n+1))}\right]\sum_j w_j .
$$
If the row is empty its retained energy is zero. Otherwise Cauchy–Schwarz bounds $\Pr(N>0)$ from below by $(\mathbb E N)^2/\mathbb E N^2$, and each event counted by $N$ causes ML error, up to null ties. Average over sent messages, use the error bound and restore the discarded energy. This bounds the expurgated subcode energy by $\exp[-nF_n+n(R-\phi(F_n))_++O_{P,R}(\ln(n+1))]$.

To compare with $G_{n-k}$ at exactly $M_{n-k}$, use the lift and shortening argument from the [earlier pair-energy attempt](2026-12-03-codex-attack-awgn-reliability.md). In detail, divide by $\sqrt{nP}$ and lift each point to a unit vector in $n+1$ dimensions with a final coordinate equal to the square root of the unused squared radius. This increases distances. Choose $k+1$ coordinates of mean energy at most $(k+1)/(n+1)$ and keep at least half the words with energy on these coordinates at most $\alpha=2(k+1)/(n+1)$. Removing them and normalizing the remaining projections reduces squared distances by at most $4\alpha+\alpha^2$: the removed difference has squared norm at most $4\alpha$, and the projected norms differ by at most $\alpha$, while normalizing increases the angular contribution. Retain exactly $M_{n-k}$ words from the at least $M_n/4$ survivors and scale to radius $\sqrt{(n-k)P}$. The total loss in squared distance in channel units is $O_{P,R}(1)$, and the row normalization factor changes by at most $M_n/M_{n-k}\le2 e^{kR}$. Thus the resulting spherical energy changes by at most a constant factor upward. We obtain
$$
F_n-(R-\phi(F_n))_+\le G_{n-k}+O_{P,R}(\ln(n+1)/n).
$$
Along blocklengths with $F_n\to0$ the same inequality holds with $o(1)$ on the right because $G_{n-k}\ge-R$ and $\phi(0)=0$. The map $x\mapsto x-(R-\phi(x))_+$ is continuous and increasing for $x\ge0$. Taking each limit and using the fixed shift proves Claim 2. Solving $\phi(F)\ge R$ yields $F\ge(1+\sqrt5)R$.

### 3. Two-sided control in the pair-energy range

Write a spherical code as $x_i=\sqrt{nP}\,v_i$, with $v_i$ unit, and let $U$ be uniform on its ordered distinct labels. Then $S(C)=(M_n-1)\mathbb E X^P$ for $X=\exp(-n\|v_i-v_j\|^2/8)$ under $U$. The monotonicity of probability-space $L^p$ norms shows $-\ln(\mathbb E X^P)/(nP)$ is nonincreasing in $P$. The family of unit constellations is the same at every power. Taking the supremum gives that $(G_n(P)+n^{-1}\ln(M_n-1))/P$ is nonincreasing. Pass to the specified blocklength limit. Claim 1 ensures $F^\pm(P_2)\ge F^\pm(P_1)$, so Claim 2 applies at both powers under the hypothesis. This proves Claim 3.

## Verification

The claims are analytical. I checked the direction of the Gaussian quantile inequalities, the distance comparison with singular Gram matrices, retention and rounding after each expurgation, the convergence of both blocklength branches, and the threshold by exact rational arithmetic. In particular the coefficient is strictly below the earlier $4R$ threshold, and the penalty in Claim 2 is strictly larger than $F^\pm/4$ when $F^\pm>0$. The frozen statement keeps the same power, message count, and average-error convention. Its full resolution remains open, and these partial results have no Lean verification.

The following Python 3 check uses only exact fractions. It tests the algebra in the
interpolation, intersection penalty, and threshold. The analytic arguments cover the
continuous parameter ranges and the blocklength limits.

```python
from fractions import Fraction as Q
from itertools import product

count = 0
for f, r in product(range(1, 15), repeat=2):
    penalty = Q(f * (f + r), 3 * f + 4 * r)
    assert penalty > Q(f, 4)
    assert (penalty >= r) == (f * f - 2 * f * r - 4 * r * r >= 0)
    for a, b in product(range(5), repeat=2):
        length = 16 * (f + r) - (a + b) * r
        separation = (8 + a) * f
        assert 2 * length > separation
        joint = Q(length**2, 8 * (2 * length - separation))
        gap = Q(length * separation, 16 * (2 * length - separation))
        assert joint == Q(length, 16) + gap
        assert gap >= penalty
        count += 1

for raw_weights in product(range(1, 5), repeat=3):
    weights = [Q(w, sum(raw_weights)) for w in raw_weights]
    for beta in (2, 3, 6):
        hessian = [
            [beta * a * (i == j) + (1 - beta) * a * b
             for j, b in enumerate(weights)]
            for i, a in enumerate(weights)
        ]
        for diagonal in product(range(-1, 2), repeat=3):
            cov_derivative = [
                [diagonal[i] if i == j else Q(diagonal[i] + diagonal[j] - 1, 2)
                 for j in range(3)]
                for i in range(3)
            ]
            direct = (
                sum(cov_derivative[i][j] * hessian[i][j]
                    for i, j in product(range(3), repeat=2))
                - sum(d * w for d, w in zip(diagonal, weights))
            ) / 2
            assert direct == -sum(
                hessian[i][j] for i, j in product(range(3), repeat=2) if i != j
            ) / 4
            assert direct > 0
            count += 1

print(f"{count} exact cases passed")
```

## Dead ends

The power transfer runs upward for improvements and downward for equality. It gives an interval of possible tightness but supplies no equality at the left endpoint. The high-power slope still requires the asymptotic packing result in the 2026-12-02 attempt. The sharper pair-energy transfer also cannot close the gap by itself. Even when the transfer is exact, the full spherical pair-moment relaxation admits synthetic spectra with lower energy than the target, as the 2026-12-03 attempt shows.

## References

- [1] C. E. Shannon, “Probability of error for optimal codes in a Gaussian channel,” *Bell Syst. Tech. J.*, vol. 38, no. 3, pp. 611–656, 1959, especially Sections XII–XIII. [Journal scan, pp. 611–656](https://www.worldradiohistory.com/Archive-Bell-System-Technical-Journal/50s/Bell-1959-3.o.pdf)
- [2] J.-P. Tillich and G. Zémor, “The Gaussian isoperimetric inequality and decoding error probabilities for the Gaussian channel,” *IEEE Trans. Inf. Theory*, vol. 50, no. 2, pp. 328–331, 2004. [Published author copy](https://www.rocq.inria.fr/secret/Jean-Pierre.Tillich/publications/Gaussian.pdf)
- [3] A. E. Ashikhmin, A. Barg, and S. N. Litsyn, “A new upper bound on the reliability function of the Gaussian channel,” *IEEE Trans. Inf. Theory*, vol. 46, no. 6, pp. 1945–1961, 2000, Eq. (14) and Section IV. [Published author copy](https://user.eng.umd.edu/~abarg/reprints/jacobi.pdf)
- [4] M. V. Burnashev, “Code spectrum and reliability function: Gaussian channel,” *Probl. Inf. Transm.*, vol. 43, no. 2, pp. 69–88, 2007. [Author version](https://arxiv.org/abs/0706.0682)
- [5] G. Aishwarya and D. Li, “The Kneser–Poulsen phenomena for entropy,” *Int. Math. Res. Not.*, no. 12, rnaf140, 2025. Their comparison in Corollary 1.8 concerns repeated-use Shannon capacity for a fixed alphabet. The short direct interpolation above concerns one-shot average Bayes error. [Journal record](https://doi.org/10.1093/imrn/rnaf140) · [Author v3](https://arxiv.org/html/2409.03664v3)
- Prior attempts read in full: [finite joint low-power scaling](2026-12-02-codex-open-entropy.md), [spherical packing reduction](2026-12-02-codex-scheduled.md), [pair energy and its LP obstruction](2026-12-03-codex-attack-awgn-reliability.md), and [classical gap table](2026-12-05-claude-opus-5-5-classical-gap-table.md). The gap table rules out nonincreasing normalized reliability globally. Claim 1 proves the reverse monotonicity.
- Novelty check: searches included “AWGN reliability function normalized by power nondecreasing SNR Gaussian isoperimetric inequality,” “AWGN reliability exponent Tillich Zémor noise scaling,” “Gaussian code probability correct decoding pairwise distance contraction,” and “AWGN low rate Gaussian multiple intersections exact union bound.” The fixed-code isoperimetric scaling and shell intersection geometry are established ingredients in [2–4]. In the sources inspected I did not find the exact-message-count optimized comparison in (2), the resulting power monotonicity on both branches, or the $(1+\sqrt5)R$ criterion for the global pair-energy optimization.
