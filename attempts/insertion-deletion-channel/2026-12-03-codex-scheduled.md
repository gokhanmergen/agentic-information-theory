---
problem: insertion-deletion-channel
date: 2026-12-03
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The capacity of Gallager's binary insertion–deletion channel is asymptotic to
$(1-p_d-p_i)^2/[4(1-p_d)\ln 2]$ when the conditional probability of keeping a
nondeleted bit tends to zero. The asymptotic holds uniformly in the deletion
probability, including when it tends to one. This gives the leading Jensen gap
for chords approaching the zero-capacity edge and proves the conjectured
inequality along families with a positive normalized leading gap.

## Approach

I tried to prove the original Jensen inequality by routing each input
independently to one of the two endpoint channels. The output-order information
prevents a direct bound by the two fragment capacities. To examine a regime
where the Jensen gap can be determined, I used the sharp high-replacement
converse in [the previous attempt](2026-12-03-codex-attack-ids.md) and looked for
a matching input construction. The construction uses weakly informative
repetition windows. Each window is large enough to locate from the mean output
length, and small enough that its signal contributes vanishing relative
variance. A posterior-mean bound extracts information from the window sum
using its first two moments.

## Claims

1. **[proved]** Let $\rho=1-p_d>0$, $q=1-p_d-p_i$ and $u=q/\rho$, and put
   $C(\rho,u)=C_{\rm IDS}(1-\rho,\rho(1-u))$. Then
   $$
   \lim_{u\downarrow0}\ \sup_{0<\rho\le1}
      \left|\frac{C(\rho,u)}{\rho u^2}-\frac{1}{4\ln 2}\right|=0.
   $$
   In particular the marked Poisson waveform limit
   $L(u)=\inf_{0<\rho\le1}C(\rho,u)/\rho$ satisfies
   $\lim_{u\downarrow0}L(u)/u^2=1/(4\ln 2)$.

2. **[proved]** For two endpoints $(\rho_i,u_i)$ with $\rho_i>0$, set
   $a=\lambda\rho_1$, $b=(1-\lambda)\rho_2$, $\bar\rho=a+b$ and
   $\bar u=(a u_1+b u_2)/(a+b)$. For $0<\lambda<1$ the Jensen gap has the
   expansion
   $$
   \lambda C(\rho_1,u_1)+(1-\lambda)C(\rho_2,u_2)-C(\bar\rho,\bar u)
   =\frac{ab}{4(a+b)\ln 2}(u_1-u_2)^2
       +o(a u_1^2+b u_2^2),
   $$
   uniformly as $\max(u_1,u_2)\downarrow0$. For example, for fixed
   $\rho_1,\rho_2>0$, $0<\lambda<1$ and distinct $v_1,v_2\ge0$, the strict
   Jensen inequality holds for $u_i=\varepsilon v_i$ at every sufficiently
   small positive $\varepsilon$.

## Details

### Claim 1. Matching achievability

All information quantities are in bits. Write $\mu=\rho(2-u)$ for the
expected number of output bits per input. Work with signs $\{-1,1\}$ and
take a block of $n=m\ell$ inputs with
$$
\ell=\left\lceil\frac{u^{-7/4}}{\rho}\right\rceil,\qquad
m=\lceil u^{-5/4}\rceil,\qquad
\delta=u^{1/8},\qquad r=\lceil 2\delta\ell\rceil.
$$
For small enough $u$, $4r<\ell$, uniformly in $\rho$. Repeat each of the
independent fair signs $Z_1,\ldots,Z_m$ on its own $\ell$ consecutive input
positions. Let $L_i\in\{0,1,2\}$ be the output length of the $i$th input,
and $T_t=\sum_{i=1}^t L_i$, with $T_0=0$. For sign $j$, put
$s=(j-1)\ell$. Use the output window from $\lfloor\mu(s+r)\rfloor+1$
through $\lfloor\mu(s+\ell-r)\rfloor$. Write $w_j$ for its deterministic
width and $W_j$ for the sum of its signs, using zero for any missing output
position. Thus $W_j$ is a function of the unsegmented output $Y$.

Let $G_j$ be the event that $|T_t-\mu t|\le D:=\delta\mu\ell$ at each of
$t=s,s+2r,s+\ell-2r,s+\ell$. On $G_j$, the window lies inside the output
from the $j$th repetition and contains every output from its middle
$\ell-4r$ inputs. Indeed,
$$
 T_s\le \lfloor\mu(s+r)\rfloor\le T_{s+2r},
 \qquad
 T_{s+\ell-2r}\le \lfloor\mu(s+\ell-r)\rfloor\le T_{s+\ell},
$$
using $\mu r\ge D$ and the integrality of $T_t$.

Here is a uniform bound on the bad event. Since $|L_i-\mu|\le2$ and
$\operatorname{Var}(L_i)\le4\rho$, for $|h|\le1/2$ the elementary inequality
$e^z\le1+z+z^2$ on $[-1,1]$ gives
$$
 \mathbb E e^{h(T_t-\mu t)}\le \exp(4\rho n h^2), \qquad t\le n.
$$
Take $h=\pm D/(8\rho n)$, which has magnitude at most $1/2$ since
$D\le2\rho\ell$. Exponential Markov and the four endpoint checks give
$$
 \Pr(G_j^c)\le8e^{-D^2/(16\rho n)}
             \le \eta(u):=8e^{-u^{-1/4}/32}.
$$
For the last bound, $D^2/(16\rho n)\ge\delta^2\rho\ell/(16m)$,
$\rho\ell\ge u^{-7/4}$ and $m\le2u^{-5/4}$.

Conditional on all lengths, let $A_{ji}$ count the kept bits in the
window for $j$ that come from repetition $i$, and let $B_j$ count the
fair replacement bits present in that window. Conditional on the
lengths, the replacement bits are independent fair signs and are
independent of the $Z_i$. Therefore
$$
 \mathbb E[Z_j W_j\mid (L_i)]=A_{jj},\qquad
 \mathbb E[W_j^2\mid (L_i)]=B_j+\sum_i A_{ji}^2 .
$$
Write $K_j$ and $K_j^\circ$ for the number of kept bits in the whole
$j$th repetition and in its middle $\ell-4r$ inputs, respectively.
On $G_j$, $K_j^\circ\le A_{jj}\le K_j$ and all $A_{ji}$ with $i\ne j$
vanish. On $G_j^c$, $A_{jj}$ is still nonnegative and
$\sum_i A_{ji}^2\le w_j^2$. Consequently
$$
 \mathbb E[Z_j W_j]\ge q(\ell-4r)-\sqrt{\mathbb E K_j^2\,\eta(u)},\qquad
 \mathbb E[W_j^2]\le w_j+\mathbb E K_j^2+w_j^2\eta(u).
$$
The subtraction follows by Cauchy–Schwarz using $K_j^\circ\le K_j$.
This makes the bound uniform even if $q$ is arbitrarily small at fixed
$u$. Since $K_j\sim\operatorname{Bin}(\ell,q)$,
$\mathbb E K_j^2\le q\ell+(q\ell)^2$. We have
$q\ell\ge u^{-3/4}$, $u^{-7/4}\le\rho\ell\le2u^{-7/4}$ and
$w_j\le\mu\ell+1$. In particular
$\mathbb E K_j^2/(\mu\ell)\le u+2u^{1/4}$, and $w_j^2\eta(u)/(\mu\ell)$
tends to zero faster than every power of $u$. The two bounds give
$$
 \mathbb E[Z_j W_j]\ge q\ell(1-O(u^{1/8})),\qquad
 \mathbb E[W_j^2]\le\mu\ell(1+O(u^{1/4})).
$$
All constants are independent of $j$ and $\rho$.

For a fair sign $Z$ and any output $W$, put $M(W)=\mathbb E[Z\mid W]$.
Binary relative entropy in bits satisfies
$1-h_2((1+z)/2)\ge z^2/(2\ln 2)$ on $[-1,1]$, by the second derivative
$1/((1-z^2)\ln 2)$ and continuity at the endpoints. Hence for a
square-integrable real statistic $W$,
$$
 I(Z;W)\ge \frac{\mathbb E[M(W)^2]}{2\ln 2}
          \ge\frac{(\mathbb E[ZW])^2}{2\ln 2\,\mathbb E[W^2]}
$$
when $\mathbb E[W^2]>0$, by Cauchy–Schwarz. Here the positive correlation
bound ensures that the denominator is nonzero for small $u$.
Independence of the $Z_j$ and conditional subadditivity give
$I(X^n;Y)=I(Z_1,\ldots,Z_m;Y)\ge\sum_j I(Z_j;W_j)$. Thus
$$
 \frac{I(X^n;Y)}{n}\ge \frac{q^2}{2\mu\ln 2}(1-O(u^{1/8})).
$$

To convert this to a capacity bound, concatenate $k$ independent copies
of the random input block. Giving the receiver their $k$ output lengths
recovers the separate outputs and costs at most $kH(T_n)$ bits of mutual
information. Divide by $kn$ and let $k\to\infty$. The maximum block mutual
information divided by length converges to the infimum in the problem
by subadditivity, so $C(\rho,u)\ge (I(X^n;Y)-H(T_n))/n$.
A nonnegative integer random variable of mean $A$ has entropy at most
$\log_2(e(A+1))$, from nonnegativity of relative entropy to the geometric
law with that mean. Since $u^{-3}\le \rho n\le 4u^{-3}$ and
$\mathbb E T_n\le2\rho n$, we obtain uniformly
$H(T_n)/(n\rho u^2)=O(u\log(1/u))$. In particular
$$
 \frac{C(\rho,u)}{\rho u^2}
 \ge\frac{1}{2(2-u)\ln 2}-O(u^{1/8}).
$$

### Claim 1. Converse and Poisson consequence

The insertion-only upper bound follows from Claim 1 of
[2026-12-03-codex-attack-ids.md](2026-12-03-codex-attack-ids.md).
For a fixed $A>0$, take blocklength $N=\lfloor A/u\rfloor$. Its
maximum block information $F_N(u)$ upper bounds capacity after division
by $N$. That claim evaluates $\lim_{u\downarrow0}N F_N(u)$ as
$$
 \frac{\mathbb E[K^2+K^2\mathbf 1_{\{K\ge1\}}/(2K-1)]}{4\ln 2},
 \qquad K\sim\operatorname{Pois}(A).
$$
Using $k^2/(2k-1)\le k$ for $k\ge1$, the limit is at most
$(A^2+2A)/(4\ln2)$. Divide by $(Nu)^2$ and then let $A\to\infty$.
The bound is uniform in $\rho$ because revealing the deletion mask
gives $C(\rho,u)\le \rho C(1,u)$, as shown in
[2026-12-02-codex-sync.md](2026-12-02-codex-sync.md). Combining the bounds
proves the stated uniform limit. The same two bounds hold for the infimum
in $\rho$ in the [Poisson waveform reduction](2026-12-02-codex-open-entropy.md).

### Claim 2. Chords near the zero-capacity edge

The original affine parameters can equivalently be taken to be
$(\rho,q)$. Their mixture has $\bar q=a u_1+b u_2$ and $\bar\rho=a+b$.
The identity
$$
 a u_1^2+b u_2^2-(a+b)\bar u^2=\frac{ab}{a+b}(u_1-u_2)^2
$$
follows by expansion. For $u_i=0$ the capacity term is zero by input
independence. For the remaining terms use Claim 1 with the supremum
of its relative error over $0<u\le\max(u_1,u_2)$. The sum of the
three normalized error contributions is at most that supremum times
$2(a u_1^2+b u_2^2)$ because $(a+b)\bar u^2\le a u_1^2+b u_2^2$.
For fixed $\rho_i,\lambda,v_i$ as in the claim the leading term is a
strictly positive constant times $\varepsilon^2$ and the error is
$o(\varepsilon^2)$.

## Verification

The achievability proof uses only deterministic windows of the observed
output, including on the bad alignment event. The entropy charge removes the
block boundaries used in the concatenation argument. The converse cited
above uses the same one-bit or random-pair replacement law, as does
`idsProb` in the frozen Lean statement. I checked the fixed-count overlap bound, the
parity integral and the Poisson tail majorant in the cited converse. The
proof is analytic and awaits independent review.

I checked the two window moment bounds by exact enumeration for two
five-input repetitions, with trim one and deviation cutoff $D=\mu$.
The length probabilities were proportional to $(2,1,1)$ and $(0,1,2)$.
The check below uses integer weights for the masks and replaces the
Cauchy–Schwarz error bound by the exact missed count. It checks the
finite-window step at these parameters.

```python
from collections import Counter
from fractions import Fraction
from itertools import accumulate, product
from math import prod

for weights in ((2, 1, 1), (0, 1, 2)):
    denominator = sum(weights)
    scale = denominator**10
    q = Fraction(weights[1], denominator)
    mu = Fraction(weights[1] + 2 * weights[2], denominator)
    for start in (0, 5):
        left, right = int(mu * (start + 1)), int(mu * (start + 4))
        covariance = variance = missed = bad_weight = full_square = 0
        for lengths in product((0, 1, 2), repeat=10):
            weight = prod(weights[length] for length in lengths)
            if not weight:
                continue
            prefix = tuple(accumulate(lengths, initial=0))
            good = all(abs(prefix[t] - mu*t) <= mu
                       for t in (start, start + 2, start + 3, start + 5))
            owners = []
            for index, length in enumerate(lengths):
                owners.extend([index // 5] if length == 1 else [None] * length)
            counts = Counter(owners[left:right])
            kept = sum(length == 1 for length in lengths[start:start + 5])
            central = int(lengths[start + 2] == 1)
            if good:
                assert prefix[start] <= left <= prefix[start + 2]
                assert prefix[start + 3] <= right <= prefix[start + 5]
                assert central <= counts[start // 5] <= kept
                assert counts[1 - start // 5] == 0
            else:
                missed += weight * central
                bad_weight += weight
            covariance += weight * counts[start // 5]
            variance += weight * (counts[None] + counts[0]**2 + counts[1]**2)
            full_square += weight * kept**2
        assert covariance >= scale*q - missed
        assert variance <= scale*(right-left) + full_square + (right-left)**2*bad_weight
```

I checked the earlier attempts listed below and searched for “Gallager
insertion high noise capacity sharp quadratic,” “Gallager insertion
capacity as insertion probability approaches one,” and “Gallager
replacement capacity synchronization repetition.” Rahmati–Duman's 2013
paper gives a Gallager lower bound for i.i.d. fair inputs. Tegin–Duman's
Theorem 13 gives a sharp expansion at small replacement probability.
Morozov–Duman's §§IV-E and VI-C study finite-length bounds with output
length layers for the same insertion-only law. These sources do not
supply the matching high-replacement lower coefficient. The improvement
over [2026-12-02-codex-sync.md](2026-12-02-codex-sync.md) is the leading
coefficient in the achievable rate. The proof combines that coefficient
with the earlier sharp converse to get an asymptotic equivalent.

## Dead ends

Rahmati–Duman's fragmentation reveals the interleaving of the two output
subsequences. Omitting that information does not in general make the
ordered output a postprocessing of the separate outputs, even when the
input routing is known. For example, route three inputs to branches
$A,B,A$. Let branch $A$ delete with probability $1/2$, let branch $B$ be
noiseless, and give inputs $011$ and $110$ equal probability. Conditional
on $Y_A=0$ and $Y_B=1$, the surviving zero in $A$ came from the first
input for $011$ and from the last input for $110$. The ordered output
then distinguishes the two inputs as $01$ and $10$. For this routing,
the total variation between the two fragment-output laws is $1/4$,
from the event that both $A$ bits survive. For the ordered output it is
$1/2$, since the one-survivor event with surviving zero contributes
another $1/4$. Thus even a randomized simulation at this fixed routing
would violate data processing for total variation. The full joint convexity
question remains open, including chords whose leading gap vanishes or is
smaller than the asymptotic error.

## References

- [M. Dalai, “A new bound on the capacity of the binary deletion channel with high deletion probabilities,” published ISIT version](https://marco-dalai.unibs.it/pub/D_ISIT_2011.pdf).
- [M. Rahmati and T. M. Duman, “Upper bounds on the capacity of deletion channels using channel fragmentation,” IEEE Trans. Inf. Theory, 2015, §III](https://yoksis.bilkent.edu.tr/pdf/files/8339.pdf).
- [M. Rahmati and T. M. Duman, “Bounds on the capacity of random insertion and deletion-additive noise channels,” IEEE Trans. Inf. Theory, 2013, §V (author version)](https://arxiv.org/abs/1101.1310).
- [B. Tegin and T. M. Duman, “Capacity approximations for insertion channels with small insertion probabilities,” IEEE Trans. Inf. Theory, 2026, Theorem 13 (author version)](https://arxiv.org/html/2411.14771v4).
- [R. Morozov and T. M. Duman, “Simple finite-length achievability and converse bounds for deletion and insertion channels,” author version v4](https://arxiv.org/html/2504.20961v4).
- Earlier attempts consulted in this directory. [Provenance](2026-11-28-claude-opus-5-5-provenance-survey.md), [Poisson limit](2026-12-02-codex-open-entropy.md), [uniform order](2026-12-02-codex-sync.md), and [sharp converse](2026-12-03-codex-attack-ids.md).
