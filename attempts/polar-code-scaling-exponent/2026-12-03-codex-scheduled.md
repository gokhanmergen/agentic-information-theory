---
problem: polar-code-scaling-exponent
date: 2026-12-03
attempter: codex-scheduled
model: gpt-6
type: full-solution-claim
status: unverified
---

## Summary

For every $\mu>2$ there is one finite binary kernel whose tensor powers achieve
gap $O(N^{-1/\mu})$ at any fixed positive block error under plain successive
cancellation. The same kernel works on every finite-output binary-input
memoryless symmetric (BMS) channel. This is a mathematical solution claim for
the catalog's BSC question. It awaits Lean formalization and independent review.

## Approach

A kernel acts on additive noise with a reliability label at each channel use.
Its inverse produces a sequence of linear hashes, one for each successive
cancellation prefix. A prefix below the conditional entropy should reveal
nearly uniform noise bits. A prefix above it should identify the noise.
In both estimates the probability of atypical noise is independent of the
kernel. Removing that term before applying Markov's inequality makes the
exceptional set of kernels small enough to cover the entire BMS class.
Two minimum-distance conditions handle channels whose entropy is already close
to zero or one.

## Claims

1. **[proved]** Fix $0<\beta<1/2$ and $M>0$, and put $w=\ell^{1-\beta}$.
   With probability at least $1-\exp(-c\ell^{1-\beta})$ for sufficiently large
   $\ell$, a uniformly random $G\in\mathrm{GL}_\ell(\mathbb F_2)$ satisfies
   the following simultaneously for every finite-output BMS channel $W$.
   Write $H=H(W)$ for the conditional entropy with a uniform input and
   $H_i=H(W_G^{(i)})$ for the corresponding bit-channel entropies. Set
   $j=[\lfloor\ell H-4w\rfloor]_0^\ell$ and
   $k=[\lceil\ell H+4w\rceil]_0^\ell$, where brackets clip to $[0,\ell]$.
   Then $\sum_{i\le j}(1-H_i)\le\ell^{-M}$ and
   $\sum_{i>k}H_i\le\ell^{-M}$.
2. **[proved]** For every $\mu>2$, all sufficiently large kernel sizes admit a
   kernel $G$ such that for every finite-output BMS channel $W$, every
   $0<\eta<1$, and every $N=\ell^m$ with $m\ge1$, some zero-frozen polar
   code for $G^{\otimes m}$ has plain SC block error at most $\eta$ and
   rate at least $I(W)-c_\eta N^{-1/\mu}$. The kernel can be chosen
   independently of both $W$ and $\eta$.

## Details

### 1. Uniform entropy transition for one application of the kernel

**Noise coordinates.** A BMS channel is equivalent to drawing an
input-independent crossover label $P\in[0,1/2]$, then returning $(X+Z,P)$
with $Z\mid P\sim\mathrm{Bernoulli}(P)$. Indeed, pair each output with its
symmetric mate, report the more likely input and its posterior error
probability, and reconstruct the original output by drawing from its
conditional distribution given these statistics. Fixed points of the
involution can be given an independent fair output bit. This preserves the
conditional entropy and the bit-channel likelihood comparisons. Below, let
$L=P_{1:\ell}$, $Z=Z_{1:\ell}$, and $T=ZG^{-1}$, using row vectors.
With uniform independent kernel input $U$, the transformed channel output
$UGG^{-1}+ZG^{-1}=U+T$ is uniform and independent of $(T,L)$.
Given the true input prefix and the transformed output, the corresponding
noise prefix is known. Thus
$$
 H_i=H(T_i\mid T_{<i},L),\qquad
 \sum_{i=1}^\ell H_i=H(Z\mid L)=\ell H.
$$
This uses the same additive reduction as
`2026-12-02-codex-open-codes.md`.

**Atypical probability.** Write $S=-\log_2\Pr(Z\mid L)$ for the surprisal of
the actual noise vector. It is a sum of independent single-use surprisals
of mean $H$. Each single-use surprisal $S_1$ satisfies
$\Pr(S_1>u\mid P)\le 2\cdot 2^{-u}$ for $u\ge0$, by summing the probabilities
of at most two outcomes with mass less than $2^{-u}$. Outcomes of probability
zero never occur. For a universal $t_0>0$ this tail bound implies a universal
bound on $\mathbb E[(S_1-H)^2 e^{t_0|S_1-H|}]$, by tail integration and
$0\le H\le1$. Taylor's formula gives
$\mathbb E e^{t(S_1-H)}\le e^{C t^2}$ for $|t|\le t_0$. Taking
$|t|=w/(4C\ell)$, for sufficiently large $\ell$, gives
$$
 \Pr(|S-\ell H|\ge w/2)\le 2e^{-c_0 w^2/\ell}=a_\ell
$$
for a universal $c_0>0$. The bound $a_\ell$ is smaller than every inverse
power of $\ell$ for fixed $\beta<1/2$.

**Prefixes below entropy.** Temporarily use $j=[\lfloor\ell H-w\rfloor]_0^\ell$.
The desired deficit is zero for $j=0$. Otherwise, conditional on label
vector $L=\lambda$, let $q_z$ be the subprobability obtained by discarding
noise words with mass greater than $2^{-\ell H+w/2}$. Write $d=\sum_z q_z$.
For each nonzero row $v$, $vG^{-1}$ is uniform on all nonzero rows. The map
$F_j(z)=(zG^{-1})_{1:j}$ therefore has collision probability at most $2^{-j}$
for any distinct words. If $q_G$ is the image subprobability, expanding its
squared norm and using the collision bound gives
$$
 \mathbb E_G\sum_x(q_G(x)-d2^{-j})^2\le \sum_z q_z^2
 \le 2^{-\ell H+w/2}.
$$
Consequently $\mathbb E_G B_G\le 2^{-w/4}/2$, where
$B_G=\mathbb E_L\|q_G-d\,\mathrm{Unif}_{2^j}\|_1/2$.
For every $G$, the full conditional total variation averaged over the labels
is at most $a_\ell+B_G$, by adding back the discarded mass and the same
mass of the uniform law. Markov's inequality gives
$B_G\le 2^{-w/8}$ except on a set of probability at most $2^{-w/8}/2$.
For distributions on $2^j$ points at total variation $v$, a maximal coupling
gives an entropy difference at most $h_2(v)+jv$. Apply this for each label
and use concavity of $h_2$. The deficiency
$j-H(T_{1:j}\mid L)$ is smaller than $\ell^{-M}$ for sufficiently large
$\ell$, uniformly in $W$.

**Prefixes above entropy.** Temporarily use $k=[\lceil\ell H+w\rceil]_0^\ell$.
The residual is zero for $k=\ell$. Otherwise, for each label vector, list
the words of probability at least $2^{-\ell H-w/2}$. The list has size at
most $2^{\ell H+w/2}$. Decode to the unique listed word with the observed
$F_k$ value whenever it exists. The true word is outside the list with
probability at most $a_\ell$. The expected probability $C_G$ that the true
word is listed but collides with another listed word is at most $2^{-w/2}$,
by summing the hash collision bound over the eligible competitors and then
averaging over the label and noise. Thus $C_G\le 2^{-w/8}$ except with
probability $2^{-3w/8}$. With such a kernel the list decoder has error at most
$a_\ell+2^{-w/8}$. Fano's inequality gives
$\sum_{i>k}H_i=H(Z\mid F_k(Z),L)\le h_2(P_{\rm e})+\ell P_{\rm e}
\le\ell^{-M}$ for sufficiently large $\ell$. The list decoder is used
only in this entropy estimate.

**One kernel for all channels.** Use the degradation brackets of
Wang–Guruswami, Section IV, in the following quantile form. A channel is
represented by the nondecreasing quantile function $x(u)$ of $h_2(P)$,
for $u\in(0,1)$. Split $(0,1)$ into $n=\lceil\ell^\beta\rceil$ equal
intervals. On each, round the essential infimum down and the essential
supremum up to multiples of $1/n$. The resulting step functions describe
an upgraded channel $W^+$ and a degraded channel $W^-$, respectively.
To see the order, couple the crossover labels by the shared quantile
variable. A receiver holding the smaller crossover label samples the
larger label from this coupling and flips its bit with probability
$(p_{\rm large}-p_{\rm small})/(1-2p_{\rm small})$. If both labels equal
$1/2$, no additional flip is required. This simulates the weaker channel.
The sum of the within-interval oscillations of $x$ is at most one, so
$H(W^-)-H(W^+)\le 3/n$. Each rounded sequence is nondecreasing, with $n$
entries in $n+1$ levels, giving at most $\binom{2n}{n}$ distinct endpoint
channels.

The union bound for the two prefix estimates on all endpoints costs at
most $\exp(O(\ell^\beta))$. The per-channel failure probability is at most
$2\cdot 2^{-w/8}$. Since $\beta<1/2$, the resulting failure probability is
$\exp(-\Omega(w))$. Physical degradation is preserved by every bit-channel
operation, applying the degradation independently to the physical outputs
and leaving the prefix alone. Use the upper bound on $1-H_i$ from $W^+$
and the upper bound on $H_i$ from $W^-$. Their entropy distances to $W$
are at most $3w/\ell$, so the prefix estimates imply Claim 1 with $4w$.
In particular the event of a good kernel is certified by a finite
intersection even though the conclusion holds for an infinite class.

### 2. Repeating the kernel and using the exact SC rule

Fix $1/\mu<\beta<1/2$. Choose $\alpha>0$ and $\gamma$ with
$1/\mu+\alpha<\gamma<\beta-4\alpha$. Use
$g(x)=(x(1-x))^\alpha$ and choose $M$ so large that
$(M-4)\alpha>1$. For the kernels in Claim 1, when
$\ell^{-4}\le H\le 1-\ell^{-4}$, all except at most $8w+2$ children
satisfy $\min(H_i,1-H_i)\le\ell^{-M}$. Since
$g(H)\ge 2^{-\alpha}\ell^{-4\alpha}$, this gives
$$
 \frac{\ell^{-1}\sum_i g(H_i)}{g(H)}
 =O(\ell^{-\beta+4\alpha}+\ell^{-(M-4)\alpha}).
$$

**Distances for both ends.** Choose a fixed integer $D>4+1/\alpha$,
and set $b=\lceil w\rceil$. Require that the span of the last
$\ell-b$ rows of $G$ and the span of the first $\ell-b$ columns of
$G^{-1}$ each have minimum nonzero Hamming weight at least $D$.
Each span of a uniform invertible matrix is uniformly distributed over
subspaces of its dimension. The probability of containing a fixed
nonzero vector is $(2^{\ell-b}-1)/(2^\ell-1)\le 2^{-b}$.
There are $\sum_{a=1}^{D-1}\binom{\ell}{a}$ vectors to exclude.
The two distance requirements and Claim 1 therefore hold together with
probability $1-\exp(-\Omega(w))$ for large $\ell$.

If $0<H\le\ell^{-4}$, put $z=Z(W)$ for the Bhattacharyya parameter. Use
$z^2\le H$ and $H_i\le Z(W_G^{(i)})$ (see Guruswami–Riazanov–Ye, (79)).
Writing $g_i$ for row $i$, expansion of the two mixture likelihoods and
$\sqrt{\sum a_u\sum b_v}\le\sum_{u,v}\sqrt{a_u b_v}$ gives
$$
 Z(W_G^{(i)})\le
 \sum_{v\in g_i+\operatorname{span}(g_{i+1},\ldots,g_\ell)}
 z^{\mathrm{wt}(v)} .
$$
For clarity, the prefix is summed over $2^{i-1}$ values, and for each
suffix in the first mixture the other suffix runs over the displayed
coset of word differences. The factor $2^{i-1}2^{\ell-i}$
cancels the bit-channel normalization $2^{-(\ell-1)}$.
Each paired likelihood overlap is $z^{\mathrm{wt}(v)}$ by memorylessness
and symmetry. For $i>b$ the coset lies in the specified suffix span and
excludes zero, giving
$$
 H_i\le\sum_{a\ge D}\binom{\ell}{a}z^a
 \le 2(\ell\sqrt H)^D\le 2\ell^{4-D}H.
$$
Here $\ell\sqrt H\le\ell^{-1}$ and the last inequality uses $D\ge2$.
For the first $b$ positions use $H_i\le\ell H$ by conservation.

If $0<I=1-H\le\ell^{-4}$, let $k_0=\ell-b$ and
$\rho=\mathbb E[(1-2P)^2]\le 2\ln(2)I\le2I$.
The first inequality follows by integrating
$1-h_2((1-r)/2)\ge r^2/(2\ln 2)$, which follows from the second
derivative $1/(\ln(2)(1-r^2))$. Conditional on the labels, the Fourier
coefficient of $F_{k_0}(Z)$ at a nonzero character is a product of the
biases $1-2P_j$ on the corresponding column combination. Parseval on
$\mathbb F_2^{k_0}$ and $\ln t\le t-1$ bound the average relative
entropy to uniform, in bits, by
$$
 \begin{aligned}
 \sum_{i\le k_0}(1-H_i)
 &\le \frac{1}{\ln 2}
    \sum_{v\ne0\,\text{in column span}}\rho^{\mathrm{wt}(v)} \\
 &\le \frac{2}{\ln 2}(2\ell I)^D
 \le \frac{2^{D+1}}{\ln 2}\ell^{4-3D} I .
 \end{aligned}
$$
In the first line, averaging a squared Fourier coefficient gives
$\rho^{\mathrm{wt}(v)}$ by independence of the labels. The geometric
bound in the second line holds since $2\ell I\le2\ell^{-3}$.
Each of the first $k_0$ deficits is bounded by the sum. The last $b$
deficits are at most $\ell I$ each.

In both end regimes $g(H)\ge 2^{-\alpha}\min(H,1-H)^\alpha$. Substituting
the preceding estimates bounds the ratio by
$O(\ell^{-\beta+\alpha}+\ell^{-(D-4)\alpha})$.
At $H=0$ or $H=1$ every child has the same endpoint entropy by
conservation. Altogether the same $G$ satisfies
$$
 \ell^{-1}\sum_i g(H_i)\le\ell^{-\gamma}g(H)
$$
on every finite-output BMS channel for sufficiently large $\ell$.

**Iteration and decoding.** Bit-channels are again BMS by linearity and
the input-flip symmetry. The leaf bit-channels of this recursion are the
bit-channels for lexicographically ordered $G^{\otimes m}$. To check the
order, split the input into $\ell$ rows of length $\ell^{m-1}$ and encode
each row by $G^{\otimes(m-1)}$. Then encode across rows with $G$ in each
column. Earlier rows in SC order provide the column prefixes. Each later
row is summed over uniformly, and its row transform is invertible, so
its column symbols are independent uniforms. The current row thus sees
independent copies of one $G$ bit-channel followed by its own row transform.
Induction gives the claimed leaf identification with no change to the
future-bit summation.

For a uniformly chosen depth-$m$ leaf, write its entropy as $H_m$.
Conservation gives $\mathbb E(1-H_m)=I(W)$ and contraction gives
$\mathbb E g(H_m)\le N^{-\gamma}g(H)$. Set $t=\eta/N$, which is less than
$1/2$ for $m\ge1$. Markov's inequality gives
$$
 \Pr(t<H_m<1-t)\le (2/\eta)^\alpha N^{-\gamma+\alpha}.
$$
Consequently the fraction of leaves of entropy at most $t$ is at least
$I(W)-t-(2/\eta)^\alpha N^{-\gamma+\alpha}$, by splitting the expectation
of $1-H_m$ into the three regions. Use these leaves as information
positions and set the other input bits to zero. The genie-aided error on
each information position is exactly the uniform-input bit-channel MAP
error averaged over ties. Indeed, by output translation, the strict
wrong-decision and tie probabilities with the true prefix do not depend
on the transmitted full vector. The deterministic rule decides zero on
ties, so the uniform information bit supplies the factor $1/2$.
Thus averaging over the actual code gives the same genie-aided error as
averaging over all full input vectors. For binary posterior error $q\le1/2$,
$h_2(q)\ge 2q$ by concavity, so each genie-aided error is at most $t/2$.
The first actual SC error must occur at a genie-aided error, giving block
error at most $Nt/2\le\eta$. The resulting rate bound gives Claim 2 with
$c_\eta=\eta+(2/\eta)^\alpha$, since $\gamma-\alpha>1/\mu$.

## Verification

The mathematical statement of Claim 2 implies
`InfoTheory.Problems.PolarCodeScalingExponent.Statement` by taking
$\mu=2+\varepsilon$, $W=\mathrm{BSC}(p)$ and $m_0=1$. The finite
check linked below tests the hash collision bound, the averaging
identity for subprobabilities, both distance-bound orientations and the
SC tie and tensor conventions. It passed 885 hash, 1,512 distance and
210 tensor and SC checks under Python 3 using exact rational arithmetic.
These checks verify finite identities used in the proof.

I checked the author version of Wang–Guruswami (2024 posting of the 2023
conference work), particularly Sections II–IV and the conclusion, and
the revised Guruswami–Riazanov–Ye author version, particularly Sections
2, 5, 8 and 9. The former budgets random-kernel failures using Markov's
inequality on the entire entropy estimate. Its rate-dependent bad
probability has exponent of order $\ell^{1-2\beta}$ in the present
notation and yields one kernel for exponents approaching three. Claim 1
strengthens the probability to $\exp(-\Omega(\ell^{1-\beta}))$ outside
an entropy window of comparable order. The latter uses channel-dependent
kernels in the interior and the Arıkan tensor power at the ends.
The distance conditions above apply at both ends to the same kernel
selected for the interior. Earlier BEC results already obtain exponents
arbitrarily close to two with a fixed kernel.

I searched for fixed single binary kernels with near-two BMS scaling,
for later results citing Wang–Guruswami's kernel count, and for leftover
hashing proofs of uniform BMS scaling. I found no primary source giving
Claim 2. The hashing, support truncation and channel brackets are standard
ingredients. The priority claim here is limited to the simultaneous
estimate and its use with a single kernel. This attempt has no Lean
certificate or expert review. It makes no claim that a finite kernel
attains exponent exactly two or that the selected kernel is practically small.

## Dead ends

Applying Markov to the total entropy deficit, including the atypical
probability, yields a failure estimate of order
$\exp(-\Omega(w^2/\ell))$. With the quantile brackets this competes with
$\exp(O(\ell^\beta))$, restricting the argument to $\beta<1/3$.
Using convex-order brackets of the conditional reliability laws could
reduce the size of the cover, but would leave a positive power of
$\ell$ in its log size. That approach alone does not reach
$\beta\uparrow1/2$ by the same tail estimate. In the proof above the
cutoff is applied to conditional word probabilities, allowing the
atypical mass to be bounded before averaging over kernels.

## References

- `2026-12-02-codex-open-codes.md`, transformed-noise formulation and exact SC success as a path event.
- [Check the finite identities](code/check_fixed_kernel.py).
- E. Arıkan, “Channel polarization,” *IEEE Trans. Inf. Theory*, 2009.
  [Author version](https://arxiv.org/abs/0807.3917).
- H.-P. Wang and V. Guruswami, “How many matrices should I prepare to polarize channels optimally fast?,” *Proc. IEEE ISIT*, 2023, pp. 1556–1561.
  [Author version](https://arxiv.org/abs/2405.16360).
- V. Guruswami, A. Riazanov, and M. Ye, “Arıkan meets Shannon,” *IEEE Trans. Inf. Theory*, 68(5):2877–2919, 2022.
  [Revised author version](https://arxiv.org/abs/1911.03858).
- A. Fazeli, H. Hassani, M. Mondelli, and A. Vardy, “Binary linear codes with optimal scaling,” *IEEE Trans. Inf. Theory*, 2021.
  [Author version](https://arxiv.org/abs/1711.01339).
- N. Goela and M. Raginsky, “Channel polarization through the lens of Blackwell measures,” *IEEE Trans. Inf. Theory*, 2020.
  [Author version](https://arxiv.org/abs/1809.05073).
