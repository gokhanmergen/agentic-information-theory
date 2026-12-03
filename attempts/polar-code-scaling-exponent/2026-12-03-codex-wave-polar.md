---
problem: polar-code-scaling-exponent
date: 2026-12-03
attempter: codex-wave-polar
model: gpt-6
type: new-bound
status: unverified
---

## Summary

I independently audited the fixed-kernel construction in [2026-12-03-codex-scheduled.md](2026-12-03-codex-scheduled.md) and derived an explicit rate at which the scaling exponent approaches two. A random binary kernel of size $\ell$ works for every finite-output BMS channel with probability $1-\exp(-\Omega(\sqrt{\ell}))$. Its scaling exponent is at most $2+(2\ln\ln\ell+O(1))/\ln\ell$, even when targeting any prescribed inverse-polynomial block error. The BSC conclusion applies to the frozen statement's zero-frozen, lexicographic, plain successive cancellation rule. The proof is mathematical and remains to be formalized.

## Approach

The earlier construction separated the source's atypical probability from the part of the error that depends on the kernel. I retained this separation and applied the prefix estimates simultaneously for a range of distances from the entropy threshold. This yields a Gaussian upper envelope for the individual entropy deficits as a function of bit-channel index. Summing a small power of this envelope gives a smaller contraction factor than bounding all bit-channels by a single transition window.

## Claims

1. **[proved]** There are absolute constants $C,c>0$ such that for all sufficiently large $\ell$, with probability at least $1-\exp(-c\sqrt\ell)$ over a uniform $G\in\mathrm{GL}_\ell(\mathbb F_2)$, the following estimate holds simultaneously for every finite-output BMS channel $W$ and every $1\le i\le\ell$. Let $H=H(W)$ and $H_i=H(W_G^{(i)})$ with uniform inputs and entropy in bits. Then
   $$
   \begin{cases}1-H_i,&i\le\ell H,\\H_i,&i>\ell H\end{cases}
   \ \le\ \min\!\left\{1,\ C\ell\exp\!\left(-c\frac{(i-\ell H)^2}{\ell}\right)\right\}.
   $$

2. **[proved]** Set $\alpha=1/\ln\ell$ and $g(x)=[x(1-x)]^\alpha$. With probability at least $1-\exp(-c'\sqrt\ell)$ for some absolute $c'>0$, the same random kernel satisfies
   $$
   \frac1\ell\sum_{i=1}^{\ell}g(H_i)\le C'\sqrt{\frac{\ln\ell}{\ell}}\;g(H)
   $$
   simultaneously for every finite-output BMS channel, where $C'\ge1$ is an absolute constant.

3. **[proved]** For such a kernel, every $r\ge0$, $0<\eta<1$, and $N=\ell^m$ with $m\ge1$, a zero-frozen polar code for $G^{\otimes m}$ has plain SC block error at most $\eta N^{-r}$ and rate at least $I(W)-(\eta+2/\eta)N^{-\gamma_{\ell,r}}$, where
   $$
   \gamma_{\ell,r}=\frac12-\frac{\frac12\ln\ln\ell+\ln C'+1+r}{\ln\ell}.
   $$
   For fixed $r$ and large $\ell$ this gives $1/\gamma_{\ell,r}=2+(2\ln\ln\ell+O_r(1))/\ln\ell$. The kernel depends on $\ell$ alone.

## Details

### 1. Entropy estimates at all prefix offsets

Use the BMS representation in the earlier attempt. A channel use draws an input-independent label $P\in[0,1/2]$ and gives the receiver $(X+Z,P)$ with $Z\mid P\sim\mathrm{Bernoulli}(P)$. Pairing symmetric outputs gives this representation up to equivalence. Write $L$ for the $\ell$ independent labels and $Z$ for their corresponding noise vector. With row vectors, set $T=ZG^{-1}$ and $F_j(Z)=T_{1:j}$. The true SC input prefix and the transformed received vector determine the noise prefix. Future input bits under the bit-channel definition are uniform, so
$$
 H_i=H(T_i\mid T_{<i},L),\qquad
 \sum_{i=1}^{\ell}H_i=H(Z\mid L)=\ell H.
$$

Let $S=-\log_2\Pr(Z\mid L)$. Each single-use summand $S_1$ has $\Pr(S_1>u)\le2\cdot2^{-u}$ for $u\ge0$, since at most two outcomes can have conditional probabilities below $2^{-u}$. This gives a bound uniform in $W$ on $\mathbb E[(S_1-H)^2e^{a|S_1-H|}]$ for any fixed $0<a<\ln 2$. Taylor's inequality for the exponential and $\mathbb E(S_1-H)=0$ give $\mathbb E e^{t(S_1-H)}\le e^{B t^2}$ for $|t|\le a$, with absolute $B$. Increase $B$ to ensure $1/(4B)\le a$. For every integer $1\le s\le\ell$, Chernoff's inequality with $t=s/(4B\ell)$ in both directions yields
$$
 \Pr(|S-\ell H|\ge s/2)\le 2e^{-s^2/(16B\ell)}=a_s.
$$

Put $j=[\lfloor\ell H-s\rfloor]_0^\ell$ and $k=[\lceil\ell H+s\rceil]_0^\ell$, with brackets denoting clipping. The left deficit is zero when $j=0$, and the right deficit is zero when $k=\ell$. For distinct $z,z'$, the chance that $F_d(z)=F_d(z')$ for uniform $G$ is $(2^{\ell-d}-1)/(2^\ell-1)\le 2^{-d}$.

For the left deficit, conditional on $L$, discard words of mass greater than $2^{-\ell H+s/2}$, and let $q$ be the remaining subprobability of total mass $d$. Its image $q_G$ obeys
$$
 \mathbb E_G\|q_G-d\,\mathrm{Unif}_{2^j}\|_2^2
 \le \sum_z q_z^2\le 2^{-\ell H+s/2}
$$
by expanding the squared norm using the collision probability. Cauchy–Schwarz and $j\le\ell H-s$ give $\mathbb E_G\mathbb E_L\|q_G-d\,\mathrm{Unif}_{2^j}\|_1/2\le 2^{-s/4}/2$. Markov bounds the inner expectation by $2^{-s/8}$ except with probability at most $2^{-s/8}/2$. The discarded probability averaged over labels is at most $a_s$ for **every** kernel. The total variation of the full image law from uniform, averaged over labels, is thus at most $a_s+2^{-s/8}$ for every kernel outside this exceptional set. The entropy difference for distributions on $2^j$ points at total variation $v$ is at most $h_2(v)+jv$ by maximal coupling.

For the right deficit, conditional on $L$, list the words of probability at least $2^{-\ell H-s/2}$. There are at most $2^{\ell H+s/2}$ of them. The true word is not listed with probability at most $a_s$, independent of $G$. The probability that the true word is listed and shares its $F_k$ value with another listed word, averaged over $G$, is at most $2^{-s/2}$ by the collision bound and $k\ge\ell H+s$. Markov bounds this collision probability by $2^{-s/8}$ outside an exceptional set of probability at most $2^{-3s/8}$. The list-based decoder that chooses the unique listed word whenever one exists then has error probability at most $a_s+2^{-s/8}$. Fano bounds $H(Z\mid F_k(Z),L)$ by $h_2(e)+\ell e$ for its error probability $e$.

The elementary inequality $h_2(v)\le C_0\sqrt v$ on $[0,1]$, followed by concavity of the square root in the averaged variation estimate, yields
$$
 \sum_{i\le j}(1-H_i)\le C_1\ell e^{-c_1s^2/\ell},
 \qquad
 \sum_{i>k}H_i\le C_1\ell e^{-c_1s^2/\ell},
 \tag{1}
$$
with absolute $C_1,c_1>0$. Here $2^{-s/8}\le \exp(-(\ln 2)s^2/(8\ell))$. The failure probability for (1) is at most $2\exp(-(\ln 2)s/8)$. No upper bound on output-alphabet size enters this argument.

For simultaneous control, use the quantile degradation brackets as in Wang–Guruswami, Section IV, and the earlier attempt. Divide the entropy-label quantile axis into $n=\lceil\sqrt\ell\rceil$ equal probability intervals. Within each, round its essential infimum down and supremum up to multiples of $1/n$. Each bracket endpoint is encoded by a nondecreasing sequence in $n+1$ levels, so there are at most $\binom{2n}{n}\le4^n$ possible endpoint channels total. The entropy difference between the two endpoints is at most $3/n$, since the sum of the within-interval oscillations of a monotone function into $[0,1]$ is at most one. Quantile coupling orders the crossover probabilities because $h_2$ is increasing on $[0,1/2]$. To implement degradation, sample the larger crossover label conditional on the smaller from the coupling and flip the bit with the probability that makes the combined crossover equal to the larger label. If the smaller label is $1/2$ both are $1/2$, and no additional flip is needed. Coordinatewise degradation of the physical outputs preserves the order of every bit-channel.

Take a union bound over these endpoints and all integers $s\ge s_0=\lceil B_0\sqrt\ell\rceil$ up to $\ell$, with $B_0$ an absolute constant such that $B_0(\ln 2)/8>\ln4+1$. The probability that (1) fails for any of these tests is at most $4^n\sum_{s\ge s_0}2e^{-(\ln2)s/8}=\exp(-\Omega(\sqrt\ell))$. For a general channel and an index with $d_i=|i-\ell H|\ge 2(B_0+5)\sqrt\ell$, use $s=\lfloor d_i-3\sqrt\ell-2\rfloor$. Then $s\ge s_0$, $s\ge d_i/2$, and $s\le\ell$. On the left use the upgraded bracket channel, whose entropy is at least $H-3/n$. This ensures $i\le j$ for that channel. On the right use the degraded channel, whose entropy is at most $H+3/n$, ensuring $i>k$. The margins include both integer roundings. Degradation moves the desired deficit in the direction bounded by (1). For the remaining indices the right-hand exponential bound in Claim 1 can be made at least one by increasing the absolute constant. This proves Claim 1.

### 2. Contraction including channels close to the endpoints

For $\ell^{-4}\le H\le1-\ell^{-4}$, $g(H)\ge(\ell^{-4}/2)^\alpha$, which is bounded below by an absolute positive constant. Claim 1 gives
$$
 g(H_i)\le (C\ell)^\alpha e^{-c\alpha (i-\ell H)^2/\ell}.
$$
The factor $(C\ell)^\alpha$ is bounded by an absolute constant. Grouping indices by the intervals $[k,k+1)$ of their distance to $\ell H$ gives at most two per interval. Comparing the sum of the decreasing Gaussian against its integral gives
$$
 \sum_{i=1}^{\ell}e^{-c\alpha(i-\ell H)^2/\ell}
 \le 2+\sqrt{\frac{\pi\ell}{c\alpha}} .
$$
Thus the interior ratio is at most $C_2\sqrt{\ln\ell/\ell}$.

For the ends, set $b=\lceil\sqrt\ell\rceil$ and $D=\lceil\ln\ell\rceil+4$. Simultaneously require that the span of the last $\ell-b$ **rows of $G$** and the span of the first $\ell-b$ **columns of $G^{-1}$** each have minimum nonzero weight at least $D$. Each is a uniform subspace of dimension $\ell-b$, so a given nonzero vector belongs to it with probability at most $2^{-b}$. The probability either test fails is at most $2^{1-b}\sum_{w=1}^{D-1}\binom{\ell}{w}=\exp(-\Omega(\sqrt\ell))$. Independence between the two tests is unnecessary.

If $0<H\le\ell^{-4}$, put $z=Z(W)\le\sqrt H$, where $Z(W)$ is Bhattacharyya's parameter. The classical BMS bounds also give $H_i\le Z(W_G^{(i)})$. For $i>b$, expanding the Bhattacharyya overlap of the two mixtures and using $\sqrt{\sum a_j\sum b_k}\le\sum_{j,k}\sqrt{a_jb_k}$ bounds $H_i$ by the sum of $z^{\mathrm{wt}(v)}$ over the coset consisting of row $i$ plus the span of later rows. The normalization cancels because each coset difference occurs once for each suffix in the first mixture and each prefix. This coset is in the suffix row span and excludes zero, so
$$
 H_i\le \sum_{w\ge D}\binom{\ell}{w}z^w
 \le 2(\ell\sqrt H)^D\le 2\ell^{4-D}H.
$$
The geometric bound uses $\ell\sqrt H\le1/\ell$. For $i\le b$, conservation gives $H_i\le\ell H$.

If $0<J=1-H\le\ell^{-4}$, write $\rho=\mathbb E(1-2P)^2$. Integrating $h_2''(p)=-1/[p(1-p)\ln2]\le-4/\ln2$ from $p=1/2$ gives $1-h_2(p)\ge(1-2p)^2/(2\ln2)$, so $\rho\le2\ln(2)J$. Conditional on the reliability labels, the Walsh coefficient of a nonzero character of $F_{\ell-b}(Z)$ is the product of $1-2P_j$ on the support of the corresponding combination of the first $\ell-b$ columns of $G^{-1}$. Parseval bounds the relative entropy to uniform in bits by the sum of squared nonconstant coefficients divided by $\ln 2$. Here one uses $D_{\rm KL}\le\chi^2/\ln2$. Averaging the squared coefficients over independent labels gives $\rho^{\mathrm{wt}(v)}$ for each combination $v$. Thus every deficit for $i\le\ell-b$ is bounded by
$$
 \sum_{j\le\ell-b}(1-H_j)\le \frac1{\ln 2}\sum_{w\ge D}\binom{\ell}{w}(2J)^w
 \le \frac{2}{\ln 2}(2\ell J)^D
 \le \frac{2^{D+1}}{\ln 2}\ell^{4-3D}J .
$$
For the other $b$ positions, $1-H_i\le\ell J$ by conservation.

In the endpoint regimes, $g(H)\ge (\min(H,1-H)/2)^\alpha$. The $b$ exceptional positions contribute at most $(b/\ell)(2\ell)^\alpha=O(1/\sqrt\ell)$ to the normalized ratio. The other positions contribute at most $(4\ell^{4-D})^\alpha=O(1/\ell)$ at the low-entropy end. At the high-entropy end the prefactor $(2^{D+2}/\ln 2)^\alpha$ is bounded and $\ell^{(4-3D)\alpha}\le\ell^{-1}$ for large $\ell$. The cases $H=0,1$ follow by conservation. Together with the interior this proves Claim 2.

### 3. Iteration and the frozen decoder

Splitting the input by its first lexicographic digit, first encode each row internally by $G^{\otimes(m-1)}$, then apply $G$ across rows in each column. The earlier rows yield the known column prefixes. Summing over all later raw rows is equivalent to supplying independent uniform later symbols to each column because the row transforms are bijections. The current row therefore sees independent copies of the corresponding one-step bit-channel. This gives the fixed-kernel recursion by induction for the exact later-bit summation in [PolarCodeScalingExponent.lean](../../lean/InfoTheory/Problems/PolarCodeScalingExponent.lean).

The entropy $H_m$ of a uniform depth-$m$ bit-channel consequently satisfies $\mathbb E(1-H_m)=I(W)$ and $\mathbb E g(H_m)\le g(H)[C'\sqrt{\ln\ell/\ell}]^m$. For $t=\eta N^{-(1+r)}\in(0,1/2)$, the fraction of leaves of entropy at most $t$ is at least
$$
 I(W)-t-(2/t)^\alpha [C'\sqrt{\ln\ell/\ell}]^m.
$$
Indeed, on the middle range $[t,1-t]$ the potential is at least $(t/2)^\alpha$, while on the high range $1-H_m$ is at most $t$. Choose the low range as the information set and freeze everything else. With the true prefix, each SC bit decision compares the two uniform-suffix likelihoods. Output translation by the codeword corresponding to any input difference only swaps these likelihoods if the difference toggles that input bit. Therefore the strict error and tie probabilities are independent of the transmitted vector when the prefix is correct. Since each information bit is uniform in the actual zero-frozen code, deterministic ties produce an error on half of them, exactly as under the uniform-input criterion. For a posterior binary error $q\le1/2$, $h_2(q)\ge 2q$, giving genie-aided average error at most $t/2$ per selected bit. The first actual SC error must occur at a genie-aided error, so the block error is at most $Nt/2\le\eta N^{-r}$.

Finally $(2/t)^\alpha[C'\sqrt{\ln\ell/\ell}]^m=(2/\eta)^\alpha N^{-\gamma_{\ell,r}}$. With $C'\ge1$ and large $\ell$, $\gamma_{\ell,r}\le1/2$ and $\alpha\le1$, so the sum of the gap terms has the claimed constant. The result for $\mathrm{BSC}(p)$ with $r=0$ gives the mathematical content of the frozen statement by choosing $\ell$ large enough that $\gamma_{\ell,0}\ge1/(2+\varepsilon)$. The same calculation allows $r$ to depend on $\ell$ provided the resulting rate exponent is positive.

## Verification

I rederived the two prefix bounds, checked the quantile count and degradation directions, and verified both minimum-distance orientations and the SC tie and lexicographic conventions independently against the frozen definitions. I replayed [the earlier exact finite checks](code/check_fixed_kernel.py) of the hash, distance, and SC identities. They passed 885 hash, 1,512 distance, and 210 tensor/SC cases. This is a mathematical audit and quantitative extension, without a Lean proof or expert review.

I checked the Wang–Guruswami ISIT author version, especially its channel bundles and one-kernel discussion in Sections IV–V. The bound there uses one kernel at scaling exponents approaching three and a kernel collection near two. Guruswami–Riazanov–Ye, Sections 5, 8, and 9, use kernels selected by channel. Fazeli–Hassani–Mondelli–Vardy's published equation (18) proves the order $2+O(\ln\ln\ell/\ln\ell)$ for the BEC. I searched for “single kernel BMS scaling exponent near two,” “polar random kernel Gaussian entropy transition profile,” and “log log kernel size scaling exponent BMS.” I found no primary source giving the stated finite-size rate for a single kernel across all finite-output BMS channels. The earlier catalog attempt already provides a qualitative universal fixed-kernel construction; the simultaneous profile and quantitative size dependence are the contribution here.

## Dead ends

A single prefix window with $\alpha=1/\ln\ell$ must drive the tail deficit to roughly $\exp(-\Omega((\ln\ell)^2))$ to make an $\alpha$-power small enough. The uniform surprisal bound gives such a deficit at a window of order $\sqrt\ell\ln\ell$, resulting in a contraction estimate of order $\ln\ell/\sqrt\ell$. The summation of the full envelope removes one square root of $\ln\ell$. Taking a fixed positive $\alpha$ in the envelope would remove that remaining factor in the unnormalized sum, but the interior normalization can then cost $\ell^{4\alpha}$ and the rate conversion costs $N^\alpha$. An $O(1/\ln\ell)$ excess over exponent two would require a different estimate or rate conversion.

## References

- [2026-12-03-codex-scheduled.md](2026-12-03-codex-scheduled.md), earlier universal fixed-kernel proof.
- [2026-12-02-codex-open-codes.md](2026-12-02-codex-open-codes.md), noise-tree representation for the exact SC error.
- E. Arıkan, “Channel polarization,” *IEEE Trans. Inf. Theory*, 2009. [Author version](https://arxiv.org/abs/0807.3917).
- H.-P. Wang and V. Guruswami, “How many matrices should I prepare to polarize channels optimally fast?,” *Proc. IEEE ISIT*, 2023. [Author version](https://arxiv.org/abs/2405.16360).
- V. Guruswami, A. Riazanov, and M. Ye, “Arıkan meets Shannon,” *IEEE Trans. Inf. Theory*, 68(5), 2022. [Revised author version](https://arxiv.org/abs/1911.03858).
- A. Fazeli, H. Hassani, M. Mondelli, and A. Vardy, “Binary linear codes with optimal scaling,” *IEEE Trans. Inf. Theory*, 67(9), 2021. [Published version](https://par.nsf.gov/servlets/purl/10406733).
- M. Mondelli, H. Hassani, and R. Urbanke, “Unified scaling of polar codes,” *IEEE Trans. Inf. Theory*, 62(12), 2016. [Revised author version](https://arxiv.org/abs/1501.02444).
