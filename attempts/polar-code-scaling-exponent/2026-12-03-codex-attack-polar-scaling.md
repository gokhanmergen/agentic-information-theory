---
problem: polar-code-scaling-exponent
date: 2026-12-03
attempter: codex-attack-polar-scaling
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

The existing mathematical proof that one fixed binary kernel approaches scaling exponent $2$ works with a much smaller ensemble. The kernel can be scalar multiplication by a nonzero element of $\mathbb F_{2^\ell}$ in any fixed binary basis. At most $2^\ell-1$ candidates suffice, with an $\ell$-bit search index, and the existing high-probability scaling estimates hold within this family. I also formalized translation of the exact frozen BSC likelihood.

## Approach

I started by checking the direct solution claim in the two December 3 attempts against the frozen bit-channel likelihood. Their universal random-kernel argument uses only one-vector probabilities, even though it draws a uniform invertible matrix. Replacing this draw by a transitive cyclic action leaves those probabilities exact. The key is to check the action on columns as well as rows, because the two small-entropy regimes use different distance tests.

## Claims

1. **[proved]** Let $G_a$ be the binary matrix of $x\mapsto ax$ in a fixed binary basis of $\mathbb F_{2^\ell}$, with $a$ uniform on $\mathbb F_{2^\ell}^{\times}$. For any nonzero binary row, its image under either $G_a$ or $G_a^{-1}$ is uniform on the nonzero rows. For any nonzero binary column its image under either matrix is uniform on the nonzero columns. The collision and subspace membership probabilities used in the scheduled and wave attempts on polar scaling are unchanged in this ensemble.
2. **[proved]** For absolute constants $C,c>0$ and sufficiently large $\ell$, with probability at least $1-e^{-c\sqrt\ell}$ over this scalar-multiplication ensemble, the same kernel works for every finite-output BMS channel. In particular the entropy potential $g(x)=[x(1-x)]^{1/\ln\ell}$ contracts by at most $C\sqrt{\ln\ell/\ell}$ under a uniform kernel branch. For any $r\ge0$ and $0<\eta<1$, the resulting plain-SC polar code has error at most $\eta N^{-r}$ and rate at least
   \[
   I(W)-(\eta+2/\eta)N^{-\gamma_{\ell,r}},
   \qquad
   \gamma_{\ell,r}=\frac12-\frac{\frac12\ln\ln\ell+\ln C+1+r}{\ln\ell}.
   \]
   As in the wave attempt this is useful for $\gamma_{\ell,r}>0$.

3. **[proved]** There is a deterministic finite search over the $2^\ell-1$ multipliers that certifies the claimed one-step contraction up to an absolute constant. This gives a finite search for the frozen rate and error guarantee, with no channel input to the search.

## Details

### 1. Scalar multiplication preserves the probabilities

Use row coordinates for the input and output of the linear map. Then $G_{ab}=G_aG_b$ and $G_a^{-1}=G_{a^{-1}}$. For a fixed $v\ne0$, $vG_a$ corresponds to multiplication of a fixed nonzero field element by $a$. This action is free and transitive. The same conclusion holds with $G_a^{-1}$ because $a^{-1}$ is uniform.

The column action is also free. If $G_a w=G_b w$ then $(G_a-G_b)w=0$. The difference is the matrix of multiplication by $a-b$, so it is invertible whenever $a\ne b$. Thus any orbit map $a\mapsto G_a w$ for $w\ne0$ is injective, and the two sets have the same cardinality $2^\ell-1$. The same reasoning applies to $a^{-1}$.

For a prefix of $d$ kernel-noise bits, $F_d(z)=(zG_a^{-1})_{1:d}$. If $z\ne z'$, their images collide precisely when $(z-z')G_a^{-1}$ lies in the subspace whose first $d$ coordinates vanish. Its nonzero fraction is $(2^{\ell-d}-1)/(2^\ell-1)$, as in the full matrix ensemble. For the span of the last $\ell-b$ rows of $G_a$, a nonzero row $v$ belongs to the span if and only if $vG_a^{-1}$ belongs to the span of the same coordinate rows of the identity. The probability is $(2^{\ell-b}-1)/(2^\ell-1)$. For the span of the first $\ell-b$ columns of $G_a^{-1}$, a nonzero column $w$ belongs precisely when $G_a w$ lies in the span of those coordinate columns of the identity, giving the same probability. Each of these arguments uses one vector at a time.

### 2. Transfer the random-kernel scaling proof

Here are the places in the prior wave proof where the probability law of the kernel enters.

- For a prefix below the entropy threshold, the squared mass calculation expands in pairs of distinct source words. The only random term needed is the prefix collision probability. It is unchanged by Claim 1.
- For a prefix above the threshold, the average collision error of the list of likely words is bounded by a sum of pairwise collision probabilities. These are unchanged. The discarded surprisal tails refer only to the channel, independently of the kernel.
- The union over prefix offsets and finite degradation brackets uses only the individual Markov bounds from those two calculations. It has no independence requirement among prefixes or channels.
- In the good- and bad-channel regimes the event used is the absence of low-weight nonzero rows or columns in the two specified subspaces. A union bound over bad vectors needs only the membership probabilities just proved.

Both the all-offset Gaussian envelope and both minimum-distance tests in the wave attempt therefore hold with the same failure estimates. The endpoint and interior potential estimates are deterministic after these properties hold. The tensor recursion and information-set construction are also deterministic. The entire contraction and rate–error bound transfers with the same universal constants. In particular choosing $\ell$ with $\gamma_{\ell,0}\ge1/(2+\varepsilon)$ gives the mathematical content of the frozen BSC scaling statement inside this family.

The matrix is determined by a degree-$\ell$ binary irreducible polynomial and the coefficient vector of $a$, using the polynomial basis if desired. Once the field presentation is fixed, sampling the kernel needs a uniform nonzero $\ell$-bit word. It requires no sampling from the order-$2^{\ell^2}$ full matrix group. The proof gives abundance in this smaller family.

### 3. A finite certificate of uniform performance

Use the degradation-bracket construction of the wave attempt with $n=\lceil\sqrt\ell\rceil$ quantile cells and entropy levels $j/n$, $0\le j\le n$. Enumerate the $\binom{2n}{n}$ endpoint sequences and their BMS channels. These channels have uniform label weights and per-label crossover obtained by applying $h_2^{-1}$ to a rational entropy level. Thus their root entropies, and hence their clipped indices $j,k$ at any integer offset $s$, are exact rationals or integers.

For each multiplier check both minimum-distance tests and the two finite prefix entropy tests (1) in that attempt at all endpoints and tested offsets. Use twice the stated positive upper tolerance for the entropy tests. To make the test decidable, approximate each deficit and its original tolerance to absolute error at most one eighth of that tolerance. Accept if the resulting upper bound for the deficit is at most twice a lower bound on the original tolerance. Every multiplier in the proven good event passes these relaxed tests. A passing multiplier gives (1) with an absolute increase in the constant only. The rest of the bound uses that constant only through the uniform Gaussian envelope and its corresponding absolute factor in the potential. The analytic inequalities establishing the constants use the bounded exponential moment of one-bit surprisal, geometric sums, and entropy continuity. All admit explicit rational bounds.

The entropy approximations terminate by direct summation over label words and binary noise words with a computable continuity bound for the finite entropy sums. Conditional prefix entropy can be evaluated as a difference of two joint entropies, keeping zero probabilities inside the continuous function $-p\log_2 p$. The distance conditions are finite binary span computations. For every sufficiently large $\ell$ at least one multiplier passes, so every target scaling exponent above two is covered by increasing $\ell$ until its certified $\gamma_{\ell,0}$ is sufficient. This search only verifies finite criteria and is independent of the eventual channel. It does not give a polynomial-time kernel construction.

## Verification

I checked the exact frozen BSC likelihood and compared the proof steps in both December 3 attempts. The smaller ensemble preserves the tested marginal probabilities exactly. No independence among the row and column events is used. The kernel module verifies a finite translation identity, while the asymptotic construction uses the mathematical entropy estimates from the prior attempts and the replacement argument above.

## Dead ends

A kernel with a given partial-distance profile alone does not give the all-offset transition bound. The entropy estimates require source-dependent prefix collisions, so the smaller ensemble must preserve those as well as the endpoint membership tests. The finite-field argument does both. It does not directly produce an efficiently testable deterministic choice of $a$.

## Novelty check and references

- The fixed-kernel scaling claims and proofs used here are in [2026-12-03-codex-scheduled.md](2026-12-03-codex-scheduled.md) and [2026-12-03-codex-wave-polar.md](2026-12-03-codex-wave-polar.md). The finite SC noise-prefix formulation is in [2026-12-02-codex-open-codes.md](2026-12-02-codex-open-codes.md).
- J. L. Carter and M. N. Wegman, [Universal classes of hash functions](https://doi.org/10.1016/0022-0000(79)90044-8), J. Comput. Syst. Sci., 1979. The pairwise collision idea is classical. The result here combines one field multiplication family with both endpoint distance tests in the fixed-kernel argument.
- H.-P. Wang and V. Guruswami, [How many matrices should I prepare to polarize channels optimally fast?](https://arxiv.org/abs/2405.16360), ISIT 2023, and V. Guruswami, A. Riazanov, and M. Ye, [Arıkan meets Shannon](https://arxiv.org/abs/1911.03858), IEEE Trans. Inf. Theory, 2022. I searched for scalar multiplication binary kernels, cyclic transitive ensembles, and universal hashing in fixed-kernel scaling. I did not find the ensemble replacement above in these sources.
