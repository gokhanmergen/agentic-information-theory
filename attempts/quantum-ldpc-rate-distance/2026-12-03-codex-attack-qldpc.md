---
problem: quantum-ldpc-rate-distance
date: 2026-12-03
attempter: codex-attack-qldpc
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

I checked the December 2 mathematical CSS Gilbert–Varshamov proof against the frozen row, column and pure-logical distance conditions. Its construction can dispense with the additional Marcus–Spielman–Srivastava spectral theorem by using a one-sided cut property of a union of random matchings. The final two-sector randomization can also use one nonzero field scalar per block in place of a general invertible binary matrix. It gives the same distance bound with a smaller ensemble. Counting the neighbors of each block improves the locality bound from $m^2(w_b+1)$ to $m\Delta(w_b+1)$ in the notation of the previous proof.

## Approach

I first tried to close the formal gap in the [December 2 proof](2026-12-02-codex-solve-first.md). He et al.'s QECert gives a reusable high-rate quantum Tanner family theorem, but its relevant arithmetic statement retains the mean-zero operator norm hypotheses. I focused on eliminating the independent spectral existence premise for the amplification graph and formalizing the subsequent selection of CSS-preserving block maps.

## Claims

1. **[proved]** Fix finitely many pairs $0\le \tau_s<\alpha_s<1$, and $\gamma>0$. For some constant $\Delta$, there are $\Delta$-regular bipartite multigraphs for every sufficiently large common side size $n$, with
   $$
   |U|\ge\gamma n,\quad |T|\le\tau_s n
   \quad\Longrightarrow\quad e(U,T)<\alpha_s\Delta |U|
   $$
   for every pair of left and right vertex sets and every sector $s$.
2. **[proved]** In the December 2 CSS rate–distance proof, Claim 1 suffices in place of the additional bipartite Ramanujan theorem. A single independent scalar from $\mathbb F_{2^m}^{\times}$ per right block, with its reciprocal in the other sector, suffices for the final pure-logical distance proof. Under either block-randomization scheme, $w=m\Delta(w_b+1)$ is a common upper bound for all row and column weights. These changes attain the same symmetric and asymmetric CSS GV tradeoffs and preserve the order of quantifiers of the frozen statement.
3. **[proved]** For any finite field $K$, a test word $v\in K^n$ of block support $J$ and a finite target set $D\subseteq K^n$, the number of $a\in(K^\times)^n$ with $a\cdot v\in D$ is exactly
   $$
   \big|\{u\in D:\operatorname{supp}u=J\}\big|\,(|K|-1)^{n-|J|}.
   $$
   The reciprocal-scalar finite union bound over any two sets of test words follows. The accompanying Lean module verifies both statements.

## Details

### Claim 1. Random perfect matchings

Let the graph be the union of $\Delta$ independent uniform perfect matchings, using the matching index to distinguish parallel edges. For fixed $U,T$, put $p=|T|/n$. Within one matching $\pi$ let $X=|\{u\in U:\pi(u)\in T\}|$. For $S\subseteq U$, the probability that all its images lie in $T$ is $(|T|)_{|S|}/(n)_{|S|}\le p^{|S|}$, using falling factorials. The numerator is zero if $|S|>|T|$. Expanding the product of $1+x\,\mathbf1_{\{\pi(u)\in T\}}$ over $u\in U$ gives
$$
\mathbb E(1+x)^X\le(1+px)^{|U|}\quad(x\ge0).
$$
Independence of the matchings gives the same bound with exponent $\Delta |U|$ for the total $e(U,T)$. Take $\theta_s=\alpha_s-\tau_s>0$, $x=\theta_s$. If $p\le\tau_s$, the upper bound $\ln(1+z)\le z$ and the lower bound $\ln(1+z)\ge z-z^2/2$ for $z\ge0$ give
$$
\ln(1+p\theta_s)-\alpha_s\ln(1+\theta_s)
 \le (p-\alpha_s)\theta_s+\alpha_s\theta_s^2/2
 \le -\theta_s^2/2 .
$$
Markov's inequality bounds the probability of $e(U,T)\ge\alpha_s\Delta|U|$ by $\exp(-\Delta|U|\theta_s^2/2)$. There are at most $4^n$ pairs of cuts for each $s$. Thus $\Delta\gamma\min_s\theta_s^2/2>\ln4$ suffices for the joint failure probability to tend to zero.

### Claim 2. Application to the CSS construction

Use the concatenated outer CSS construction of [the December 2 proof](2026-12-02-codex-solve-first.md). There are $n$ left inner-code blocks with $\Delta$ field symbols per block, each with $b$ bits. The two pure inner normalizers have symbol distance at least $\alpha_s\Delta$ for the chosen constants $\alpha_s$. The high-rate base CSS code gives a positive lower bound $\delta_b n$ on the number of left blocks of each nontrivial pure logical before regrouping. Each left block of a pure normalizer remains in its corresponding inner normalizer. Consequently a pure normalizer with left support $U$ and right support $T$ obeys $e(U,T)\ge\alpha_s\Delta|U|$, because all its nonzero symbols belong to those edges.

Choose $\gamma<\delta_b$ and $\tau_s=\alpha_s-\theta_s$ with small $\gamma,\theta_s>0$. The cut property forces every pure logical to have right support above $\tau_s n$. Every stabilizer with right support at most $\tau_s n$ has left support below $\gamma n$. This proves exactly the two consequences used in the previous restriction-fiber count, with $\gamma$ replacing its spectral expression $(\lambda/\theta)^2$. In particular, the number of low-right-support stabilizers is at most $D_0=2^{n h_2(\gamma)+mn\gamma}$ for $\gamma<1/2$, where $m=b\Delta$. Put $d_{0,s}=\lceil\tau_s n\rceil$. Difference vectors with right weight below $d_{0,s}$ are stabilizers. Restricting normalizers of an exact support $J$ of size $j\ge d_{0,s}$ to $j-d_{0,s}+1$ blocks gives at most $D_0$ words per restriction fiber by translation. This gives $D_0\,2^{m(j-d_{0,s}+1)}$ as before.

Now use $K=\mathbb F_{2^m}$ to represent each right block as an $m$-bit vector, with trace-dual bases for the two sectors. The inner Reed–Solomon field has size $2^b$ and the choice of $K$ does not change the previous concatenation. Multiplication by $a_i$ in the $X$ block and by $a_i^{-1}$ in the $Z$ block preserves $\operatorname{Tr}_{K/\mathbb F_2}(xz)$, so it gives the required inverse-transpose change of basis in the binary checks. For any fixed nonzero block, multiplying by a uniform nonzero scalar is uniform over $K^\times$. Inverse images in either single sector therefore remain uniform over the entire exact-support class. There is no need for the code spaces themselves to be $K$-linear.

The probability of any fixed pure $s$-sector word becoming a nontrivial logical is zero below $d_{0,s}$ right blocks. On larger supports the count gives the same bound as the December 2 proof,
$$
D_0\,2^{-m(d_{0,s}-1)}(1-2^{-m})^{-n}.
$$
The normalized log bound is at most $-\alpha_s+\theta_s+\gamma+1/n+(h_2(\gamma)-\log_2(1-2^{-m}))/m$. Choose $\alpha_s>h_2(\delta_s)$ with $\sum_s\alpha_s<1$ and sufficiently small gap sums to retain the desired rate. Choose $\theta_s,\gamma$ small before increasing the constant degree and field size, so that the logarithmic bound is eventually strictly below $-h_2(\delta_s)$ in each sector. A union bound over both binary weight balls then gives the same pure-logical distance conclusion. The rate calculation is unchanged. The scalar ensemble has $(2^m-1)^n$ choices; the full matrix ensemble has $|\mathrm{GL}_m(\mathbb F_2)|^n$ choices, with $\log_2|\mathrm{GL}_m(\mathbb F_2)|$ of order $m^2$.

For locality, a lifted base row meets at most $w_b$ left blocks, and a local inner row meets one. Each left block has at most $\Delta$ distinct right neighbors. After any allowed linear mixing within the right blocks, such a row therefore has weight at most $m\Delta\max(w_b,1)$. Fix a final physical bit in one right block. All rows touching that bit originated in the at most $\Delta$ left neighbors of that block. At each such left vertex at most $bk_0 w_b$ lifted base rows and $m$ local rows can contribute, because there are $bk_0$ copies of the base code and each copy originally has column degree at most $w_b$. Here $k_0$ is the number of encoded Reed–Solomon field symbols per inner block. Thus the final column weight is at most $\Delta(bk_0w_b+m)\le m\Delta(w_b+1)$. This bound counts each binary row in either check matrix once even when a matching repeats an edge. The rate, orthogonality and distance are those of the check matrices on the physical bits. The common weight bound is fixed before sending $n$ to infinity, and passing to the integer ceiling of the target distance gives the frozen inequalities.

### Claim 3. Exact finite counts

If $u$ and $v$ have support $J$, the equation $a_i v_i=u_i$ specifies the unique nonzero scalar $u_i/v_i$ on $J$ and leaves $a_i$ arbitrary off $J$. Vectors with a different support have no preimages. Fibers corresponding to different $u$ are disjoint, proving the formula.

For the two-sector statement define the bad set for each test word in its own sector and sum sizes. Inversion $a\mapsto a^{-1}$ is a bijection on the full scalar ensemble, so the same count applies to the reciprocal sector without any cross-sector independence assumption. If the resulting sum is smaller than the size of the scalar ensemble, there is a tuple avoiding both collections.

## Verification

- [ScalarOrbit.lean](../../lean/InfoTheory/Solutions/QuantumLdpcRateDistanceSupport/ScalarOrbit.lean) proves the exact preimage count and the finite reciprocal union bound as `card_scaleBlocks_preimage` and `exists_reciprocal_scalars_avoiding`. It reuses the support definition from `Shortening.lean`. Both statements compile with only `propext`, `Classical.choice` and `Quot.sound`, and `leanchecker InfoTheory.Solutions.QuantumLdpcRateDistanceSupport.ScalarOrbit` exited zero.
- Mittal et al. v1 use a full symplectic final randomization and define LDPC by bounded generator-row weight in Definition 2.2. Their Theorem 5.7 in the HTML gives the general stabilizer GV guarantee. Kasai v3 Section 2.4 expressly allows dense compressed physical checks, and the certified CSS GV points belong to 56 degree triples. The newer Kasai extension paper studies a different permutation-lift construction and verifies finite distances; it gives no asymptotic binary CSS GV theorem. Kasai's November random-permutation obstruction concerns the ensemble of full permutation-array checks sampled subject to commutation. In Claim 1 the permutations form a graph used to regroup coordinates of already commuting checks.
- He et al.'s QECert v1 Listing 15 and repository commit `c0ff74952c65b48e2ba5430fc4dfa4459d120440` state a conditional high-rate Tanner family theorem. Its two arithmetic Cayley graph mean-zero bounds are explicit hypotheses. This narrows the missing base-family proof identified in the December 2 attempt. The source pins Lean 4.33.1, and I did not replay or port the conditional theorem into the frozen Lean 4.36.0 project.
- I searched for “binary CSS Gilbert–Varshamov quantum LDPC bounded check 2026”, “Thommesen concatenate quantum CSS Gilbert Varshamov scalar random nonzero field multiplication AEL codes”, and “Alon Edmonds Luby random permutation cut expansion distance amplification random matchings”. Random linear and multiplicative inner maps have precedents in classical concatenation. I found no source using the exact reciprocal-scalar count and this single-cut replacement together to obtain the binary CSS qLDPC GV tradeoff. I claim the simplification and locality accounting here, building on the earlier repository proof.

## Dead ends

The scalar action does not retain the large mixed-error orbits of the full GL action. On a right block with $x,z$ both nonzero, it preserves $xz$ as a field element, so the orbit has only $|K|-1$ points among $(|K|-1)^2$ possible pairs. The loss of as much as $|K|-1$ per common active block prevents transferring the previous joint-Pauli hashing argument by that proof. The distance result uses the two pure logical sectors, where the orbit is unchanged.

The exact finite union bound and shortening theorem are only parts of the full Lean development. The high-rate binary CSS base family, the nested pure inner-code construction and their concatenation and rate accounting remain to be connected to the frozen proposition. The new cut argument also remains to be formalized.

## References

- [Prior preprint check](2026-11-28-claude-opus-5-5-preprint-verification.md), [first CSS GV construction](2026-12-02-codex-open-codes.md), and [asymmetric and hashing extension](2026-12-02-codex-solve-first.md).
- T. Mittal, S. Srivastava, M. Tulsiani, and M. Wootters, “Random Quantum LDPC Codes Approaching the Gilbert–Varshamov Bound.” [v1](https://arxiv.org/html/2610.02648v1)
- K. Kasai, “Finite-Degree Quantum LDPC Codes Reaching the Gilbert–Varshamov Bound.” [v3](https://arxiv.org/html/2603.24588v3)
- K. Kasai, “Increasing Quantum LDPC Code Distance through Explicit Extensions.” [v1](https://arxiv.org/html/2611.28847v1)
- K. Kasai, “Vanishing Relative Distance of Uniformly Random CSS LDPC Codes Built from Permutation Matrices.” [v1](https://arxiv.org/html/2611.21389v1)
- A. Leverrier and G. Zémor, “Efficient Decoding up to a Constant Fraction of the Code Length for Asymptotically Good Quantum Codes,” Theorem 10. [Author text](https://arxiv.org/pdf/2206.07571v2), [published paper](https://doi.org/10.1145/3663763)
- K. He, J. Chen, E. Xiong, Z. Ni, L. Zhang, and X. Wang, “QECert: Formal Foundations for Quantum Error-Correction Theory in Lean.” [v1](https://arxiv.org/html/2611.05047v1), [pinned source](https://github.com/QudeLeap/Lean-QECert/tree/c0ff74952c65b48e2ba5430fc4dfa4459d120440)
- Y. Ouyang, “Concatenated quantum codes can attain the quantum Gilbert–Varshamov bound.” [Author text](https://arxiv.org/abs/1004.1127)
