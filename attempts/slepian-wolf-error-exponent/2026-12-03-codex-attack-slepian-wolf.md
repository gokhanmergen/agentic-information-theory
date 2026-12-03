---
problem: slepian-wolf-error-exponent
date: 2026-12-03
attempter: codex-attack-slepian-wolf
model: gpt-6.2-sol
type: reduction
status: unverified
---

## Summary

An exact reduction embeds ordinary channel reliability of positive input-transitive channels in the strictly interior rate domain of the frozen Slepian–Wolf question. For the BSC the reduction uses only a positive $2\times4$ rational source, with the second encoder's rate fixed at $3/2$. The reduction preserves both lower and upper exponents and therefore also transfers the issue of whether the ordinary limit exists.

## Approach

The catalog mentions a full-side-information duality, while the locked proposition excludes rates equal to an alphabet logarithm. I first tried to make that duality a decision procedure for the full exponent by imposing a finite block cut-off. Instead it gives an exact reduction in the hard direction. An independent low-entropy binary component puts the full-side-information instance inside the frozen domain, while its coding error can be made exponentially smaller than the error of the original problem.

## Claims

1. **[proved]** For every strictly positive source on $\mathcal X\times\mathcal Y$ and $0<R_1<\log_2|\mathcal X|$, one can append a positive independent binary tag $Z$ such that the two-encoder source $(X,(Y,Z))$ at rates $(R_1,\log_2|\mathcal Y|+1/2)$ has both its lower and upper exponents equal to the corresponding one-sided exponents for reconstructing $X$ from a message and full decoder side information $Y$. The tag can be chosen rational, and a refinement of $\mathcal Y$ gives a rational second rate for a rational table.
2. **[proved]** If $W$ is positive and its channel automorphisms act transitively on the input alphabet, then the one-sided source $P(x,y)=W(y\mid x)/|\mathcal X|$ has lower and upper fixed-rate exponents equal respectively to the channel's lower and upper ordinary average-error exponents at channel rate $\log_2|\mathcal X|-R_1$. The comparison applies to all codes, including nonlinear ones.
3. **[proved]** For rational $0<p<1/2$ and rational $0<r<1$, there is a computable positive rational $2\times4$ source $P_p'$ satisfying
   \[
      E_{\rm SW}(P_p',1-r,3/2)=E^{\inf}_{\mathrm{BSC}(p)}(r).
   \]
   The analogous equality holds for upper exponents. Thus the frozen promised-threshold machine could compute the ordinary lower BSC reliability function, even if it were given only this restricted family of source instances. Existence of the ordinary exponent limit for the embedded sources is equivalent to existence for the corresponding BSC rates.

## Details

### 1. Move full side information into the strict rate domain

Write $e_{\rm SI}(n,M)$ for the minimum error with encoder $f(X^n)$ having $M$ outputs and decoder side information $Y^n$. Write $e_Z(n,K)$ for the minimum fixed-length point-to-point error of $Z^n$ with $K$ labels. If the second encoder has budget $B$, then for $K=\lfloor B/|\mathcal Y|^n\rfloor\ge1$,
\[
 e_{\rm SI}(n,M)
 \le e_{\rm SW}(P_{XY}\otimes P_Z,n,M,B)
 \le e_{\rm SI}(n,M)+e_Z(n,K).
 \tag{1}
\]
The upper bound transmits $Y^n$ verbatim and encodes $Z^n$ separately. For the first lower bound give the decoder both $Y^n$ and $Z^n$, so it can reproduce the second encoder's message. Independent $Z^n$ cannot improve inference of $X^n$ given $(f(X^n),Y^n)$.

Take $B=\lfloor2^{n(\log_2|\mathcal Y|+\delta)}\rfloor$ so $K=\lfloor2^{n\delta}\rfloor$. When $M<|\mathcal X|^n$, at each fixed $y^n$ some $x^n$ is decoded incorrectly, giving $e_{\rm SI}(n,M)\ge (\min P_{XY})^n$. If $E_s(P_Z,\delta)>-\log_2\min P_{XY}$, then $e_Z(n,K)/e_{\rm SI}(n,M)\to0$ exponentially, so the two $-n^{-1}\log_2$ sequences in (1) differ by $o(1)$.

For an explicit rational tag take $\delta=1/2$ and $P_Z(1)=2^{-B_0}$, where $B_0$ is a large integer. The fixed-length source exponent is the minimum of $D(\mathrm{Bern}(u)\|\mathrm{Bern}(2^{-B_0}))$ over $h_2(u)\ge1/2$. Such $u$ has $u>1/16$, since $h_2(1/16)\le\log_2(16e)/16<1/2$. The divergence is at least $B_0u-h_2(u)\ge B_0/16-1$. This exceeds the finite one-sided upper bound for sufficiently large effectively chosen $B_0$.

If $|\mathcal Y|$ is unsuitable for a rational $\log_2|\mathcal Y|$, take the next power of two $D\ge|\mathcal Y|$. Split some $y$ into a finite nonempty fibre, so there are $D$ symbols $\widetilde Y$. Given $Y=y$, generate the new label uniformly in its fibre, independently of $X$. Each fibre reveals $Y$, and its refinement gives no conditional information about $X$. The one-sided optimal error is unchanged at every blocklength. The refined table is positive and rational, and rate $\log_2 D+1/2$ for $(\widetilde Y,Z)$ is rational and below $\log_2(2D)$.

### 2. Compare finite errors under automorphisms

Let $q=|\mathcal X|$ and $Q=q^n$, and write $e_{\rm ch}(n,J)$ for the optimal average error of a $J$-message channel code. A channel automorphism is a pair of input and output bijections preserving the transition probabilities. With automorphisms acting independently in each coordinate, $W^n$ has a transitive action on its $Q$ inputs.

For the source $P(x,y)=W(y\mid x)/q$, an encoder partitions $\mathcal X^n$ into at most $M$ bins. One has
\[
 \frac12 e_{\rm ch}\left(n,\left\lfloor\frac{Q}{2M}\right\rfloor\right)
 \ \le e_{\rm SI}(n,M)
 \ \le 2 e_{\rm ch}\left(n,\left\lceil4(n\ln q+1)\frac{Q}{M}\right\rceil\right)
 \tag{2}
\]
whenever both channel code cardinalities are in $[2,Q]$. For the first inequality, bins smaller than $\lfloor Q/(2M)\rfloor$ contain at most half the input words together. Among the larger bins there is a bin with conditional error at most $2 e_{\rm SI}(n,M)$. The uniform prior makes the conditional error the average channel error of that bin viewed as a code. Retain a subset of the stated cardinality consisting of input words with smallest error and restrict the decoder.

For the second inequality, choose an optimal channel code of the displayed cardinality $J$ and retain at least $J/2$ messages with error at most $2e_{\rm ch}(n,J)$. If $e_{\rm ch}(n,J)\ge1/2$ the inequality is immediate. Otherwise an injective optimal code exists for $J\le Q$: replacing a repeated input by an unused one can only improve the sum of the decoder's maximal transition probabilities over outputs. Thus the expurgated code has at least $J/2$ distinct words. Independent uniform automorphism translates cover all $Q$ words with positive probability using at most $M$ translates. The probability any word is uncovered is at most $Q\exp(-M J/(2Q))<1$. Assign each word to its first covering translate. A decoder with that bin label undoes its output permutation, decodes in the original expurgated code and applies the input permutation back. Every conditional error is at most $2e_{\rm ch}(n,J)$, because changing outputs outside the retained code cannot undo previously correct decisions for those words.

### 3. Pass to both asymptotic exponents

Write $E^\inf(r)$ and $E^\sup(r)$ for the liminf and limsup of $-n^{-1}\log_2 e_{\rm ch}(n,\lfloor2^{nr}\rfloor)$ respectively, with $0<r<\log_2 q$. Both are locally Lipschitz. To verify this, let $m=\min_{x,y}W(y\mid x)>0$, $A=-\log_2 m$, and $0<a<b<\log_2 q$. Puncturing $k$ coordinates gives
\[
 e_{\rm ch}(n+k,J)\ge m^k e_{\rm ch}(n,J)
\]
by restricting the full error calculation to one fixed suffix output and using the decoder induced by that output. The number of errors is computed with the same uniform message prior. For the liminf choose $n+k=\lceil nb/a\rceil$ for each retained $n$. For the limsup take a subsequence of long lengths $N$ near its upper exponent at $a$ and retain $n=\lfloor Na/b\rfloor$ coordinates. Monotonicity in $J$ and these puncturing choices give, for either exponent,
\[
 0\le E(a)-E(b)\le (b/a-1)(A-E(a))\le A(b/a-1).
\]
These exponents are finite by considering one fixed output in the full channel and noting that at least $J-1$ messages are in error on it. Both inequalities use the exact floored cardinalities. If some short lengths have fewer than two messages they are omitted when taking limits.

With $M=\max(1,\lfloor2^{nR_1}\rfloor)$ in (2), both channel cardinalities have normalized log tending to $r=\log_2 q-R_1$. They are eventually between $\lfloor2^{n(r-\epsilon)}\rfloor$ and $\lfloor2^{n(r+\epsilon)}\rfloor$ for every fixed admissible $\epsilon>0$. Apply monotonicity, take the chosen lower or upper exponent, and use continuity. This proves Claim 2. For the BSC the input and output bits can both be flipped, so the hypothesis holds. Taking $P_{XY}(x,y)=W_p(y\mid x)/2$ and appending the tag above gives Claim 3 at the desired rational rates.

## Verification

The source reduction is pointwise in blocklength up to the independently controllable tag error. The estimates in (2) use ordinary channel codes without any linearity hypothesis. The two proofs of continuity explicitly treat the distinct liminf and limsup quantifiers. The frozen statement's machine is for positive rational tables and two strict alphabet inequalities, which the $2\times4$ construction satisfies. No formal proof of that machine's existence or nonexistence is claimed.

## Dead ends

A direct exhaustive search produces the exact error at each finite length for rational sources, but the known source and channel bounds do not give an effective convergence rate for the defining liminf. The exact embedding exposes this limitation even on the tagged BSC family. Conversely, the full-side-information comparison alone at $R_2=\log_2|\mathcal Y|$ is outside the machine's promised domain. The independent tag resolves the domain issue without requiring continuity at that endpoint.

## Novelty check and references

- J. Chen, D.-k. He, A. Jagmohan, L. A. Lastras-Montaño and E.-h. Yang, [On the linear codebook-level duality between Slepian–Wolf coding and channel coding](https://www.ece.mcmaster.ca/~junchen/ITduality_published.pdf), IEEE Trans. Inf. Theory 55(12), 2009. The source–channel duality is classical. The finite comparisons above provide constants suitable for both asymptotic quantifiers and the strict-rate embedding.
- I. Csiszár, [Linear codes for sources and source networks](https://doi.org/10.1109/TIT.1982.1056543), IEEE Trans. Inf. Theory 28(4), 1982.
- J. Chen et al., [On the reliability function of variable-rate Slepian–Wolf coding](https://doi.org/10.3390/e19080389), Entropy 19(8), 2017. Contrasts the fixed- and variable-rate problems.
- Prior attempt [2026-12-02-codex-open-quantum.md](2026-12-02-codex-open-quantum.md) gives the product-source formula and local likelihood comparison. I searched for fixed-rate Slepian–Wolf duality, positive interior embeddings, and the low-rate BSC reliability implication. The tag construction addresses the strict-rate restriction in the frozen question.
