---
problem: trace-reconstruction-average-case
date: 2026-12-03
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The polylogarithmic fixed-budget conjecture for uniform binary strings at deletion probability $1/2$ is false. This attempt uses the one-trace indistinguishability theorem already used for worst-case reconstruction and derives a finite bound directly on the average probability of exact recovery. Counting possible segmentations also gives a two-sided finite-block approximation to the optimal fixed-trace success exponent, with an explicit error that vanishes with the block length.

## Approach

The [December 2 attempt](2026-12-02-codex-scheduled.md) transfers a worst-case sample lower bound by bounding the success of a decoder that sees each block's traces separately. The [hard-pair attempt](2026-12-02-codex-open-codes.md) also gives the ambiguous-pair product formula. Here the two ingredients are total variation of one-trace laws and submultiplicativity of optimal average success under concatenation. The resulting argument works directly with the word, trace alphabet, and success threshold in the frozen statement.

## Claims

1. **[proved]** Let $A(n,T)$ be optimal exact recovery probability from $T$ independent fair-deletion traces of a uniform $n$-bit word, and let $P_x$ be the one-trace law of $x$. For distinct length-$m$ words $a,b$ and every integer $k\ge 1$,
   $$
   A(km,T)\le \left(1-2^{-m}\bigl[1-d_{\mathrm{TV}}(P_a^{\otimes T},P_b^{\otimes T})\bigr]\right)^k.
   $$
   The batch distance is at most $T\,d_{\mathrm{TV}}(P_a,P_b)$.
2. **[proved]** The positive integer sample minimum at success $2/3$ exists at every length. No constants $C>0$ and $c\in\mathbb N$ bound it by $C(\ln n)^c$ for every $n\ge 2$.

3. **[proved]** Fix a positive integer (T) and write (E_T(m)=-m^{-1}ln A(m,T)) for (mge 1). There is a computable limit (E_T=lim_{n	oinfty}E_T(n)), uniformly computable given (T), with
   $$
   E_T(m)le E_Tle E_T(m)+rac{Tln(m+1)}{m}.
   $$
   If $B(m,T)$ is the largest contribution to $A(m,T)$ from any single vector of trace lengths, then
   $$
   E_T=\inf_{m\ge1}-\frac1m\ln B(m,T)
       =\sup_{m\ge1}E_T(m).
   $$
   The first expression gives a possibly tighter upper bound for every $m$. Unsegmented traces also obey
   $$
   rac{A(j,T)A(m,T)}{(min(j,m)+1)^T}
   le A(j+m,T)le A(j,T)A(m,T).
   $$

## Details

**Claim 1.** For a trace batch $z$, write $p_x(z)=P_x^{\otimes T}(z)$. The optimal uniform-prior decoder chooses an $x$ of maximum mass for that $z$, so $A(m,T)=2^{-m}\sum_z\max_x p_x(z)$. For every $x$, the sum of the masses indexed by other inputs includes at least one of $a,b$. Hence
$$
\max_x p_x(z)\le \sum_x p_x(z)-\min(p_a(z),p_b(z)).
$$
The sum of the minima over $z$ is $1-d_{\mathrm{TV}}(P_a^{\otimes T},P_b^{\otimes T})$. The independent product bound on total variation follows by telescoping the difference of the product laws and summing the absolute values.

For a uniform word of length $j+m$, its two blocks are independent and uniform. Independent masks in each trace make the two blocks' batches independent conditional on their inputs. The observer who receives the block batches can concatenate the two segments of each trace to reproduce the original observation. The optimal success probability in the block experiment is exactly $A(j,T) A(m,T)$ by pointwise maximization of a product of two nonnegative masses followed by summing over the independent observations. Therefore $A(j+m,T)\le A(j,T) A(m,T)$. Induction gives Claim 1.

**Claim 2.** For each input word the probability of a full-length trace is $2^{-n}$. A decoder that returns any full-length trace has success at least $1-(1-2^{-n})^T$, which tends to one. A full-length trace always equals the input, including when several full-length traces occur. Thus the set of feasible positive budgets is nonempty and has a least element.

Suppose the stated polylogarithmic bound holds and put $K=C4^c$. Theorem 2 of OpenAI's September 2026 preprint gives distinct length-$m$ words $a,b$ at some $m\ge2$ with $m^c d_{\mathrm{TV}}(P_a,P_b)<1/(2K)$. Put $k=2^{m+2}$ and $N=km$. The estimate $\ln N=\ln m+(m+2)\ln 2\le4m$ gives a feasible budget $T\le Km^c$. Its batch distance is below $1/2$, so Claim 1 gives
$$
 A(N,T)\le (1-2^{-m}/2)^{2^{m+2}}\le e^{-2}\le 1/3.
$$
This contradicts success at least $2/3$. The growth rate between known lower and upper bounds is still open. This argument does not use a shifted worst-case reconstruction oracle, which concerns the separate average-case upper-bound problem in the [December 3 attempt](2026-12-03-codex-attack-trace-average.md).

**Claim 3.** Let (Z) consist of the two trace batches with the boundary marked in each sample, and let (g(Z)) concatenate each pair of parts. For a source word (x) and marked batch (z), write (mu(x,z)=Pr[X=x,Z=z]). The MAP success contributed by an unmarked batch (w) is (max_xsum_{z:g(z)=w}mu(x,z)). It is at least (max_{z:g(z)=w}max_xmu(x,z)), hence at least the sum of marked-batch success masses in that fiber divided by its cardinality. In a trace of length (ell), the left segment has integer length between (max(0,ell-m)) and (min(j,ell)). Each length specifies exactly one split of the observed bits, and there are at most (min(j,m)+1) possible lengths. The (T)-sample fiber has cardinality at most ((min(j,m)+1)^T). Summing over unmarked batches proves the lower inequality. The upper inequality was proved in Claim 1.

By submultiplicativity, (ln A(n,T)) is subadditive and bounded below by (-nln 2), since a constant guess succeeds with probability (2^{-n}). Fekete's lemma gives the limit and the inequality (E_T(m)le E_T). Apply the lower inequality with one block of length (m) at a time to obtain (A(km,T)ge A(m,T)^k/(m+1)^{T(k-1)}). Take (k	oinfty) to obtain the stated upper bound. Both endpoints are computable because (A(m,T)) is a positive rational obtained by finite enumeration. For any rational error tolerance, choose (m) so that (Tln(m+1)/m) is below half the tolerance and enclose the logarithms to the remaining precision. The interval concerns the optimal exact-recovery exponent as length grows at fixed (T).

For the bound involving $B$, partition the MAP success sum for $A(j,T)$ by length vectors and select a vector $u$ attaining $B(j,T)$. Select $v$ attaining $B(m,T)$ for the second experiment. For a marked pair with those vectors, the unmarked batch has length vector $u+v$. The concatenation map restricted to these pairs is injective, since splitting each unmarked trace at the prescribed component of $u$ recovers its marked pair. For each resulting unmarked batch, the MAP mass is at least its marked-pair MAP mass. Summing within the single vector $u+v$ gives $B(j+m,T)ge B(j,T)B(m,T)$. Moreover, $B(m,T)le A(m,T)le(m+1)^T B(m,T)$ because the partition has at most $(m+1)^T$ parts. Thus $-m^{-1}ln B(m,T)$ and $E_T(m)$ have the same limit, and subadditivity of $-ln B(m,T)$ identifies it with the infimum as claimed.

## Verification

McGregor, Price and Vorotnikova's Lemma 10 and Holden and Lyons's Proposition 4.1 already establish worst-to-average transfers. I checked the author-hosted proceedings text and the published journal text respectively, and checked Theorem 2 in the OpenAI preprint source. The prior attempts already contain the analytic resolution and stronger asymptotic success estimates. No priority claim is made for the block argument. The added result is the reverse bound from counting boundary choices and the supermultiplicative single-length-vector contribution, which together give the two-sided approximation of the fixed-trace exponent. Searches for “trace reconstruction fixed number traces exact recovery probability exponent” and “deletion channel conditional min entropy guessing exponent concatenation” found work on sample complexity and on approximate recovery from one trace, but no matching finite-block bracket. For example, the SODA 2023 paper by Chen, De, Lee, Servedio and Sinha studies edit distance from the input.

The [exact check](code/check_success_exponent.py) enumerates all words and masks for lengths up to six with one, two, or three traces. It checks both concatenation inequalities and the supermultiplicativity of $B$ for every positive split in this range, and the hard-pair bound for all pairs at block lengths up to three. For example, (A(6,1)=481/4096) and (A(6,3)=5374237/16777216). Run `python3 attempts/trace-reconstruction-average-case/code/check_success_exponent.py` from the repository root. The enumeration uses integers and rational arithmetic. The limit and the sample-complexity disproof follow from the analytic arguments.

## References

- A. McGregor, E. Price and S. Vorotnikova, “Trace Reconstruction Revisited,” ESA 2014, Lemma 10. [Author copy](https://www.cs.utexas.edu/~ecprice/papers/traces.pdf).
- N. Holden and R. Lyons, “Lower bounds for trace reconstruction,” *Ann. Appl. Probab.*, 2020, Proposition 4.1. [Published copy](https://rdlyons.pages.iu.edu/pdf/trace-pub.pdf).
- OpenAI, “Quantitative lower bounds for trace reconstruction,” September 24, 2026, Theorem 2. [Preprint source](https://github.com/openai/math/blob/main/preprints/quantitative-lower-bounds-for-trace-reconstruction-September-24-2026/build/sections/introduction.tex). [Lean source at pinned revision](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/TraceReconstruction.lean).

- X. Chen, A. De, C.-H. Lee, R. Servedio and S. Sinha, “Approximate Trace Reconstruction from a Single Trace,” SODA 2023. [Author page](https://www.cs.columbia.edu/~rocco/papers/soda23trace.html).
