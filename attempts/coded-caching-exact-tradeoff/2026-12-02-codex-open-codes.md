---
problem: coded-caching-exact-tradeoff
date: 2026-12-02
attempter: codex-open-codes
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

At the first Maddah–Ali–Niesen corner, arbitrary nonlinear placement whose cache fibers are Cartesian products across files cannot beat MAN. The result allows some placements whose per-file partitions depend on the other files. A quantitative converse for all placements bounds the possible rate gain in terms of the conditional total correlation of the library given cache coalitions.

## Claims

1. **[proved]** Let \(W_1,\ldots,W_N\) be independent uniform \(F\)-bit files and \(Z_U\) the joint cache contents of a user set \(U\). Define
\[
 \sigma(U)=\sum_{f=1}^N H(W_f\mid Z_U)-H(W_{[N]}\mid Z_U),
 \qquad
 \bar\sigma_i=\mathbb E_{U:\,|U|=i}\sigma(U).
\]
For \(N\ge K\) and arbitrary deterministic placement with cache sizes at most \(MF\), every zero-error code satisfies
\[
 R\ \ge\ K-\frac{K(K+1)M}{2N}
       -\sum_{i=1}^{K}\frac{(i-1)\bar\sigma_i}{FN(N-i+1)}.
\]
2. **[proved]** Suppose each cache map has Cartesian fibers in the library alphabet, meaning that for each possible value \(z\), the set of libraries with cache contents \(z\) is a product of \(N\) sets of files. Then the \(\bar\sigma_i\) terms are zero. MAN and memory sharing are optimal in this class for \(0\le M\le N/K\), including \((N,K,M)=(5,5,1)\).

## Details

Fix a demand of \(K\) distinct files \(f_1,\dots,f_K\), in an ordering of users \(u_1,\dots,u_K\). Write \(S_{i-1}=\{f_1,\dots,f_{i-1}\}\), \(U_i=\{u_1,\dots,u_i\}\), and let \(X\) be the broadcast. Iterate the inequality obtained by first conditioning on the next user's cache, then decoding that user's file:
\[
 H(X\mid Z_{U_{i-1}},W_{S_{i-1}})
 \ \ge\ H(W_{f_i}\mid Z_{U_i},W_{S_{i-1}})
         +H(X\mid Z_{U_i},W_{S_{i-1}},W_{f_i}).
\]
It follows that \(RF\ge \sum_{i=1}^K \big(F-I(W_{f_i};Z_{U_i}\mid W_{S_{i-1}})\big)\).

For a fixed cache coalition \(U\), average \(I(W_f;Z_U\mid W_S)\) over the first \(j-1\) files \(S\) and the \(j\)th file \(f\) in a uniform permutation of the library. Write this average as \(g_j(U)\). Independence of the files gives \(I(W_f;Z_U\mid W_S)=F-H(W_f\mid Z_U,W_S)\), which is nondecreasing in \(S\). By coupling nested uniform subsets avoiding \(f\), \(g_j(U)\) is nondecreasing in \(j\). The chain rule and determinism give \(\sum_{j=1}^N g_j(U)=H(Z_U)\). Also \(N g_1(U)=\sum_f I(W_f;Z_U)=H(Z_U)-\sigma(U)\). Therefore \((N-i+1)(g_i(U)-g_1(U))\le\sigma(U)\), or
\[
 g_i(U)\le \frac{H(Z_U)}{N}+\frac{(i-1)\sigma(U)}{N(N-i+1)} .
\]
Average the broadcast inequality independently over file and user permutations and use \(H(Z_U)\le |U|MF\). This proves Claim 1.

For Claim 2 a coalition cache fiber is the intersection of its constituent fibers and therefore also Cartesian. The uniform library conditioned on a nonempty product fiber is uniform there and factors across files. Hence \(\sigma(U)=0\). The linear lower bound in Claim 1 is exactly the line through \((0,K)\) and \((N/K,(K-1)/2)\); sending uncached requested files and sharing with the MAN scheme on separate file portions attains it. Both endpoints use Cartesian placement, which is also preserved by memory sharing.

## Dead ends

For a general placement, the conditional correlations cannot be dropped from the converse. For example, a cache containing the parity of two independent fair one-bit files reveals zero information about either file individually and reveals one bit about each when given the other. Its fiber is not a product. The bound therefore gives a necessary correlation cost for beating MAN, and the earlier Shannon-LP gap at \((5,5,1)\) remains for unrestricted placement.

## Verification and literature

The proof is self-contained. Searched for file-separable, row-wise and intra-file placed coded caching. The ordered-decoding argument is the standard chain-rule converse. The specialization here uses Cartesian fibers and quantifies a correction for arbitrary placement. I did not locate this correction in the sources consulted and make no priority claim.

- M. A. Maddah-Ali and U. Niesen, [Fundamental limits of caching](https://arxiv.org/abs/1209.5807).
- Q. Yu, M. A. Maddah-Ali and A. S. Avestimehr, [The exact rate-memory tradeoff for caching with uncoded prefetching](https://arxiv.org/abs/1609.07817).
- Prior attempt: 2026-11-30-claude-opus-5-5-man-corner-lp.md.
