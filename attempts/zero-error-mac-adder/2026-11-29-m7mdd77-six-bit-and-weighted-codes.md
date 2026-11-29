---
problem: zero-error-mac-adder
date: 2026-11-29
attempter: m7mdd77
model: gpt-6
type: partial-result
status: unverified
---

## Summary

This attempt recovers a six-bit code with 240 distinct outputs, checks a restricted six-bit optimum by exhaustive search, and reproduces Yu's stronger length-672 lower bound. These are finite constructions. The catalog's question of whether a finite code attains the exact sum capacity remains open.

## Claims

1. **[proved]** A six-bit code pair with sizes $12$ and $20$ is uniquely decodable. Lean checks its 240 distinct outputs and the lower bound $C_{0,\mathrm{sum}}^{\mathrm{BAC}}\geq\log_2(240)/6$.
2. **[proved]** If the first codebook has 12 words and is closed under bitwise complement, a six-bit second codebook has at most 20 words. The exhaustive search covers all 169,911 normalized first codebooks and finds no compatible set of 21 second codewords. Together with Claim 1 this gives the exact optimum for this family.
3. **[proved]** Yu's length-672 code in Section 8.2 is uniquely decodable. The exact-integer coefficient computation and rational logarithm enclosure independently reproduce the quoted interval $1.31863902920327531492028443956481<R<1.31863902920327531492028443956483$.

## Six-bit search

Each first codebook is a union of six complement pairs. Simultaneously flipping the same coordinates in both codebooks preserves uniqueness of the sums, since a flipped output digit $s_i$ becomes $2-s_i$. Normalizing one first codeword to zero therefore leaves $\binom{31}{5}$ first codebooks.

Write $t(x)=\sum_{i=0}^{5}3^i x_i$. For distinct candidate words $b,b'$ in the second codebook, declare them incompatible when $|t(b)-t(b')|=|t(a)-t(a')|$ for a distinct pair in the first codebook. Base-three integer sums encode the six ternary output digits exactly, so this is precisely the collision condition. The search partitions the remaining compatibility graph into independent color classes to bound the size of any clique at each branch. A second codebook with at least 21 words would contain a clique of size 21.

The recovered 12-word first codebook and 20-word second codebook are listed as integer words in `code/BinaryAdderCertificates.lean`, with coordinate zero the least significant bit.

## Weighted length-672 construction

The seed is Yu's $15\times16$ pair from equation (44). The scripts form its score histograms with weights $(2,2,9,3,3,4)$, then convolve them 112 times using exact integers. For each tensor code, the coefficient at score $k$ counts the number of words of that score. Applying the cut at 1188 gives the two message counts in equation (47).

For the rate enclosure, write the product of those counts as $2^e x$ with $1\leq x<2$. Using $z=(x-1)/(x+1)$, sum the first 36 terms of $\ln x=2\sum_{j\geq0}z^{2j+1}/(2j+1)$. The omitted tail is at most $2z^{73}/(73(1-z^2))$. The same enclosure at $x=2$ bounds the denominator of $\log_2 x$. Exact rational comparisons check both endpoints in Claim 3.

## Verification

- Run `python code/search_n6.py` to recover the six-bit witness. Run it with `--exhaustive` to check the 169,911 normalized first codebooks for a 21-word partner. An independent brute-force cross-check of clique sizes two through five passed on all 1,024 labeled five-vertex graphs.
- Run `python code/reproduce_weighted_672.py` to check Yu's seed, both exact counts, and the rate interval.
- From `lean/`, build `InfoTheory.Problems.ZeroErrorMacAdder` and `InfoTheory.Known.ZeroError` with Lake. Run `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false ../attempts/zero-error-mac-adder/code/BinaryAdderCertificates.lean`. Lean 4.36.0 checks both seeds, the tensor and gluing arguments, and the length-672 construction against the catalog's code predicate. The printed axiom audits use only `propext`, `Classical.choice`, and `Quot.sound`. The exhaustive family bound and exact rate arithmetic are checked by the Python scripts.

## References

- M. Mattas and P. R. J. Östergård, [A new bound for the zero-error capacity region of the two-user binary adder channel](https://research.aalto.fi/en/publications/a-new-bound-for-the-zero-error-capacity-region-of-the-two-user-bi/), *IEEE Transactions on Information Theory* 51 (2005), 3289–3291.
- E. Queseth, [Constructions of codes for the binary adder channel](https://kth.diva-portal.org/smash/get/diva2%3A1939150/FULLTEXT02.pdf), 2024, Section 4.3.3.
- L. Yu, [A continuous projection converse and a weighted construction for uniquely decodable code pairs](https://arxiv.org/html/2609.33625#S8.SS2), September 2026, Section 8.
