---
problem: list-decoding-zero-error-capacity
date: 2026-11-29
attempter: m7mdd77
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The frozen Lean definition measures the asymptotic rate. The previous display on the problem
page instead took the supremum over all finite lengths. Here we give a certificate for
the difference and verify the list-decoding interpretation against the frozen predicate.
We also check explicit finite codebooks and reproduce small-length converses by exact search.

## Claims

1. **[proved]** For the frozen `IsTrifferentCode` predicate, a code is trifferent exactly when
   every output of the 3/2 channel is compatible with at most two inputs in the code.
   Three different inputs share a possible output exactly when each coordinate omits at
   least one symbol. Counting compatible input/output pairs then gives
   $2^n |C| \le 2\cdot 3^n$, since each input has $2^n$ outputs and each output has at
   most two compatible codewords.
2. **[proved]** The old all-length supremum is $\log_2 3$. The ambient alphabet bounds
   every length-$n$ code by $3^n$, and the three symbols form a trifferent length-one code.
   The corrected display uses the limiting upper rate, which agrees with the frozen Lean
   definition as the infimum of eventual upper bounds.
3. **[proved]** The codebooks from Kurz's paper give sizes $9,10,13,16,20,27$ at lengths
   $4,5,6,7,8,9$, respectively. Lean checks each codebook and proves the matching
   length-four bound by shortening to length three and applying the incidence inequality.
4. **[proved]** The accompanying search rules out 11 words at length five and 14 words at
   length six, independently reproducing the published upper bounds in these two cases.
   Trifference passes to subsets, so excluding the first size above each witness proves
   $T(5)=10$ and $T(6)=13$.

## Verification

Compile [TrifferentCertificates.lean](code/TrifferentCertificates.lean) in the
catalog's Lean environment from its `lean/` directory.

```sh
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false ../attempts/list-decoding-zero-error-capacity/code/TrifferentCertificates.lean
```

The kernel checked the certificates on Lean 4.36.0 with the repository's pinned Mathlib.
Every audited theorem used only the standard Lean axioms. The length-five and length-six
upper-bound computations use Python, with the following commands from the repository root.

```sh
python3 attempts/list-decoding-zero-error-capacity/code/search_small.py 5 11
python3 attempts/list-decoding-zero-error-capacity/code/search_small.py 6 14 --shorter-bound 10
```

Every code has a minimum-distance pair. Independent symbol permutations and a coordinate
permutation send it to $0^n$ and to a word starting with $d$ ones and ending in zeros.
The search considers every possible $d$. At each step the remaining candidates are
intersected with the set of words at distance at least $d$ from the new word and the sets
of words that separate it from each previous word. Taking candidates in increasing order
covers every extension of the normalized pair.

The length-six run also uses the established length-five upper bound of 10. In a code of
target size $m$, each coordinate must use each symbol at least $m-10$ times. Otherwise,
removing its class leaves more than 10 words using at most two symbols in that coordinate.
The remaining words project injectively to the other five coordinates and stay trifferent.
For injectivity, any two words with the same projection and any third remaining word would
form a triple that fails to separate at every coordinate. Comparing against direct
output-list enumeration at every target for lengths one and two checked the search on small
instances, including the pruning rule at length two.

## References

- Peter Elias, *Zero error capacity under list decoding*, IEEE Transactions on Information
  Theory, 1988.
- Sascha Kurz, [Trifferent codes with small lengths](https://arxiv.org/abs/2310.13563),
  Examples and Counterexamples, 2024. The witnesses are in the displayed examples and appendix.
- Stefano Della Fiore, Alessandro Gnutti and Sven Polak,
  [The maximum cardinality of trifferent codes with lengths 5 and 6](https://www.sciencedirect.com/science/article/pii/S2666657X22000039),
  Examples and Counterexamples, 2022.
- Siddharth Bhandari and Abhishek Khetan,
  [Constructions and Upper Bounds for Trifferent Codes](https://arxiv.org/abs/2611.33212).
  This work gives asymptotic bounds and leaves the strict rate upper bound open.

