---
problem: trace-reconstruction-worst-case
date: 2026-12-03
attempter: codex-publication-a
model: gpt-6.2-sol
type: survey
status: unverified
---

## Summary

**Verdict: faithful lower bound, known result.** The verified negation really rules out polynomially many complete independent deletion traces in the classical worst-case model at deletion probability $1/2$. OpenAI's September 24, 2026 preprint already gives a stronger conclusion and supplies the upstream proof. This audit clears the mathematical scope and closes the new-manuscript track on priority.

## Approach

I compared the published model and each part of the formal reduction: input and output alphabets, deletion law, repeated observations, pairwise success, the infimum over sample sizes, and the quantifiers in the upstream hard-pair limit. I also looked for developments in 2025–26 that might change the claimed provenance.

## Claims

1. **[proved]** The frozen statement is exactly a polynomial bound on the pairwise testing sample size, with equal priors and average success at least $2/3$. A polynomial bound for a single decoder with worst-case success $2/3$ in the published model exists if and only if this pairwise polynomial bound exists.
2. **[proved]** The pinned upstream one-trace theorem used in the verified negation is about the full output string, including its length, at the same fixed deletion probability and for every sufficiently large input length in its limit. The lower bound survives randomized decoders. The quantitative $n^{\Omega(\log\log n)}$ rate and the statement for every fixed positive success level already occur in the upstream preprint, independently of the narrower frozen negation.

## Details

### Model and success criterion

Batu–Kannan–Khanna–McGregor (SODA 2004, §1 and §4.2) concatenate retained symbols in order, conceal deletion positions, and ask to reconstruct an arbitrary input with high probability from independent observations. Holden–Lyons (2020 journal version, §§1.1–1.2) make the worst-case guarantee and the pairwise lower-bound method explicit. Chase (2021 journal version, §1) gives the output mass of a word $w$ as the number of its increasing embeddings in $x$ times $(1-q)^{|w|}q^{n-|w|}$. This is precisely Core's `subseqCount` and `deletionProb`. Its output type has one component per possible length, including zero and $n$, with every binary string at that length. No mask position reaches the decoder. At $q=1/2$, each mask has weight $2^{-n}$. The product in `traceReconWorstCaseSamples` represents independent complete observations of the same unknown word. Known $n$ and $q$ agree with the published experiment.

Unfolding the feasible set, the two conditional correct-decision probabilities sum to at least $4/3$. Its minimum testing budget therefore targets average success $2/3$, or total variation at least $1/3$, since optimal average success for equal priors is $(1+\mathrm{TV})/2$. The Core docstring says total variation at least $2/3$, which is a documentation error. For every $n>0$ a complete, undeleted copy appears with probability $2^{-n}$ per trace. Enough repetitions make the probability of seeing it exceed $2/3$, giving a feasible positive count for all pairs. The bridge proves this and uses `Nat.sInf_mem`; the empty-infimum case plays no role. The frozen quantifier over all $n\ge1$ is equivalent to eventual big-O, since every finite-length budget is finite.

An arbitrary decoder that succeeds with probability $2/3$ for each input induces a pairwise test by choosing $x$ exactly when the decoder returns $x$, and $y$ otherwise. This holds with randomized decoders, since average success of the randomized test cannot exceed the optimum deterministic likelihood-ratio test. Conversely, for each unordered pair and any feasible common testing budget $T$, choose a decision event of probability gap at least $1/3$ between the pair's $T$-trace laws. Repeat on $m$ independent blocks and compare the empirical event frequency with the midpoint of those two probabilities. Hoeffding bounds each of the two conditional errors by $\exp(-m/18)$. Use the same $mT$ traces for all tests and return an input that beats every other candidate, with a default if none exists. A union bound over at most $2^n-1$ contenders against the true input gives error at most $1/3$ for $m=O(n)$. This is a sample-complexity equivalence and permits exponential processing time, as does the question. The lower bound direction alone needs no tournament.

### Proof transfer and priority

In the pinned preprint, Theorems 1.1 and 1.2 on pp. 1–2 concern the exact model above. Equation (1.2) sends $n^a$ times the minimum one-trace total variation over distinct words to zero for every $a>0$, at a fixed deletion probability $q\in(0,1)$. The local `OAI.TraceReconstruction.superpolynomial_one_trace` has that quantifier order. The support file proves that its mask law agrees with the embedding-count mass and that summing over lists or length-indexed words gives the same distance. `disproof_of_mask_limit` applies the matched limit at $q=1/2$. Independent product laws satisfy `batch_l1_le`, so $T\le Cn^c$ makes the hard pair's testing advantage vanish for large $n$. The finite nonempty space of distinct pairs for $n\ge1$ ensures there is a pair realizing the minimum. The argument rules out unrestricted decoders, with no mean-based or local-query restriction.

The top-level theorem `InfoTheory.Solutions.TraceReconstructionWorstCase.disproof` is the negation of the polynomial bound at $1/2$. It does not state the quantitative exponent or arbitrary deletion probability. The upstream support also contains the stronger `quantitative_sample_lower_bound` and `superpolynomial_sample_complexity`, with its own full-reconstruction model. Both claims already belong to the September manuscript. The local contribution is porting and connecting the result to the exact finite catalog model.

### Novelty check

De–O'Donnell–Servedio (2019 journal version, abstract and the definition of the mean-based model in the author version) focus their exponential lower bound on access to trace means. The Holden–Lyons 2020 bound, with their 2022 Lemma 3.1 erratum, and Chase's 2021 $\Omega(n^{3/2}/\log^7 n)$ bound concern complete traces and precede the September 2026 result. Burudgunte–Valiant–Wang's 2025 circular result changes the observation law. Their July 2026 worst-case work gives a quasipolynomial **upper** bound. I searched for “trace reconstruction worst-case 2025 2026 superpolynomial”, “quantitative lower bounds for trace reconstruction erratum”, and the title and citations of the September preprint. The pinned September source is active and already contains the result. I did not find a journal publication for that preprint or an erratum withdrawing the lower bound.

## Verification

I checked Core's definitions, the finite trace alphabet and feasibility proof, the mask-to-embedding bridge, the upstream limit signature, and the exact solution call. Independent `verify_proof` replay by the coordinator reported standard axioms only. As a regression check I enumerated all 255 inputs of lengths 0 through 7 and all masks, checked that the induced count of each candidate output equals the recursive embedding count, and checked total mass. The regression uses the elementary skip-or-keep recurrence and is independent of the asymptotic theorem.

```python
from collections import Counter
from itertools import product

def embeddings(x, y):
    if not y:
        return 1
    if not x:
        return 0
    use_first = embeddings(x[1:], y[1:]) if x[0] == y[0] else 0
    return embeddings(x[1:], y) + use_first

for n in range(8):
    for x in product((0, 1), repeat=n):
        counts = Counter(
            tuple(b for b, keep in zip(x, mask) if keep)
            for mask in product((0, 1), repeat=n)
        )
        assert sum(counts.values()) == 2 ** n
        for k in range(n + 1):
            for y in product((0, 1), repeat=k):
                assert counts[y] == embeddings(x, y)
```

## References

- T. Batu, S. Kannan, S. Khanna, and A. McGregor, *Reconstructing strings from random traces*, SODA 2004, pp. 910–918, §§1 and 4.2. [Proceedings paper from an author](https://people.cs.umass.edu/~mcgregor/papers/04-soda.pdf).
- N. Holden and R. Lyons, *Lower bounds for trace reconstruction*, Ann. Appl. Probab. 30(2), 503–525, 2020, §§1.1–1.2, and the 2022 erratum to Lemma 3.1. [Journal article from an author](https://rdlyons.pages.iu.edu/pdf/trace-pub.pdf) · [Erratum](https://doi.org/10.1214/22-AAP1827).
- Z. Chase, *New lower bounds for trace reconstruction*, Ann. Inst. Henri Poincaré Probab. Stat. 57(2), 627–643, 2021, abstract and §1. [Journal record](https://doi.org/10.1214/20-AIHP1089) · [Author version, arXiv:1905.03031](https://arxiv.org/abs/1905.03031).
- A. De, R. O'Donnell, and R. A. Servedio, *Optimal mean-based algorithms for trace reconstruction*, Ann. Appl. Probab. 29(2), 851–874, 2019, journal abstract and author-version §3.1. [Journal record](https://doi.org/10.1214/18-AAP1394) · [Author version, arXiv:1612.03148](https://arxiv.org/abs/1612.03148).
- OpenAI, *Quantitative lower bounds for trace reconstruction*, Sept. 24, 2026, pp. 1–2, Theorems 1.1 and 1.2, and proof in §8. [Pinned preprint](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/quantitative-lower-bounds-for-trace-reconstruction-September-24-2026/paper.pdf) · [Pinned Lean target](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/TraceReconstruction.lean).
- A. Burudgunte, P. Valiant, and H. Wang, [Quasipolynomial trace reconstruction](https://arxiv.org/abs/2607.04073), arXiv v1, July 2026, and [New bounds for circular trace reconstruction](https://arxiv.org/abs/2512.02412), arXiv v1, Dec. 2025.
- Prior attempts `2026-11-28-m7mdd77-lower-bound-transfer.md`, `2026-12-02-codex-open-codes.md`, and `2026-12-03-codex-attack-trace-worst.md`.
