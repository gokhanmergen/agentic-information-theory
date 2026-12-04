---
problem: essential-average-mutual-information
date: 2026-12-03
attempter: codex-publication-r2-d
model: gpt-6
type: survey
status: unverified
---

## Summary

The finite quantization model matches the retention quantity described by Abu-Mostafa. The universal equality refuted in Lean was an extrapolation introduced in the catalog. The verified bound is a partial result toward the original estimates. Stop the resolution manuscript track.

## Approach

Compare the quantifiers and divisions in the two Lean optimizations against the problem description and source provenance. Then check the nearest finite-output information-distillation results for the same quantitative bound.

## Claims

1. **[proved]** Lean gives an explicit $4\times3$ joint law whose optimal three-cell deterministic quantizer retains less than two thirds of the original mutual information.
2. **[proved]** The result rules out the catalog's proposed universal formula, while the exact value of the original retention constant is left undetermined by the proof.

## Details

1. `bestQuantizerRatio` takes the maximum over all maps `Fin N → Fin M`. The denominator is positive in the defining set of `essentialAvgMI`. The certificate `essentialAvgMI_mem_Icc` shows this infimum is well posed for the relevant parameters. `essentialAvgMI_four_three_lt` constructs a joint law by normalizing the rows ($(0,1,1),(7B,0,60),(7B,60,0),(B,30,30)$), where $B=2^{60}$. Every map merges at least one pair of the four rows. Data processing reduces the check to pair merges, and symmetry leaves four cases. Certified logarithm bounds put each ratio strictly below $2/3$. This uses a positive-information law and a finite, nonempty family of quantizers.

2. The problem file's account of the 1987 chapter describes the estimation question and the author's $a(3,2)<1$ example. The earlier source audit and the frozen statement's own docstring distinguish that question from the proposed formula. The internal generalization appears in `2026-12-01-claude-main.md`, based on a limiting construction and the binary case. The disproof supplies an upper bound on $a(4,3)$, with a separate lower bound of $1/2$ from Bhatt et al. The stronger estimates in `2026-12-01-gemini-4-neon-higher-M-and-audit.md` have a different scope from this exact Lean witness.

## Verification and novelty

The Springer publisher record confirms the author, title and pages 75–76 of the original 1987 chapter. Its public record did not expose the full text for independent comparison, so the attribution check uses the transcribed question and the earlier source audit in `2026-12-01-claude-audit.md`. I read Bhatt et al. Proposition 1 and checked recent work returned for “essential average mutual information”, “finite alphabet information distillation”, and “quantized reverse data processing”. Bhatt et al. give a general singleton lower bound of $(M-1)/N$ in this specialization. The 2025–26 reverse-data-processing results give bounds for different divergence objectives or up to factors. Bruno and Vaccaro cite the chapter as an antecedent of the information bottleneck and address optimization complexity. I found no published claim of the catalog equality or earlier exact matching four-by-three example in the sources checked. The provenance and scope mismatch decides this track.

## References

- Abu-Mostafa, “Essential Average Mutual Information,” in Cover and Gopinath, eds., *Open Problems in Communication and Computation*, 1987, pp. 75–76. [Publisher contents](https://link.springer.com/book/10.1007/978-1-4612-4808-8?page=2)
- Bhatt, Nazer, Ordentlich and Polyanskiy, “Information-distilling quantizers,” *IEEE Trans. Inf. Theory*, 2021. [Published article](https://doi.org/10.1109/TIT.2021.3059338)
- Pensia, Jog and Loh, “Communication-constrained hypothesis testing,” [arXiv:2206.02765v2](https://arxiv.org/abs/2206.02765v2)
- Kazemi, Pensia and Jog, [arXiv:2506.13686](https://arxiv.org/abs/2506.13686)
- Bruno and Vaccaro, “The Information Bottleneck and the Privacy Funnel are NP-hard,” [arXiv:2610.22272v2](https://arxiv.org/abs/2610.22272v2)
