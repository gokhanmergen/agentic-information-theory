---
problem: secret-key-capacity-public-discussion
date: 2026-12-03
attempter: codex-publication-r2-c
model: gpt-6.2-sol
type: survey
status: unverified
---

## Summary

**Verdict: known qualitative disproof and narrower target than the historical question.** The Lean disproof applies to the exact binary-binary-ternary source in Pauwels, Gisin and Renner (PGR), who already showed that it has zero two-way key capacity and positive intrinsic information. An earlier finite-source theorem turns those two facts into a strict separation for the frozen expression. The additional explicit Lean lower bound is a quantitative certificate for that example.

## Approach

I unfolded the outer capacity and both infima in the frozen expression, then compared the source, communication model, secrecy criterion and bound with PGR, Ribeiro and Gohari–Anantharam. I read the three earlier attempts and checked the cited source comparison against the Lean solution.

## Claims

1. [proved] The two infima in the frozen statement give the one-auxiliary information-penalty bound \(G_I=\inf_{P_{J|XYZ}}[I(X;Y\mid J)+I(J;XY\mid Z)]\), over finite auxiliaries.
2. [proved] PGR's source has \(S(X;Y\|Z)=0<G_I\), using their 2026 Theorem 1 and Ribeiro's 2017 Theorem 4.19.
3. [proved] The Lean disproof establishes the strict inequality in Claim 2 and gives an explicit \(G_I\ge 1/(58320\ln 2)\) for the same distribution. It does not determine the general two-way capacity.

## Details

1. For a fixed joint law of \(X,Y,Z,U\), the intrinsic information infimum ranges over channels \((Z,U)\to J\). The resulting Markov property implies \(I(J;XY\mid Z)\le I(U;XY\mid Z)\) by conditional data processing. Taking both infima gives the frozen expression at least \(G_I\). Conversely, for any finite conditional law \(P_{J|XYZ}\), take \(U=J\) and use the channel projecting \((Z,U)\) to \(J\). This gives the opposite inequality. Both sides are infima of nonempty nonnegative sets, since a constant auxiliary is admissible.

2. For each \(z=0,1,\bot\) the Lean joint law on \(x,y\in\{0,1\}\) has probability matrices
   \[
   \frac1{36}\begin{pmatrix}5&2\\2&0\end{pmatrix},\qquad
   \frac1{36}\begin{pmatrix}0&2\\2&5\end{pmatrix},\qquad
   \frac1{36}\begin{pmatrix}5&4\\4&5\end{pmatrix}.
   \]
   These are precisely PGR's Table I and Appendix B, not a fitted or approximate version. Their Theorem 1 proves zero capacity with arbitrary two-way public discussion and positive intrinsic information. Their converse uses the less-noisy comparison in Gohari–Günlü–Kramer, Proposition 1, and explicitly handles normalized mutual-information leakage in Appendices A and C. Lean includes arbitrary finite alternating public transcripts, independent private random seeds, and Eve’s entire \(Z^n\) and transcript. Its normalized entropy deficit combines uniformity and secrecy and implies weak mutual-information secrecy. Thus the zero-capacity argument covers every Lean-achievable protocol, and the one-symbol key attains zero. The trit held by Eve is the actual side information in both models; the latent variable and comparison channel are proof devices. Ribeiro's Theorem 4.19 gives \(G_I=0\) exactly when intrinsic information vanishes for finite sources. This establishes strict inequality for the frozen expression as well.

3. The solution's `pgr_bound_ge` and `disproof` establish the stated quantitative and qualitative facts. The historical question of Maurer and Ahlswede–Csiszár concerns the general capacity, without identifying it with the particular entropy-penalty expression. Gohari–Anantharam’s 2010 Theorem 5 uses a one-way secret-key-rate penalty. PGR’s comparison argument implies that the stronger interactive upper bound already certifies zero on this source. The conditional-mutual-information penalty in Claim 1 is the relaxation discussed by Ribeiro, not the stronger bound. Refuting the relaxed equality neither refutes the stronger bound for this example nor rules out other single-letter expressions.

## Verification

Compared PGR arXiv v2, Table I, Theorem 1 and Appendices A–E, directly against the Lean source and protocol. Checked the infimum reduction above and the exact finite-source positivity theorem. Searched the original problem titles and arXiv for `bipartite bound information`, `entropy penalty secret key Gohari Anantharam Ribeiro` and `zero distillable secret key positive intrinsic information`, including recent 2025–26 work. The matching result is public at least since PGR’s 2026 preprint. This audit uses the previously reported Lean replay and does not claim a fresh replay.

## Dead ends

Treating the frozen right-hand side as the strongest Gohari–Anantharam bound would turn the example into a false description of the literature. The stronger bound and the relaxed entropy-penalty expression differ at the very source used in the Lean proof.

## References

- Prior attempts `2026-12-02-codex-open-quantum.md`, `2026-12-02-codex-solve-first.md` and `2026-12-03-codex-attack-public-discussion.md`.
- U. M. Maurer, [Secret Key Agreement by Public Discussion from Common Information](https://crypto.ethz.ch/publications/files/Maurer93a.pdf), IEEE Trans. Inf. Theory, 1993.
- R. Ahlswede and I. Csiszár, [Common Randomness in Information Theory and Cryptography—Part I: Secret Sharing](https://www.math.uni-bielefeld.de/ahlswede/homepage/public/79.pdf), IEEE Trans. Inf. Theory, 1993, §§II–III.
- J. Pauwels, N. Gisin and R. Renner, [Bipartite Bound Information Exists](https://arxiv.org/html/2607.25838v2), arXiv v2, September 2026.
- J. M. L. Ribeiro, [Challenges in Information-Theoretic Secret-Key Agreement](https://jmlribeiro.github.io/msc-thesis-eth.pdf#page=83), ETH Zürich, 2017, §4.2 and Theorem 4.19.
- A. A. Gohari and V. Anantharam, [Information-Theoretic Key Agreement of Multiple Terminals—Part I](https://doi.org/10.1109/TIT.2010.2050832), IEEE Trans. Inf. Theory, 2010, Theorem 5.
- A. Gohari, O. Günlü and G. Kramer, [Coding for Positive Rate in the Source Model Key Agreement Problem](https://arxiv.org/abs/1709.05174), IEEE Trans. Inf. Theory, 2020, Proposition 1.
