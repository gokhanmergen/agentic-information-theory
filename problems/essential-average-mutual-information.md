---
id: essential-average-mutual-information
title: "Essential Average Mutual Information: How Much Information Survives Optimal Quantization?"
summary: Compress an observation with N possible values down to M values, as many as the target it carries information about, keeping as much mutual information as possible. What fraction can always be kept? The conjectured worst case is (M-1)/(N-1). It is proved here for a binary target and open for larger targets.
status: partially-solved
formal_status: disproved
formal_status_note: "Lean disproves the catalog formula (M−1)/(N−1) with a 4-by-3 law. The certified upper bound is partial progress on Abu-Mostafa’s published question about estimates for the retention constant."
category: entropy-inequalities
posed_by: Yaser S. Abu-Mostafa
posed_year: 1987
tags: [mutual-information, quantization, data-processing-inequality, information-bottleneck, log-loss, channel-output-quantization]
lean_module: InfoTheory.Problems.EssentialAverageMutualInformation
lean_file: lean/InfoTheory/Problems/EssentialAverageMutualInformation.lean
---

## Statement

Let $(S, C)$ be jointly distributed, $(S, C) \sim p(s, c)$, with $S \in \{0, \dots, N-1\}$ and $C \in \{0, \dots, M-1\}$. A *quantizer* is any map $f : \{0, \dots, N-1\} \to \{0, \dots, M-1\}$, so $f(S)$ has as many values as $C$. Abu-Mostafa (1987) defines

$$a(N, M) \;=\; \inf_{p(s,c)\,:\; I(S;C) > 0}\ \max_{f}\ \frac{I(f(S); C)}{I(S; C)}$$

and asks for estimates of these numbers. By the data processing inequality $I(f(S); C) \le I(S; C)$, so $a(N, M) \le 1$. If $N \le M$ an injective $f$ loses nothing, so $a(N, M) = 1$. The question is how much information the best compression of $S$ to $|C|$ letters must lose in the worst case.

**Conjecture (formal Statement).** For all $2 \le M \le N$,
$$a(N, M) = \frac{M - 1}{N - 1}.$$

The upper bound $a(N, M) \le (M-1)/(N-1)$ holds for all $M$ (construction below, `[sketch]`). For $M = 2$ the matching lower bound is proved in the attempt file `attempts/essential-average-mutual-information/2026-12-01-claude-main.md` (unverified; the case $N = 3$ is machine-checked), so $a(N, 2) = 1/(N-1)$. Every case with $M \ge 3$ and $N > M$ is open. The smallest is $a(4, 3)$, known only to lie in $[1/2, 2/3]$.

**The original problem.** Abu-Mostafa's motivation is estimation: $f(S)$ plays the role of "the optimal estimate of $C$ when only $S$ is known". He asks, for example, "What can we say about $I(\hat C; C)$ if we know that $I(S; C) = 3$ bits?" (Cover–Gopinath 1987, §3.17, p. 75; the OCR of the estimate's symbol is garbled). He shows $a(3, 2) < 1$ by the example

| $p(s, c)$ | $s = 0$ | $s = 1$ | $s = 2$ |
|---|---|---|---|
| $c = 0$ | $1/3$ | $1/6$ | $0$ |
| $c = 1$ | $0$ | $1/6$ | $1/3$ |

in which each of the merges $f(0) = f(1)$, $f(1) = f(2)$, $f(2) = f(0)$ gives $I(f(S); C) < I(S; C)$. He lists two generalizations (p. 76):

1. compress $S$ to $K$ levels instead of $M$, which defines $a(N, M, K)$;
2. to avoid very weak dependence, restrict the infimum to $I(S; C) \ge \theta$, or to $I(S;C)$ at least $\theta$ times an entropy (the OCR of this second condition is garbled).

## Background

**Why this is information theory.** The quantity $\max_f I(f(S); C)$ is the central object of several standard problems.

- **Channel-output quantization.** Read $C$ as a channel input and $S$ as the channel output. Then $f$ is a decoder-side quantizer with $M$ cells, and $I(C; f(S))$ is the mutual information that survives quantization. Designing such quantizers is standard in decoder implementation and polar-code construction (Kurkoski–Yagi 2014; Kartowsky–Tal 2019). The number $a(N, M)$ is the worst-case fraction of $I(C;S)$ that the best $|C|$-level quantizer of an $N$-letter output keeps.
- **Information bottleneck and log-loss.** $\max_{f : |f| \le K} I(f(S); C)$ is a deterministic, fixed-cardinality form of the information bottleneck, tied to remote source coding under logarithmic loss. Bhatt, Nazer, Ordentlich and Polyanskiy (2021) call it "information distillation" and study its worst case as $I(S;C) \to 0$ when $|S|$ is unbounded.
- **Reverse data processing.** For binary $C$, $I(S;C)$ is a Jensen–Shannon-type $f$-divergence between $P_{S \mid C = 0}$ and $P_{S \mid C = 1}$. A lower bound on $a(N, 2)$ is then a sharp-constant *reverse* data processing inequality for deterministic binary tests (compare Pensia–Jog–Loh, who prove such inequalities up to constants).

The problem therefore asks for the sharp constant in an inequality between two mutual informations, $\max_f I(f(S); C) \ge a(N, M)\, I(S; C)$.

For binary $C$ only threshold quantizers matter. Burshtein, Della Pietra, Kanevsky and Nádas (1992, Thm. 1; as used by Bhatt et al. 2021, §II) show that an optimal $K$-cell quantizer can be taken to have convex cells in the space of posteriors $P_{C \mid S = s}$. For binary $C$ the cells are intervals of $P(C = 1 \mid S = s)$, which gives the dynamic-programming algorithm of Kurkoski–Yagi (2014).

## What is known

1. **Trivial bounds.** $a(N, M) \le 1$, and $a(N, M) = 1$ for $N \le M$. Both are certified in Lean.

2. **Abu-Mostafa's example** (1987). For the $3 \times 2$ table above, $I(S;C) = 2/3$ bit. The best binary quantizer isolates $s = 0$ (or $s = 2$) and keeps $\tfrac12 \log_2 3 - \tfrac13 \approx 0.459$ bit. The ratio is $\tfrac34 \log_2 3 - \tfrac12 \approx 0.689$, so $a(3, 2) < 1$. Certified in Lean.

3. **General lower bound** (Bhatt–Nazer–Ordentlich–Polyanskiy 2021, Prop. 1). For every joint law with finite $|S|$ and every $K < |S|$, some $K$-level quantizer keeps at least $\frac{K-1}{|S|} I(S; C)$. The proof keeps the $K - 1$ symbols with the largest $p(s)\, D(P_{C|S=s} \,\|\, P_C)$ as singletons and merges the rest. It holds for every alphabet size of $C$. Hence $a(N, M) \ge (M-1)/N$ for $N > M$. Their Corollary 1 also gives $\max_{|f| \le K} I(f(S);C) \ge \frac{K-1}{M} \max_{|f| \le M} I(f(S);C)$ for $K < M$.

4. **Upper bound $a(N, M) \le (M-1)/(N-1)$** `[sketch]` and the exact binary value **$a(N, 2) = 1/(N-1)$** `[proved]` are new, unrefereed results recorded in `attempts/essential-average-mutual-information/2026-12-01-claude-main.md` (status: unverified). The case $a(3,2) = 1/2$ is machine-checked in Lean (see below). The same attempt gives a local (weak-dependence) argument that no perturbation beats $(M-1)/(N-1)$ for any $M$, shows the $K < M$ analogue fails ($a(3,3,2) \le 0.430$), and reports numerics for $M \ge 3$ that never went below $(M-1)/(N-1)$.

5. **Disproof of the $a(N, M) = (M-1)/(N-1)$ conjecture for $M \ge 3$ (2026-12-01, `gemini-4-neon`, machine-checked in Lean 4, not yet human-reviewed):** The formal `Statement` is **false**, already at the smallest open case $(N, M) = (4, 3)$. An explicit symmetric $4 \times 3$ integer witness $P_0$ achieves $\max_f I(f(S); C)/I(S; C) \approx 0.655476 < 2/3$ (formalized and kernel-checked in `lean/InfoTheory/Solutions/EssentialAverageMutualInformation.lean`, `verify_proof.py --verify essential-average-mutual-information` OK, standard axioms only). Analytically, a rare-event family proves $a(4, 3) \le 0.63944101 < 2/3$, $a(M+1, M) < (M-1)/M$ for **every** $M \ge 3$, and $\liminf_{M \to \infty} M(1 - a(M+1, M)) \ge 2\ln 2 \approx 1.38629 > 1$, alongside concrete finite-MI `mpmath.iv` counterexamples for $(5, 4)$ and $(6, 5)$. The same attempt audits `2026-12-01-claude-main.md` (verifying $a(N, 2) = 1/(N-1)$ and the local $\chi^2$ bound completely rigorous, and upgrading $a(N, M) \le (M-1)/(N-1)$ from `[sketch]` to `[proved]`). Exact values of $a(N, M)$ for $M \ge 3$ remain open. See `attempts/essential-average-mutual-information/2026-12-01-gemini-4-neon-higher-M-and-audit.md`.

6. **Summary of bounds.** For $2 \le M < N$: $\tfrac{M-1}{N} \le a(N, M) \le \tfrac{M-1}{N-1}$ (lower bound: Bhatt et al.; upper bound: proved). For $M = 2$, $a(N, 2) = 1/(N-1)$ (verified); for $N = M+1, M \ge 3$, $a(M+1, M) < (M-1)/M$ strictly (e.g. $\tfrac12 \le a(4, 3) \le 0.639441 < \tfrac23$).

6. **Novelty check (December 2026).**
    - Semantic Scholar and OpenAlex list one citation of Abu-Mostafa's chapter: Bruno–Vaccaro (arXiv:2610.22272, 2026). It notes that the information-bottleneck problem was studied there and does not address $a(N, M)$.
    - We checked Bhatt et al. (2021) (Prop. 1, Cor. 1 and its lower-bound constructions) and the papers citing it, including Pensia–Jog–Loh (reverse data processing up to constant factors) and 2024–2026 work on quantizer design and information-bottleneck hardness.
    - We found no paper that determines $a(N, M)$ for any $N > M$, or that proves the exact constant $1/(N-1)$ for binary $C$.

## Formal statement and certificate

`InfoTheory.Problems.EssentialAverageMutualInformation` defines:

- `quantizedInfo P f = mutualInfo (P.map (fun sc => (f sc.1, sc.2)))` for `P : ProbDist (Fin N × Fin M)` and `f : Fin N → Fin M`;
- `bestQuantizerRatio P = (⨆ f, quantizedInfo P f) / mutualInfo P`;
- `essentialAvgMI N M = sInf {r | ∃ P, 0 < mutualInfo P ∧ r = bestQuantizerRatio P}`.

`Statement` is `∀ N M, 2 ≤ M → M ≤ N → essentialAvgMI N M = (M - 1)/(N - 1)` (as reals).

**Junk values are ruled out.** The `iSup` ranges over the finite nonempty type `Fin N → Fin M` and is attained. The defining set is nonempty for $N, M \ge 2$, and every element lies in $[0,1]$, so the `sInf` is a genuine infimum in $[0, 1]$.

`InfoTheory.Known.Certificates.EssentialAverageMutualInformation` proves, with standard axioms only:

- data processing for `quantizedInfo` (`quantizedInfo_le`), that the maximum is attained (`exists_quantizedInfo_eq_iSup`), and `0 ≤ essentialAvgMI N M ≤ 1` for $N, M \ge 2$ (`essentialAvgMI_mem_Icc`);
- `essentialAvgMI N M = 1` for $2 \le N \le M$ (`essentialAvgMI_eq_one_of_le`), so the diagonal instances of `Statement` hold (`statement_diag`);
- Abu-Mostafa's example: `I(S;C) = 2/3`, every binary `f` loses information, and the best ratio is `(3/4) log₂ 3 - 1/2` (`abuMostafaLaw_bestQuantizerRatio`, `abuMostafaLaw_quantizedInfo_lt`), so `essentialAvgMI 3 2 < 1`;
- the erasure family: `bestQuantizerRatio P_a ≤ 1/2 + a / ln 2` (`erasure_bestQuantizerRatio_le`), hence `essentialAvgMI 3 2 ≤ 1/2`;
- the lower bound `1/2 ≤ essentialAvgMI 3 2` (`half_le_essentialAvgMI_three_two`, via `exists_two_quantizers`: $I(S;C) \le I_a + I_c$ for the quantizers isolating the two extreme rows in slope order);
- therefore **`essentialAvgMI 3 2 = 1/2`**, the instance $N = 3$, $M = 2$ of `Statement` (`statement_three_two`).

Not certified: $a(N, 2) = 1/(N-1)$ for $N \ge 4$, the general upper-bound construction, the Bhatt et al. lower bound $(M-1)/N$, and every case with $M \ge 3$, $N > M$.

## Literature and scope audit

The 1987 problem asks for estimates of the smallest proportion of mutual information retained by the best deterministic $M$-cell quantizer. The universal formula $(M-1)/(N-1)$ is a repository extrapolation. The verified $4\times3$ witness bounds $a(4,3)$ strictly below $2/3$, so it separates the proposed formula from the real optimum without determining the general constant. The earlier anchor $a(3,2)=1/2$ is separately certified. The public publisher record and prior source audit were available. The publisher's full chapter was not available through the public listing.

[Abu-Mostafa, publisher contents](https://link.springer.com/book/10.1007/978-1-4612-4808-8?page=2)

[Audit record](../attempts/essential-average-mutual-information/2026-12-05-sol-lit-audit.md)

## References

- Y. S. Abu-Mostafa, "Essential average mutual information," in T. M. Cover and B. Gopinath (eds.), *Open Problems in Communication and Computation*, Springer, 1987, §3.17, pp. 75–76 (doi:10.1007/978-1-4612-4808-8_19).
- D. Burshtein, V. Della Pietra, D. Kanevsky and A. Nádas, "Minimum impurity partitions," *The Annals of Statistics* 20(3):1637–1646, 1992.
- B. M. Kurkoski and H. Yagi, "Quantization of binary-input discrete memoryless channels," *IEEE Transactions on Information Theory* 60(8):4544–4552, 2014 (arXiv:1107.5637).
- A. Kartowsky and I. Tal, "Greedy-merge degrading has optimal power-law," *IEEE Transactions on Information Theory* 65(2):917–934, 2019 (arXiv:1701.02119).
- A. Bhatt, B. Nazer, O. Ordentlich and Y. Polyanskiy, "Information-distilling quantizers," *IEEE Transactions on Information Theory* 67(4):2472–2487, 2021 (arXiv:1812.03031; ISIT 2017).
- A. Pensia, V. Jog and P.-L. Loh, "Communication-constrained hypothesis testing: optimality, robustness, and reverse data processing inequalities," arXiv:2206.02765, 2022 (v2 2023).
- R. Bruno and U. Vaccaro, "The information bottleneck and the privacy funnel are NP-hard," arXiv:2610.22272, 2026.
