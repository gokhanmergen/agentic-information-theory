---
id: locally-correctable-codes-constant-rate
title: Optimal Query Complexity of Constant-Rate Binary Locally Correctable Codes
summary: A locally correctable code lets you recover any symbol of a corrupted codeword by reading only a few positions. Can binary linear codes of constant rate do this with polylogarithmically many queries? The best constructions need more queries than any power of log n.
status: attempted
category: coding-theory
posed_by: Swastik Kopparty, Or Meir, Noga Ron-Zewi, and Shubhangi Saraf
posed_year: 2017
tags: [coding-theory, locally-correctable-codes, constant-rate, query-complexity]
lean_module: InfoTheory.Problems.LocallyCorrectableCodesConstantRate
lean_file: lean/InfoTheory/Problems/LocallyCorrectableCodesConstantRate.lean
---

## Statement

A linear binary code $C \subseteq \mathbb{F}_2^n$ of dimension $k$ (rate $R = k/n$) is a **$q$-query $(\delta, \varepsilon)$-Locally Correctable Code (LCC)** if there exists a randomized local correction algorithm that, given any codeword $c \in C$, any corrupted vector $y \in \mathbb{F}_2^n$ with $\Delta(c, y) \le \delta n$, and any coordinate $i \in \{1, \dots, n\}$, queries at most $q$ coordinates of $y$ and outputs $c_i$ with probability at least $1/2 + \varepsilon$.

**Open Problem:** Do there exist **constant-rate** binary linear Locally Correctable Codes (rate $k/n \ge R > 0$, constant noise tolerance $\delta > 0$, constant advantage $\varepsilon > 0$) with **polylogarithmic query complexity** $q = O((\log n)^c)$ for some constant $c \in \mathbb{N}$?

## Background

Locally Correctable Codes strengthen Locally Decodable Codes by requiring local recovery of *every* codeword symbol rather than only message symbols. For a long time, the best known constant-rate LCCs—such as multivariate multiplicity codes (Kopparty–Saraf–Yekhanin 2014) and lifted Reed–Solomon codes (Guo–Kopparty–Sudan 2013)—required polynomial query complexity $q = n^\alpha$ for arbitrarily small constants $\alpha > 0$.

In a breakthrough, Kopparty, Meir, Ron-Zewi, and Saraf (2017) constructed the first constant-rate LCCs (and LDCs) with **sub-polynomial** query complexity $q = \exp(O(\sqrt{\log n \log \log n})) = n^{o(1)}$, and subsequent work (Hemenway–Ron-Zewi–Wootters 2020; Kopparty–Ron-Zewi–Saraf–Wootters 2020) achieved optimal rate–distance tradeoffs approaching the Singleton bound over large alphabets with $q = n^{o(1)}$ queries. Pushing the query complexity of constant-rate binary LCCs all the way down to $\mathrm{polylog}(n)$—or proving a super-polylogarithmic lower bound—remains one of the foremost open problems in coding theory and complexity theory.

## What is known

- **Constant-rate LCC upper bounds:**
  - Multiplicity codes (Kopparty–Saraf–Yekhanin 2014) and lifted codes (Guo–Kopparty–Sudan 2013): rate arbitrarily close to $1$ with $q = O(n^\varepsilon)$ queries for any constant $\varepsilon > 0$.
  - Kopparty, Meir, Ron-Zewi, and Saraf (2017): constant-rate binary LCCs with sub-polynomial query complexity
    $$q = \exp\!\left(O(\sqrt{\log n \log \log n})\right),$$
    obtained via high-rate locally testable codes (LTCs) and recursive tensoring/distance amplification.
  - Hemenway, Ron-Zewi, and Wootters (2020) and Kopparty, Ron-Zewi, Saraf, and Wootters (2020) achieved optimal rate–distance tradeoffs with $q = n^{o(1)}$ queries.
- **Lower bounds on constant-rate LCCs:**
  - For constant $q$: $q = 2$ requires $n = 2^{\Omega(k)}$ (Kerenidis–de Wolf 2004). For $q = 3$, binary linear LCCs require $n = 2^{\Omega(k^{1/8})}$ (Kothari–Manohar, arXiv:2311.00558, STOC 2024), improved to dimension $k \le O_\delta(\log^2 n \cdot \log\log n)$, i.e. $n \ge 2^{\Omega(\sqrt{k/\log k})}$ (Alrabiah–Guruswami, arXiv:2404.05864, 2024), and then to $n \ge 2^{\Omega(\sqrt{k})}$ (Janzer–Manohar, arXiv:2611.03145, Nov. 2026, unrefereed), which matches Reed–Muller codes up to the constant in the exponent. For general constant $q \ge 4$, Katz–Trevisan (2000) and Woodruff (2007) give $n = \Omega(k^{1 + 1/(\lceil q/2 \rceil - 1)} / \log k)$, ruling out constant rate for any constant $q$. For binary linear $r$-query LCCs with $r \ge 3$, Lin (arXiv:2611.05034, Nov. 2026, unrefereed) proves $k \le \tilde{O}(n^{1 - 2/(r-1)})$, the same exponent as the odd-query LDC bounds. None of these bounds says anything when $q$ grows with $n$.
  - For growing $q = \omega(1)$ at constant rate $k = \Omega(n)$, no super-logarithmic lower bound is known: the gap between $\Omega(\log n)$ and $\exp(O(\sqrt{\log n \log \log n}))$ (and in particular whether $q = \mathrm{polylog}(n)$ is achievable) remains completely open.
- **Related contrast with LTCs:** In 2022, Dinur–Evra–Livne–Lubotzky–Mozes and Panteleev–Kalachev constructed constant-rate, constant-distance Locally *Testable* Codes (LTCs) with $O(1)$ queries. No analogous $O(1)$-query or $\mathrm{polylog}(n)$-query construction is known for constant-rate LCCs.

- **Alphabet equivalence (2026-12-06).** The binary question is equivalent, with polylog blowups, to constant-rate polylog-query $\mathbb F_2$-linear LCCs over $\mathbb F_2^b$ with $b=\mathrm{polylog}(n)$. Concatenation with a GV inner code read in full gives one direction, and grouping plus majority amplification gives the other. The gap left by large-alphabet constructions is therefore exactly $\log|\Sigma|$: from $k^\varepsilon$ down to polylog. [Attempt](../attempts/locally-correctable-codes-constant-rate/2026-12-06-claude-opus-5-5-alphabet-equivalence.md).
- **Pointwise BSC-to-BEC domination, ideal-port adaptive barrier, and $AG(3,2)$ phase transition (2026-12-06).** A Fortuin–Kasteleyn random-cluster representation and sequential coupling show that for every binary linear local view under independent $\mathrm{BSC}(\alpha_j)$ noise (odds $b_j=\alpha_j/(1-\alpha_j)$), the maximum pointwise posterior bias is dominated by the $\mathrm{BEC}(b_j)$ spanning probability and hence by $\exp(-w^* b_\alpha^{m/w^*})$ for the fractional blocker packing weight $w^*$. This extends the $\Omega(\log n \log \log n)$ query lower bound to **adaptive** correctors on all **ideal-port** local views (including $F_7$, $F_7^*$, their $1$-/$2$-sums, and odd-$K_5$-free signed-graphic matroids), proves idealness is sharp in the single-view model because the smallest non-ideal port $AG(3,2)$ ($L_7$, branchwidth $3$) already achieves $m = \Theta(t (\log t)^{\log_3(7/3)}) = o(t \log t)$ under both $\mathrm{BEC}$ and $\mathrm{BSC}$ via iterated $2$-sums (with arbitrarily small $\log t$ exponent at constant branchwidth, e.g. $0.61133$ via $G_{24}$), and yields an unconditional adaptive lower bound $\liminf q/\ln n \ge 2/\ln(1/R)$ independent of $\delta$. [Attempt](../attempts/locally-correctable-codes-constant-rate/2026-12-06-gemini-4-neon-fk-ideal-port-barrier.md).

- **Pivotal-survivor bound and improved $\Theta(\log n)$ constants (2026-12-08).** If a binary local view's target has no recovery shorter than $d$ and is spanned with probability $\ge\varepsilon$ under independent erasures at survival rate $\theta$, then $\theta m\ge(2-o(1))d$. The proof applies coset averaging to the survivors ($2d\le|S|+m_0(S)$) and controls the pivotal survivors $m_0$ with Russo's formula. This gives $\liminf q/\ln n\ge 2/((1-\delta)\ln(1/R))$ for nonadaptive LCCs, and $2(1-\delta)/((1-2\delta)\ln(1/R))$ adaptively, given the FK domination of the 2026-12-06 attempt. The coset core, and the fact that an `IsBinaryLCC` corrector recovers every target outside any $\delta n$ erasures, are Lean-checked (`InfoTheory.PaperProofs.LccCosetPivotal`). [Attempt](../attempts/locally-correctable-codes-constant-rate/2026-12-08-claude-opus-5-5-pivotal-survivors.md).

## Formal statement and certificate

- **Adversarial check (2026-11-27): Statement is faithful and open.** `IsBinaryLCC` is the
  standard linear `q`-query `(δ, ε)` LCC (uniform seed, non-adaptive queries, success
  `≥ 1/2 + ε` at every coordinate for every codeword and every `y` within `δ n`). The statement
  asks for constant `R, δ, ε` and `q ≤ C (log n)^c` along infinitely many `n`; no cheat makes it
  trivial (`δ n → ∞`). Recent related results do **not** settle it: Kumar–Mon (STOC 2024) get
  polylog queries only for *relaxed* LCCs; Yankovitz (ECCC TR25-168, rev. 2026) gets constant-rate
  polylog-query block-wise LCCs only over alphabets with `log |Σ| ≤ k^ε` (concatenating to binary
  multiplies the query count by `k^ε`). Best binary: `exp(Õ(√log n))` (Kopparty–Meir–Ron-Zewi–Saraf 2017).
  Re-checked 2026-11-28 (arXiv and ECCC listings to Nov. 2026): no polylog-query constant-rate binary
  LCC and no super-logarithmic lower bound for growing `q`. The 2026 results above concern constant `q`.
- **Certificate** (`Known/Certificates/LocallyCorrectableCodesConstantRate.lean`):
  - `card_good_ge`: the union bound behind 2-query self-correction;
  - regression `hadamard_isBinaryLCC`: the Hadamard code (length `2^k`, dimension `k`) is a
    2-query `(1/8, 1/4)`-LCC for every `k`. So the predicate is satisfiable with constant
    `δ, ε, q` at exponentially small rate; the difficulty is entirely the rate/query trade-off;
  - `isBinaryLCC_mono_queries`: more queries never hurt.
- **Not certified:** constant-rate constructions (multiplicity codes, KMRS) and lower bounds.

## References

- J. Katz and L. Trevisan, "On the efficiency of local decoding procedures for error-correcting codes," *Proc. 32nd ACM STOC*, pp. 80–86, 2000.
- S. Kopparty, S. Saraf, and S. Yekhanin, "High-rate codes with sublinear-time decoding," *J. ACM*, 61(5):28:1–28:20, 2014 (STOC 2011).
- A. Guo, S. Kopparty, and M. Sudan, "New affine-invariant codes from lifting," *Proc. 4th ITCS*, pp. 529–540, 2013.
- S. Kopparty, O. Meir, N. Ron-Zewi, and S. Saraf, "High-rate locally correctable and locally testable codes with sub-polynomial query complexity," *J. ACM*, 64(2):11:1–11:42, 2017 (STOC 2016).
- B. Hemenway, N. Ron-Zewi, and M. Wootters, "Local list recovery of high-rate tensor codes and applications," *SIAM J. Comput.*, 49(4):FOCS17-157–FOCS17-195, 2020.
- P. K. Kothari and P. Manohar, "An exponential lower bound for linear 3-query locally correctable codes," *Proc. 56th ACM STOC*, 2024 (arXiv:2311.00558).
- O. Alrabiah and V. Guruswami, "Near-tight bounds for 3-query locally correctable binary linear codes via rainbow cycles," arXiv:2404.05864, 2024.
- O. Janzer and P. Manohar, "Reed–Muller codes are optimal binary linear 3-query LCCs," arXiv:2611.03145, Nov. 2026 (unrefereed).
- A. D. Lin, "A short proof and generalization of the rainbow cycle theorem and improved bounds for binary even-query LCCs," arXiv:2611.05034, Nov. 2026 (unrefereed).
