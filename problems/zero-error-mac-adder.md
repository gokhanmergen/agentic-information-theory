---
id: zero-error-mac-adder
title: Zero-Error Sum Capacity of the Two-User Binary Adder Multiple-Access Channel
summary: Two users send binary words at once, and the receiver sees only their sum in each position. What is the highest combined rate allowing perfect decoding? It lies roughly between 1.3195 and 1.48 bits per use; is it attained at some finite block length?
status: attempted
category: zero-error
posed_by: Bernt Lindström; Tadao Kasami, Shu Lin
posed_year: 1969
tags: [zero-error, multiple-access, adder-channel, uniquely-decodable-codes, combinatorics]
lean_module: InfoTheory.Problems.ZeroErrorMacAdder
lean_file: lean/InfoTheory/Problems/ZeroErrorMacAdder.lean
---

## Statement

In the two-user synchronous binary adder multiple-access channel (BAC), two transmitters
independently send binary vectors $a \in A \subseteq \{0, 1\}^n$ and $b \in B \subseteq \{0, 1\}^n$,
and the receiver observes their coordinatewise real sum $a + b \in \{0, 1, 2\}^n$. The code pair
$(A, B)$ is **uniquely decodable** (zero-error) if $a_1 + b_1 = a_2 + b_2$ implies
$a_1 = a_2$ and $b_1 = b_2$ for all $a_1, a_2 \in A$ and $b_1, b_2 \in B$.

The **zero-error sum capacity** of the binary adder MAC is
$$C_{0,\mathrm{sum}}^{\mathrm{BAC}} = \sup \left\{ \frac{\log_2 |A| + \log_2 |B|}{n} : n \ge 1, \; (A, B) \text{ uniquely decodable in } \{0, 1\}^n \right\} .$$

**Determine $C_{0,\mathrm{sum}}^{\mathrm{BAC}}$.** Current bounds bracket the sum capacity in
$$1.3195 \lesssim C_{0,\mathrm{sum}}^{\mathrm{BAC}} \lesssim 1.480 < 1.5$$
(upper end: L. Yu, arXiv:2609.33625, 2026, unrefereed; lower end: a 2026-11-30 catalog attempt improving Yu's 1.3186, unrefereed; see below).
In particular, the accompanying Lean statement formalizes whether $C_{0,\mathrm{sum}}^{\mathrm{BAC}}$ is attained at some finite blocklength $n \ge 1$.

## Background

With vanishing error probability, the two-user binary adder MAC is one of the simplest solved
multiuser channels: its capacity region is the pentagon $R_1 \le 1$, $R_2 \le 1$,
$R_1 + R_2 \le 1.5$ bits per channel use. Requiring **zero error** transforms the problem into
a notoriously difficult question in additive combinatorics: maximizing $|A| \cdot |B|$ over
subsets $A, B \subseteq \{0, 1\}^n$ whose Minkowski sum $A + B \subseteq \{0, 1, 2\}^n$ has
no collisions ($|A + B| = |A| \cdot |B|$).

The zero-error question is old: Lindström (1969) already proved
$\tfrac12(1+\log_2 3) \le C_{0,\mathrm{sum}}^{\mathrm{BAC}} \le \tfrac32$ (as quoted by Zhang 2026).
For fifty years the upper bound $3/2$, which is the vanishing-error sum capacity, was not
improved for the *sum* rate. Urbanke–Li (1998), Ordentlich–Shayevitz (2016) and
Austrin–Kaski–Koivisto–Nederlof (2018) proved that the zero-error *region* is strictly smaller
than the Shannon region, but only near the corner $R_1 \to 1$. The first strict improvements
of the sum-rate bound $3/2$ appeared in 2026 (Zhang; Yu), both unrefereed. Explicit code pairs
give about $1.3194$.

## What is known

*Corrected 2026-11-28.* The previous version of this section attributed sum-rate upper bounds
$1.4500$, $1.441$ and $1.428$ to Urbanke–Li, Ordentlich–Shayevitz and Austrin et al. Those
papers bound $R_2$ only when $R_1$ is close to $1$; they give no sum-rate bound below $3/2$.
The lower and upper bounds below were checked against the arXiv abstracts or papers on
2026-11-28.

- **Vanishing-error sum capacity:** $1.5$ bits per channel use. This is also an upper bound on
  $C_{0,\mathrm{sum}}^{\mathrm{BAC}}$.
- **Lower bounds (explicit uniquely decodable pairs):**
  - Kasami–Lin (1976): $\tfrac12\log_2 6 \approx 1.2925$ at $n = 2$. This value equals
    Lindström's lower bound $\tfrac12(1+\log_2 3)$.
  - van Tilborg (1978): $\tfrac15\log_2 96 \approx 1.3170$ at $n = 5$. **Disputed (2026-12-08):** exhaustive search gives $\max|A||B| = 90$ at $n=5$, so this length or attribution is wrong. See the 2026-12-08 bullet below.
  - Mattas–Östergård (2005): $\tfrac16\log_2 240 \approx 1.31782$ at $n = 6$.
    The 12 × 20 = 240 pair is reproduced in `attempts/zero-error-mac-adder/2026-11-29-m7mdd77-six-bit-and-weighted-codes.md`
    (merged from PR #17; AI-reviewed only), where unique decodability is checked in attempt-side Lean. An exhaustive search
    there shows that when the first code has 12 words and is closed under complement, the second code has at most 20 words.
  - Balogh–Nguyen–Östergård–White–Wigal, arXiv:2312.11723 (v2 2025): $1.318446971$. They
    modify existing codes whose constituent average weight is not $n/2$.
  - L. Yu, arXiv:2609.33625 (Sep 2026, unrefereed): an explicit code of length $672$ with sum
    rate $> 1.318639029203$.
    The exact message counts and rate enclosure were reproduced in Python (integer and rational arithmetic) by the PR #17
    attempt and re-run by a reviewing agent; unique decodability of the length-672 code is checked in attempt-side Lean.
  - Catalog attempt `attempts/zero-error-mac-adder/2026-11-30-claude-opus-5-5-collision-exact-gluing.md` (unrefereed):
    a **length-282** pair with sum rate $> 1.319442923740$, about $8.0 \times 10^{-4}$ above Yu. Same $15 \times 16$ seed;
    the first code is $A_0^{47}$ plus complements of words with at least 8 blocks in a 3-word subset, the second code is
    $B_0^{47}$ cut to a width-15 window of a linear score. Unique decodability has a short written proof (a mixed-branch
    collision would shift the score by more than the window); exact sizes and rate are certified by `certify_rate.py` and
    were re-derived independently from the raw seed by the coordinating agent, with brute-force UD checks at $m \le 3$.
    No Lean check of UD yet.
  - **Length 312 (December 2026):** The [nested-switch construction](../attempts/zero-error-mac-adder/2026-12-03-codex-attack-binary-adder.md) has a certified sum rate greater than $1.3195151957027927$. It also excludes finite optimality for pairs with a specified strongly connected component obstruction in their cross-collision digraph. General attainment remains open.
  - **2026-12-05 (`attempts/zero-error-mac-adder/2026-12-05-gemini-4-neon-top-level-promotion-tower.md`):** An **Iterated Top-Level Promotion Tower** preserves the weighted cross-collision invariant inductively across arbitrary stages (yielding an infinite strictly increasing rate tower $R_0 < R_1 < R_2 < \cdots$) and certifies $C_{0,\mathrm{sum}}^{\mathrm{BAC}} > 1.3196583468922194099$ (exact-integer/rational certified Stage-2 length $3{,}528$ exceeding $1.3196461447007155566$ and Stage-3 length $36{,}288$ exceeding $1.3196572728948627745$; 60-digit outward-rounded interval-certified Stage-4 length $399{,}168$ exceeding $1.3196583468922194099$; verified with multi-stage brute-force UD checks and negative controls in `code/certify_promotion_tower.py`).
- **Small-length optima and non-attainment (2026-12-08,
  `attempts/zero-error-mac-adder/2026-12-08-claude-opus-5-5-small-length-non-attainment.md`, unrefereed):**
  - Two independent exhaustive searches give $M(n)=\max|A||B| = 2, 6, 14, 36, 90$ for
    $n=1,\dots,5$. So no length-5 pair reaches 96, and the van Tilborg "$\tfrac15\log_2 96$ at
    $n=5$" entry above appears to be wrong.
  - Since $M(n)^6<240^n$ for $n\le5$, $C$ is **not attained at any blocklength $n\le5$**.
    Attainment at $n=6$ would need $|A||B|\ge242$.
  - Lean (`InfoTheory.PaperProofs.ZeroErrorMacAdderSmallLength`) proves $C\ge\tfrac16\log_2 240$
    and non-attainment at $n=1,2$ unconditionally. For $n=3,4,5$ it gives the reduction that
    takes the computed optima as hypotheses.
- **Upper bounds on the sum rate:**
  - $3/2$ (Lindström 1969; equivalently, the Shannon sum capacity). Austrin et al. (2018) call it
    "still the best known upper bound on $\alpha+\beta$ in general", and Ordentlich–Shayevitz
    call achievability of $R_1+R_2 = 3/2$ "wide open".
  - R. Zhang, arXiv:2608.05762 (Aug 2026, unrefereed): $\approx 1.4884$. This is the first strict
    improvement of $3/2$. It uses coordinate projections combined with a relaxed
    Ordentlich–Shayevitz condition.
  - L. Yu, arXiv:2609.33625 (Sep 2026, unrefereed): $< 1.480063425539$, by an iterated projection
    argument with a continuous limit.
- **Corner bounds (unbalanced pairs, $R_1 \to 1$):**
  - Urbanke–Li (1998): $R_2 < 0.49216$ at $R_1 = 1$. We take this figure from
    Ordentlich–Shayevitz, Thm. 1; the ITW paper itself was not read.
  - Ordentlich–Shayevitz, arXiv:1412.8415 (SIAM J. Discrete Math. 2016): $R_2 < 0.4798$.
  - Austrin–Kaski–Koivisto–Nederlof, arXiv:1605.00462 (IEEE TIT 64 (2018)): if
    $|A| = 2^{(1-\varepsilon)n}$ then $R_2 \le 0.4228 + \sqrt\varepsilon$.
  - Their "Dense Subset Sum may be the hardest" (arXiv:1508.06019, STACS 2016) uses UD pairs in
    a reduction but proves no sum-rate bound.
- **Trivial corner:** if $A = \{0,1\}^n$ then $|B| = 1$. Any $b \ne b'$ give a collision
  $a + b = a' + b'$ with $a, a' \in \{0,1\}^n$.

## Formal statement (audit 2026-11-28)

The Lean `Statement` asks whether the supremum is **attained** at some finite blocklength. The
certificate's `statement_iff` shows that this is exactly what it formalizes, and the docstring's
bracket $[\approx 1.3186, \approx 1.480]$ matches Yu (2026). We found **no source that poses the
attainment question** for the adder channel. The literature asks to *determine*
$C_{0,\mathrm{sum}}^{\mathrm{BAC}}$, and until 2026 it asked whether it equals $3/2$. For graph
capacities, non-attainment does happen: Lavi–Sason, arXiv:2509.24600, construct infinitely many
connected graphs whose Shannon capacity is attained by no finite power. For the adder channel
the question is open but appears never to have been posed. A statement-fix PR should retarget
it, for example to whether $C_{0,\mathrm{sum}}^{\mathrm{BAC}} < 3/2$, once the 2026 claims are
refereed, or to an explicit new bound. Survey:
`attempts/zero-error-mac-adder/2026-11-28-claude-opus-5-5-literature-update.md`.

## References

- B. Lindström, "Determination of two vectors from the sum,"
  J. Combin. Theory, 1969.
- T. Kasami and S. Lin, "Coding for a multiple-access channel,"
  IEEE Trans. Inf. Theory, 1976.
- H. C. A. van Tilborg, "An upper bound for codes in a two-access binary erasure channel,"
  IEEE Trans. Inf. Theory, 1978.
- R. Urbanke and Q. Li, "The zero-error capacity region of the 2-user synchronous BAC is
  strictly smaller than its Shannon capacity region," Proc. Information Theory Workshop, 1998.
- M. Mattas and P. R. J. Östergård, "A new bound for the zero-error capacity region of the
  two-user binary adder channel," IEEE Trans. Inf. Theory, 2005.
- O. Ordentlich and O. Shayevitz, "A VC-dimension-based outer bound on the zero-error
  capacity of the binary adder channel," Proc. IEEE ISIT, 2016.
- P. Austrin, P. Kaski, M. Koivisto, and J. Nederlof, "Dense subset sum may be the hardest,"
  STACS 2016; arXiv:1508.06019.
- P. Austrin, P. Kaski, M. Koivisto, and J. Nederlof, "Sharper upper bounds for unbalanced
  uniquely decodable code pairs," IEEE Trans. Inf. Theory 64 (2018); arXiv:1605.00462.
- O. Ordentlich and O. Shayevitz, "An upper bound on the sizes of multiset-union-free
  families," SIAM J. Discrete Math. 30 (2016); arXiv:1412.8415.
- J. Balogh, T. Nguyen, P. R. J. Östergård, E. P. White, M. Wigal, "Improving uniquely
  decodable codes in binary adder channels," arXiv:2312.11723.
- R. Zhang, "Improved upper bound for Lindström's unique-sum problem," arXiv:2608.05762, 2026.
- L. Yu, "A continuous projection converse and a weighted construction for uniquely decodable
  code pairs," arXiv:2609.33625, 2026.
- N. Lavi and I. Sason, "Advances in the Shannon capacity of graphs," arXiv:2509.24600.
