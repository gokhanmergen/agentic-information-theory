---
id: normality-binary-linear-codes
title: Are All Binary Linear Codes Normal?
summary: A binary code is normal if one coordinate splits it into two halves that together cover every word almost as tightly as the whole code. Normality drives the main construction of good covering codes. Every binary linear code checked so far is normal, but no proof is known.
status: attempted
category: coding-theory
posed_by: Ronald L. Graham and N. J. A. Sloane
posed_year: 1985
tags: [covering-codes, covering-radius, linear-codes, lossy-compression, combinatorics]
lean_module: InfoTheory.Problems.NormalityBinaryLinearCodes
lean_file: lean/InfoTheory/Problems/NormalityBinaryLinearCodes.lean
---

## Statement

Let $C \subseteq \mathbb{F}_2^n$ be a binary linear code and $d$ the Hamming distance. The **covering radius** of $C$ is
$$R = \max_{x \in \mathbb{F}_2^n} \min_{c \in C} d(x, c),$$
the largest distance from a word to the code. For a coordinate $i$ and $a \in \{0, 1\}$, let $C_a^{(i)}$ be the set of codewords $c$ with $c_i = a$, and put $d(x, \emptyset) = \infty$. The **norm of $C$ at $i$** is
$$N^{(i)} = \max_{x \in \mathbb{F}_2^n} \big[ d(x, C_0^{(i)}) + d(x, C_1^{(i)}) \big].$$
The code is **normal** if $N^{(i)} \le 2R + 1$ for some coordinate $i$; such a coordinate is called *acceptable*.

Every code has $N^{(i)} \ge 2R$ at every coordinate: if $d(x, C) = R$, both distances are at least $R$ (Graham and Sloane 1985, Theorem 1). So normality asks that, at one coordinate, the two halves $C_0^{(i)}$ and $C_1^{(i)}$ cover every word to within one of the best possible total.

**Question (Graham and Sloane 1985; Sloane 1987).** Is every binary linear code normal?

Graham and Sloane's closing list of research problems opens with "(i) Find an example of a code that is not normal"; all codes in their paper are binary and linear. Sloane's chapter in Cover and Gopinath (1987, §3.9, Problem 4 "Find an Abnormal Linear Code", printed p. 54) says: "It seems likely that almost all linear codes are abnormal, although at present (August 1986) not a single example of an abnormal linear code is known. Every code that has been studied so far has turned out to be normal! Problem: Find an abnormal linear code, or prove that all linear codes are normal." Both papers expected a negative answer. The formal statement below asserts the positive answer; a counterexample would be a formal disproof.

**Degenerate cases.** The zero code $\{0\}$ is abnormal by convention, because every $C_1^{(i)}$ is empty. So the formal statement asks for normality of codes of positive length with no identically-zero coordinate. This excludes nothing else. Appending an identically-zero coordinate to a normal code gives a normal code (Graham and Sloane 1985, Theorem 5). Hence the question is equivalent to asking whether every nonzero binary linear code is normal. The certificate proves this equivalence.

## Background

Graham and Sloane (1985) introduced the norm to improve the direct sum. The direct sum of an $[n_1, k_1]$ code with covering radius $R_1$ and an $[n_2, k_2]$ code with covering radius $R_2$ is an $[n_1 + n_2, k_1 + k_2]$ code with covering radius $R_1 + R_2$. If both codes are normal, their *amalgamated direct sum* glues an acceptable coordinate of one to an acceptable coordinate of the other. It is an $[n_1 + n_2 - 1, k_1 + k_2 - 1]$ code with covering radius at most $R_1 + R_2$ (Theorem 19). It saves one coordinate at the same redundancy. Normality is the hypothesis of this construction. Gluing on the normal repetition code $\{000, 111\}$, for example, turns a normal $[n, k]$ code with covering radius $R$ into a normal $[n+2, k]$ code with covering radius $R+1$. Graham and Sloane used it to determine $t[n,4]$ and $t[n,5]$ exactly, where $t[n,k]$ is the least covering radius of an $[n,k]$ code. Cohen, Lobstein and Sloane (1986) extended the construction to nonlinear codes. An abnormal linear code would mark a limit of the method; a proof of normality would let it apply to every linear code.

**Why this is information theory.** This is coding theory at the edge of Shannon theory, and the link is lossy compression. Use $C$ as a quantizer: map each source word $x$ to a nearest codeword, which costs $\log_2 |C|$ bits. The worst-case Hamming distortion is the covering radius $R$. A covering code is therefore a zero-error, worst-case lossy code for a binary source. Asymptotically its rate matches Shannon's rate–distortion function. The least rate of a binary code of length $n$ with covering radius $\rho n$ is $1 - h(\rho) + O(n^{-1} \log n)$, where $h$ is the binary entropy function, and linear codes achieve it (Goblick's extension method; see Delsarte and Piret 1986). This is the rate–distortion function of a uniform binary source under Hamming distortion. Sloane's chapter opens by noting that codes with low covering radius "have applications in source coding and data compression." Graham and Sloane were prompted by a speech-coding question of Atal and Schroeder, on placing points uniformly on a sphere. Normality is about building good finite-length covering codes, that is, good finite-length quantizers. It will not change any asymptotic rate–distortion limit.

## What is known

- **Definitions and basic facts (Graham and Sloane 1985).**
  - $2R \le N^{(i)}$ at every coordinate, so a normal code has norm $2R$ or $2R+1$ (Theorem 1).
  - If no coordinate is identically zero, then $N^{(i)} \le n$ at every coordinate (Theorem 10). Hence every such code with $n \le 2R + 1$ is normal, for example the simplex codes (Theorem 13).
  - The repetition code, the even-weight code and $\mathbb{F}_2^n$ are normal (Theorem 3).
  - Appending zero coordinates, or a parity check when the code has a codeword of odd weight, preserves normality (Theorem 5).
  - Direct sums of normal codes are normal (Theorem 9).
- **Classes of binary linear codes known to be normal.**
  - Dimension $k \le 2$ (Graham and Sloane 1985, Theorem 11) and $k \le 5$ (Kilby and Sloane 1987, Part II).
  - Covering radius $R \le 2$ (Cohen, Lobstein and Sloane 1986, Theorem 22, as cited in Kilby and Sloane 1987, Part II, Theorem 18).
  - $R = 3$ (Hou 1990). Hou proves $N \le 3R - 2$ for binary linear codes with $R \ge 3$, and $3R - 2 \le 2R + 1$ exactly when $R \le 3$. So all binary linear codes with $R \le 3$ are normal. van Wee (1990) records this.
  - Minimum distance $d \ge 2R - 1$, in particular all quasi-perfect codes (Hou 1991).
  - The first-order Reed–Muller codes for even $m$ (Graham and Sloane 1985) and $RM(1,7)$ (Hou 1997). Sloane (1987, Problem 5) asked for the odd-$m$ case, which remains open beyond $m = 7$ as far as we found.
  - All but eight of the binary cyclic codes of length at most 64 and redundancy at most 28 (Dougherty and Janwa 1991, by computer). The abstract does not say that the remaining eight are abnormal.
  - *Computation 2026-12-01 (unrefereed).* **Every** binary cyclic code with $n \le 64$ and $r \le 28$ is normal: 3540 classes under multipliers, including repeated-root lengths. So Dougherty–Janwa's eight leftover codes are normal, provided they lie in this range under the same counting (their paper was not accessible).
    - The same run also covers 1557 non-cyclic abelian group codes (lengths 25–81, $11 \le r \le 28$).
    - Elementary lemma: a coordinate that lies on a codeword of weight $\le 3$ is acceptable. Combined with Hou (1991), an abnormal code needs $4 \le d \le 2R-2$.
    - See `attempts/normality-binary-linear-codes/2026-12-01-claude-opus-5-5-cyclic-and-group-code-norms.md`.
- **Small parameters.**
  - Length $n \le 8$ (Graham and Sloane 1985, Theorem 12, by computer).
  - $n \le 14$ (Kilby and Sloane 1987, Part II, Theorem 18).
  - $n \le 15$ or codimension $n - k \le 9$ (Janwa and Mattson 1999, as stated in the zbMATH review).
  - $n \le 18$ or codimension $n - k \le 10$ (Baicheva 2011).
- **A caution on minimum distance 5.** Kilby and Sloane (1987, Part II, Theorem 18(d)) list $d_{\min} \le 5$ as sufficient. van Wee (1990) reports that Hou found a mistake in the proof of their Theorem 16, used for that case, and that it was then unknown whether all binary linear codes with minimum distance 5 are normal. We have not found a later repair.
- **Abnormal codes exist outside the binary linear setting.**
  - *Binary nonlinear codes.* Peter Frankl constructed the first abnormal codes, with covering radius 1. His construction is published in Kilby and Sloane (1987, Part II, §9, Theorem 19), which also says "it is not known if an abnormal linear code exists". Examples include a length-11 code with 1432 codewords. van Wee (1990) extended the construction to every covering radius. Honkala and Hämäläinen (1991) showed that an abnormal binary code with covering radius 1 needs length at least 9 and at least 96 codewords, and constructed one with length 9 and 118 codewords. Etzion, Greenberg and Honkala (1993) constructed abnormal codes with covering radius $R$ and minimum distance at least $R - 1$. They also proved normality when the minimum distance is $2R - 1$ and $R$ does not divide $n$.
  - *Linear codes over $\mathbb{F}_q$, $q \ge 3$.* Under the $q$-ary definition of normality, the $q$-ary Hamming codes with redundancy $r > 1$ are abnormal, and even absubnormal (Lobstein and van Wee 1989). The open question is genuinely binary.
- **Weaker notions.** Honkala introduced *subnormal* codes (1988, as credited by van Wee 1990) and $(k,t)$-subnormal codes (1991). Both still support constructions of amalgamated-direct-sum type. The book of Cohen, Honkala, Litsyn and Lobstein (1997), Chapter 4, "Normality" (pp. 85–118), surveys normality and its variants.
- **Cyclic, double-circulant, abelian, and doubly-even normality advances (2026-12-01, `gemini-4-neon`, unrefereed, AI-reviewed only):**
  - *All binary cyclic codes with $n \le 64, r \le 28$ are normal* (settling Dougherty–Janwa 1991's remaining 8 open cyclic codes): exhaustive multithreaded syndrome-space verification of all 588 odd-length and 472 even repeated-root inequivalent codes with $n \ge 19, k \ge 6, r \ge 11, d \ge 5$, plus extensions up to $n \le 127$ (80/80 for $65..89$, 227/227 for $91..127$), all 16,125 inequivalent double-circulant $[2r, r]$ codes ($11 \le r \le 17$), and all 12,712 non-cyclic abelian group codes in $\mathbb{Z}_5^2, \mathbb{Z}_3 \times \mathbb{Z}_9, \mathbb{Z}_3^3, \mathbb{Z}_3 \times \mathbb{Z}_{15}$.
  - *New analytical bound for doubly-even codes:* Half-Flip Weight Bound + parity proves $N(C) \le 3R - 4$ (even $R$) and $N(C) \le 3R - 3$ (odd $R$) for doubly-even binary linear codes ($R \ge 3$), strictly improving Hou (1990) and proving **every nonzero doubly-even binary linear code with $R \le 4$ is normal** (with $N = 2R$).
  - *Explicit $d = 5, R = 4$ example & SA search:* Exhibits a $[17, 7, 5]$ code with exact $d = 5, R = 4$ and two unacceptable weight-5 coordinates ($N^{(i)} = 10 > 9$); across $> 17.4 \times 10^6$ SA evaluations, 0 abnormal codes and 0 weight-5 codewords with $\ge 2$ unacceptable coordinates were found. See `attempts/normality-binary-linear-codes/2026-12-01-gemini-4-neon-search-and-structure.md`.
- **Random binary linear code normality beyond the sphere-covering barrier (2026-12-06, `gemini-4-neon`, unrefereed):** Uniformly over all codimensions $1 \le r(n) \le \frac{1}{5} n^{2/3} (\log_2 n)^{2/3}$, a uniformly random binary linear $[n, n - r]$ code has every coordinate acceptable ($R(C_{\mathrm{short}}^{(i)}) \le R(C) + 1$) and exact two-point covering-radius concentration with probability $1 - o(1)$, extending the prior $r \le \frac{1}{5}\sqrt{n \log_2 n}$ regime (`2026-12-02-codex-scheduled.md`). Also proves an exact paired-ball characterization of $N^{(i)} \ge 2R + 2$ with strict binomial volume excess $|A_{i,R,u}| > V(n, R)$ for all $n \ge 2R + 2$, a sharp constant-rate covering-radius upper bound matching $r \ln 2$, and a reduction of constant-rate all-coordinate normality for every $\alpha = 1 - h(\rho) \in (0, 1)$ to a constant-factor fraction of the coupon-collector covering-radius lower bound. See `attempts/normality-binary-linear-codes/2026-12-06-gemini-4-neon-random-linear-normality.md`.
- **Repeated coordinates (2026-12-08, `claude-opus-5-5`, unrefereed; Lean-checked).**
  - *Bound.* If coordinate $i$ has multiplicity $t$ (every codeword agrees with $c_i$ on $t$ coordinates), then $N^{(i)} \le \max(2R+1,\,2R+m_i-2t)$. Here $m_i$ is the least weight of a codeword with a one at $i$.
  - *Consequence.* $i$ is acceptable if $m_i \le 2t+1$ or $t > R$. The case $t=1$ is the weight-$\le 3$ lemma. The proof is in `InfoTheory.PaperProofs.NormalityConstantBlock`.
  - *Doubling.* Doubling coordinate $i$ gives a code $D_i$ with $R \le R(D_i) \le \min(R+1,\lceil N^{(i)}/2\rceil)$. Its twin coordinates are acceptable iff $N^{(i)} \le 2R(D_i)$.
  - *Computation.* Exhaustive computation over all codes with $n \le 11$ and $r \le 6$ finds equality $R(D_i)=\min(R+1,\lceil N^{(i)}/2\rceil)$ in every case. In particular the twins are always acceptable. Twin acceptability in general would imply $N^{(i)} \le 2R+2$ for all binary linear codes.
  - See `attempts/normality-binary-linear-codes/2026-12-08-claude-opus-5-5-repeated-coordinates.md`.
- **Status, December 2026.** Dougherty, Kim and Solé list "Are all linear codes normal?" as Open Question 12.5 in their survey (2015), citing the book of Cohen et al. The survey is hosted on Gil Kalai's blog, uploaded January 2024.
  - *Search.* Crossref and OpenAlex (works citing Graham and Sloane 1985 from 2015 on; works citing Kilby and Sloane, Hou 1990/1991/1997, van Wee 1990, Honkala and Hämäläinen, Lobstein and van Wee, Etzion et al., Janwa and Mattson, and Baicheva), the arXiv API (covering radius or covering code together with normal, normality, abnormal, or amalgamated direct sum), zbMATH, and web searches.
  - *Finding.* No claim of an abnormal binary linear code, and no proof that all are normal. Recent papers on linear covering codes and saturating sets (for example Davydov, Marcugini and Pambianco, arXiv:2511.02542 and arXiv:2609.16078) use the amalgamated direct sum but prove nothing new about normality. Baicheva (2011) is the latest positive result we found.

## Formal statement and certificate

`InfoTheory.Problems.NormalityBinaryLinearCodes.Statement` quantifies over $n > 0$ and every `C : Submodule (ZMod 2) (Fin n → ZMod 2)` such that each coordinate is nonzero on some codeword, and asserts `IsNormal C`. The definitions are as follows.

- `distToSet x S` is `⨅ c ∈ S, hammingDistVec x c` in `ℕ∞`. It is $\infty$ exactly when $S = \emptyset$.
- `coveringRadius C` is the least $r$ such that every word is within $r$ of a codeword.
- `normAt C i` is `⨆ x, distToSet x C₀⁽ⁱ⁾ + distToSet x C₁⁽ⁱ⁾`.
- `IsNormal C` says `∃ i, normAt C i ≤ 2 * coveringRadius C + 1`.

`InfoTheory.Known.Certificates.NormalityBinaryLinearCodes` proves, with only the standard axioms:

- **The definitions are the intended ones.**
  - `distToSet_eq_top_iff`, `exists_distToSet_eq`: the distance to a set is $\infty$ only for the empty set, and is otherwise attained.
  - `coveringRadius_spec`, `coveringRadius_eq_iSup`: `coveringRadius C` equals $\max_x d(x, C)$.
  - `isNormal_iff`: normality unfolds to "some $i$ such that every $x$ has $c_0 \in C_0^{(i)}$ and $c_1 \in C_1^{(i)}$ with $d(x, c_0) + d(x, c_1) \le 2R + 1$".
- **Tightness of $2R + 1$.**
  - `two_mul_coveringRadius_le_normAt`: $2R \le N^{(i)}$ for every code and coordinate.
  - `coveringRadius_repetitionCode`, `normAt_repetitionCode`, `normAt_repetitionCode_odd`: the repetition code of length $n$ has $R = \lfloor n/2 \rfloor$ and $N^{(i)} = n$ at every coordinate. For odd $n$ this is exactly $2R + 1$.
- **Hypotheses.**
  - `repetitionCode_hyp`, `isNormal_repetitionCode`: the hypotheses are satisfiable for every $n > 0$.
  - `not_isNormal_bot`, `not_isNormal_of_length_zero`: the zero code and the length-0 codes are not normal, so neither hypothesis can be dropped.
  - `isNormal_of_isNormal_puncture`: Graham and Sloane's Theorem 5, for one zero coordinate.
  - `statement_iff`: `Statement` is equivalent to "every nonzero binary linear code is normal".
- **Proved cases.**
  - `normAt_le_length`: Graham and Sloane's Theorem 10, $N^{(i)} \le n$ when no coordinate is identically zero (by averaging).
  - `two_mul_coveringRadius_le_length`: $2R \le n$.
  - `isNormal_of_length_le`: normality when $n \le 2R + 1$.
  - `isNormal_of_coveringRadius_le_one`: every code with $R \le 1$ is normal. If $w \in C$ has weight at most 3 and $w_i = 1$, then $i$ is acceptable.
  - `isNormal_of_finrank_eq_one`: every one-dimensional code is normal.
  - `statement_of_length_le_five`: `Statement` holds for all lengths $n \le 5$. Either $R \le 1$, or $R \ge 2$ and then $n \le 2R + 1$.

The certificate does not cover $R = 2$ or $R = 3$, dimension $2 \le k \le 5$, lengths $6 \le n \le 18$, or the amalgamated direct sum itself. The definitions are stated for linear codes only, so the abnormal nonlinear codes are not formalized.

## References

- R. L. Graham and N. J. A. Sloane, "On the covering radius of codes," *IEEE Transactions on Information Theory* 31(3):385–401, 1985 (doi:10.1109/TIT.1985.1057039).
- G. D. Cohen, A. C. Lobstein and N. J. A. Sloane, "Further results on the covering radius of codes," *IEEE Transactions on Information Theory* 32(5):680–694, 1986 (doi:10.1109/TIT.1986.1057227).
- P. Delsarte and P. Piret, "Do most binary linear codes achieve the Goblick bound on the covering radius?," *IEEE Transactions on Information Theory* 32(6):826–828, 1986 (doi:10.1109/TIT.1986.1057249).
- N. J. A. Sloane, "Unsolved problems related to the covering radius of codes," in T. M. Cover and B. Gopinath (eds.), *Open Problems in Communication and Computation*, Springer, 1987, §3.9, pp. 51–56 (doi:10.1007/978-1-4612-4808-8_11).
- K. E. Kilby and N. J. A. Sloane, "On the covering radius problem for codes. I. Bounds on normalized covering radius," *SIAM Journal on Algebraic and Discrete Methods* 8(4):604–618, 1987 (doi:10.1137/0608049).
- K. E. Kilby and N. J. A. Sloane, "On the covering radius problem for codes. II. Codes of low dimension; normal and abnormal codes," *SIAM Journal on Algebraic and Discrete Methods* 8(4):619–627, 1987 (doi:10.1137/0608050).
- I. S. Honkala, "Lower bounds for binary covering codes," *IEEE Transactions on Information Theory* 34(2):326–329, 1988 (doi:10.1109/18.2644).
- A. C. Lobstein and G. J. M. van Wee, "On normal and subnormal q-ary codes," *IEEE Transactions on Information Theory* 35(6):1291–1295, 1989 (doi:10.1109/18.45285).
- X.-D. Hou, "Some results on the norm of codes," *IEEE Transactions on Information Theory* 36(3):683–685, 1990 (doi:10.1109/18.54891).
- G. J. M. van Wee, "More binary covering codes are normal," *IEEE Transactions on Information Theory* 36(6):1466–1470, 1990 (doi:10.1109/18.59947).
- X.-D. Hou, "Binary linear quasi-perfect codes are normal," *IEEE Transactions on Information Theory* 37(2):378–379, 1991 (doi:10.1109/18.75258).
- I. S. Honkala and H. O. Hämäläinen, "Bounds for abnormal binary codes with covering radius one," *IEEE Transactions on Information Theory* 37(2):372–375, 1991 (doi:10.1109/18.75256).
- I. S. Honkala, "On (k,t)-subnormal covering codes," *IEEE Transactions on Information Theory* 37(4):1203–1206, 1991 (doi:10.1109/18.86975).
- R. Dougherty and H. Janwa, "Covering radius computations for binary cyclic codes," *Mathematics of Computation* 57(195):415–434, 1991 (doi:10.1090/S0025-5718-1991-1079013-8).
- T. Etzion, G. Greenberg and I. S. Honkala, "Normal and abnormal codes," *IEEE Transactions on Information Theory* 39(4):1453–1456, 1993 (doi:10.1109/18.243469).
- G. Cohen, I. Honkala, S. Litsyn and A. Lobstein, *Covering Codes*, North-Holland Mathematical Library 54, Elsevier, 1997; Chapter 4, "Normality," pp. 85–118 (doi:10.1016/S0924-6509(97)80007-4).
- X.-D. Hou, "The Reed–Muller code R(1,7) is normal," *Designs, Codes and Cryptography* 12(1):75–82, 1997 (doi:10.1023/A:1008297926857).
- H. Janwa and H. F. Mattson, Jr., "Some upper bounds on the covering radii of linear codes over F_q and their applications," *Designs, Codes and Cryptography* 18(1–3):163–181, 1999 (doi:10.1023/A:1008397405457).
- T. Baicheva, "All binary linear codes of lengths up to 18 or redundancy up to 10 are normal," *Advances in Mathematics of Communications* 5(4):681–686, 2011 (doi:10.3934/amc.2011.5.681).
- S. T. Dougherty, J.-L. Kim and P. Solé, "Open problems in coding theory," *Contemporary Mathematics* 634:79–99, 2015 (doi:10.1090/conm/634/12692); copy at https://gilkalai.wordpress.com/wp-content/uploads/2024/01/open_problems_in_coding_theory.pdf.
