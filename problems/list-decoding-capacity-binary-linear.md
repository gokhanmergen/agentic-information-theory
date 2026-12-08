---
id: list-decoding-capacity-binary-linear
title: Optimal List Size of Binary Linear Codes Approaching List-Decoding Capacity
summary: List decoding lets a decoder output a short list of candidate messages. Near list-decoding capacity, random binary linear codes need lists of about h(p)/ε. Can any binary linear code do substantially better, or is this list size optimal among all linear codes?
status: attempted
category: coding-theory
posed_by: Peter Elias; Venkatesan Guruswami, Johan Håstad, and Swastik Kopparty
posed_year: 1957
tags: [coding-theory, list-decoding, binary-linear-codes, capacity]
lean_module: InfoTheory.Problems.ListDecodingCapacityBinaryLinear
lean_file: lean/InfoTheory/Problems/ListDecodingCapacityBinaryLinear.lean
---

## Statement

A binary code $C \subseteq \{0, 1\}^n$ is **$(p, L)$-list-decodable** if every Hamming ball of radius $p n$ in $\{0, 1\}^n$ contains at most $L$ codewords of $C$. By the list-decoding capacity theorem (Elias 1957; Wozencraft 1958), the maximum asymptotic rate of $(p, L)$-list-decodable binary codes with subexponential list size is $1 - h(p)$ for every $p \in (0, 1/2)$.

At rate $R = 1 - h(p) - \varepsilon$ (gap $\varepsilon > 0$ to list-decoding capacity), random binary linear codes achieve $(p, L)$-list-decodability with $L \le h(p)/\varepsilon + 2$ and fail below $\lfloor h(p)/\varepsilon \rfloor$ (Li–Wootters 2021; Guruswami–Li–Mosheiff–Resch–Silas–Wootters 2022). Silas (2026) shows that the list size is $\lfloor h(p)/\varepsilon\rfloor$ or $\lfloor h(p)/\varepsilon\rfloor + 1$ w.h.p. Meanwhile, the best known lower bound valid for **arbitrary** (not necessarily random) binary codes is only $L = \Omega_p(\log(1/\varepsilon))$ (Blinovsky; short proof by Guruswami–Narayanan). *(Correction 2026-11-28: this sentence previously claimed an $\Omega_p(1/\varepsilon)$ lower bound for arbitrary codes. Bounds of order $1/\varepsilon$ are known only for random or random linear codes. For arbitrary codes the best are $\Omega_p(\log(1/\varepsilon))$ for standard list decoding and $\Omega_p(1/\sqrt{\varepsilon})$ for the stronger average-radius notion.)*

**Open Problem:** Is the random-linear-code list-size threshold $L \sim h(p)/\varepsilon$ asymptotically optimal among **all** binary linear codes approaching list-decoding capacity? That is, for every $p \in (0, 1/2)$ and every constant $c < h(p)$, does there exist $\varepsilon_0 > 0$ such that for all $\varepsilon \in (0, \varepsilon_0)$ and sufficiently large $n$, no binary linear code $C \subseteq \mathbb{F}_2^n$ of rate at least $1 - h(p) - \varepsilon$ is $(p, \lfloor c / \varepsilon \rfloor)$-list-decodable?

## Background

List decoding (introduced independently by Elias and Wozencraft in 1957–1958) allows correcting up to twice as many adversarial errors as unique decoding, pushing the error radius up to $p < 1/2$ at positive rate $1 - h(p) - \varepsilon$. For decades, a major question was whether *linear* binary codes could even achieve $L = O(1/\varepsilon)$ list size (matching completely random nonlinear codes) rather than $L = 2^{O(1/\varepsilon)}$ as given by Zyablov and Pinsker (1981).

Guruswami, Håstad, and Kopparty (2011) resolved the $O(1/\varepsilon)$ scaling for random binary linear codes, and Li and Wootters (2021) pinned down the exact list size of *random* binary linear codes to $\lfloor h(p)/\varepsilon \rfloor + O(1)$, while Mosheiff, Resch, Ron-Zewi, Silas, and Wootters (2020) proved that sparse LDPC codes also achieve list-decoding capacity with constant list size. However, just as the Gilbert–Varshamov problem asks whether any binary code can beat random coding for unique decoding ($L = 1$), determining the exact optimal list size (leading constant in $1/\varepsilon$) achievable by *arbitrary* binary linear codes—as well as the exact rate–radius tradeoff $R_L(p)$ for any fixed $L \ge 2$—remains open.

## What is known

- **Random nonlinear codes:** Achieve rate $1 - h(p) - \varepsilon$ with list size $L = \lceil 1/\varepsilon \rceil$ (and random codes of size $2^{(1 - h(p) - \varepsilon)n}$ have sharp list-size threshold around $\Theta(1/\varepsilon)$).
- **Random binary linear codes:**
  - Zyablov and Pinsker (1981) proved $L \le 2^{O(1/\varepsilon)}$.
  - Guruswami, Håstad, and Kopparty (2011) proved $L \le C(p)/\varepsilon$ for random binary linear codes (and over $\mathbb{F}_q$ with $q$-dependent constant).
  - Li and Wootters (2021, arXiv:1801.07839) proved that a random binary linear code of rate $1 - h(p) - \varepsilon$ is with high probability $(p, L)$-list-decodable for $L = h(p)/\varepsilon + 2$.
  - Guruswami, Li, Mosheiff, Resch, Silas, and Wootters (2022) proved a matching converse for *random* binary linear codes: w.h.p. they are **not** $(p, L)$-list-decodable for $L < \lfloor h(p)/\varepsilon \rfloor$.
- **Structured / LDPC codes:** Mosheiff, Resch, Ron-Zewi, Silas, and Wootters (2020) proved that random Gallager LDPC codes achieve list-decoding capacity with constant list size $L = O_{p, \varepsilon}(1)$.
- **Lower bounds for all codes:** Blinovsky (1986) established combinatorial list-size lower bounds for binary codes (and Guruswami–Vadhan 2010 gave a clean proof of $L = \Omega(1/\varepsilon^2)$ at the zero-rate radius $p = 1/2 - \varepsilon$). At interior radii $p \in (0, 1/2)$ and rate $1 - h(p) - \varepsilon$, the best lower bound for arbitrary codes is $L = \Omega_p(\log(1/\varepsilon))$. Guruswami–Narayanan (arXiv:1202.6086, IEEE TIT 2014) give a short proof of it, show it cannot be improved by the constant-weight zero-rate technique, and prove $\Omega_p(1/\sqrt\varepsilon)$ only for **average-radius** list decoding. Their abstract describes "the exponential gap between the known upper bound (of $O(1/\gamma)$) and lower bound (of $\Omega_p(\log(1/\gamma))$)". The $c/\varepsilon$ lower bounds of Rudra (2011) and Guruswami–Narayanan concern random (linear) codes. *(Corrected 2026-11-28; see the note in the Statement.)*
- **Random linear codes, 2026 (unrefereed):**
  - Silas (arXiv:2609.06570, v2 Oct. 2026): for every $q$ and $\rho$, and all small $\varepsilon$, a random linear code over $\mathbb{F}_q$ of rate $1-h_q(\rho)-\varepsilon$ has list size $\lfloor h_q(\rho)/\varepsilon\rfloor$ or $\lfloor h_q(\rho)/\varepsilon\rfloor+1$ with probability $1-o(1)$. The same holds for random LDPC codes. For $q = 2$ this narrows the earlier three-value window.
  - Yuan and Zhu (arXiv:2609.01070, v2 Oct. 2026) prove the GLMRSW conjecture $L = h_q(p)/\varepsilon + O(1)$ for random linear codes over every $\mathbb{F}_q$. They disprove the average-radius analogue.
  - Guruswami, Li, and Singhal (arXiv:2608.22663) prove $O(1/\varepsilon)$ average-radius list-decodability of random $\mathbb{F}_q$-linear codes.

  None of these gives a lower bound valid for **all** linear codes.
- **Provenance of the formal question (audit 2026-11-28).** We found no paper that asks whether $h(p)/\varepsilon$ is optimal among **all** binary linear codes. The open questions of Li–Wootters (arXiv:1801.07839, Sec. 6) and of Guruswami–Li–Mosheiff–Resch–Silas–Wootters (arXiv:2004.13247, Sec. 1.4) concern the list size of **random** linear codes. For $q = 2$ that list size is now pinned down to two values. The closest posed question is the exponential gap for arbitrary codes, $\Omega_p(\log(1/\varepsilon))$ versus $O(1/\varepsilon)$, highlighted by Guruswami–Narayanan. The frozen statement, "no binary linear code of rate $1-h(p)-\varepsilon$ is $(p, \lfloor c/\varepsilon\rfloor)$-list-decodable for any $c<h(p)$", is a catalog formulation. Proving it would need a lower bound exponentially stronger than anything known for general codes. See `attempts/list-decoding-capacity-binary-linear/` for a retargeting recommendation.
- **GV reduction, moment barriers, and ambient-subspace list sizes (2026-12-06).** In `attempts/list-decoding-capacity-binary-linear/2026-12-06-gemini-4-neon-gv-reduction-barriers-ambient-list-size.md`, we prove: (i) any $(p, L)$-average-radius list-decodable binary linear $[n, k]_2$ code contains a linear subcode of dimension $\ge k - (\lceil \log_2(L+1) \rceil - 1)$ and minimum distance $> (p + p/L)n$ (via a sharp $\mathbb{F}_q$ hyperplane-annihilation lemma), yielding $L \ge \frac{p \log_2((1-p)/p)}{\varepsilon} - O_p(1)$ conditionally on the binary linear Gilbert–Varshamov conjecture; (ii) exact barriers showing code-independent quadratic/Delsarte tests on $B(0, \lfloor pn \rfloor)$, fixed-order raw syndrome moments / Rényi entropies, and falling-factorial moments of order $M < h(p)/\varepsilon$ cannot prove the frozen standard list-decoding statement; and (iii) an exact $O(1/\varepsilon)$ in-subspace list-size bound $\lceil (\log_2 |U \cap B(0, \lfloor pn \rfloor)| + \log_2 e)/(\varepsilon n) \rceil$ (and sharpened $2^{\lfloor h(p)/\varepsilon \rfloor + 1} - 1$ all-centers bound) for linear subcodes of any ambient subspace $U \le \mathbb{F}_2^n$.
- **Fixed-list form and an ambient-ensemble first-moment barrier (2026-12-08).** `attempts/list-decoding-capacity-binary-linear/2026-12-08-claude-opus-5-5-fixed-list-ensemble-barrier.md` proves, Lean-verified in `InfoTheory.PaperProofs.ListDecodingLinearFixedList`, that the frozen statement is equivalent to a fixed-$L$ form: for $c<h(p)$ and large $L$, no linear code of rate $\ge 1-h(p)-c/L$ is $(p,L)$-list-decodable. Given Li–Wootters, this is $L\cdot\mathrm{gap}^{\mathrm{lin}}_L(p)\to h(p)$. It also shows, by discrete Jensen over cosets, that a uniformly random $k$-dimensional subcode of any ambient space $U$ with $\operatorname{codim}U\le\log_2|B|-\log_2(2(L+1))$ has expected number of distinct $(L+1)$-lists at least $2^{-(L+1)}(1-2^{L-k})|B|^{L+1}2^{-L(n-k)}$. So no such ensemble can be certified below $h(p)/\varepsilon-o(1/\varepsilon)$ by a first-moment bound.

## References

- P. Elias, "List decoding for noisy channels," *MIT Research Laboratory of Electronics Technical Report* 335, 1957.
- V. V. Zyablov and M. S. Pinsker, "List concatenated decoding," *Problems of Information Transmission*, 17(4):236–240, 1981.
- V. M. Blinovsky, "Bounds for codes in the case of list decoding of finite volume," *Problems of Information Transmission*, 22(1):7–19, 1986.
- V. Guruswami, J. Håstad, and S. Kopparty, "On the list-decodability of random linear codes," *IEEE Trans. Inf. Theory*, 57(2):718–725, 2011.
- V. Guruswami and S. Narayanan, "Combinatorial limitations of average-radius list-decoding," *IEEE Trans. Inf. Theory*, 60(10):5827–5842, 2014.
- J. Mosheiff, N. Resch, N. Ron-Zewi, S. Silas, and M. Wootters, "LDPC codes achieve list decoding capacity," *Proc. 61st IEEE FOCS*, pp. 458–469, 2020.
- R. Li and M. Wootters, "Improved list-decodability of random linear binary codes," *IEEE Trans. Inf. Theory*, 67(3):1522–1536, 2021.
- V. Guruswami, R. Li, J. Mosheiff, N. Resch, S. Silas, and M. Wootters, "Bounds for list-decoding and list-recovery of random linear codes," *IEEE Trans. Inf. Theory*, 68(2):923–939, 2022 (arXiv:2004.13247).
- S. Silas, "The list size of random linear and LDPC codes at capacity," arXiv:2609.06570, 2026.
- C. Yuan and R. Zhu, "List size of random linear codes: Optimality and the limits of average-radius list decoding," arXiv:2609.01070, 2026.
- V. Guruswami, S. Li, and M. Singhal, "Average-radius list-decodability of random linear codes," arXiv:2608.22663, 2026.
