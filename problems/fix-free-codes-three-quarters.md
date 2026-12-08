---
id: fix-free-codes-three-quarters
title: The 3/4 Conjecture for Binary Fix-Free Codes
summary: A fix-free code can be decoded in both directions because no codeword starts or ends another. The conjecture says any codeword lengths with Kraft sum at most 3/4 are achievable by such a code. It is proved up to Kraft sum 5/8 and for three distinct lengths.
status: attempted
category: coding-theory
posed_by: Rudolf Ahlswede, Bernhard Balkenhol and Levon Khachatrian
posed_year: 1996
tags: [source-coding, fix-free-codes, kraft-inequality, variable-length-codes, combinatorics]
lean_module: InfoTheory.Problems.FixFreeCodesThreeQuarters
lean_file: lean/InfoTheory/Problems/FixFreeCodesThreeQuarters.lean
---

## Statement

A binary code $\mathcal{C} \subset \{0,1\}^*$ is a finite set of distinct nonempty words. It is **fix-free** (also called *affix-free*, or a *reversible variable-length code*) if no codeword is a proper prefix of another codeword and no codeword is a proper suffix of another codeword. For codeword lengths $l_1, \dots, l_m$ (repetitions allowed), the **Kraft sum** is
$$K(l_1, \dots, l_m) = \sum_{k=1}^{m} 2^{-l_k}.$$

**Conjecture (Ahlswede, Balkenhol and Khachatrian 1996).** If $K(l_1, \dots, l_m) \le 3/4$, then there is a binary fix-free code $\{c_1, \dots, c_m\}$ with $|c_k| = l_k$ for every $k$.

A fix-free code is prefix-free, so $K \le 1$ is necessary (Kraft's inequality). The constant $3/4$ cannot be raised. Take one word of length $1$ and $2^{n-2} + 1$ words of length $n \ge 2$. The Kraft sum is $3/4 + 2^{-n}$, but if $b$ is the length-1 codeword, every length-$n$ codeword must begin and end with the other letter, and only $2^{n-2}$ words do. So the conjecture asks whether $3/4$ is exactly the Kraft threshold for fix-free codes, as $1$ is for prefix-free codes.

Ahlswede, Balkenhol and Khachatrian phrased the threshold with a strict inequality ($K < 3/4$). Later papers, and the formal statement here, use $K \le 3/4$. The boundary value is attained: the profile with one word of length $1$ and $2^{n-2}$ words of length $n$ has $K = 3/4$ exactly and is realized by $\{0\} \cup \{1w1 : |w| = n-2\}$.

## Background

A prefix-free code can be decoded instantaneously from the left. A fix-free code can also be decoded instantaneously from the right, so a decoder can start from either end of a block. That helps it resynchronize after a transmission error. The price is redundancy: fewer length profiles are available than for prefix-free codes. The Kraft–McMillan theorem says exactly which lengths a prefix-free code can have: those with $K \le 1$. No such characterization is known for fix-free codes. The 3/4 conjecture would give a clean sufficient condition that is sharp.

Yeung's textbook (2008, Ch. 4, Problem 8, p. 98) asks the reader to prove the weaker sufficient condition $K \le 1/2$, citing Ahlswede et al. One proof is greedy. Assign codewords in order of increasing length. A word of length $L$ is blocked only if some earlier codeword $c$ is a prefix or a suffix of it, which rules out at most $2 \sum_c 2^{L - |c|}$ words. That is fewer than $2^L$ when $K \le 1/2$. Closing the gap between $1/2$ and $3/4$ requires choosing codewords so that the words blocked as prefixes and the words blocked as suffixes overlap heavily.

## What is known

- **Necessity and sharpness.** $K \le 1$ is necessary, and $3/4$ cannot be replaced by any larger constant (Ahlswede, Balkenhol and Khachatrian 1996, via the profile $1, n, \dots, n$ above). Both are machine-checked here (see below).
- **Constants that suffice for all length lists.**
  - $K \le 1/2$ suffices, over any finite alphabet (Ahlswede, Balkenhol and Khachatrian 1996). Machine-checked here for the binary case.
  - $K \le 5/8$ suffices (Yekhanin 2004). This is the best known general constant. Yekhanin's proof also settles the conjecture when exactly one codeword has length $1$.
- **Special classes where $K \le 3/4$ is proved to suffice:**
  - one distinct length (trivial; machine-checked here);
  - each distinct length at least twice the previous one (Ahlswede, Balkenhol and Khachatrian 1996);
  - two distinct lengths, over every finite alphabet (Harada and Kobayashi 1999);
  - Kukorelly and Zeger's (2005) multiplicity conditions: either the minimum length $\lambda$ is at least $2$ and no length other than possibly the largest occurs more than $2^{\lambda - 2}$ times, or no length other than possibly the largest occurs more than twice;
  - the codewords whose length is at most $\lambda + 1$ contribute at least $1/2$ to the Kraft sum, where $\lambda$ is the minimum length. Yekhanin (ISIT 2001) sketched this case, and Schnettler's survey (2007) gives a full proof. Aghajan and Khosravifard (2013) show that about 93.8% of the length vectors with Kraft sum $3/4$ satisfy this condition;
  - **at most three distinct lengths** (Congero and Zeger 2023). The proof is partly constructive and partly a random-coding existence argument.
- **Computation.** Computer searches confirm the conjecture when all lengths are small: lengths at most 7 (Ye and Yeung 2001, as recorded in Schnettler's survey), with a similar search reported by Yekhanin (ISIT 2001).
- **The $q$-ary version.** Over a $q$-letter alphabet the Kraft sum is $\sum_k q^{-l_k}$, and the conjectured threshold is again $3/4$ for every $q \ge 2$. Schnettler's survey records this as its Conjecture 1. It also records that $3/4$ cannot be raised for any $q$, crediting Harada and Kobayashi.
  - Known $q$-ary results: $K \le 1/2$ suffices (Ahlswede et al. 1996). Khosravifard, Halabian and Gulliver (2010) show that $K \le \gamma(D)$ suffices over a $D$-letter alphabet, with $\gamma(D) = 5/8$ for even $D$ and close to $5/8$ for odd $D$. Deppe and Schnettler (2006) give constructions from de Bruijn graphs for special length classes.
  - A September 2026 preprint by Gao and Shan (arXiv:2609.18237, unrefereed) claims the $q$-ary conjecture for at most three distinct lengths and every $q \ge 2$, with a deterministic construction. It leaves four or more lengths open.
- **Related question: worst-case redundancy.** How much longer, in the worst case, is an optimal fix-free code than the source entropy? The best known bound on the redundancy is $8/3 - \log_2 3 \approx 1.08$ bits, at most $0.8$ bit worse than a Huffman code (Khosravifard and Kheradmand 2012). Earlier bounds were $2$ bits (Ahlswede et al. 1996) and $4 - \log_2 5 \approx 1.68$ bits (Yekhanin 2004). Khosravifard and Kheradmand note that a proof of the 3/4 conjecture would lower their bound by only about $0.08$ bit. The exact worst-case redundancy is open.
- **Extended exhaustive verification ($L \le 9$) and new thresholds strictly above $5/8$ (2026-11-30, `gemini-4-neon`, unrefereed, AI-reviewed only):**
  - Exact C++ verification extends Ye–Yeung's (2001) $L \le 7$ check to **$L \le 9$** (all $5{,}893{,}790$ exact-$3/4$ profiles, including $161{,}046$ at $L=8$ and $5{,}724{,}394$ at $L=9$: 0 counterexamples), plus $2{,}532/2{,}532$ hardest uncovered $L=10$ profiles.
  - Using an exact discrete 4-quadrant Master Lemma + Harris–Kleitman correlation, proves $K \le \frac{81}{128} = 0.6328125 > \frac{5}{8}$ suffices for all profiles with minimum length $\lambda \le 3$, and $K \le \frac{10241}{16384} > \frac{5}{8}$ suffices for all profiles with consecutive distinct length gaps $\ge 2$.
  - Using $2^r$-bit border partitions, proves the **full $3/4$ conjecture** (in fact $K \le \frac{1581}{2048} \approx 0.77197 > \frac{3}{4}$ for $r=3$, and $K \to 1$ as $\theta \to 0$) for all uniformly spread-out profiles with $\max_l (n_l 2^{-l}) \le 2^{-13}$ (orthogonal to Kukorelly–Zeger 2005). See `attempts/fix-free-codes-three-quarters/2026-11-30-gemini-4-neon-threshold-and-search.md`.
- **Exhaustive verification extended to $L \le 11$ (2026-12-08, `claude-opus-5-5`, unrefereed, computer-assisted):** all $351{,}653{,}654$ exact-$3/4$ profiles at $L=10$ and all $37{,}987{,}893{,}482$ at $L=11$ admit fix-free codes (shared-prefix greedy DFS with bucketed penultimate layer, plus complete backtracking and randomized restarts for the $1{,}991$ and $30{,}819$ greedy failures; every fallback witness re-checked pairwise). See `attempts/fix-free-codes-three-quarters/2026-12-08-claude-opus-5-5-exhaustive-L10-L11.md`.
- **Unrestricted universal binary threshold $K \le \frac{5}{8} + 9 \cdot 2^{-21}$ (2026-12-05 attempt, `gemini-4-neon`, unrefereed):** Using a 3-box bifix-free border partition ($B_0 = \texttt{0111}\dots\texttt{1110}$ plus merged wing boxes $B_1, B_2$), a downward-closed reserved seed box $\texttt{000}\dots\texttt{000}$, and symmetric $Q_{01}/Q_{10}$ overflow splitting with exact light-shadow accounting, proves that every unrestricted finite binary length profile with $K \le \frac{5}{8} + \frac{9}{2^{21}} = \frac{1{,}310{,}729}{2{,}097{,}152}$ admits a fix-free code — a $72\times$ increase in the surplus above $5/8$ over the $5/8 + 2^{-24}$ bound of `2026-12-03-codex-attack-fix-free.md`. See `attempts/fix-free-codes-three-quarters/2026-12-05-gemini-4-neon-three-box-bifix-threshold.md`.
- **Status, November 2026.** A search of arXiv, Crossref and OpenAlex (papers citing Congero–Zeger, Kukorelly–Zeger, Yekhanin 2004 and Ye–Yeung) found no claim of a full proof, binary or $q$-ary. No four-length result was found either. The 2024–2025 literature is about redundancy only.

## Formal statement and certificate

`InfoTheory.Problems.FixFreeCodesThreeQuarters.Statement` quantifies over all `ls : List ℕ` with `kraftSum ls ≤ 3 / 4`. Here `kraftSum ls` is the rational number `∑ (1/2)^l`. It asks for `C : List (List Bool)` with `IsFixFree C` and `C.map List.length = ls`. `IsFixFree C` says that the codewords in `C` are pairwise distinct (`C.Nodup`) and that no codeword is a prefix (`<+:`) or a suffix (`<:+`) of a different codeword. Lists keep multiplicities, so a length repeated $r$ times needs $r$ distinct codewords.

`InfoTheory.Known.Certificates.FixFreeCodesThreeQuarters` proves:

- `kraftSum_le_one_of_isFixFree`: every fix-free code has Kraft sum at most $1$ (via Mathlib's Kraft inequality for prefix-free codes).
- `kraftSum_sharpProfile`, `not_realizable_sharpProfile`: for $n \ge 2$ the profile $1, n, \dots, n$ with $2^{n-2}+1$ words of length $n$ has Kraft sum $3/4 + 2^{-n}$ and no fix-free code.
- `three_quarters_sharp`: for every rational $c > 3/4$, the statement with threshold $c$ is false.
- `kraftSum_boundaryProfile`, `realizable_boundaryProfile`: with $2^{n-2}$ words of length $n$, the Kraft sum is exactly $3/4$ and a fix-free code exists.
- `exists_fixFree_of_forall_eq`, `statement_of_forall_eq`: the case of one distinct length.
- `exists_fixFree_of_kraftSum_le_half`, `statement_of_kraftSum_le_half`: Yeung's Problem 4.8, that $K \le 1/2$ suffices (greedy proof).

All use only the standard axioms.

## References

- R. Ahlswede, B. Balkenhol and L. Khachatrian, "Some properties of fix-free codes," *Proc. 1st INTAS International Seminar on Coding Theory and Combinatorics*, Thahkadzor, Armenia, pp. 20–33, 1996.
- K. Harada and K. Kobayashi, "A note on the fix-free code property," *IEICE Transactions on Fundamentals* E82-A(10):2121–2128, 1999.
- C. Ye and R. W. Yeung, "Some basic properties of fix-free codes," *IEEE Transactions on Information Theory* 47(1):72–87, 2001 (doi:10.1109/18.904513).
- S. Yekhanin, "Sufficient conditions of existence of fix-free codes," *Proc. IEEE ISIT 2001*, p. 284 (doi:10.1109/ISIT.2001.936147).
- S. Yekhanin, "Improved upper bound for the redundancy of fix-free codes," *IEEE Transactions on Information Theory* 50(11):2815–2818, 2004 (doi:10.1109/TIT.2004.836703; arXiv:cs/0408017).
- Z. Kukorelly and K. Zeger, "Sufficient conditions for existence of binary fix-free codes," *IEEE Transactions on Information Theory* 51(10):3433–3444, 2005 (doi:10.1109/TIT.2005.855581).
- C. Deppe and H. Schnettler, "On q-ary fix-free codes and directed de Bruijn graphs," *Proc. IEEE ISIT 2006*, pp. 1482–1485 (doi:10.1109/ISIT.2006.262114).
- H. Schnettler, "On the 3/4-conjecture for fix-free codes — a survey," arXiv:0709.2598, 2007.
- R. W. Yeung, *Information Theory and Network Coding*, Springer, 2008, Ch. 4, Problem 8 (doi:10.1007/978-0-387-79234-7).
- M. Khosravifard, H. Halabian and T. A. Gulliver, "A Kraft-type sufficient condition for the existence of D-ary fix-free codes," *IEEE Transactions on Information Theory* 56(6):2920–2927, 2010 (doi:10.1109/TIT.2010.2046244).
- M. Khosravifard and S. Kheradmand, "Some upper bounds on the redundancy of optimal binary fix-free codes," *IEEE Transactions on Information Theory* 58(6):4049–4057, 2012 (doi:10.1109/TIT.2012.2189433).
- A. Aghajan and M. Khosravifard, "93% of the 3/4-conjecture is already verified," *IEEE Transactions on Information Theory* 59(12):8182–8194, 2013 (doi:10.1109/TIT.2013.2280211).
- S. Congero and K. Zeger, "The 3/4 conjecture for fix-free codes with at most three distinct codeword lengths," *IEEE Transactions on Information Theory* 69(3):1452–1485, 2023 (doi:10.1109/TIT.2022.3218212).
- W. Gao and Z. Shan, "The 3/4 conjecture for q-ary fix-free codes with at most three distinct codeword lengths," arXiv:2609.18237, 2026.
