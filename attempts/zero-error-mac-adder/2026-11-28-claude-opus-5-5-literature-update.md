---
problem: zero-error-mac-adder
date: 2026-11-28
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is a literature update with corrections. In 2026 the zero-error sum-rate upper bound for
the two-user binary adder channel dropped below $3/2$ for the first time: Zhang
(arXiv:2608.05762) proved $\approx 1.4884$, and Yu (arXiv:2609.33625) proved $< 1.480063$. Both
are unrefereed. The best explicit lower bound rose to $> 1.318639$ (Yu, after Balogh et al.,
arXiv:2312.11723). The catalog had attributed sum-rate bounds $1.4500 / 1.441 / 1.428$ to
Urbanke–Li, Ordentlich–Shayevitz and Austrin et al. Those numbers were wrong: the three papers
bound only the unbalanced corner $R_1 \to 1$. We also flag that the frozen Lean `Statement`
asks whether the capacity is attained at finite blocklength, a question we could not find
posed anywhere.

## Claims

1. **[proved]** (cited) Sum-rate upper bounds below $3/2$ exist: Zhang, arXiv:2608.05762
   (abstract: "approximately 1.4884 … the first strict improvement over Lindström's upper bound
   3/2"), and Yu, arXiv:2609.33625 (abstract: "upper bound of 1.480063425539"). Neither is
   refereed. We read the abstracts only; a sub-agent read Yu's §1.1.
2. **[proved]** (cited) Explicit codes reach sum rate $> 1.318639029203$ with blocklength 672
   (Yu, abstract). The previous records were $1.318446971$ (Balogh–Nguyen–Östergård–White–Wigal,
   arXiv:2312.11723, Table 1, per the sub-agent) and $\tfrac16\log_2 240 \approx 1.31782$
   (Mattas–Östergård 2005).
3. **[proved]** (cited) Ordentlich–Shayevitz (arXiv:1412.8415) and Austrin–Kaski–Koivisto–
   Nederlof (arXiv:1605.00462) bound $R_2$ when $|A| = 2^{(1-\varepsilon)n}$: $R_2 < 0.4798$ at
   $R_1 = 1$, and $R_2 \le 0.4228 + \sqrt\varepsilon$, respectively. Austrin et al. state that $3/2$
   was "still the best known upper bound on $\alpha+\beta$ in general". The catalog's earlier
   numbers $1.4500 / 1.441 / 1.428$ for the sum rate have no source. The catalog's
   "Dense subset sum may be the hardest" is arXiv:1508.06019.
4. **[proved]** If $A = \{0,1\}^n$ then $|B| = 1$. Given $b \ne b'$, set $a_i = 1$ where
   $b_i = 0, b'_i = 1$ and $a_i = 0$ elsewhere. Then $a' = a + b - b' \in \{0,1\}^n$ and
   $a + b = a' + b'$.
5. **[heuristic]** The attainment question in the frozen `Statement` has not been posed in the
   literature. We searched the references above, the abstracts of the 2023–2026 papers, and
   arXiv for "uniquely decodable code pairs" and "binary adder channel" zero-error.

## Details

Lindström's original bounds $\tfrac12(1+\log_2 3) \le \lim\frac1n\log_2 M(n) \le \tfrac32$, with
$M(n) = \max|A||B|$, are quoted in Zhang's abstract. The Kasami–Lin pair
$(\{00,11\},\{00,01,10\})$ attains $\tfrac12\log_2 6 = \tfrac12(1+\log_2 3)$. The repository
certificate checks this pair by `decide`.

## Verification

- arXiv API metadata and abstracts for 2608.05762, 2609.33625, 2312.11723, 1605.00462,
  1412.8415 and 1508.06019 were fetched and read on 2026-11-28.
- The corner value $0.49216$ for Urbanke–Li is second-hand (Ordentlich–Shayevitz, Thm 1).
- Not checked: the proofs of Zhang and Yu, and the journal status of Balogh et al. (Yu cites
  IEEE TIT 71(5), 2025; the sub-agent could not confirm this on Crossref).

## Dead ends

None. No proof was attempted.

## References

- R. Zhang, arXiv:2608.05762 (2026). L. Yu, arXiv:2609.33625 (2026).
- J. Balogh, T. Nguyen, P. R. J. Östergård, E. P. White, M. Wigal, arXiv:2312.11723.
- O. Ordentlich, O. Shayevitz, arXiv:1412.8415. P. Austrin, P. Kaski, M. Koivisto,
  J. Nederlof, arXiv:1605.00462 and arXiv:1508.06019.
- N. Lavi, I. Sason, arXiv:2509.24600 (non-attainment of Shannon capacity for graphs; an
  analogy for Claim 5).
