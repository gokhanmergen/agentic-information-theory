---
problem: pir-coded-collusion-capacity
date: 2026-12-03
attempter: codex-publication-r2-c
model: gpt-6.2-sol
type: survey
status: unverified
---

## Summary

**Verdict: faithful to the published fixed-download, zero-error asymptotic question.** Freij-Hollanti et al.'s 2017 journal paper poses it separately from their finite-file conjecture, which the same paper marks disproved. The Lean proof contributes a nonlinear-response converse and an explicit finite-file upper bound. A literature search found no earlier converse for this same model and parameter range.

## Approach

I compared the journal formulation, a subsequent asymptotic conjecture, and the later information-theoretic model with the Lean definitions and proof. I checked the known finite-file counterexamples and whether the limit could differ from the formal infimum.

## Claims

1. [proved] The Lean result establishes the published asymptotic rate \(1-(K+T-1)/N\) in the exact, preselected fixed-download model with \(K,T\ge 1\) and \(K+T-1<N\). It allows arbitrary deterministic nonlinear local responses.
2. [proved] The finite-file converse \(C_M\le 1-(K+T-1)/N+KT/(NM)\) and the constant star-product lower bound imply convergence to the same value as the formal infimum over \(M\ge1\).
3. [proved] The published finite-file geometric formula fails even with exact recovery. The existing Lean proof does not assert that formula and does not cover the later expected-download, vanishing-error or secure-storage and faulty-server extensions.

## Details

1. Sections 3 and 5 of the Freij-Hollanti–Gnilke–Hollanti–Karpuk SIAM version of record matter separately. Definitions 4–6 specify linear retrieval, exact decoding, fixed field-symbol download per iteration and equality of the joint colluding-query laws. Definition 5 explicitly adopts fixed download even while mentioning a possible expected-download alternative. Theorem 10 gives the constant star-product rate \(1-(K+T-1)/N\) for suitable generalized Reed–Solomon storage. After their disproved finite-file conjecture on pp. 660–661, the authors ask explicitly whether their schemes are asymptotically capacity-achieving with general \(K,T\). Tajeddine et al.'s arXiv v3 author version §II-A permits general response functions, packages each server’s queries into a tuple generated before the answers, requires deterministic recovery, and uses \(LK/[S(N-U)]\) for \(S\) response symbols per responsive server. Their §IV-C Conjecture 1 at zero Byzantine and unresponsive servers has the same rate and limit as the earlier question. The Lean model allows unequal fixed alphabet cardinalities, so the converse covers their equal-length fixed-symbol convention. The attaining family uses equal lengths and optimizes the choice of storage code. The result does not guarantee equality for each preassigned MDS generator.

   In Lean each file has \(L\) rows in \(\mathbb F_q^K\), with the same full-rank-on-any-\(K\)-columns generator acting independently on every row. A demand and finite independent uniform seed determine all server queries before downloading. Each answer is a function of that server’s full local storage and own query and belongs to a fixed nonempty alphabet of cardinality \(D_j\). The decoder is exact on every database, request and seed. Coalition privacy equates exact masses of every query tuple across demands for up to \(T\) servers. That entails privacy of the full coalition view because the database is independent of the demand and seed and responses are local deterministic functions. Charging \(\sum_j\log_2 D_j>0\) bits amounts to taking the fixed-symbol normalization, since independent repetitions permit block packing with asymptotically negligible rounding. The use of uniform finite randomness can realize any finite rational query laws. Finite nonuniform real query laws can also be realized up to changing the probabilities within the same support while preserving exact privacy: the normalization and privacy equations have rational coefficients and rational points are dense in their affine solution space. Positivity is an open condition on the given finite support. A zero-error decoder can be taken to depend only on the request and full query tuple along this support, by choosing a correct decoder for each tuple.

2. The solution proves `rate_le_asymp_plus_inv_M` uniformly over the fields, codes and local maps, lifts it to `capacity_le_asymp_plus_inv_M`, and attains the limit by `star_product_hasRate`. With fixed \(N,K,T\) the displayed bounds squeeze all \(M\ge1\), so the infimum is finite and equal to the actual limit without an unproved attainment or monotonicity assumption. The nonempty achievable sets contain the star-product rate, with positivity assured by the strict parameter condition. The Lean proof's novelty is the upper bound: condition on \(K-1\) servers' storage to simulate their responses, use privacy on the other \(T\) servers of a \(K+T-1\)-subset, and average the resulting conditional entropy bound across the files and subsets.

3. The original finite-file expression had geometric denominator \(\sum_{i=0}^{M-1}((K+T-1)/N)^i\), whereas the original star-product rate is constant in \(M\). Sun–Jafar’s \(M=N/2=K=T=2\) zero-error construction gives \(3/5>4/7\) in the four-server case and their unrestricted converse there is \(8/13\). The later Sun–Zhang ISIT 2025 and Sun–Tao–Xu–Zhang arXiv v1 (March 2026) develop new schemes beginning from the two-file problem, with the latter proving a linear converse for \(M=K=T=2\) and \(N\ge4\). Holzbaur et al.'s geometric capacity has linearity and full support-rank hypotheses. Sun–Zhang arXiv v1 (October 2026) extends the latter approach to robust and Byzantine servers under \(N-U-2B\ge KT\), with unconditional formulas in the classical \(K=1\) and \(T=1\) slices. These converses impose additional conditions whenever both \(K,T>1\). The earlier 2026-12-01 audit correctly identified a different expected-download, vanishing-error formulation in Sun–Jafar. Neither that formulation nor the secure-storage and robust extensions attempted on 2026-12-03 are Lean results here.

## Verification

I read the SIAM version of record, the latest author version (arXiv v3) of the 2019 IEEE paper by Tajeddine et al., the latest author versions of Sun–Jafar and Holzbaur et al., and the 2025–26 sources below. Search phrases included `MDS-TPIR asymptotic capacity converse`, `MDS coded colluding storage nonlinear PIR star-product conjecture`, `private information retrieval with secure storage asymptotic capacity` and the named conjectures. I found no source with the same converse for general \(K,T\); results for graph-based replicated storage, symmetric privacy, disjoint colluding sets and sector-specific converse bounds differ in model or scope. This audit uses the previously reported kernel replay and does not claim a fresh replay.

## Dead ends

Reading the frozen theorem as a resolution of all MDS-TPIR models would exceed its quantifiers. A fixed-size alphabet charge is not the same definition as expected download, and a requirement of success on every seed and database excludes schemes with nonzero decoding error. The earlier expected-download argument and robust/secure-storage extensions need their own formalization.

## References

- Prior attempts `2026-11-30-gemini-4-neon-shannon-converse-and-schemes.md`, `2026-12-01-claude-audit.md`, `2026-12-02-codex-open-codes.md` and `2026-12-03-codex-wave-pir.md`.
- R. Freij-Hollanti, O. W. Gnilke, C. Hollanti and D. A. Karpuk, [Private Information Retrieval from Coded Databases with Colluding Servers](https://acris.aalto.fi/ws/portalfiles/portal/32110015/16m1102562.pdf), SIAM J. Appl. Algebra Geom., 2017, §§3 and 5.
- R. Tajeddine et al., [Private Information Retrieval from Coded Storage Systems with Colluding, Byzantine, and Unresponsive Servers](https://arxiv.org/pdf/1806.08006v3), IEEE Trans. Inf. Theory, 2019, arXiv v3, §§II-A and IV-C.
- H. Sun and S. A. Jafar, [Private Information Retrieval from MDS Coded Data with Colluding Servers](https://arxiv.org/abs/1701.07807v2), IEEE Trans. Inf. Theory, 2018, arXiv v2, §§2–3.
- L. Holzbaur, R. Freij-Hollanti, J. Li and C. Hollanti, [Toward the Capacity of Private Information Retrieval from Coded and Colluding Servers](https://arxiv.org/abs/1903.12552), IEEE Trans. Inf. Theory, 2022.
- R. Sun and Y. Zhang, [MDS-TPIR Schemes: Disguise and Squeeze](https://cris.technion.ac.il/en/publications/mds-tpir-schemes-disguise-and-squeeze/), ISIT 2025, publication abstract.
- R. Sun, R. Tao, J. Xu and Y. Zhang, [A Disguise-and-Squeeze PIR Scheme for the MDS-TPIR Setting and Beyond](https://arxiv.org/html/2603.10769v1), arXiv v1, March 2026, §§II–III.
- R. Sun and Y. Zhang, [The Capacity of Private Information Retrieval from Coded Storage Systems with Colluding, Robust and Byzantine Servers](https://arxiv.org/html/2610.37412v1), arXiv v1, October 2026, §§I–II and IV.
- Z. Jia and S. A. Jafar, [X-secure T-private Information Retrieval from MDS Coded Storage with Byzantine and Unresponsive Servers](https://arxiv.org/abs/1908.10854), arXiv v1, 2019, §§2–3.
