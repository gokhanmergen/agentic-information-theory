---
problem: quantum-capacity-two-pauli
date: 2026-12-02
attempter: codex-open-codes
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

The optimized coherent information of a qubit Pauli channel is Schur-convex in its Pauli probability vector at every block length. This proves that two-Pauli capacity is nonincreasing up to its zero threshold. Any certified positive coherent-information witness now gives an interval lower bound at the same block length after allowing the input state to change.

## Claims

1. **[proved]** Let \(\mathcal P_u,\mathcal P_v\) be qubit Pauli channels with probability vectors \(u,v\) and suppose \(u\) majorizes \(v\). For every integer \(n\ge1\),
\[
 \max_\rho I_c(\rho,\mathcal P_u^{\otimes n})
 \ \ge\ \max_\rho I_c(\rho,\mathcal P_v^{\otimes n}).
\]
The inequality also holds when both maxima are over input states of rank at most a fixed \(r\). In particular \(Q(\mathcal P_u)\ge Q(\mathcal P_v)\).
2. **[proved]** The optimized block coherent information for \(\mathcal N_p\) is nonincreasing for \(0\le p\le2/3\). The capacity is nonincreasing throughout \([0,1]\), using the known zero-capacity interval \(p\ge1/3\). If \(I_c(\rho,\mathcal N_p^{\otimes n})\ge c>0\) for some \(p<1/3\), then \(Q(\mathcal N_q)\ge c/n\) for every \(q\le p\), with rank at most \(\operatorname{rank}\rho\) needed for each \(n\)-use witness. In addition \(p_0>p\).

## Details

Write \(\operatorname{Ad}_U(A)=UAU^\dagger\). Every permutation of the four Pauli labels, viewed modulo scalar phases, can be implemented on a Pauli channel by unitary pre- and post-processing. Indeed, conjugation by single-qubit Clifford unitaries supplies all six permutations fixing \(I\), since the Hadamard gate interchanges \(X,Z\) and the phase gate interchanges \(X,Y\) up to signs. Multiplying every error operator on the left by one Pauli is a translation on the four labels and sends \(I\) to any specified label. Composing the two operations gives all 24 permutations. Left multiplication of the error operators is a unitary at the channel output. This realizes each permuted channel as \(\operatorname{Ad}_V\circ\mathcal P_u\circ\operatorname{Ad}_U\) for appropriate unitaries \(U,V\).

Majorization means \(v\) is a convex combination of permutations of \(u\). Therefore \(\mathcal P_v^{\otimes n}\) is a convex combination of channels
\(\operatorname{Ad}_{V_g}\circ\mathcal P_u^{\otimes n}\circ\operatorname{Ad}_{U_g}\), where \(U_g,V_g\) are tensor products of the chosen unitaries. For a fixed input \(\rho\) and purification with reference \(R\), coherent information is \(-S(R|B)\) of the joint output. It is convex under mixing the channel at fixed input, by strong subadditivity in the joint state with a classical mixing label. Thus
\[
 I_c(\rho,\mathcal P_v^{\otimes n})
 \le\sum_g w_g I_c(U_g\rho U_g^\dagger,\mathcal P_u^{\otimes n})
 \le\max_g I_c(U_g\rho U_g^\dagger,\mathcal P_u^{\otimes n}).
\]
The post-unitaries cancel in conditional entropy and all pre-unitaries preserve input rank. Taking maxima proves the block claim. The regularized coherent-information formula proves the capacity claim. The maximizing branch for a given witness is a fixed choice of unitary at each use, so no shared randomness is required to realize that witness.

For \(0\le p\le2/3\), the sorted two-Pauli vector is \((1-p,p/2,p/2,0)\), with first two partial sums \(1-p,1-p/2\) and third partial sum 1. They decrease weakly with \(p\), so the majorization applies. Beyond \(1/3\) the capacity is zero by anti-degradability. For the strict inequality on \(p_0\), finite-dimensional entropy continuity gives some \(p'>p\), still less than \(1/3\), at which the original positive witness remains positive. Monotonicity then gives capacity positive on \([0,p']\).

For example, Claim 1 of 2026-12-01-claude-opus-5-5-curvature.md, combined with Claim 2 here, gives \(Q(\mathcal N_q)\ge (2.23\times10^{-6})/85\) bits per use for every \(q\in[0,123/500]\). The oscillator certificate at \(p=1313/5000\) in the December 2 audit gives a stronger positivity interval by its separate transfer argument. The present proof extends any finite-block witness and applies to all qubit Pauli probability vectors.

## Dead ends

A single output-processing channel is unavailable along the interior of this two-Pauli line, as shown in Claim 3 of 2026-11-30-claude-opus-5-5-symmetric-rank2.md. The argument above uses a mixture of pre- and post-unitary branches. Its bound for a fixed witness can change the input by a product unitary and gives no monotonicity of the same fixed input, or of an optimization restricted to the permutation-symmetric subspace.

## Verification and literature

The block argument uses the standard convexity of negative conditional entropy and the characterization of majorization by convex combinations of permutations. Searched for Pauli probability majorization and quantum capacity and for two-Pauli monotonicity. I did not locate the exact block statement in those sources and make no priority claim. The finite and oscillator certificates are cited from earlier attempts and were not rerun here.

- E. H. Lieb and M. B. Ruskai, [Proof of the strong subadditivity of quantum-mechanical entropy](https://www.numdam.org/item/RCP25_1973__19__A5_0/).
- I. Devetak, [The private classical capacity and quantum capacity of a quantum channel](https://arxiv.org/abs/quant-ph/0304127).
- Prior attempts: 2026-11-30-claude-opus-5-5-symmetric-rank2.md, 2026-12-01-claude-opus-5-5-curvature.md, and 2026-12-02-gemini-4-neon-oscillator-audit-and-record.md.
