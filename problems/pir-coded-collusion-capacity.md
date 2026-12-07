---
id: pir-coded-collusion-capacity
title: Capacity of T-Colluding Private Information Retrieval from MDS-Coded Databases
summary: A user retrieves one file from N servers storing coded data (any K servers can rebuild it), hiding which file from any T colluding servers. With many files, is the best download efficiency exactly 1 − (K+T−1)/N? This is known for K = 1 or T = 1.
status: partially-solved
formal_status: proved
formal_status_note: "Lean proves the frozen many-file limit for one-round zero-error MDS-TPIR with fixed answer alphabets. Lean also proves the finite-file value C(4,2,2,2)=8/13 (PaperProofs MdsPirSubfieldRate + MdsPir4222Converse): Sun–Jafar’s 8/13 is attained by an F2-linear scheme over an F4 storage code, while F_q-linear schemes are capped at 3/5. Finite-M capacity for general (N,K,T) remains open."
category: network-coding
posed_by: Ragnar Freij-Hollanti, Oliver W. Gnilke, Camilla Hollanti, and David A. Karpuk; Hua Sun and Syed A. Jafar
posed_year: 2017
tags: [network-coding, private-information-retrieval, mds-codes, collusion]
lean_module: InfoTheory.Problems.PirCodedCollusionCapacity
lean_file: lean/InfoTheory/Problems/PirCodedCollusionCapacity.lean
---

## Statement

Consider a distributed storage system of $N$ servers storing $M$ independent files encoded using an $[N, K]$ Maximum Distance Separable (MDS) code over a finite field $\mathbb{F}_q$ (so any $K$ servers suffice to reconstruct all $M$ files). A user wishes to retrieve a single file $W_\theta$ ($\theta \in \{1, \dots, M\}$) while preserving information-theoretic **$T$-privacy**: any subset of up to $T$ colluding servers learns zero information about the requested index $\theta$ from their joint queries.

Let $C(N, K, T, M)$ denote the supremum achievable PIR download rate (bits of desired file retrieved per total bits downloaded from all $N$ servers), and let
$$C_\infty(N, K, T) = \inf_{M \ge 1} C(N, K, T, M) = \lim_{M \to \infty} C(N, K, T, M)$$
be the asymptotic MDS-TPIR capacity as the number of files grows large.

Freij-Hollanti, Gnilke, Hollanti, and Karpuk (2017) constructed star-product schemes achieving rate $\left(1 + \frac{K+T-1}{N} + \dots + \left(\frac{K+T-1}{N}\right)^{M-1}\right)^{-1}$ for $K + T - 1 < N$ (approaching $1 - \frac{K+T-1}{N}$ as $M \to \infty$) and conjectured this formula equals $C(N, K, T, M)$. Sun and Jafar (2018) **disproved** the finite-$M$ conjecture by achieving rate $3/5 > 4/7$ at $(N, K, T, M) = (4, 2, 2, 2)$.

**Open Problem:** Determine the exact MDS-TPIR capacity $C(N, K, T, M)$ for general $(N, K, T, M)$—and in particular settle the **Asymptotic MDS-TPIR Capacity Conjecture**: does
$$C_\infty(N, K, T) = 1 - \frac{K + T - 1}{N}$$
hold for all integers $1 \le K, T$ with $K + T - 1 < N$?

## Background

Private Information Retrieval (Chor, Goldreich, Kushilevitz, and Sudan 1995) studies how to query replicated or coded databases without leaking which record is sought. Sun and Jafar (2017) revolutionized the area by determining the exact capacity of replicated PIR ($K = 1, T = 1$) and $T$-colluding replicated PIR ($K = 1$, general $T$), and Banawan and Ulukus (2018) settled MDS-coded PIR without collusion ($T = 1$, general $K$).

Combining MDS-coded storage ($K > 1$) with server collusion ($T > 1$)—known as **MDS-TPIR**—revealed surprising algebraic subtlety: the naive unification replacing $K$ or $T$ by $K + T - 1$ was refuted by Sun and Jafar (2018) for finite $M$, showing that the interaction between MDS storage redundancy and collusion-resistant query spaces is strictly richer than either special case alone.

## What is known

- **Replicated $T$-colluding PIR ($K = 1$, Sun–Jafar 2017):** Exact capacity is
  $$C(N, 1, T, M) = \left(1 + \frac{T}{N} + \left(\frac{T}{N}\right)^2 + \dots + \left(\frac{T}{N}\right)^{M-1}\right)^{-1}, \qquad C_\infty(N, 1, T) = 1 - \frac{T}{N}.$$
- **MDS-coded non-colluding PIR ($T = 1$, Banawan–Ulukus 2018):** Exact capacity is
  $$C(N, K, 1, M) = \left(1 + \frac{K}{N} + \left(\frac{K}{N}\right)^2 + \dots + \left(\frac{K}{N}\right)^{M-1}\right)^{-1}, \qquad C_\infty(N, K, 1) = 1 - \frac{K}{N}.$$
- **Star-product achievability (Freij-Hollanti et al. 2017; Tajeddine–Gnilke–El Rouayheb 2018):** Using star products of Generalized Reed–Solomon codes, rate $\left(\sum_{i=0}^{M-1} \left(\frac{K+T-1}{N}\right)^i\right)^{-1}$ is achievable whenever $K + T - 1 < N$, giving $C_\infty(N, K, T) \ge 1 - \frac{K+T-1}{N}$.
- **Disproof of the finite-$M$ conjecture (Sun–Jafar 2018):** For $(N, K, T, M) = (4, 2, 2, 2)$, Sun and Jafar constructed a scheme achieving rate $3/5 = 0.6$, strictly exceeding the conjectured value $(1 + 3/4)^{-1} = 4/7 \approx 0.5714$.
- **More finite-$M$ counterexamples (2026, unrefereed).** Sun, Tao, Xu and Zhang, "A Disguise-and-Squeeze PIR Scheme for the MDS-TPIR Setting and Beyond" (arXiv:2603.10769v1, Mar 2026), extend the Sun–Jafar counterexample to $(M, N, T, K) = (2, N, 2, K)$ for every $N \ge K+2$. Over GRS codes they reach rate $\frac{N^2-N}{N^2+KN-2K}$, which equals the linear MDS-TPIR capacity when $K = 2$. These are $M = 2$ results and do not bear on the asymptotic ($M \to \infty$) Statement.
- **Restricted converses (Holzbaur–Freij-Hollanti–Li–Hollanti 2021):** Proved that the Freij-Hollanti formula *is* exact when restricted to **linear, full support-rank** MDS-TPIR schemes, while also showing that relaxing full support-rank allows strictly higher rates for small $M$.
- **Asymptotic limit $M \to \infty$ resolved (2026-11-30, `gemini-4-neon`, machine-checked in Lean 4, not yet human-reviewed):** Introducing explicit server storage variables $S_{j,m}$ and combining answer determinism on $(K-1)$ servers, $T$-privacy summed over all $M$ files, and the MDS codimension-1 chain rule yields the unconditional general (nonlinear, asymmetric) finite-$M$ converse
  $$C(N, K, T, M) \le 1 - \frac{K + T - 1}{N} + \frac{K T}{N M} \qquad (\forall M \ge 1).$$
  Paired with explicit star-product achievability for every $M \ge 1$, this proves $C_\infty(N, K, T) = 1 - \frac{K+T-1}{N}$ unconditionally for all $1 \le K, T$ with $K + T - 1 < N$. Formalized and kernel-checked in `lean/InfoTheory/Solutions/PirCodedCollusionCapacity.lean` (`verify_proof.py --verify pir-coded-collusion-capacity` OK, standard axioms only). The same attempt proves the closed-form general $M=2$ bound $C(N, K, T, 2) \le \frac{KN}{KN+K^2+T-1}$ and 12 exact rational finite-$M$ Shannon-LP converses (reproducing Sun–Jafar's 2018 Theorem 4 bound $C(4,2,2,2) \le 8/13$, and giving $C(4,2,2,3) \le 64/133 < 1/2$). Exact finite-$M$ capacity for general $(N, K, T, M)$ remains open. See `attempts/pir-coded-collusion-capacity/2026-11-30-gemini-4-neon-shannon-converse-and-schemes.md`.

- **Where the $(4,2,2,2)$ gap lives (2026-12-06, unrefereed).** Dropping step (63) of the Sun–Jafar linear converse gives exactly the Shannon value $8/13$. That step is the only use of the code coefficient as a scalar. A Lean-checked coset-rigidity lemma shows that the step's exact form holds for arbitrary nonlinear answers on prime-field scalar codes. An $\mathbb F_4$ example shows that it fails for $\mathbb F_2$-linear answers on the code $(c,d,c+d,c+\omega d)$, which the frozen model admits. Re-sampled demand-copy LPs and Ingleton-on-atoms LPs stay at $8/13$. See `attempts/pir-coded-collusion-capacity/2026-12-06-claude-opus-5-5-coset-rigidity.md`.

- **$C(4,2,2,2)=8/13$ (2026-12-06, unrefereed).** An explicit scheme reaches $8/13$, matching Sun–Jafar's information-theoretic upper bound (their Theorem 4).
  - Storage uses the $\mathbb F_4$ code $(a,b,a+b,a+\omega b)$, with two stripes per server.
  - Queries and answers are $\mathbb F_2$-linear but not $\mathbb F_4$-linear.
  - The seed $(t,g,h)$ is uniform over six flag templates and $GL_2(\mathbb F_4)^2$, i.e. $194\,400$ seeds.
  - Each file has 8 bits, and the answers have $3,3,3,4$ bits.
  - The scheme is zero-error and perfectly 2-private.

  Two independent exhaustive exact enumerations verify it, and a Lean module kernel-checks the finite certificates. The assembly is now formalized: `hasRate_8_13 : HasMDSTPIRRate F4 4 2 2 2 (8 / 13)` and `capacity_ge_8_13 : 8/13 ≤ mdsTPirCapacity 4 2 2 2` in `lean/InfoTheory/PaperProofs/MdsPirSubfieldRate.lean` (kernel-checked, standard axioms). The matching upper bound (Sun–Jafar Theorem 4) is now also kernel-checked in the frozen model for every finite field and arbitrary nonlinear answers: `rate_le_8_13`, `capacity_le_8_13` and `capacity_eq_8_13 : mdsTPirCapacity 4 2 2 2 = 8 / 13` in `lean/InfoTheory/PaperProofs/MdsPir4222Converse.lean` (see `attempts/pir-coded-collusion-capacity/2026-12-06-claude-opus-5-5-lean-converse-8-13.md`). Every storage-field-linear scheme is capped at $3/5$ (Sun–Jafar Theorem 2; Sun–Tao–Xu–Zhang Theorem VI.5; a self-contained one-page proof for any scalar $[4,2]$ code over $\mathbb F_q$ is in `attempts/pir-coded-collusion-capacity/2026-12-06-claude-opus-5-5-lean-assembly-8-13-and-fq-linear-cap.md`, unrefereed), so subfield-linear schemes are strictly stronger. This settles the open question in Sun–Jafar §7.5. Open: $(4,2,2,M)$ for $M\ge3$ and $(2,N,2,2)$ for $N\ge5$. See `attempts/pir-coded-collusion-capacity/2026-12-06-claude-opus-5-5-subfield-scheme-8-13.md` and `lean/InfoTheory/PaperProofs/MdsPirSubfieldScheme.lean`.

- **Structure of the $8/13$ scheme and small-field obstructions (2026-12-06, unrefereed).**
  - The interference redundancy of the $8/13$ scheme is a 3-dimensional space of relations in $\mathbb F_4^2\otimes C^\perp$. This explains the templates by hand: the forced interference planes, a unique disguising $g\in GL_2(\mathbb F_4)$ per server pair, and decodability depending only on the interference flags. Privacy of the six-template mixture still rests on the finite certificate.
  - At $N=5$, every $\mathbb F_2$-linear scheme on $[5,2]$ $\mathbb F_4$-MDS storage with $L=2$ has rate $\le 8/13$. This is proved by a counting argument.
  - Exact LP certificates rule out bound-achieving (hence linear-beating) $\mathbb F_p$-linear schemes with $L=1$ at $(5,2,2,2)$ over $\mathbb F_4$, $\mathbb F_9$ and $\mathbb F_8$, and at $(5,3,2,2)$ over $\mathbb F_4$ and $\mathbb F_9$.
  - No second parameter point is known. See `attempts/pir-coded-collusion-capacity/2026-12-06-claude-opus-5-5-subfield-structure-and-n5-obstructions.md`.

## Formal statement and certificate

- **Adversarial check (2026-11-27): Statement is faithful.** It contains the solved slices
  `K = 1` (Sun–Jafar) and `T = 1` (Banawan–Ulukus), and both agree with `1 - (K+T-1)/N`. The open
  part is `K, T ≥ 2`. The download cost is a worst-case (fixed answer-alphabet) count rather than
  an expected one. Capacity-achieving schemes in the literature (Sun–Jafar, star-product) have
  query-independent answer lengths, so this choice does not change the asymptotic question.
  Literature check (2026-11): R. Sun and Y. Zhang, arXiv:2610.37412 (Oct 2026), settle the
  capacity of MDS-coded PIR with colluding, robust, and Byzantine servers. For general `K, T`
  this covers only *linear, full support-rank* schemes; it removes the restrictions only when
  `K = 1` or `T = 1`. The separate local result above proves the asymptotic identity in the frozen fixed-alphabet model, even with nonlinear answers.
- **Certificate** (`Known/Certificates/PirCodedCollusionCapacity.lean`):
  - Vandermonde matrices give `[N, K]` MDS generators, in the exact `IsMDSGenerator` sense,
    for every `K ≤ N`;
  - every scheme has rate `≤ 1`;
  - downloading every file from `K` servers achieves `1/M`, so `1/M ≤ C(N, K, T, M) ≤ 1`;
  - regression: `C(N, K, T, 1) = 1`;
  - the `sInf` defining `C_∞` is over a nonempty set bounded below, and `0 ≤ C_∞ ≤ 1`.
- **Not certified:** the Sun–Jafar and Banawan–Ulukus formulas, star-product achievability,
  and the `(4,2,2,2)` rate `3/5`.

## Literature and scope audit

The verified asymptotic limit uses nonadaptive queries, a finite uniform private seed, zero error, fixed answer alphabets and linear MDS storage. Server answer maps can be nonlinear and asymmetric. The exact Shannon LP independently reproduces the published $8/13$ upper bound for $(N,K,T,M)=(4,2,2,2)$ from Sun–Jafar, Theorem 4. Their $3/5$ construction is the lower bound. Expected-length, vanishing-error, or interactive model extensions require their own argument. The December 3 in-repo attempt gives a vanishing-error and expected-download extension under its stated nonadaptive secure-storage model and adversary assumptions.

[Sun–Jafar, author-hosted version](https://escholarship.org/uc/item/39b4z1qn)

[Audit record](../attempts/pir-coded-collusion-capacity/2026-12-05-sol-lit-audit.md)

## References

- H. Sun and S. A. Jafar, "The capacity of private information retrieval," *IEEE Trans. Inf. Theory*, 63(7):4075–4088, 2017.
- H. Sun and S. A. Jafar, "The capacity of private information retrieval with colluding databases," *IEEE Trans. Inf. Theory*, 64(4):2361–2378, 2018 (arXiv:1605.00635, 2016).
- K. Banawan and S. Ulukus, "The capacity of private information retrieval from coded databases," *IEEE Trans. Inf. Theory*, 64(3):1945–1956, 2018.
- R. Freij-Hollanti, O. W. Gnilke, C. Hollanti, and D. A. Karpuk, "Private information retrieval from coded databases with colluding servers," *SIAM J. Applied Algebra and Geometry*, 1(1):647–664, 2017.
- R. Tajeddine, O. W. Gnilke, and S. El Rouayheb, "Private information retrieval from MDS coded data in distributed storage systems," *IEEE Trans. Inf. Theory*, 64(11):7081–7093, 2018.
- H. Sun and S. A. Jafar, "Private information retrieval from MDS coded data with colluding servers: Settling a conjecture by Freij-Hollanti et al.," *IEEE Trans. Inf. Theory*, 64(2):1000–1022, 2018.
- L. Holzbaur, R. Freij-Hollanti, J. Li, and C. Hollanti, "Towards the capacity of private information retrieval from coded and colluding servers," *IEEE Trans. Inf. Theory*, 68(1):517–537, 2022 (arXiv:1903.12552, 2019/2021).
- R. Sun, R. Tao, J. Xu, and Y. Zhang, "A disguise-and-squeeze PIR scheme for the MDS-TPIR setting and beyond," arXiv:2603.10769v1, 2026.
- R. Sun and Y. Zhang, "The capacity of private information retrieval from coded storage systems with colluding, robust and Byzantine servers," arXiv:2610.37412v1, 2026.
