---
id: quantum-ldpc-rate-distance
title: Optimal Rate–Distance Tradeoff for Constant-Weight Quantum LDPC Codes
summary: Quantum LDPC codes protect qubits using checks that each involve only a few qubits. Good such codes exist since 2022, but can they match the best rate-versus-distance tradeoff of random CSS codes (the Gilbert–Varshamov bound)? Recent preprints come close without settling it.
status: attempted
category: coding-theory
posed_by: Pavel Panteleev and Gleb Kalachev; Anthony Leverrier and Gilles Zémor (folklore)
posed_year: 2022
tags: [coding-theory, quantum-ldpc, css-codes, gilbert-varshamov]
lean_module: InfoTheory.Problems.QuantumLdpcRateDistance
lean_file: lean/InfoTheory/Problems/QuantumLdpcRateDistance.lean
---

## Statement

A **Calderbank–Shor–Steane (CSS) quantum code** on $n$ physical qubits is defined by a pair of binary parity-check matrices $H_X \in \mathbb{F}_2^{m_X \times n}$ and $H_Z \in \mathbb{F}_2^{m_Z \times n}$ satisfying the orthogonality (commutativity) condition $H_X H_Z^T = 0$. The number of encoded logical qubits is $k = n - \mathrm{rank}(H_X) - \mathrm{rank}(H_Z)$, the rate is $R = k/n$, and the CSS minimum distance is $d = \min(d_X, d_Z)$, where
$$d_Z = \min \{ \mathrm{wt}(v) \mid v \in \ker(H_X) \setminus \mathrm{row}(H_Z) \}, \qquad d_X = \min \{ \mathrm{wt}(v) \mid v \in \ker(H_Z) \setminus \mathrm{row}(H_X) \}.$$
A CSS code is **$w$-LDPC** if every row and every column of both $H_X$ and $H_Z$ has Hamming weight at most $w$.

For dense (non-LDPC) random CSS codes, Calderbank and Shor (1996) established the **CSS Gilbert–Varshamov bound**: for every relative distance $\delta \in (0, h^{-1}(1/2))$ (where $h^{-1}(1/2) \approx 0.110028$), there exist CSS codes achieving asymptotic rate $R = 1 - 2 h(\delta)$.

**Open Problem:** Can constant-check-weight **quantum LDPC (CSS)** codes achieve the CSS Gilbert–Varshamov rate–distance tradeoff $R = 1 - 2 h(\delta)$? That is, for every $\delta \in (0, 1/2)$ with $1 - 2 h(\delta) > 0$ and every $\varepsilon > 0$, does there exist a constant check weight $w \in \mathbb{N}$ such that for infinitely many blocklengths $n$, there exists a $w$-LDPC CSS code of blocklength $n$ with rate $k/n \ge 1 - 2 h(\delta) - \varepsilon$ and CSS distance $d \ge \delta n$?

## Background

For over two decades following Kitaev's toric code and Gottesman's stabilizer formalism, the central open problem in quantum coding theory was the **qLDPC conjecture**: whether *asymptotically good* quantum LDPC codes (constant check weight $w = O(1)$, linear dimension $k = \Theta(n)$, and linear distance $d = \Theta(n)$) exist at all. Classical LDPC codes achieve $k = \Theta(n), d = \Theta(n)$—and even approach the classical Gilbert–Varshamov bound $1 - h(\delta)$ as $w \to \infty$ (Gallager 1962)—but the CSS commutativity constraint $H_X H_Z^T = 0$ defeated random sparse constructions.

In 2021–2022, Panteleev and Kalachev (STOC 2022), followed closely by Leverrier and Zémor (FOCS 2022) and Dinur, Hsieh, Lin, and Vidick (STOC 2023), famously resolved the qLDPC conjecture by constructing explicit families of asymptotically good qLDPC codes via lifted products / balanced products of classical Tanner codes on left–right Cayley complexes. However, the resulting rate–distance curves lie far below the CSS Gilbert–Varshamov bound $1 - 2 h(\delta)$ (and even further below the general non-CSS quantum GV bound $1 - h(\delta) - \delta \log_2 3$). Determining the optimal rate–distance tradeoff of constant-weight qLDPC codes—and in particular whether they can reach $1 - 2 h(\delta)$ as $w$ grows—is the premier post-breakthrough open problem in quantum coding theory.

## What is known

- **Existence of asymptotically good qLDPC codes (solved 2022):**
  - Tillich and Zémor (2014): hypergraph product codes with $k = \Theta(n)$, $d = \Theta(\sqrt{n})$, $w = O(1)$.
  - Hastings, Haah, and O'Donnell (2021), Panteleev and Kalachev (2021), and Breuckmann and Eberhardt (2021): broke the $\sqrt{n}$ distance barrier via fiber bundle and balanced product codes.
  - Panteleev and Kalachev (STOC 2022): first proof of asymptotically good qLDPC codes ($k = \Theta(n)$, $d = \Theta(n)$, $w = O(1)$) using lifted products over non-abelian groups.
  - Leverrier and Zémor (FOCS 2022) and Dinur, Hsieh, Lin, and Vidick (STOC 2023): Quantum Tanner codes with simpler analysis and linear-time decoders.
- **Rate–distance tradeoffs for qLDPC codes:**
  - The explicit constants in Panteleev–Kalachev and Quantum Tanner codes yield very small relative distances $\delta$ for a given rate $R$ (orders of magnitude below $1 - 2 h(\delta)$) and require large check weights $w$.
  - For classical LDPC codes, Gallager (1962) proved that regular $w$-LDPC codes approach the classical Gilbert–Varshamov bound $1 - h(\delta)$ as $w \to \infty$.
  - Recent work (e.g., distance-amplification and concatenated/random-product qLDPC constructions, such as Bergamaschi–Golowich–Gunn 2024 and related works) has improved rate–distance tradeoffs in specific regimes (such as near $R \to 1$ or near $R \to 0$), but achieving the full CSS Gilbert–Varshamov curve $R = 1 - 2 h(\delta)$ with constant check weight $w = O_{\delta, \varepsilon}(1)$ remains open.
  - **2026 preprints. They are close, but neither settles the CSS question.** Both were checked against the full texts on 2026-11-28 (`attempts/quantum-ldpc-rate-distance/2026-11-28-claude-opus-5-5-preprint-verification.md`).
    - T. Mittal, S. Srivastava, M. Tulsiani, and M. Wootters, "Random Quantum LDPC Codes Approaching the Gilbert–Varshamov Bound", `arXiv:2610.02648` (v1 only, 2 Oct 2026, unrefereed). Thm. 1.2 / Thm. 5.8: for every prime $p$, rate $\rho$ and $\varepsilon > 0$ there are $p$-ary **stabilizer** QLDPC codes with check weight $O_{\varepsilon,\rho}(1)$ and relative distance $\ge H_{p^2}^{-1}((1-\rho)/2) - \varepsilon$. For $p = 2$ this is the general stabilizer GV curve $R = 1 - h(\delta) - \delta\log_2 3$. The construction concatenates an AEL-amplified good qLDPC outer code with independent, uniformly random **symplectic** inner encodings. These mix $X$ and $Z$, so the codes are not CSS, and the paper states no CSS version. Its LDPC notion (Def. 2.2) bounds only the row (check) weight. Bounded qubit degree is plausible from the construction but is not stated. The codes therefore do not witness the CSS existential `ExistsQLDPCCSSCode` in the Lean Statement.
    - K. Kasai, "Finite-Degree Quantum LDPC Codes Reaching the Gilbert–Varshamov Bound", `arXiv:2603.24588` (v1 25 Mar, v2 2 Apr, v3 13 Sep 2026; unrefereed). The codes are nested CSS pairs from punctured MacKay–Neal / Hsu–Anastasopoulos codes. "Finite degree" refers to the *extended* parity-check matrices with hidden (punctured) variables. Kasai states (§2.4) that the compressed stabilizer matrices $H_X, H_Z$ on the physical qubits "are generally dense". MSTW (footnote 2) also note that these codes are not LDPC. Moreover, CSS-GV attainment (Cor. 5.2) is proved only for 56 degree triples, $10 \le k \le 30$ even and $4 \le j_Z \le 10$, i.e. 56 isolated rates $R_Q = 1 - 2j_Z/k$. The all-triples version is Conjecture 6.2.
    - **What remains open (the Lean Statement):** do bounded row- *and* column-weight **CSS** codes reach $R = 1 - 2h(\delta)$ for every $\delta$? The most direct route is a CSS analogue of MSTW: random CSS-preserving inner encodings $x \mapsto Ax$, $z \mapsto A^{-\top}z$ over the CSS AEL outer code. This is unproved. The subgroup is transitive on pure $X$- or pure $Z$-type vectors but not on mixed ones. So MSTW Prop. 3.2 and the degeneracy counting would have to be redone separately for $X$- and $Z$-type errors.
- **Upper bounds:** The quantum Singleton bound gives $R \le 1 - 2\delta$ (Rains 1999), and quantum LP bounds (Ashikhmin–Litsyn 1999) tighten this further for general (not necessarily LDPC) quantum codes.

- **Mathematical resolution claimed and reviewed (2026-12-02 to 2026-12-06; not Lean-verified).** [`2026-12-02-codex-solve-first`](../attempts/quantum-ldpc-rate-distance/2026-12-02-codex-solve-first.md) proves that binary CSS LDPC codes with constant row and column weight reach $1-2h(\delta)-\varepsilon$ at distance $\delta N$, and also the asymmetric CSS GV region and the joint Pauli hashing rate. The construction is AEL amplification of high-rate quantum Tanner codes with a pure Reed–Solomon CSS inner code and CSS-preserving random block bases. It was checked by a second Codex agent, simplified in [codex-attack](../attempts/quantum-ldpc-rate-distance/2026-12-03-codex-attack-qldpc.md) (random matchings, scalar randomization), and independently reviewed with no gap found ([review](../attempts/quantum-ldpc-rate-distance/2026-12-06-claude-opus-5-5-review-css-gv-proof.md)). Only supporting counting lemmas are formalized so far; the frozen `Statement` awaits a Lean proof.

## Formal statement and certificate

Adversarial re-check (2026-11-27): the Lean `Statement` faithfully encodes CSS codes (`H_X H_Z^T = 0`, logical operators `ker H_X / row H_Z` and `ker H_Z / row H_X`, row *and* column weight `≤ w`, `w` depending only on `(δ, ε)`). Good qLDPC codes (Panteleev–Kalachev 2022) do **not** settle it: their rate–distance curve is far below `1 − 2h(δ)`. Neither 2026 preprint settles it either (2026-11-28 check). Mittal–Srivastava–Tulsiani–Wootters reach the general *stabilizer* GV curve with non-CSS codes. Kasai's CSS codes have dense stabilizer matrices and are certified only at 56 isolated rates. The earlier `formal_status: claimed-resolved` was therefore removed. The certificate `InfoTheory.Known.Certificates.QuantumLdpcRateDistance` proves `trivial_code` (the `[[n, n, 1]]` code with weight `0`), `rate_le_one` (`k ≤ n`), `trivial_rate_forces_distance_le_one` (a rate-one CSS code has `d ≤ 1`, so the distance clause is a genuine constraint), and `binaryEntropy_hundredth_lt` (`h(1/100) < 1/2`, so the Statement's premises are satisfiable).

## References

- A. R. Calderbank and P. W. Shor, "Good quantum error-correcting codes exist," *Physical Review A*, 54(2):1098–1105, 1996.
- A. Ashikhmin and S. Litsyn, "Upper bounds on the size of quantum codes," *IEEE Trans. Inf. Theory*, 45(4):1206–1215, 1999.
- J.-P. Tillich and G. Zémor, "Quantum LDPC codes with positive rate and minimum distance proportional to the square root of the blocklength," *IEEE Trans. Inf. Theory*, 60(2):1193–1202, 2014.
- M. B. Hastings, J. Haah, and R. O'Donnell, "Fiber bundle codes: Breaking the $N^{1/2}\operatorname{polylog}(N)$ barrier for quantum LDPC codes," *Proc. 53rd ACM STOC*, pp. 1276–1288, 2021.
- P. Panteleev and G. Kalachev, "Asymptotically good quantum and locally testable classical LDPC codes," *Proc. 54th ACM STOC*, pp. 375–388, 2022.
- A. Leverrier and G. Zémor, "Quantum Tanner codes," *Proc. 63rd IEEE FOCS*, pp. 872–883, 2022.
- I. Dinur, M.-H. Hsieh, T.-C. Lin, and T. Vidick, "Good quantum LDPC codes with linear time decoders," *Proc. 55th ACM STOC*, pp. 905–918, 2023.
- T. Mittal, S. Srivastava, M. Tulsiani, and M. Wootters, "Random quantum LDPC codes approaching the Gilbert–Varshamov bound," arXiv:2610.02648, Oct. 2026. https://arxiv.org/abs/2610.02648
- K. Kasai, "Finite-degree quantum LDPC codes reaching the Gilbert–Varshamov bound," arXiv:2603.24588, Mar. 2026 (v3 Sept. 2026). https://arxiv.org/abs/2603.24588
