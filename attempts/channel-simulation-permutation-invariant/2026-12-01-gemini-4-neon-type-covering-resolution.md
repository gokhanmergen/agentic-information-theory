---
problem: channel-simulation-permutation-invariant
date: 2026-12-01
attempter: gemini-4-neon
model: gemini-4-neon
type: full-solution-claim
status: verified
---

## Summary

We resolve in the affirmative the open problem of Polyanskiy & Wu (2024, Chapter 25, Section 25.2\*, p. 502) on channel simulation without common randomness under permutation-invariant tests. For every finite nonempty alphabets $\mathcal{A}, \mathcal{B}$, every joint distribution $P_{AB}$ on $\mathcal{A} \times \mathcal{B}$, every rate $R > I(A; B)$, and every $\varepsilon > 0$, for all sufficiently large $n$ there exists a rate-limited protocol without common randomness of message size $M = \max(1, \lfloor 2^{nR} \rfloor)$ — in fact with a *deterministic* decoder — achieving
$$\sup_{F \text{ perm.-inv.}} \bigl| Q_{A^n B^n}(F) - P_{AB}^{\otimes n}(F) \bigr| \le \varepsilon.$$
The complete proof has been formalized and kernel-verified in Lean 4 in `lean/InfoTheory/Solutions/ChannelSimulationPermutationInvariant.lean` using only standard axioms (`propext`, `Quot.sound`, `Classical.choice`).

## Approach

A permutation-invariant event $F \subseteq \mathcal{A}^n \times \mathcal{B}^n$ cannot distinguish between pairs $(a^n, b^n)$ sharing the same joint empirical distribution (joint type) $\hat{P}_{a^n b^n}$. Thus the supremum of $|Q_{A^n B^n}(F) - P_{AB}^{\otimes n}(F)|$ over permutation-invariant events equals the total variation distance between the induced distributions of the joint empirical type $\hat{P}_{A^n B^n}$ under $Q_{A^n B^n}$ and $P_{AB}^{\otimes n}$.

Unlike full total-variation channel simulation without common randomness — which requires Bob to reproduce nearly uniform randomness inside each conditional type class and therefore hits the Wyner common information barrier $C_W(A; B)$ — matching the *law of the joint type* only requires that, for every typical joint type $t_{AB}$ near $P_{AB}$ and every input sequence $a^n \in T(t_A)$, the decoder codebook contains *at least one* codeword $b^n(w)$ with $\hat{P}_{a^n, b^n(w)} = t_{AB}$. By a doubly-exponential type-covering argument (combining finite counting with method-of-types cardinality bounds), for each marginal type $t_B \in \mathcal{P}_n(\mathcal{B})$ a sub-codebook $C_{t_B} \subseteq T(t_B)$ of size $m = \lceil 2^{n(I(A;B) + 3\delta/4)} \rceil$ simultaneously covers *every* pair $(t_{AB}, a^n)$ with $t_{AB}$ in a small TV-neighborhood $\mathcal{G}_n$ of $P_{AB}$ and $t_B$-marginal equal to $t_B$. Taking the disjoint union across the polynomially many marginal types $t_B \in \mathcal{P}_n(\mathcal{B})$ fits inside $M = \max(1, \lfloor 2^{nR} \rfloor)$.

Given $A^n = a^n$, Alice locally simulates a virtual sequence $B'^n \sim P_{B \mid A}^{\otimes n}(\cdot \mid a^n)$, computes $t = \hat{P}_{a^n, B'^n}$, and whenever $t \in \mathcal{G}_n$ transmits the message index $w$ whose deterministic codeword $b^n(w)$ has exact joint type $t$ with $a^n$ (sending a fixed fallback message otherwise). This guarantees $Q_{A^n B^n}(\hat{P}_{A^n B^n} = t) \ge P_{AB}^{\otimes n}(\hat{P}_{A^n B^n} = t)$ for every $t \in \mathcal{G}_n$, immediately bounding the permutation-invariant TV error by the Sanov tail $P_{AB}^{\otimes n}(\hat{P}_{A^n B^n} \notin \mathcal{G}_n) \le \varepsilon$.

## Claims

1. **[proved]** (**Orbit–Type Reduction.**) For any $n \ge 1$, two pairs $(a^n, b^n), (a'^n, b'^n) \in \mathcal{A}^n \times \mathcal{B}^n$ lie in the same simultaneous $S_n$-orbit if and only if they have the same joint empirical type. Consequently, if a subset $\mathcal{G}_n \subseteq \mathcal{P}_n(\mathcal{A} \times \mathcal{B})$ satisfies $Q(T(t)) \ge P^{\otimes n}(T(t))$ for all $t \in \mathcal{G}_n$, then for every permutation-invariant event $F \subseteq \mathcal{A}^n \times \mathcal{B}^n$,
   $$\bigl|Q(F) - P^{\otimes n}(F)\bigr| \le P^{\otimes n}\bigl(\hat{P}_{A^n B^n} \notin \mathcal{G}_n\bigr).$$
2. **[proved]** (**Conditional Type-Class Fraction Lower Bound.**) For every $n \ge 1$, every joint empirical type $t \in \mathcal{P}_n(\mathcal{A} \times \mathcal{B})$ with marginals $(t_A, t_B)$, and every $a^n \in T(t_A)$, the conditional type class $T_t(a^n) = \{b^n \in \mathcal{B}^n : \hat{P}_{a^n b^n} = t\} \subseteq T(t_B)$ satisfies
   $$\frac{|T_t(a^n)|}{|T(t_B)|} \ge (n + 1)^{-|\mathcal{A}||\mathcal{B}|}\, 2^{-n I(t)}.$$
3. **[proved]** (**Finite Combinatorial Covering Lemma.**) Let $S$ be a finite nonempty set, $U$ a finite index set, and $\{E_u\}_{u \in U}$ subsets of $S$ satisfying $|E_u| \ge p |S|$ for all $u \in U$ (with $0 \le p \le 1$). If $|U| (1 - p)^m < 1$, then there exists $c : [m] \to S$ such that $\forall u \in U, \exists j \in [m],\, c(j) \in E_u$.
4. **[proved]** (**Simultaneous Multi-Type Covering Codebook.**) Let $P_{AB}$ be a joint distribution on $\mathcal{A} \times \mathcal{B}$, $R > I(A; B)$, $\delta = R - I(A; B) > 0$, and $\varepsilon > 0$. There exists $\eta > 0$ and $N \in \mathbb{N}$ such that for all $n \ge N$, setting $\mathcal{G}_n = \{t \in \mathcal{P}_n(\mathcal{A} \times \mathcal{B}) : \mathrm{TV}(t, P_{AB}) \le \eta\}$ and $M = \max(1, \lfloor 2^{nR} \rfloor)$:
   - $P_{AB}^{\otimes n}(\hat{P}_{A^n B^n} \notin \mathcal{G}_n) \le \varepsilon$, and
   - there exists a deterministic codebook $\mathrm{cw} : [M] \to \mathcal{B}^n$ such that for every $t \in \mathcal{G}_n$ and every $a^n \in T(t_A)$, there exists $w \in [M]$ with $\hat{P}_{a^n, \mathrm{cw}(w)} = t$.
5. **[proved]** (**Main Theorem — Affirmative Resolution of Polyanskiy & Wu 2024, Section 25.2\*.**) Using the codebook from Claim 4 as a deterministic decoder and defining the stochastic encoder $P_{W \mid A^n}(\cdot \mid a^n)$ as the pushforward of $P_{B \mid A}^{\otimes n}(\cdot \mid a^n)$ under the deterministic type-matching map $b'^n \mapsto w(a^n, \hat{P}_{a^n b'^n})$ (when $\hat{P}_{a^n b'^n} \in \mathcal{G}_n$, else a fixed fallback $w_0$), the induced joint distribution $Q_{A^n B^n}$ satisfies $Q_{A^n B^n}(T(t)) \ge P_{AB}^{\otimes n}(T(t))$ for every $t \in \mathcal{G}_n$. Combining with Claims 1 and 4 yields $|Q_{A^n B^n}(F) - P_{AB}^{\otimes n}(F)| \le \varepsilon$ for every permutation-invariant event $F \subseteq \mathcal{A}^n \times \mathcal{B}^n$.

## Details

### Proof of Claim 1 (Orbit–Type Reduction)

Let $\mathrm{pair}(a^n, b^n) \in (\mathcal{A} \times \mathcal{B})^n$ denote $i \mapsto (a_i, b_i)$, and let $\hat{P}_{z}$ denote the empirical type of $z \in (\mathcal{A} \times \mathcal{B})^n$. If $(a'^n, b'^n) = (a^n \circ \sigma, b^n \circ \sigma)$ for $\sigma \in S_n$, then $\sigma$ bijects each symbol fiber $\{i : (a'_i, b'_i) = (x, y)\}$ onto $\{i : (a_i, b_i) = (x, y)\}$, so $\hat{P}_{\mathrm{pair}(a'^n, b'^n)} = \hat{P}_{\mathrm{pair}(a^n, b^n)}$. Conversely, if the two empirical types agree, then for each $c \in \mathcal{A} \times \mathcal{B}$ the corresponding coordinate fibers have equal cardinality; patching fiberwise bijections via the canonical equivalence $\bigsqcup_{c} \{i : z_i = c\} \simeq [n]$ constructs $\sigma \in S_n$ with $a^n \circ \sigma = a'^n$ and $b^n \circ \sigma = b'^n$.

Hence every permutation-invariant event $F \subseteq \mathcal{A}^n \times \mathcal{B}^n$ is a disjoint union $F = \bigsqcup_{t \in \mathcal{F}} T(t)$ over a subset $\mathcal{F} \subseteq \mathcal{T}_n := \mathcal{P}_n(\mathcal{A} \times \mathcal{B})$. Write $q(t) = Q(T(t))$ and $p(t) = P^{\otimes n}(T(t))$. Then $\sum_{t \in \mathcal{T}_n} q(t) = \sum_{t \in \mathcal{T}_n} p(t) = 1$, $q, p \ge 0$, and $p(t) \le q(t)$ for all $t \in \mathcal{G}_n$. For any subset $\mathcal{S} \subseteq \mathcal{T}_n$,
$$\sum_{t \in \mathcal{S}} (p(t) - q(t)) = \sum_{t \in \mathcal{S} \cap \mathcal{G}_n} (p(t) - q(t)) + \sum_{t \in \mathcal{S} \setminus \mathcal{G}_n} (p(t) - q(t)) \le 0 + \sum_{t \in \mathcal{S} \setminus \mathcal{G}_n} p(t) \le \sum_{t \in \mathcal{T}_n \setminus \mathcal{G}_n} p(t).$$
Applying this to $\mathcal{S} = \mathcal{F}$ bounds $P^{\otimes n}(F) - Q(F)$, and applying it to $\mathcal{S} = \mathcal{T}_n \setminus \mathcal{F}$ (using $\sum_{t \in \mathcal{F}} (q(t) - p(t)) = \sum_{t \in \mathcal{T}_n \setminus \mathcal{F}} (p(t) - q(t))$) bounds $Q(F) - P^{\otimes n}(F)$. Thus $|Q(F) - P^{\otimes n}(F)| \le \sum_{t \notin \mathcal{G}_n} p(t) = P^{\otimes n}(\hat{P}_{A^n B^n} \notin \mathcal{G}_n)$.

### Proof of Claim 2 (Conditional Type-Class Fraction Lower Bound)

Fix $t \in \mathcal{P}_n(\mathcal{A} \times \mathcal{B})$ with marginals $t_A, t_B$, and fix $a^n \in T(t_A)$. Every $b^n \in T_t(a^n)$ has marginal empirical type $t_B$, so $T_t(a^n) \subseteq T(t_B)$. Moreover, for any $a'^n \in T(t_A)$ there exists $\sigma \in S_n$ with $a'^n = a^n \circ \sigma$, and the map $b^n \mapsto b^n \circ \sigma^{-1}$ is a bijection from $T_t(a'^n)$ to $T_t(a^n)$. Partitioning the joint type class $T(t) \subseteq \mathcal{A}^n \times \mathcal{B}^n$ by its first coordinate therefore yields the exact factorization
$$|T(t)| = |T(t_A)| \cdot |T_t(a^n)|.$$
By the standard method-of-types cardinality bounds (Cover & Thomas, Theorem 11.1.3; `typeClass_card_ge` and `typeClass_card_le` in `InfoTheory.Bridge.MethodOfTypes`),
$$|T(t)| \ge (n + 1)^{-|\mathcal{A}||\mathcal{B}|} 2^{n H(t)}, \qquad |T(t_A)| \le 2^{n H(t_A)}, \qquad |T(t_B)| \le 2^{n H(t_B)}.$$
Since $|T(t_A)| > 0$ (as $a^n \in T(t_A)$) and $I(t) = H(t_A) + H(t_B) - H(t)$,
$$|T(t_A)| \cdot \bigl((n + 1)^{-|\mathcal{A}||\mathcal{B}|} 2^{-n I(t)} |T(t_B)|\bigr) \le (n + 1)^{-|\mathcal{A}||\mathcal{B}|} 2^{n H(t)} \le |T(t)| = |T(t_A)| \cdot |T_t(a^n)|.$$
Dividing by $|T(t_A)| > 0$ gives Claim 2.

### Proof of Claim 3 (Finite Combinatorial Covering Lemma)

Let $\mathrm{All} = S^{[m]}$ (cardinality $|S|^m$). For each $u \in U$, let $\mathrm{Bad}_u = (S \setminus E_u)^{[m]} \subseteq \mathrm{All}$. Since $E_u \subseteq S$ and $|E_u| \ge p |S|$, we have $|S \setminus E_u| = |S| - |E_u| \le (1 - p)|S|$, hence
$$|\mathrm{Bad}_u| = |S \setminus E_u|^m \le (1 - p)^m |S|^m.$$
By the union bound,
$$\Bigl|\bigcup_{u \in U} \mathrm{Bad}_u\Bigr| \le \sum_{u \in U} |\mathrm{Bad}_u| \le |U| (1 - p)^m |S|^m < |S|^m = |\mathrm{All}|.$$
Therefore there exists $c \in \mathrm{All} \setminus \bigcup_{u \in U} \mathrm{Bad}_u$, which means $c(j) \in S$ for all $j \in [m]$ and for every $u \in U$ there exists $j \in [m]$ with $c(j) \in E_u$.

### Proof of Claim 4 (Simultaneous Multi-Type Covering Codebook)

Let $I = I(P_{AB}) \ge 0$, $\delta = R - I > 0$, $R_1 = I + \delta / 2$, and $R_2 = I + 3\delta / 4$.

1. **Continuity of mutual information:** By the Alicki–Fannes–Winter continuity bound (`mutualInfo_continuity`),
   $$|I(P_{AB}) - I(Q)| \le 2\,\mathrm{TV}(P_{AB}, Q)\log_2|\mathcal{A}| + 2(1 + \mathrm{TV}(P_{AB}, Q))\, h\!\left(\frac{\mathrm{TV}(P_{AB}, Q)}{1 + \mathrm{TV}(P_{AB}, Q)}\right),$$
   which tends to $0$ as $\mathrm{TV}(P_{AB}, Q) \to 0$. Hence there exists $\eta > 0$ such that $\mathrm{TV}(t, P_{AB}) \le \eta \implies I(t) \le I + \delta/2 = R_1$.

2. **Sanov tail bound:** Let $d_{\mathrm{Sanov}} = \frac{2 \eta^2}{\ln 2} > 0$. By Pinsker's inequality (`pinsker_inequality`), every distribution $Q \ll P_{AB}$ with $\mathrm{TV}(Q, P_{AB}) > \eta$ satisfies $D(Q \| P_{AB}) \ge d_{\mathrm{Sanov}}$. By Sanov's upper bound (`sanov_upper_bound`),
   $$P_{AB}^{\otimes n}(\hat{P}_{A^n B^n} \notin \mathcal{G}_n) \le (n + 1)^{|\mathcal{A}||\mathcal{B}|}\, 2^{-n d_{\mathrm{Sanov}}} \le \varepsilon$$
   for all $n \ge N_1$.

3. **Sub-codebook size and total message budget:** Set $m = \lceil 2^{n R_2} \rceil$. Since $R_2 > 0$, $2^{n R_2} \le m \le 2 \cdot 2^{n R_2}$. Since $|\mathcal{P}_n(\mathcal{B})| \le (n + 1)^{|\mathcal{B}|}$, we have
   $$|\mathcal{P}_n(\mathcal{B})| \cdot m \le 2 (n + 1)^{|\mathcal{B}|} 2^{n(R - \delta/4)} \le 2^{nR}$$
   for all $n \ge N_2$, hence $|\mathcal{P}_n(\mathcal{B})| \cdot m \le \lfloor 2^{nR} \rfloor \le M$.

4. **Doubly-exponential covering for each $t_B \in \mathcal{P}_n(\mathcal{B})$:** Fix $t_B \in \mathcal{P}_n(\mathcal{B})$ and let $S = T(t_B)$ (nonempty). Let $U = \{(t, a^n) : t \in \mathcal{G}_n,\, t_B\text{-marginal}(t) = t_B,\, a^n \in T(t_A)\}$ and $E_{(t, a^n)} = T_t(a^n) \subseteq S$. By Claim 2 and the choice of $\eta$, every $u \in U$ satisfies $|E_u| \ge p |S|$ with
   $$p := (n + 1)^{-|\mathcal{A}||\mathcal{B}|} 2^{-n R_1} \in (0, 1].$$
   Using $1 - p \le e^{-p}$, $p m \ge (n + 1)^{-|\mathcal{A}||\mathcal{B}|} 2^{n \delta / 4}$, and $|U| \le |\mathcal{P}_n(\mathcal{A} \times \mathcal{B})| \cdot |\mathcal{A}|^n \le (n + 1)^{|\mathcal{A}||\mathcal{B}|} |\mathcal{A}|^n \le \exp(|\mathcal{A}||\mathcal{B}|(n + 1) + n |\mathcal{A}|)$,
   $$|U| (1 - p)^m \le \exp\!\Bigl(|\mathcal{A}||\mathcal{B}|(n + 1) + n|\mathcal{A}| - (n + 1)^{-|\mathcal{A}||\mathcal{B}|} 2^{n \delta / 4}\Bigr) < 1$$
   for all $n \ge N_3$ (since $(|\mathcal{A}||\mathcal{B}| + |\mathcal{A}|)(n + 1)^{|\mathcal{A}||\mathcal{B}| + 1} < 2^{n \delta / 4}$ eventually). By Claim 3, there exists a sub-codebook $C_{t_B} : [m] \to T(t_B)$ covering every $u \in U$. Packing the disjoint union $\bigsqcup_{t_B \in \mathcal{P}_n(\mathcal{B})} C_{t_B}$ into $[M]$ via `finProdFinEquiv` (padding unused indices with a constant sequence) gives the global codebook $\mathrm{cw} : [M] \to \mathcal{B}^n$.

### Proof of Claim 5 (Protocol Construction and Exact Type Domination)

Define the deterministic decoder $\mathrm{dec}(w) = \delta_{\mathrm{cw}(w)}$. For each $a^n \in \mathcal{A}^n$, let $P_{B \mid A}^{\otimes n}(\cdot \mid a^n)$ be the product conditional distribution (defaulting to a point mass on $0 \in \mathcal{B}$ at coordinates where $P_A(a_i) = 0$, so that $P_A^{\otimes n}(a^n) P_{B \mid A}^{\otimes n}(b^n \mid a^n) = P_{AB}^{\otimes n}(a^n, b^n)$ holds identically for all $(a^n, b^n)$). Define $f_{a^n} : \mathcal{B}^n \to [M]$ by choosing, whenever $\hat{P}_{a^n b'^n} \in \mathcal{G}_n$, a message $w \in [M]$ with $\hat{P}_{a^n, \mathrm{cw}(w)} = \hat{P}_{a^n b'^n}$ (guaranteed by Claim 4), and sending a fixed fallback $w_0$ otherwise. Set the stochastic encoder $\mathrm{enc}(a^n) := (f_{a^n})_* P_{B \mid A}^{\otimes n}(\cdot \mid a^n)$.

Fix any $t \in \mathcal{G}_n$. Expanding $Q_{A^n B^n}(T(t))$ using the deterministic decoder and pushforward encoder:
$$\begin{aligned}
Q_{A^n B^n}(T(t))
&= \sum_{a^n \in \mathcal{A}^n} P_A^{\otimes n}(a^n) \sum_{w \in [M]} \mathrm{enc}(a^n)(w)\, \mathbf{1}\bigl[\hat{P}_{a^n, \mathrm{cw}(w)} = t\bigr] \\
&= \sum_{a^n \in \mathcal{A}^n} P_A^{\otimes n}(a^n) \sum_{b'^n \in \mathcal{B}^n} P_{B \mid A}^{\otimes n}(b'^n \mid a^n)\, \mathbf{1}\bigl[\hat{P}_{a^n, \mathrm{cw}(f_{a^n}(b'^n))} = t\bigr].
\end{aligned}$$
Whenever $\hat{P}_{a^n b'^n} = t$, we have $\hat{P}_{a^n b'^n} \in \mathcal{G}_n$, so by construction $\hat{P}_{a^n, \mathrm{cw}(f_{a^n}(b'^n))} = t$, making the indicator equal to $1$. Since all remaining terms are nonnegative,
$$Q_{A^n B^n}(T(t)) \ge \sum_{a^n \in \mathcal{A}^n} P_A^{\otimes n}(a^n) \sum_{b'^n \in \mathcal{B}^n} P_{B \mid A}^{\otimes n}(b'^n \mid a^n)\, \mathbf{1}\bigl[\hat{P}_{a^n b'^n} = t\bigr] = P_{AB}^{\otimes n}(T(t)).$$
Combining this domination with Claims 1 and 4 yields $|Q_{A^n B^n}(F) - P_{AB}^{\otimes n}(F)| \le P_{AB}^{\otimes n}(\hat{P}_{A^n B^n} \notin \mathcal{G}_n) \le \varepsilon$ for every permutation-invariant event $F \subseteq \mathcal{A}^n \times \mathcal{B}^n$.

### Novelty Check

We searched the literature (including web searches for Polyanskiy & Wu 2024 Section 25.2\*, Wyner 1975, Cuff–Permuter–Cover 2010, Cuff 2013, and arXiv works on permutation-invariant channel simulation without common randomness). The problem is posed as an open question in Polyanskiy & Wu (2024, Chapter 25, Section 25.2\*, p. 502) and cataloged as `open` in `problems/channel-simulation-permutation-invariant.md`. While type-covering arguments are classical in rate-distortion theory and empirical coordination (Cuff–Permuter–Cover 2010), we found no prior published proof resolving the uniform permutation-invariant total-variation question at rate $R > I(A; B)$ without common randomness, nor any prior formal proof in Lean 4.

## Verification

Independent audit (claude-opus-5-5, 2026-12-01): re-ran `verify_proof.py --verify` and `--check-lock` (both pass), grepped the solution for escape hatches (none), checked the frozen `Statement` against Polyanskiy–Wu §25.2*, p. 502, and re-derived every step by hand. Status set to `verified`. The audit notes that the argument is the classical Csiszár–Körner type-covering lemma plus one observation, so novelty claims should be modest. See `2026-12-01-claude-audit.md`.

The full proof is formalized in `lean/InfoTheory/Solutions/ChannelSimulationPermutationInvariant.lean`, proving
`InfoTheory.Solutions.ChannelSimulationPermutationInvariant.proof : InfoTheory.Problems.ChannelSimulationPermutationInvariant.Statement`
against the frozen problem statement `lean/InfoTheory/Problems/ChannelSimulationPermutationInvariant.lean` without modifying any frozen file.

Key theorem correspondence in `lean/InfoTheory/Solutions/ChannelSimulationPermutationInvariant.lean`:
- Claim 1: `exists_perm_of_empiricalType_eq`, `isPermInvariant_iff_of_empiricalType_eq`, `permInv_abs_sum_le_of_type_ge`.
- Claim 2: `jointTypeClass_card_eq_mul`, `condTypeClass_card_ge`.
- Claim 3: `exists_covering_codebook`.
- Claims 4 & 5: `exists_tv_delta_mutualInfo`, `eventually_poly_lt_rpow`, `proof`.

Verification commands run on 2026-12-01:
```bash
python3 scripts/verify_proof.py --verify channel-simulation-permutation-invariant
python3 scripts/verify_proof.py --check-lock
```
Exact output:
```text
VERIFIED channel-simulation-permutation-invariant: OK proof of InfoTheory.Problems.ChannelSimulationPermutationInvariant.Statement; axioms: #[propext, Quot.sound, Classical.choice] (leanchecker + CheckSolution passed)
STATEMENT LOCK CHECK PASSED: 169 frozen files match SHA-256 hashes.
```

## Dead ends

1. **Direct soft-covering / likelihood-encoder approach without common randomness.** Attempting to simulate $P_{AB}^{\otimes n}$ directly via a likelihood encoder or soft-covering lemma (Cuff 2013) approximates $P_{AB}^{\otimes n}$ in full total variation across *all* events, which inherently requires $R > C_W(A; B)$ without common randomness (Wyner 1975; Cuff 2013) because a deterministic or low-randomness decoder cannot spread mass uniformly over conditional type classes of size $\approx 2^{n H(B \mid A)}$ using fewer than $C_W(A; B)$ bits per symbol. Passing to the quotient by $S_n$ (empirical types) eliminates the need for uniformity inside conditional type classes.
2. **Single-type empirical coordination (Cuff–Permuter–Cover 2010).** Covering only a single empirical type $t^* \approx P_{AB}$ achieves empirical coordination ($\hat{P}_{A^n B^n} \to P_{AB}$ in probability), but fails completely under permutation-invariant total variation: the event $F = \{(a^n, b^n) : \hat{P}_{a^n b^n} = t^*\}$ is permutation-invariant and has $P_{AB}^{\otimes n}(F) = O(n^{-(|\mathcal{A}||\mathcal{B}|-1)/2}) \to 0$, whereas a single-type scheme puts probability $\approx 1$ on $F$, giving permutation-invariant TV error $\to 1$. Covering *all* joint types $t \in \mathcal{G}_n$ simultaneously (requiring the doubly-exponential union bound over both $a^n \in \mathcal{A}^n$ and all $\le (n+1)^{|\mathcal{A}||\mathcal{B}|}$ typical joint types) is essential to match the $O(1/\sqrt{n})$ fluctuations of $\hat{P}_{A^n B^n}$.
3. **Conditional multinomial counting via Stirling's formula.** Directly lower-bounding $|T_t(a^n)| = \prod_a (n t_A(a))! / \prod_{a,b} (n t_{AB}(a,b))!$ via Stirling's approximation adds substantial combinatorial overhead. Factorizing $|T(t)| = |T(t_A)| \cdot |T_t(a^n)|$ via $S_n$-symmetry and applying the existing unconditional bounds $|T(t)| \ge (n+1)^{-|\mathcal{A}||\mathcal{B}|} 2^{n H(t)}$ and $|T(t_A)| \le 2^{n H(t_A)}$ yields the exact same bound cleanly and without Stirling's formula.

## References

- Problem statement: `problems/channel-simulation-permutation-invariant.md`, `lean/InfoTheory/Problems/ChannelSimulationPermutationInvariant.lean`, `lean/InfoTheory/Known/Certificates/ChannelSimulationPermutationInvariant.lean` (no prior attempts existed in `attempts/channel-simulation-permutation-invariant/`).
- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2024 (Chapter 25, Section 25.2\*, p. 502).
- P. Cuff, "Distributed channel synthesis," *IEEE Transactions on Information Theory* 59(11), 7071–7096, 2013.
- P. W. Cuff, H. H. Permuter, and T. M. Cover, "Coordination capacity," *IEEE Transactions on Information Theory* 56(9), 4181–4206, 2010.
- A. D. Wyner, "The common information of two dependent random variables," *IEEE Transactions on Information Theory* 21(2), 163–179, 1975.
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006 (Chapter 11: Method of Types & Sanov's Theorem).
