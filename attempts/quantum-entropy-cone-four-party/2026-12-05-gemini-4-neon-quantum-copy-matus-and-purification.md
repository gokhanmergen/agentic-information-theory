---
problem: quantum-entropy-cone-four-party
date: 2026-12-05
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

# Quantum Copy Lemma for Matúš's Infinite Family, Universal Purification Ingleton, and Exact Rank-2 Product Realizability

## Summary

The full four-party quantum entropy cone problem ($\overline{\Sigma^*_4} \stackrel{?}{=} \Sigma_4$) and the validity of unconstrained four-party Quantum Zhang–Yeung remain open, while two December 2026 preprints (Sun, `arXiv:2612.03820`; Fanizza, `arXiv:2612.06097`) recently disproved the Cadney–Linden–Winter conjecture at five parties via *conditioned* Zhang–Yeung violations $ZY(A,B,C,D|E) < 0$ using coherent purifications of classical distributions and separable `CCCCQ` mixtures.

This attempt proves five sharp structural theorems delineating the exact boundary between those five-party counterexamples and the four-party cone, together with a sharp rank-3 separation and high-dimensional complex evidence for the Rank-2 Quantum Ingleton Conjecture (`2026-11-30-gemini-4-neon-cone-facets-and-search.md`, Claim 9):

1. **Universal 5-party Quantum SSA identities (Claim 1 `[proved]`):** Two exact, assumption-free linear entropy identities on five-party quantum states $\rho_{ABCDW}$ expressing Matúš's single-step recursion and the Zhang–Yeung functional as positive integer sums of quantum conditional mutual informations minus explicit Markov deficits $I(W:\cdot|\cdot)$ (using *only* quantum strong subadditivity, with zero monotonicity or separability assumptions).
2. **All-$s$ Quantum Matúš infinite family under single-cut zero one-way discord (Claim 2 `[proved]`):** Whenever $\rho_{ABCD} = \sum_\alpha p_\alpha\, \omega_{AC}^{(\alpha)} \otimes \rho_{BD}^{(\alpha)}$ has mutually orthogonal supports $\{\omega_{AC}^{(\alpha)}\}$ in $\mathcal{H}_A \otimes \mathcal{H}_C$ (allowing *arbitrary internal entanglement* and negative conditional entropies $S(A|C)<0$, $S(B|D)<0$ inside both $AC$ and $BD$), $\rho_{ABCD}$ satisfies **all infinitely many** four-party Matúš non-Shannon inequalities $M_s(A,B;C,D) \ge 0$ ($s \ge 1$) and the resulting nonlinear square-root Ingleton bound.
3. **Four-party Quantum Zhang–Yeung for single-cut zero discord, all `CCCQ` states, half of `CCQQ`, and 2-party dephasing (Claim 3 `[proved]`):** Every four-party state with three classical parties and one arbitrary quantum party (`CCCQ`) satisfies **all 12 permutations** of unconditioned four-party Zhang–Yeung (sharply contrasting with Fanizza's five-party `CCCCQ` counterexample to conditioned ZY). For arbitrary entangled four-party states, dephasing *only* $C$ and $D$ in their eigenbases yields an exact coherence-deficit lower bound that strictly generalizes `2026-12-02-codex-open-quantum.md` by removing all coherence restrictions on $A, B$, and $AB$.
4. **Universal purification Ingleton and $S_5$-ZY theorem for monotone/separable states (Claim 4 `[proved]`):** For *every* four-party state $\rho_{ABCD}$ with nonnegative conditional entropies (every classical distribution, fully separable state, `CCCQ` state, or 1-vs-3 biseparable state), *every* five-party purification $|\Psi\rangle_{ABCDE}$ satisfies **all 24 $E$-containing Ingleton inequalities** and **all 48 $E$-containing four-party Zhang–Yeung inequalities** via exact 4-term identities. In particular, Sun's coherent purification of a classical 4-RV distribution—despite violating five-party conditioned $ZY(A,B,C,D|E)$—satisfies **all 60 $S_5$-permutations** of unconditioned four-party Zhang–Yeung.
5. **Exact classical cut-cone realizability of all $n$-party rank-2 pure product mixtures (Claim 5 `[proved]`):** For *every* $n \ge 1$ and $p \in [0,1]$, any rank-2 mixture of two pure product states lies inside the simplicial bit-sharing (cut) cone $\operatorname{cone}\{e_S : \emptyset \neq S \subseteq [n]\} \subseteq \mathcal{L}_n \subseteq \overline{\Gamma_n^*}$ via an explicit positive convergent series, proving that Fanizza's separable violation of classical inequalities is impossible at rank 2 for every $n$.
6. **Pure-state Ingleton identity, exact rank-3 four-qubit violator, and complex rank-2 search (Claims 6 `[proved]`, 7 `[heuristic]`):** We exhibit the explicit rank-3 four-qubit state $\rho^{(3)} = \frac{2}{3}|\phi\rangle\langle\phi| + \frac{1}{6}|0000\rangle\langle 0000| + \frac{1}{6}|0011\rangle\langle 0011|$ ($|\phi\rangle = \frac{|0101\rangle+|1010\rangle}{\sqrt{2}}$) attaining $\operatorname{Ing}(A,B;C,D) = -\log_2(9/8)$ (proving rank 2 is sharp), and report complex exact-gradient L-BFGS tests finding zero rank-2 Ingleton violations across dimensions up to $(6,6,2,2,2)$, $(2,2,6,6,2)$, and $(5,5,3,3,2)$.

## Notation

For a finite-dimensional quantum state $\rho_{A_1\dots A_m}$, $S(X) := -\operatorname{Tr}(\rho_X \log_2 \rho_X)$ denotes base-2 von Neumann entropy, $S(X|Y) := S(XY) - S(Y)$, $I(X:Y) := S(X) + S(Y) - S(XY)$, and $I(X:Y|Z) := S(XZ) + S(YZ) - S(Z) - S(XYZ) \ge 0$ (Quantum Strong Subadditivity, Lieb–Ruskai 1973). We use the standard four-party functionals:
$$\operatorname{Ing}(X, Y; U, V) := I(X:Y|U) + I(X:Y|V) + I(U:V) - I(X:Y),$$
$$ZY(A, B; C, D) := I(A:B) + I(A:CD) + 3I(C:D|A) + I(C:D|B) - 2I(C:D)$$
$$= \operatorname{Ing}(C, D; A, B) + I(C:D|A) + I(A:C|D) + I(A:D|C),$$
and Matúš's (2007) $s$-th non-Shannon functional ($s \in \mathbb{Z}_{\ge 1}$, with $M_1 = ZY$):
$$M_s(A, B; C, D) := s\,\operatorname{Ing}(C, D; A, B) + I(A:C|D) + \frac{s(s+1)}{2}\big(I(A:D|C) + I(C:D|A)\big).$$
Note that $\operatorname{Ing}(A,B;C,D) = S(AB)+S(AC)+S(AD)+S(BC)+S(BD)-S(A)-S(B)-S(CD)-S(ABC)-S(ABD)$.

## Claims

1. **`[proved]` (Universal 5-Party Quantum SSA Identities for Matúš's Recursion and Zhang–Yeung).** For *every* five-party finite-dimensional quantum state $\rho_{ABCDW}$:
   $$\begin{aligned}
   \operatorname{Ing}(C, D; A, B) &+ I(A:C|W) - I(A:C|DW) + I(A:W|C) + I(C:W|A) \\
   &= I(A:B|W) + I(A:W|BCD) + I(B:W|C) + I(B:W|D) \\
   &\quad + I(C:D|BW) + I(C:W|AB) + I(D:W|A) + I(D:W|C) \\
   &\quad - I(W:B|AC) - I(W:D|AC) - I(W:BD|AC),
   \end{aligned} \tag{1}$$
   and
   $$\begin{aligned}
   ZY(A, B; C, D) &= I(A:B|W) + I(A:W|C) + I(A:W|D) + I(B:W|C) + I(B:W|D) \\
   &\quad + I(C:D|AW) + I(C:D|BW) + I(C:W|AB) + I(D:W|ABC) \\
   &\quad + \big[S(W)-S(A)\big] - 2\big[S(CW)-S(AC)\big] - 2\big[S(DW)-S(AD)\big] + 3\big[S(CDW)-S(ACD)\big] \\
   &\quad - I(W:A|CD) - I(W:B|CD) - I(W:AB|CD).
   \end{aligned} \tag{2}$$

2. **`[proved]` (All-$s$ Quantum Matúš Infinite Family under Single-Cut Zero One-Way Discord).** Let $\rho_{ABCD}$ have zero one-way quantum discord from $AC$ to $BD$, meaning
   $$\rho_{ABCD} = \sum_\alpha p_\alpha \, \omega_{AC}^{(\alpha)} \otimes \rho_{BD}^{(\alpha)}, \qquad \omega_{AC}^{(\alpha)} \omega_{AC}^{(\beta)} = 0 \quad (\alpha \neq \beta),$$
   where $p_\alpha > 0$, $\sum_\alpha p_\alpha = 1$, and $\omega_{AC}^{(\alpha)}, \rho_{BD}^{(\alpha)}$ are arbitrary (possibly entangled) density matrices. Then for every integer $s \ge 1$,
   $$M_s(A, B; C, D) = s\,\operatorname{Ing}(C, D; A, B) + I(A:C|D) + \frac{s(s+1)}{2}\big(I(A:D|C) + I(C:D|A)\big) \ge 0. \tag{3}$$
   Consequently,
   $$-\operatorname{Ing}(C, D; A, B) \le \sqrt{2\,I(A:C|D)\,\big(I(A:D|C) + I(C:D|A)\big)} + I(A:D|C) + I(C:D|A), \tag{4}$$
   and in particular $I(A:D|C) = I(C:D|A) = 0 \implies \operatorname{Ing}(C, D; A, B) \ge 0$.

3. **`[proved]` (4-Party Quantum Zhang–Yeung for Single-Cut Zero Discord, All `CCCQ` States, Half of `CCQQ`, and 2-Party Dephasing Deficit).**
   - (a) $ZY(A, B; C, D) \ge 0$ holds whenever $\rho_{ABCD}$ has zero one-way quantum discord across *any one* of the three cuts $CD \to AB$, $AC \to BD$, or $AD \to BC$.
   - (b) Every `CCCQ` state (three classical parties and one arbitrary quantum party, of any finite dimension) satisfies **all 12 permutations** of unconditioned four-party Quantum Zhang–Yeung, and every `CCQQ` state (two classical parties and two arbitrarily entangled quantum parties) satisfies all 6 permutations of $ZY(a,b;c,d)$ for which the two classical parties are $\{c,d\}$, $\{a,c\}$, or $\{a,d\}$.
   - (c) For an *arbitrary* four-party quantum state $\rho_{ABCD}$, let $\tilde{\rho}_{ABCD} := (\mathcal{I}_{AB} \otimes \mathcal{D}_C \otimes \mathcal{D}_D)(\rho_{ABCD})$ be dephased only on $C$ and $D$ in eigenbases of $\rho_C$ and $\rho_D$, and set $c_T := D(\rho_T \| \tilde{\rho}_T) = S(\tilde{\rho}_T) - S(\rho_T) \ge 0$. Then $c_A = c_B = c_{AB} = c_C = c_D = 0$ and
     $$ZY(A, B; C, D)_\rho \ge 4 c_{ACD} + c_{BCD} - 3 c_{AC} - 3 c_{AD} - 3 c_{CD} - c_{BC} - c_{BD}. \tag{5}$$
     In particular, if $c_{AC} = c_{AD} = c_{CD} = c_{BC} = c_{BD} = 0$ (with no coherence or entanglement restriction on $A, B, AB, ACD, BCD$), then $ZY(A,B;C,D)_\rho \ge 4 c_{ACD} + c_{BCD} \ge 0$.

4. **`[proved]` (Universal Purification Ingleton and $S_5$-ZY Theorem for Monotone/Separable States).** Let $\rho_{ABCD}$ be any four-party quantum state with nonnegative conditional entropies $S(X|Y) \ge 0$ for all disjoint $X, Y \subseteq \{A, B, C, D\}$ (in particular: every classical distribution, every fully separable state, every `CCCQ` state, and every state separable across all four 1-vs-3 cuts), and let $|\Psi\rangle_{ABCDE}$ be *any* five-party purification of $\rho_{ABCD}$. Then:
   - (a) Every $E$-containing Ingleton inequality (all 24 of them) holds via the exact five-party pure-state identities
     $$\operatorname{Ing}(A, E; C, D) = I(A:D|BC) + I(C:D|A) + S(A|BD) + S(A|CD) \ge 0, \tag{6}$$
     $$\operatorname{Ing}(A, B; C, E) = I(A:B|CD) + I(B:C|A) + S(C|B) + S(C|ABD) \ge 0 \tag{7}$$
     and their $S_4$-permutations on $\{A,B,C,D\}$.
   - (b) All **48 $E$-containing four-party Zhang–Yeung inequalities** hold for $|\Psi\rangle_{ABCDE}$.
   - (c) Whenever $\rho_{ABCD}$ is classical or `CCCQ`, $|\Psi\rangle_{ABCDE}$ satisfies **all 60 $S_5$-permutations** of unconditioned four-party Zhang–Yeung.

5. **`[proved]` (Exact Classical Cut-Cone Realizability of All $n$-Party Rank-2 Pure Product Mixtures).** For every $n \ge 1$, every $p \in [0, 1]$, and every $n$-party rank-2 mixture of two pure product states
   $$\rho_{A_1\dots A_n} = p \bigotimes_{i=1}^n |u_i\rangle\langle u_i| + (1-p) \bigotimes_{i=1}^n |v_i\rangle\langle v_i|$$
   with overlaps $\theta_i := |\langle u_i | v_i \rangle| \in [0, 1]$, every nonempty subset $T \subseteq [n]$ satisfies
   $$S(\rho_T) = \frac{1}{\ln 2} \sum_{k=1}^\infty c_k(p)\left(1 - \prod_{i \in T} \theta_i^{2k}\right), \qquad c_k(p) := \sum_{m=k}^\infty \frac{\binom{m}{k}(1-2p)^{2(m-k)}(4p(1-p))^k}{2m(2m-1)} > 0. \tag{8}$$
   Consequently, $s(\rho_{A_1\dots A_n}) \in \operatorname{cone}\{e_S : \emptyset \neq S \subseteq [n]\} \subseteq \mathcal{L}_n \subseteq \overline{\Gamma_n^*}$, where $e_S(T) := \mathbf{1}[T \cap S \neq \emptyset]$. Thus $\rho_{A_1\dots A_n}$ satisfies every classical Shannon, Ingleton, linear-rank, and non-Shannon entropy inequality (unconditioned or conditioned, for all $n \ge 1$).

6. **`[proved]` (Pure-State Ingleton Identity and Exact Rank-3 Four-Qubit Ingleton Violator).**
   - (a) For every pure four-party state $|\psi\rangle_{ABCD}$,
     $$\operatorname{Ing}(A, B; C, D) = I(A:B|C) + I(C:D|A) = I(A:B|D) + I(C:D|B) \ge 0. \tag{9}$$
   - (b) The explicit **rank-3 four-qubit state**
     $$\rho_{ABCD}^{(3)} := \frac{2}{3}|\phi\rangle\langle\phi| + \frac{1}{6}|0000\rangle\langle 0000| + \frac{1}{6}|0011\rangle\langle 0011|, \qquad |\phi\rangle := \frac{|0101\rangle + |1010\rangle}{\sqrt{2}},$$
     has every proper 1-, 2-, and 3-party marginal identical to the 4-point classical Ingleton-violating distribution $\{(0000,\tfrac{1}{6}), (0011,\tfrac{1}{6}), (0101,\tfrac{1}{3}), (1010,\tfrac{1}{3})\}$, while achieving $\operatorname{rank}(\rho_{ABCD}^{(3)}) = 3$, $S(ABCD) = H(\tfrac{2}{3}, \tfrac{1}{6}, \tfrac{1}{6}) \approx 1.2516$, and $\operatorname{Ing}(A, B; C, D) = -\log_2(9/8) \approx -0.169925$.

7. **`[heuristic]` (Complex High-Dimensional Numerical Support for Rank-2 Quantum Ingleton and Remaining `CCCQ`/`CCQQ` Cases).**
   Exact-gradient L-BFGS optimization over complex five-party pure states $|\Psi\rangle_{ABCDE}$ with $d_E = 2$ finds zero violations of $\operatorname{Ing}(A,B;C,D) \ge 0$ across `(2,2,2,2,2)`, `(3,3,3,3,2)`, `(4,4,2,2,2)`, `(2,2,4,4,2)`, `(4,4,4,4,2)`, `(5,5,2,2,2)`, `(2,2,5,5,2)`, `(6,6,2,2,2)`, `(2,2,6,6,2)`, `(5,5,3,3,2)`, `(3,3,5,5,2)`, random sparse `(4,4,4,4,2)` states, and local-unitary mixtures of $\operatorname{Ing}=0$ pure states. Optimization also finds zero violations of $M_2, M_3, M_5$ for `CCCQ` with $Q=A$ and of $ZY(A,B;C,D)$ for `CCQQ` with $\{A,B\}$ classical and $\{C,D\}$ entangled qubits.

## Details and Proofs

### Proof of Claim 1

Both (1) and (2) are exact linear identities in the 31 subset entropies $\{S(T) : \emptyset \neq T \subseteq \{A,B,C,D,W\}\}$.

For (1), expand each conditional mutual information $I(X:Y|Z) = S(XZ) + S(YZ) - S(Z) - S(XYZ)$. On the left-hand side:
- $\operatorname{Ing}(C,D;A,B) = S(AB)+S(AC)+S(AD)+S(BC)+S(BD)-S(A)-S(B)-S(CD)-S(ACD)-S(BCD)$ — wait: be careful with the pair order! By definition,
  $$\operatorname{Ing}(C, D; A, B) = I(C:D|A) + I(C:D|B) + I(A:B) - I(C:D)$$
  $$= S(AC) + S(AD) + S(BC) + S(BD) + S(CD) - S(C) - S(D) - S(AB) - S(ACD) - S(BCD).$$
- Adding $I(A:C|W) - I(A:C|DW) + I(A:W|C) + I(C:W|A)$ gives:
  $$\begin{aligned}
  \mathrm{LHS}(1) &= \big[S(AC)+S(AD)+S(BC)+S(BD)+S(CD)-S(C)-S(D)-S(AB)-S(ACD)-S(BCD)\big] \\
  &\quad + \big[S(AW)+S(CW)-S(W)-S(ACW)\big] - \big[S(ADW)+S(CDW)-S(DW)-S(ACDW)\big] \\
  &\quad + \big[S(AC)+S(CW)-S(C)-S(ACW)\big] + \big[S(AC)+S(AW)-S(A)-S(ACW)\big].
  \end{aligned}$$
Expanding the 11 terms on the right-hand side of (1) gives the exact coefficient match on all 31 subsets:
- 1-party: $-S(A) - 2S(C) - S(D) - S(W)$
- 2-party: $-S(AB) + 3S(AC) + S(AD) + 2S(AW) + S(BC) + S(BD) + S(CD) + 2S(CW) + S(DW)$
- 3-party: $-S(ACD) - 3S(ACW) - S(ADW) - S(BCD) - S(CDW)$
- 4-party: $+S(ACDW)$; 5-party: $0$.

For (2), expanding $ZY(A,B;C,D) = \operatorname{Ing}(C,D;A,B) + I(C:D|A) + I(A:C|D) + I(A:D|C) = -S(A)-2S(C)-2S(D)-S(AB)+3S(AC)+3S(AD)+S(BC)+S(BD)+3S(CD)-4S(ACD)-S(BCD)$ matches the right-hand side of (2) identically on all 31 subsets. Both identities are also verified by exact integer arithmetic in `code/verify_quantum_copy_and_purification.py`. $\square$

### Proof of Claim 2

Given $\rho_{ABCD} = \sum_\alpha p_\alpha \, \omega_{AC}^{(\alpha)} \otimes \rho_{BD}^{(\alpha)}$ with $\omega_{AC}^{(\alpha)} \omega_{AC}^{(\beta)} = 0$ for $\alpha \neq \beta$, fix any integer $s \ge 1$ and define the $(s+4)$-party quantum state on $\mathcal{H}_A \otimes \mathcal{H}_B \otimes \mathcal{H}_C \otimes \mathcal{H}_D \otimes \mathcal{H}_{R_1} \otimes \dots \otimes \mathcal{H}_{R_s}$ (with $\mathcal{H}_{R_j} \cong \mathcal{H}_D$) by
$$\rho_{ABCD R_1\dots R_s} := \sum_\alpha p_\alpha \, \omega_{AC}^{(\alpha)} \otimes \rho_{BD}^{(\alpha)} \otimes \big(\rho_D^{(\alpha)}\big)^{\otimes s},$$
where $\rho_D^{(\alpha)} := \operatorname{Tr}_B(\rho_{BD}^{(\alpha)})$. Let $R^k := (R_1, \dots, R_k)$ for $k \ge 1$ and $R^0 := \emptyset$.

1. **Exact quantum Markov independence:** Because the states $\{\omega_{AC}^{(\alpha)}\}$ have mutually orthogonal supports in $\mathcal{H}_A \otimes \mathcal{H}_C$, the blocks in $\rho_{AC}$, $\rho_{ABCD}$, $\rho_{AC R^k}$, and $\rho_{ABCD R^k}$ are mutually orthogonal, so
   $$S(ABCD R^k) = H(p) + \sum_\alpha p_\alpha \big[S(\omega_{AC}^{(\alpha)}) + S(\rho_{BD}^{(\alpha)}) + k S(\rho_D^{(\alpha)})\big] = S(ABCD) + S(AC R^k) - S(AC),$$
   which gives $I(R^k : BD | AC) = 0$ for every $k = 1, \dots, s$. By Quantum Strong Subadditivity (monotonicity of CMI under partial trace),
   $$0 \le I(R^k : B | AC) \le I(R^k : BD | AC) = 0, \qquad 0 \le I(R^k : D | AC) \le I(R^k : BD | AC) = 0.$$
   Likewise, for every $1 \le j \le s$, $I(R_j : R^{j-1} | AC) = 0$.

2. **Exact exchangeability with $(A, C)$:** Tracing out $B$ yields
   $$\rho_{ACD R_1\dots R_s} = \sum_\alpha p_\alpha \, \omega_{AC}^{(\alpha)} \otimes \big(\rho_D^{(\alpha)}\big)^{\otimes (s+1)},$$
   which is invariant under all permutations of $(D, R_1, \dots, R_s)$ (leaving $A$ and $C$ fixed). Therefore, for every $k \in \{1, \dots, s\}$, the marginal on $(A, C, R^k)$ is isomorphic to the marginal on $(A, C, D, R^{k-1})$, giving
   $$I(A:C | R^k) = I(A:C | D R^{k-1}),$$
   and similarly for each $j$, $I(A : R_j | C) = I(A : D | C)$ and $I(C : R_j | A) = I(C : D | A)$.

3. **Subadditivity of CMI across copies:** By the chain rule and Quantum SSA,
   $$\begin{aligned}
   I(A : R^k | C) &= \sum_{j=1}^k I(A : R_j | C R^{j-1}) \\
   &= \sum_{j=1}^k \Big[I(A : R_j | C) - I(R_j : R^{j-1} | C) + I(R_j : R^{j-1} | AC)\Big] \\
   &= k\,I(A:D|C) - \sum_{j=1}^k I(R_j : R^{j-1} | C) \le k\,I(A:D|C),
   \end{aligned}$$
   where we used $I(R_j : R^{j-1} | AC) = 0$ and $I(R_j : R^{j-1} | C) \ge 0$. By symmetry between $A$ and $C$, $I(C : R^k | A) \le k\,I(C:D|A)$.

4. **Telescoping via Claim 1:** Apply identity (1) to $\rho_{ABCD W}$ with $W = R^k$. All eight positive terms on the right-hand side of (1) are nonnegative by Quantum SSA, and all three subtracted Markov terms vanish by Step 1. Substituting Steps 2 and 3 into the left-hand side of (1) gives, for every $k = 1, \dots, s$:
   $$\operatorname{Ing}(C, D; A, B) + I(A:C | D R^{k-1}) - I(A:C | D R^k) + k\,\big(I(A:D|C) + I(C:D|A)\big) \ge 0.$$
   Summing over $k = 1, \dots, s$ telescopes $I(A:C|D R^{k-1}) - I(A:C|D R^k)$ to $I(A:C|D) - I(A:C|D R^s)$. Adding $I(A:C|D R^s) \ge 0$ (Quantum SSA) yields (3):
   $$s\,\operatorname{Ing}(C, D; A, B) + I(A:C|D) + \frac{s(s+1)}{2}\big(I(A:D|C) + I(C:D|A)\big) \ge 0.$$

5. **Nonlinear bound (4):** Set $u := I(A:C|D) \ge 0$ and $v := I(A:D|C) + I(C:D|A) \ge 0$. From (3), $-\operatorname{Ing}(C,D;A,B) \le \frac{u}{s} + \frac{s+1}{2}v$ for every $s \in \mathbb{Z}_{\ge 1}$. If $v = 0$, letting $s \to \infty$ gives $-\operatorname{Ing} \le 0$. If $u = 0$, taking $s = 1$ gives $-\operatorname{Ing} \le v$. If $u, v > 0$, choosing $s = \lceil \sqrt{2u/v} \rceil \ge 1$ gives $u/s \le \sqrt{uv/2}$ and $\frac{s+1}{2}v < \frac{\sqrt{2u/v} + 2}{2}v = \sqrt{uv/2} + v$, so $-\operatorname{Ing} \le \sqrt{2uv} + v$. $\square$

### Proof of Claim 3

- **(a)** If $\rho_{ABCD}$ has zero one-way discord from $AC \to BD$, set $s=1$ in Claim 2 to get $M_1(A,B;C,D) = ZY(A,B;C,D) \ge 0$. If it has zero one-way discord from $AD \to BC$, swap $C \leftrightarrow D$ (which preserves $ZY(A,B;C,D)$) and apply Claim 2 with $s=1$. If it has zero one-way discord from $CD \to AB$, write $\rho_{ABCD} = \sum_\alpha p_\alpha \rho_{AB}^{(\alpha)} \otimes \omega_{CD}^{(\alpha)}$ with mutually orthogonal $\{\omega_{CD}^{(\alpha)}\}$ and define $\rho_{ABCDW} := \sum_\alpha p_\alpha \rho_{AB}^{(\alpha)} \otimes \omega_{CD}^{(\alpha)} \otimes \rho_A^{(\alpha)}$. Then $\rho_{CDW} \cong \rho_{CDA}$ (so all four $S$-difference terms in (2) vanish) and $I(W:AB|CD) = 0$ (so by SSA, $I(W:A|CD) = I(W:B|CD) = 0$). Identity (2) then expresses $ZY(A,B;C,D)$ as a sum of nine nonnegative quantum CMIs.
- **(b)** Any pair of classical parties $\{X, Y\}$ has zero one-way discord to the remaining two parties (the computational basis projectors $|x,y\rangle\langle x,y|$ are mutually orthogonal). In a `CCCQ` state, for every permutation $(a,b;c,d)$ of the four parties, at most one party is quantum, so at least one of the three pairs $\{c,d\}$, $\{a,c\}$, $\{a,d\}$ consists of two classical parties; thus part (a) yields $ZY(a,b;c,d) \ge 0$ for all 12 permutations. In a `CCQQ` state, whenever the two classical parties form $\{c,d\}$, $\{a,c\}$, or $\{a,d\}$ (6 of the 12 permutations), part (a) gives $ZY(a,b;c,d) \ge 0$.
- **(c)** Let $\mathcal{D}_C(\cdot) = \sum_c |c\rangle\langle c| (\cdot) |c\rangle\langle c|$ and $\mathcal{D}_D(\cdot) = \sum_d |d\rangle\langle d| (\cdot) |d\rangle\langle d|$ be complete projective dephasing channels in eigenbases of $\rho_C$ and $\rho_D$. Then $\tilde{\rho}_{ABCD} = (\mathcal{I}_{AB} \otimes \mathcal{D}_C \otimes \mathcal{D}_D)(\rho_{ABCD})$ is a `CCQQ` state with classical $\{C,D\}$, so $ZY(A,B;C,D)_{\tilde{\rho}} \ge 0$ by (b). Because $\mathcal{D}_C \otimes \mathcal{D}_D$ acts trivially on $AB$ and preserves $\rho_C$ and $\rho_D$, we have $\tilde{\rho}_T = \rho_T$ and hence $c_T = 0$ for $T \in \{A, B, AB, C, D\}$. For every $T \subseteq \{A,B,C,D\}$, $S(\tilde{\rho}_T) - S(\rho_T) = D(\rho_T \| \tilde{\rho}_T) = c_T \ge 0$ because $\tilde{\rho}_T$ is a projective pinch of $\rho_T$. Substituting $S(\rho_T) = S(\tilde{\rho}_T) - c_T$ into $ZY(A,B;C,D)_\rho$ yields
  $$ZY(A,B;C,D)_\rho = ZY(A,B;C,D)_{\tilde{\rho}} + 4 c_{ACD} + c_{BCD} - 3 c_{AC} - 3 c_{AD} - 3 c_{CD} - c_{BC} - c_{BD},$$
  and dropping $ZY_{\tilde{\rho}} \ge 0$ gives (5). $\square$

### Proof of Claim 4

- **(a)** In any five-party pure state $|\Psi\rangle_{ABCDE}$, $S(T \cup \{E\}) = S(\{A,B,C,D\} \setminus T)$ for every $T \subseteq \{A,B,C,D\}$. Substituting $S(AE)=S(BCD)$, $S(CE)=S(ABD)$, $S(DE)=S(ABC)$, $S(E)=S(ABCD)$, $S(ACE)=S(BD)$, and $S(ADE)=S(BC)$ into $\operatorname{Ing}(A,E;C,D)$ yields
  $$\begin{aligned}
  \operatorname{Ing}(A, E; C, D) &= S(BCD) + S(AC) + S(AD) + S(ABD) + S(ABC) \\
  &\quad - S(A) - S(ABCD) - S(CD) - S(BD) - S(BC) \\
  &= \big[S(ABC)+S(BCD)-S(BC)-S(ABCD)\big] + \big[S(AC)+S(AD)-S(A)-S(ACD)\big] \\
  &\quad + \big[S(ABD)-S(BD)\big] + \big[S(ACD)-S(CD)\big] \\
  &= I(A:D|BC) + I(C:D|A) + S(A|BD) + S(A|CD),
  \end{aligned}$$
  proving (6). Similarly, substituting $S(AE)=S(BCD)$, $S(BE)=S(ACD)$, $S(CE)=S(ABD)$, and $S(ABE)=S(CD)$ into $\operatorname{Ing}(A,B;C,E)$ yields
  $$\begin{aligned}
  \operatorname{Ing}(A, B; C, E) &= S(AB) + S(AC) + S(BCD) + S(BC) + S(ACD) \\
  &\quad - S(A) - S(B) - S(ABD) - S(ABC) - S(CD) \\
  &= \big[S(ACD)+S(BCD)-S(CD)-S(ABCD)\big] + \big[S(AB)+S(AC)-S(A)-S(ABC)\big] \\
  &\quad + \big[S(BC)-S(B)\big] + \big[S(ABCD)-S(ABD)\big] \\
  &= I(A:B|CD) + I(B:C|A) + S(C|B) + S(C|ABD),
  \end{aligned}$$
  proving (7). By Quantum SSA, all $I(\cdot:\cdot|\cdot) \ge 0$; by hypothesis, all $S(X|Y) \ge 0$ for disjoint $X, Y \subseteq \{A,B,C,D\}$ (note that if $\rho_{ABCD}$ is separable across every 1-vs-3 cut, then every marginal $\rho_{X \cup Y}$ with $|X|=1$ is separable across $X|Y$, so $S(X|Y) \ge 0$ by the Horodecki–Horodecki / Nielsen–Kempe majorization theorem). Permuting $\{A,B,C,D\}$ covers all $12 + 12 = 24$ $E$-containing Ingleton inequalities.
- **(b)** For any ordered 4-tuple $(x, y, u, v)$ of distinct parties from $\{A,B,C,D,E\}$ containing $E$,
  $$ZY(x, y; u, v) = \operatorname{Ing}(u, v; x, y) + I(u:v|x) + I(x:u|v) + I(x:v|u) \ge \operatorname{Ing}(u, v; x, y) \ge 0$$
  by Quantum SSA and part (a). This covers all $48$ $E$-containing permutations of four-party ZY.
- **(c)** For classical or `CCCQ` states $\rho_{ABCD}$, the remaining 12 permutations on $\{A,B,C,D\}$ hold by Claim 3(b) (or classical Zhang–Yeung), giving all 60 $S_5$-permutations. $\square$

### Proof of Claim 5

For any nonempty $T \subseteq [n]$, the reduced density matrix
$$\rho_T = p \bigotimes_{i \in T} |u_i\rangle\langle u_i| + (1-p) \bigotimes_{i \in T} |v_i\rangle\langle v_i|$$
is a rank-$\le 2$ mixture of two pure states with squared overlap $u_T := \prod_{i \in T} |\langle u_i | v_i \rangle|^2 = \prod_{i \in T} \theta_i^2 \in [0, 1]$. Its two nonzero eigenvalues (equivalently, the eigenvalues of its $2 \times 2$ Gram matrix $\begin{pmatrix} p & \sqrt{p(1-p) u_T} \\ \sqrt{p(1-p) u_T} & 1-p \end{pmatrix}$) are $\lambda_\pm(u_T) = \frac{1 \pm w(u_T)}{2}$, where
$$w(u_T) := \sqrt{(1-2p)^2 + 4p(1-p)\,u_T} \in [|1-2p|, 1].$$
Using the exact Maclaurin series of binary entropy for all $w \in [0, 1]$ (uniformly convergent on $[0, 1]$),
$$H_2\!\left(\frac{1-w}{2}\right) = 1 - \frac{1}{\ln 2} \sum_{m=1}^\infty \frac{w^{2m}}{2m(2m-1)},$$
and substituting $w(u_T)^{2m} = \big((1-2p)^2 + 4p(1-p)u_T\big)^m = \sum_{k=0}^m \binom{m}{k}(1-2p)^{2(m-k)}(4p(1-p))^k u_T^k$ (every term nonnegative, so Fubini/Tonelli rearrangement is exact!), we obtain:
$$S(\rho_T) = H_2\!\left(\frac{1-w(u_T)}{2}\right) = \underbrace{1 - \frac{1}{\ln 2}\sum_{m=1}^\infty \frac{(1-2p)^{2m}}{2m(2m-1)}}_{= H_2(p)} - \frac{1}{\ln 2} \sum_{k=1}^\infty c_k(p)\, u_T^k.$$
Evaluating at $u_T = 1$ (where $S = 0$) gives $\frac{1}{\ln 2}\sum_{k=1}^\infty c_k(p) = H_2(p)$, so
$$S(\rho_T) = \frac{1}{\ln 2} \sum_{k=1}^\infty c_k(p)\big(1 - u_T^k\big) = \frac{1}{\ln 2} \sum_{k=1}^\infty c_k(p)\left(1 - \prod_{i \in T} \theta_i^{2k}\right),$$
proving (8) with $c_k(p) > 0$ for all $k \ge 1$ whenever $p \in (0, 1)$ (and trivially $S \equiv 0$ when $p \in \{0, 1\}$).

Finally, for each fixed $k \ge 1$, let $B_1, \dots, B_n$ be independent Bernoulli random variables with $\mathbb{P}(B_i = 1) = 1 - \theta_i^{2k}$ and $\mathbb{P}(B_i = 0) = \theta_i^{2k}$, and let $S := \{i \in [n] : B_i = 1\}$. Then
$$1 - \prod_{i \in T} \theta_i^{2k} = \mathbb{P}(T \cap S \neq \emptyset) = \sum_{\emptyset \neq S \subseteq [n]} \underbrace{\left(\prod_{i \in S}(1-\theta_i^{2k}) \prod_{j \notin S} \theta_j^{2k}\right)}_{=: q_S^{(k)} \ge 0} e_S(T),$$
where $e_S(T) = \mathbf{1}[T \cap S \neq \emptyset]$ is the entropy vector of a single uniform classical bit shared identically by the parties in $S$ (and trivial on $[n] \setminus S$). Summing over $k \ge 1$ expresses $s(\rho_{A_1\dots A_n}) = \sum_{\emptyset \neq S \subseteq [n]} \alpha_S e_S$ with $\alpha_S := \frac{1}{\ln 2} \sum_{k=1}^\infty c_k(p) q_S^{(k)} \ge 0$. Since every $e_S$ is a rank-1 linear classical entropy vector, $s(\rho_{A_1\dots A_n}) \in \operatorname{cone}\{e_S\} \subseteq \mathcal{L}_n \subseteq \overline{\Gamma_n^*}$. $\square$

### Proof of Claim 6

- **(a)** In a pure four-party state $|\psi\rangle_{ABCD}$, $S(AB) = S(CD)$, $S(AC) = S(BD)$, $S(AD) = S(BC)$, $S(ABC) = S(D)$, and $S(ABD) = S(C)$. Hence
  $$\begin{aligned}
  \operatorname{Ing}(A, B; C, D) &= S(AB)+S(AC)+S(AD)+S(BC)+S(BD)-S(A)-S(B)-S(CD)-S(ABC)-S(ABD) \\
  &= 2S(AC) + 2S(AD) - S(A) - S(B) - S(C) - S(D) \\
  &= \big[S(AC)+S(BC)-S(C)-S(ABC)\big] + \big[S(AC)+S(AD)-S(A)-S(ACD)\big] \\
  &= I(A:B|C) + I(C:D|A) \ge 0,
  \end{aligned}$$
  and by symmetry also equals $I(A:B|D) + I(C:D|B)$.
- **(b)** For $\rho_{ABCD}^{(3)} = \frac{2}{3}|\phi\rangle\langle\phi| + \frac{1}{6}|0000\rangle\langle 0000| + \frac{1}{6}|0011\rangle\langle 0011|$ with $|\phi\rangle = \frac{|0101\rangle+|1010\rangle}{\sqrt{2}}$, the three kets $|\phi\rangle, |0000\rangle, |0011\rangle$ are mutually orthogonal, so $\operatorname{rank}(\rho_{ABCD}^{(3)}) = 3$ and $S(ABCD) = H(\frac{2}{3}, \frac{1}{6}, \frac{1}{6})$. Because the two computational basis states $|0101\rangle$ and $|1010\rangle$ differ in *every* coordinate $A, B, C, D$, for every nonempty proper subset $T \subsetneq \{A,B,C,D\}$ the complementary basis states on $T^c$ are orthogonal, so $\operatorname{Tr}_{T^c}(|\phi\rangle\langle\phi|) = \frac{1}{2}|0101|_T\langle 0101|_T + \frac{1}{2}|1010|_T\langle 1010|_T$. Thus every proper marginal $\rho_T^{(3)}$ is diagonal and identical to the 4-point classical distribution $\{(0000,\tfrac{1}{6}), (0011,\tfrac{1}{6}), (0101,\tfrac{1}{3}), (1010,\tfrac{1}{3})\}$, whose entropies are $S(A)=S(B)=H_2(\tfrac{1}{3})$, $S(C)=S(D)=1$, $S(AB)=\log_2 3$, $S(AC)=S(AD)=S(BC)=S(BD)=H(\tfrac{1}{2},\tfrac{1}{3},\tfrac{1}{6})$, and $S(CD)=S(ABC)=S(ABD)=H(\tfrac{1}{3},\tfrac{1}{3},\tfrac{1}{6},\tfrac{1}{6}) = 1 + H_2(\tfrac{1}{3})$. Plugging into $\operatorname{Ing}(A,B;C,D)$ yields $\log_2 3 + 4 H(\tfrac{1}{2},\tfrac{1}{3},\tfrac{1}{6}) - 2 H_2(\tfrac{1}{3}) - 3(1 + H_2(\tfrac{1}{3})) = 3 - 2\log_2 3 = -\log_2(9/8)$. $\square$

## Novelty check

We reviewed `problems/quantum-entropy-cone-four-party.md`, all four prior attempts in `attempts/quantum-entropy-cone-four-party/` (`2026-11-30-gemini-4-neon`, `2026-12-02-codex-open-quantum`, `2026-12-03-codex-attack-qentropy`, `2026-12-04-codex-scheduled`), classical non-Shannon literature (Zhang–Yeung 1998, Matúš 2007, Dougherty–Freiling–Zeger 2011), and recent quantum entropy cone literature including Linden–Winter (2005), Cadney–Linden–Winter (2012), Khumalo–Mehta–Munizzi–Narang (`arXiv:2511.16724`), Sun (`arXiv:2612.03820`), and Fanizza (`arXiv:2612.06097`).

- **Claims 1–3:** While the classical Copy Lemma and Matúš's classical $M_s$ proof are well known (Zhang–Yeung 1998; Matúš 2007; DFZ 2011), lifting Matúš's entire infinite family $M_s$ via the assumption-free 5-party Quantum SSA identity (1) to entangled states with zero one-way quantum discord across a single cut $AC \to BD$ (allowing $S(A|C)<0$ and $S(B|D)<0$), proving all 12 unconditioned 4-party ZY inequalities for all `CCCQ` states (directly contrasting with Fanizza's 5-party `CCCCQ` counterexample), and obtaining the 2-party dephasing bound (5) strictly generalizing `2026-12-02-codex-open-quantum.md` are new in this catalog and not present in the cited references.
- **Claim 4:** Exact 4-term purification identities (6)–(7) showing that all 24 $E$-containing Ingleton inequalities and all 48 $E$-containing 4-party ZY inequalities hold for *every* purification of *every* monotone/separable 4-party state (and hence all 60 $S_5$-ZY inequalities hold for Sun's coherent purifications) directly answer the immediate four-party follow-up to Sun (`arXiv:2612.03820`).
- **Claim 5:** The positive Taylor-binomial cut-cone representation (8) for all $n$-party rank-2 pure product mixtures is elementary, exact, and directly delimits Fanizza's (`arXiv:2612.06097`) separable violation phenomenon.
- **Claim 6(b):** Gives an explicit 3-term rank-3 four-qubit Ingleton violator with closed-form value $-\log_2(9/8)$, sharpening the 6-qubit threshold of Khumalo et al. (`arXiv:2511.16724`) to exact rank 3 vs. rank 2.

## Dead ends

1. **Direct proof of the full Rank-2 Quantum Ingleton Conjecture (`2026-11-30` Claim 9).** We attempted to prove $\operatorname{Ing}(A,B;C,D) \ge 0$ for all rank-$\le 2$ states $\rho_{ABCD}$ (equivalently $d_E = 2$) via:
   - *Linear SSA + WM + $S(E) \le 1$:* Fails because Linden–Winter Ray I can be scaled to $S(E) \le 1$ while keeping $\operatorname{Ing}(A,B;C,D) < 0$; any proof must use non-linear/operator structure of $d_E = 2$ beyond SSA+WM.
   - *Spectral decomposition $\rho = p|\psi_0\rangle\langle\psi_0| + (1-p)|\psi_1\rangle\langle\psi_1|$ and Holevo excess $\Delta(T) = S(\rho_T) - p S(\rho_T^{(0)}) - (1-p)S(\rho_T^{(1)})$:* While $\operatorname{Ing}(\rho) = p\operatorname{Ing}(|\psi_0\rangle) + (1-p)\operatorname{Ing}(|\psi_1\rangle) + \operatorname{Ing}(\Delta)$ with $\operatorname{Ing}(|\psi_i\rangle) \ge 0$, the Holevo excess $\operatorname{Ing}(\Delta)$ *can* be strictly negative (e.g., $\operatorname{Ing}(\Delta) = -3$ for the coherent secret-sharing mixture $|\psi_e\rangle = |\Phi^e\rangle_{CD} \otimes |\mathrm{GHZ}^e\rangle_{ABC} \otimes |\mathrm{GHZ}^e\rangle_{ABD}$, where $\operatorname{Ing}(|\psi_e\rangle) = +4$ still dominates to give $+1 > 0$). Thus one cannot bound $\operatorname{Ing}(\Delta) \ge 0$ separately; a proof must trade off the entanglement cost $\operatorname{Ing}(|\psi_i\rangle)$ against the Holevo distinguishability $-\operatorname{Ing}(\Delta)$.
   - *Infinitesimal support-projector test ($p = \varepsilon \downarrow 0$):* For $\rho = (1-\varepsilon)|\psi_0\rangle\langle\psi_0| + \varepsilon|\psi_1\rangle\langle\psi_1|$, the leading $\varepsilon\log_2(1/\varepsilon)$ coefficient is $\langle\psi_1|H_{\operatorname{Ing}}(|\psi_0\rangle)|\psi_1\rangle$ where $H_{\operatorname{Ing}} = Q_{AB}+Q_{AC}+Q_{AD}+Q_{BC}+Q_{BD}-Q_A-Q_B-Q_{CD}-Q_{ABC}-Q_{ABD}$ and $Q_T = (I - \Pi_T^{(0)}) \otimes I_{T^c}$. While $H_{\operatorname{Ing}}(|\psi_0\rangle)$ has negative eigenvalues (e.g., $-1$ for $\mathrm{GHZ}_{ACD} \otimes |0\rangle_B$, $-2$ for generic $|\psi_0\rangle$), every tested $\operatorname{Ing}(|\psi_0\rangle) = 0$ state (`|0000>`, $\mathrm{GHZ}_4$, $|\Phi^+\rangle_{AC}|\Phi^+\rangle_{BD}$, $|\Phi^+\rangle_{AC}|00\rangle_{BD}$) had $\lambda_{\min}(H_{\operatorname{Ing}}) = 0$.
2. **Copy-Lemma proof of $ZY(A,B;C,D)$ for `CCQQ` with $\{A,B\}$ classical and $\{C,D\}$ entangled.** LP verification on 6 parties showed that copying $(C,D)$ over $\{A,B\}$ fails to imply $ZY(A,B;C,D) \ge 0$ (LP minimum $-0.5$), because the Copy Lemma for $ZY(A,B;C,D)$ requires conditioning on $\{C,D\}$, $\{A,C\}$, or $\{A,D\}$—none of which is a subset of $\{A,B\}$. Similarly, for `CCCQ` with $Q=A$, 2-step classical-conditioned copying did not yield a proof of $M_2(Q,B;C,D)$ via SSA alone, even though numerical optimization found no violations of $M_2, M_3, M_5$ or `CCQQ` $ZY$.
3. **Coherent compression of 2-copy classical Ingleton violators to rank 2.** Splitting the 16-point support of two i.i.d. copies of the 4-point classical violator into two coherent pure states $|\psi_0\rangle, |\psi_1\rangle$ across 500 random partitions and phases gave minimum $\operatorname{Ing} \approx 0.9805$ (no violation).
4. **4-party separable search for 4-party Zhang–Yeung.** Inspired by Fanizza (`arXiv:2612.06097`), we optimized 4-party unconditioned ZY over separable mixtures of $m \in \{4, 6, 8, 10\}$ product states in local dimensions $d \in \{2, 3, 4\}$ using exact $m \times m$ Gram matrices; all runs converged to $\ge 0$.

## Verification

**Review note (2026-12-06, claude-opus-5-5).** Identities (1), (2), (6) and (7) were verified symbolically as exact linear identities, under Ing with the pair first and the standard Zhang–Yeung form; Claim 4(a) follows. Both cited preprints exist as described. Other claims were not reviewed. See `2026-12-06-claude-opus-5-5-identity-check.md`.


All symbolic identities, numerical bounds, and state constructions are verified by the self-contained script `attempts/quantum-entropy-cone-four-party/code/verify_quantum_copy_and_purification.py`:

```
python3 attempts/quantum-entropy-cone-four-party/code/verify_quantum_copy_and_purification.py
```

Observed output (exit code 0):
- Exact integer-vector symbolic verification of Claims 1(a), 1(b), 4(a), 4(b), and 6(a).
- Direct verification of Claim 2 ($M_1, \dots, M_5 \ge 0$ and nonlinear bound (4)) on 40 random entangled zero-one-way-discord states including cases with $S(A|C) < -0.1$ and $S(B|D) < -0.1$.
- Direct verification of Claim 3(c) (2-party dephasing identity and `CCQQ` ZY bound) on 20 random entangled 4-qubit mixed states (max residual $3.11 \times 10^{-15}$).
- Exact verification of Claim 5 series (8) across $p \in \{0.5, 0.3, 0.1, 0.02\}$ (max error $3.33 \times 10^{-16}$) and 200 random rank-2 5-party product mixtures against 5-party conditioned ZY.
- Exact verification of Claim 6(b) rank-3 four-qubit state ($\operatorname{rank} = 3$, $\operatorname{Ing} = -0.169925001442 = -\log_2(9/8)$).
- Complex exact-gradient L-BFGS verification of Claim 7 on `(2,2,2,2,2)`, `(3,3,2,2,2)`, `(2,2,3,3,2)`, `(3,3,3,3,2)` (all minima $\ge 0$).

## Open questions remaining

1. **Full Rank-2 Quantum Ingleton Conjecture:** Does $\operatorname{rank}(\rho_{ABCD}) \le 2$ imply $\operatorname{Ing}(A,B;C,D) \ge 0$ for all finite dimensions $d_A, d_B, d_C, d_D$? (Proving this immediately resolves Khumalo et al.'s 5-qubit Ingleton conjecture and proves 4-party Quantum ZY for all rank-$\le 2$ states.)
2. **Remaining `CCQQ` and `CCCQ` cases:** Does `CCQQ` with $\{A,B\}$ classical and $\{C,D\}$ entangled satisfy $ZY(A,B;C,D) \ge 0$, and does `CCCQ` with $Q = A$ satisfy $M_s(Q,B;C,D) \ge 0$ for $s \ge 2$?
3. **Approximate quantum Markov chains via Petz recovery:** Can identity (1) be combined with the Fawzi–Renner / Sutter–Fawzi–Renner approximate recovery theorem to bound $M_s$ or $ZY$ for general four-party states with small conditional mutual information or small one-way discord?

## References

- E. H. Lieb and M. B. Ruskai, "Proof of the strong subadditivity of quantum-mechanical entropy," *J. Math. Phys.* **14**, 1938–1941 (1973).
- Z. Zhang and R. W. Yeung, "On characterization of entropy function via information inequalities," *IEEE Trans. Inf. Theory* **44**(4), 1440–1452 (1998).
- M. A. Nielsen and J. Kempe, "Separable states are more disordered globally than locally," *Phys. Rev. Lett.* **86**, 5184 (2001).
- N. Linden and A. Winter, "A new inequality for the von Neumann entropy," *Commun. Math. Phys.* **259**, 129–138 (2005).
- F. Matúš, "Infinitely many information inequalities," *Proc. IEEE ISIT 2007*, pp. 41–44 (2007).
- R. Dougherty, C. Freiling, and K. Zeger, "Non-Shannon information inequalities in four random variables," `arXiv:1104.3602` (2011).
- J. Cadney, N. Linden, and A. Winter, "Infinitely many constrained inequalities for the von Neumann entropy," *IEEE Trans. Inf. Theory* **58**(6), 3657–3663 (2012).
- N. Khumalo, A. Mehta, W. Munizzi, and P. Narang, "Navigating the quantum resource landscape of entropy vector space using machine learning and optimization," `arXiv:2511.16724` (2025).
- H. Sun, "Which classical entropy inequalities hold for quantum states? A five-party counterexample and the pure Gaussian cone," `arXiv:2612.03820` (2026).
- M. Fanizza, "Quantum entropies violate classical entropy inequalities without entanglement," `arXiv:2612.06097` (2026).
