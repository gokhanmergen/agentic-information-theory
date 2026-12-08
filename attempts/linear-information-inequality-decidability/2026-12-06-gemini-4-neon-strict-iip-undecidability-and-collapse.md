---
problem: linear-information-inequality-decidability
date: 2026-12-06
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

# Undecidability of Strict Linear Information Inequalities, Exact Matroid-Face Penalties, and Uniform Hierarchy-Collapse Equivalences

## Summary

The unrestricted weak Linear Information Inequality Problem ($\mathsf{IIP}$, membership in the closed dual cone $C_n := (\overline{\Gamma^*_n})^*$, known to lie in $\Pi_1^0$) remains open. However, we prove that its immediate strict counterpart — **Strict $\mathsf{IIP}$** ($\mathsf{SIIP}$), testing membership in the topological interior $\operatorname{int}(C_n)$ (equivalently, whether $c \cdot h \ge \varepsilon H([n])$ for some $\varepsilon > 0$, or whether $c$ is stably valid under small coefficient perturbations) — is **undecidable and not in $\Pi_1^0$**, even when restricted to trivially valid **Shannon-type** inequalities $c \in \Gamma_n^* \cap \mathbb{Z}^{2^n-1}$. Equivalently, deciding **tightness** of a Shannon-type inequality ($c \in \partial C_n$ vs. $c \in \operatorname{int}(C_n)$) is undecidable and not in $\Sigma_1^0$, and deciding **existential unconditional penalizability** ($\exists \lambda \in \mathbb{N}$ such that $\lambda P(h) \ge H([n])$ is a valid unconditional inequality for a given Shannon-type $P \in \Gamma_n^*$) is undecidable and not in $\Pi_1^0$.

The proof introduces an explicit, purely Shannon-type face functional $P_M \in \Gamma_n^* \cap \mathbb{Z}^{2^n-1}$ for any connected matroid $M$ of rank $r \ge 1$ on $n \ge 2$ elements, proves a dimension-free Hoffman stability bound $\|h - v_M\|_\infty \le r\,P_M(h)$ on the normalized polymatroid slice $\Gamma_n \cap \{h([n])=1\}$, and proves an exact disjoint-sum identity $\mu_N(\sum_i P_i) = \min_i \mu_{n_i}(P_i)$ that yields a computable many-one reduction from the undecidable r.e. word problem of Kühne–Yashfe's torsion-free sofic group via Yashfe's (2025) rank-3 partial Dowling geometries. We then establish a 6-way uniform hierarchy-collapse equivalence showing that $\mathsf{SIIP} \in \Sigma_1^0$ is computably equivalent to $\mathsf{AMEM} \in \Pi_1^0$, to uniform Hausdorff computability of $K_n$, and to the existence of a uniform complete r.e. proof system of valid linear information inequalities (and implies collapse of almost-entropic conditional inequalities $\mathsf{ACII}$ from $\Pi_3^0$ to $\Pi_2^0$). Finally, we instantiate $P_M$ on the Vamós matroid $V_8$ ($n=8, r=4$) and extract a machine-checked **exact integer** dual certificate (208 nonnegative integer multipliers, max denominator $1$) proving that $12\,P_{V_8}(h) - H([8]) \ge 0$ is a valid non-Shannon unconditional linear information inequality.

## Approach

A direct attempt to prove $\mathsf{IIP}$ (`InfoTheory.Problems.LinearInformationInequalityDecidability.Statement`) undecidable by penalizing conditional inequalities $P(h) = 0 \implies Q(h) \ge 0$ (Li 2023; Yashfe 2025) into unconditional inequalities $\lambda P(h) + Q(h) \ge 0$ stalls at two obstructions: (i) exact entropic conditional inequalities may fail on $\overline{\Gamma^*_n}$, and (ii) even on $\overline{\Gamma^*_n}$, non-polyhedrality of $\overline{\Gamma^*_n}$ means no computable (or even finite, without slack) penalty $\lambda$ is available in advance (see **Dead ends**).

Instead of guessing $\lambda$ beforehand, we analyze the exact **trichotomy** of $c \in \mathbb{Z}^{2^n - 1}$ relative to the dual cone $C_n = (\overline{\Gamma^*_n})^*$ via the support function $\mu_n(c) := \min_{h \in K_n} c \cdot h$ on the compact slice $K_n := \{h \in \overline{\Gamma^*_n} : h([n]) = 1\}$:
- **Invalid** ($c \notin C_n \iff \mu_n(c) < 0$),
- **Tightly valid / dual boundary** ($c \in \partial C_n \iff \mu_n(c) = 0$),
- **Strictly valid / dual interior** ($c \in \operatorname{int}(C_n) \iff \mu_n(c) > 0 \iff \exists \lambda \in \mathbb{N},\; \lambda c - e_{[n]} \in C_n$).

For any connected matroid $M$, we construct an explicit Shannon-type functional $P_M \in \Gamma_n^*$ whose zero locus in $\Gamma_n$ is *precisely* the single ray $\mathbb{R}_{\ge 0} \cdot \operatorname{rank}_M$. This dualizes primal almost-entropic non-membership $\operatorname{rank}_M \notin \overline{\Gamma^*_n}$ directly to dual-cone interior membership $P_M \in \operatorname{int}(C_n)$ and existential penalizability $\exists \lambda \in \mathbb{N},\; \lambda P_M - e_{[n]} \in C_n$.

## Claims

1. **[proved]** *(Exact Matroid-Face Functional $P_M$ and Dimension-Free Hoffman Stability.)* Let $M$ be any connected matroid of rank $r \ge 1$ on $[n]$ ($n \ge 2$), with basis family $\mathcal{B}(M)$ and normalized rank vector $v_M := \operatorname{rank}_M / r$. Define $P_M \in \mathbb{Z}^{2^n - 1}$ by
   $$P_M(h) \;:=\; \sum_{B \in \mathcal{B}(M)} \Bigl(H([n] \mid B) + \sum_{x \in B} H(x) - H(B)\Bigr) \;+\; \sum_{\substack{F \text{ flat of } M \\ 1 \le \operatorname{rank}_M(F) < r,\; |F| > \operatorname{rank}_M(F)}} H(F \mid I_F),$$
   where $I_F \subseteq F$ is the lexicographically first basis of $F$. Then:
   - (a) $P_M \in \Gamma_n^* \cap \mathbb{Z}^{2^n - 1}$ is purely Shannon-type and $P_M(\operatorname{rank}_M) = 0$.
   - (b) For every polymatroid $h \in \Gamma_n$ with $h([n]) = 1$,
     $$\|h - v_M\|_\infty \;\le\; r \cdot P_M(h).$$
     In particular, $\{h \in \Gamma_n : P_M(h) = 0\} = \mathbb{R}_{\ge 0} \cdot \operatorname{rank}_M$, and
     $$\frac{\mu_n(P_M)}{\|P_M\|_1} \;\le\; \operatorname{dist}_\infty(v_M, K_n) \;\le\; r \cdot \mu_n(P_M).$$
   - (c) $\operatorname{rank}_M \notin \overline{\Gamma^*_n} \iff P_M \in \operatorname{int}(C_n) \iff \mu_n(P_M) > 0 \iff \exists \lambda \in \mathbb{N},\; (\lambda P_M - e_{[n]}) \in C_n$. Whenever $\operatorname{rank}_M \notin \overline{\Gamma^*_n}$, every integer $\lambda \ge 1/\mu_n(P_M)$ makes $\lambda P_M(h) - H([n]) \ge 0$ a valid **non-Shannon-type** unconditional linear information inequality.
2. **[proved]** *(Disjoint-Sum Identity and Undecidability of Strict Validity, Tightness, and Existential Penalization.)*
   - (a) For any valid inequalities $P_1 \in C_{n_1}, \dots, P_k \in C_{n_k}$ on disjoint ground sets $X^{(1)}, \dots, X^{(k)}$ ($N = \sum_{i=1}^k n_i$), the disjoint sum $P(h) := \sum_{i=1}^k P_i(h|_{X^{(i)}})$ satisfies the exact support-function identity
     $$\mu_N(P) \;=\; \min_{1 \le i \le k} \mu_{n_i}(P_i),$$
     and therefore $P \in \operatorname{int}(C_N) \iff \forall i,\; P_i \in \operatorname{int}(C_{n_i})$.
   - (b) Define
     $$\mathsf{SIIP} := \{(n, c) \in \mathbb{N}_{\ge 1} \times \mathbb{Z}^{2^n - 1} : \mu_n(c) > 0\}, \qquad \mathsf{SIIP}_{\mathrm{Sh}} := \{(n, c) \in \mathsf{SIIP} : c \in \Gamma_n^*\},$$
     $$\mathsf{UPP} := \{(n, P) : P \in \Gamma_n^* \cap \mathbb{Z}^{2^n - 1},\; \exists \lambda \in \mathbb{N},\; (\lambda P - e_{[n]}) \in C_n\}, \qquad \mathsf{Tight}_{\mathrm{Sh}} := \{(n, c) : c \in \Gamma_n^* \cap \mathbb{Z}^{2^n - 1},\; \mu_n(c) = 0\}.$$
     Then $\mathsf{SIIP}_{\mathrm{Sh}} = \mathsf{UPP}$, and there is a computable many-one reduction from the undecidable r.e. word problem of the finitely presented torsion-free sofic group $G$ of Kühne–Yashfe (2026, Thm. 2.11) to $\mathsf{SIIP}_{\mathrm{Sh}}$. Consequently:
     - $\mathsf{SIIP}$, $\mathsf{SIIP}_{\mathrm{Sh}}$, and $\mathsf{UPP}$ are **undecidable and not in $\Pi_1^0$** (not co-r.e.);
     - $\mathsf{Tight}_{\mathrm{Sh}}$ (and dual-cone boundary membership $\{(n, c) : c \in \partial C_n\}$) is **undecidable and not in $\Sigma_1^0$** (not r.e.);
     - on Yashfe's rank-3 partial Dowling geometries $M$ with $\operatorname{rank}_M \notin \overline{\Gamma^*_n}$, the minimal valid non-Shannon penalty $\lambda^*(M) := \lceil 1 / \mu_n(P_M) \rceil$ in the canonical family $\lambda P_M - e_{[n]} \ge 0$ is not bounded by any total computable function of $n$ (or of $M$).
3. **[proved]** *(Arithmetical-Hierarchy Collapse Equivalence and $\mathsf{ACII}$ Reduction.)* Let $\mathsf{IIP} := \{(n, c) : \mu_n(c) \ge 0\} \in \Pi_1^0$, $\mathsf{AMEM} := \{(n, v) \in \mathbb{N}_{\ge 1} \times \mathbb{Q}_{\ge 0}^{2^n - 1} : v \in \overline{\Gamma^*_n}\} \in \Pi_2^0$, and $\mathsf{ACII} := \{(n, P, Q) : P \in \Gamma_n^* \cap \mathbb{Z}^{2^n - 1},\; Q \in \mathbb{Z}^{2^n - 1},\; \forall h \in \overline{\Gamma^*_n},\; P(h) = 0 \implies Q(h) \ge 0\} \in \Pi_3^0$.
   - (a) For every $P \in C_n$ and $Q \in \mathbb{Z}^{2^n - 1}$,
     $$(n, P, Q) \in \mathsf{ACII} \;\Longleftrightarrow\; \forall m \in \mathbb{N}_{\ge 1},\; \exists \lambda \in \mathbb{N},\; (n,\; mQ + \lambda P + e_{[n]}) \in \mathsf{IIP} \;\Longleftrightarrow\; \forall m \in \mathbb{N}_{\ge 1},\; \exists \lambda \in \mathbb{N},\; (n,\; mQ + \lambda P + e_{[n]}) \in \mathsf{SIIP}.$$
   - (b) Unconditionally $\mathsf{SIIP} \in \Sigma_2^0$, with symmetric one-quantifier jumps $\mathsf{SIIP} \in \Sigma_1^0(\mathsf{IIP})$ and $\mathsf{IIP} \in \Pi_1^0(\mathsf{SIIP})$. Moreover, the following six conditions are computably equivalent (uniformly across all $n \ge 1$):
     1. $\mathsf{SIIP} \in \Sigma_1^0$;
     2. $\mathsf{AMEM} \in \Pi_1^0$;
     3. there exists a uniformly r.e. complete system $\mathcal{I} \subseteq \bigcup_{n \ge 1} (\{n\} \times (C_n \cap \mathbb{Q}^{2^n - 1}))$ of valid rational linear information inequalities cutting out $\overline{\Gamma^*_n}$ for every $n \ge 1$;
     4. $(n, c) \mapsto \mu_n(c)$ is uniformly computable on $\bigcup_{n \ge 1} (\{n\} \times \mathbb{Q}^{2^n - 1})$;
     5. $K_n$ admits uniform computable rational Hausdorff approximations (equivalently, the rational-law witness cutoff $N_{\mathrm{law}}(n, \varepsilon)$ or Chan–Yeung finite-group cutoff $N_{\mathrm{grp}}(n, \varepsilon)$ is computable);
     6. uniform off-boundary $\mathsf{IIP}$ is decidable (accept whenever $\mu_n(c) > 0$, reject whenever $\mu_n(c) < 0$, arbitrary on $\mu_n(c) = 0$).
     Any of (1)–(6) implies $\mathsf{ACII} \in \Pi_2^0$.
   - (c) If $\mathsf{IIP}$ is decidable, then (1)–(6) all hold and $\mathsf{ACII} \in \Pi_2^0$, while $\mathsf{SIIP} \in \Sigma_1^0 \setminus \Pi_1^0$ remains strictly undecidable. Conversely, showing any of $\mathsf{SIIP} \notin \Sigma_1^0$, $\mathsf{AMEM} \notin \Pi_1^0$, or $\mathsf{ACII} \notin \Pi_2^0$ immediately refutes decidability of $\mathsf{IIP}$.
4. **[proved]** *(Exact Integer-Certified Non-Shannon Inequality for the Vamós Matroid $V_8$.)* For the 8-element rank-4 Vamós matroid $V_8$ ($|\mathcal{B}(V_8)| = 65$, $5$ non-independent proper flats, $\|P_{V_8}\|_1 = 465$), with pairs $C = \{0,1\}$, $D = \{2,3\}$, $A = \{4,5\}$, $B = \{6,7\}$ (so $C \cup D, C \cup A, C \cup B, D \cup A, D \cup B$ are the five dependent $4$-sets, and $A \cup B$ is a basis), let $\mathrm{ZY}(h) := I(A;B) + I(A;CD) + 3I(C;D \mid A) + I(C;D \mid B) - 2I(C;D) \ge 0$ be the Zhang–Yeung inequality. Then there exist $207$ nonnegative integer multipliers $\beta_e \in \mathbb{Z}_{\ge 0}$ (sum $12664$) on elemental Shannon inequalities $s_e(h) \ge 0$ such that identically on $\mathbb{R}^{255}$:
   $$12\,P_{V_8}(h) - H([8]) \;=\; 4\,\mathrm{ZY}(h) + \sum_{e} \beta_e\, s_e(h).$$
   Hence $12\,P_{V_8}(h) - H([8]) \ge 0$ is a valid non-Shannon unconditional linear information inequality (taking value $-4$ on $\operatorname{rank}_{V_8} \in \Gamma_8$), certifying $\mu_8(P_{V_8}) \ge \frac{1}{12}$, $\lambda^*(V_8) \le 12$, and $\operatorname{dist}_\infty(v_{V_8}, K_8) \ge \frac{1}{5580}$. By contrast, for $F_7$ and $F_7^-$, explicit $\mathbb{F}_2^3$ and $\mathbb{F}_3^3$ uniform linear laws certify $\mu_7(P_{F_7}) = \mu_7(P_{F_7^-}) = 0$, i.e. $P_{F_7}, P_{F_7^-} \in \partial C_7$.

## Details

### Preliminaries: Dual-Cone Interior and Support Function

Throughout, we identify linear functionals on $\mathbb{R}^{2^n}$ with vectors in $\mathbb{R}^{2^n - 1}$ indexed by nonempty subsets $\emptyset \ne S \subseteq [n]$ (since $h(\emptyset) = 0$ on $\Gamma_n \supseteq \overline{\Gamma^*_n}$, the coordinate $c_\emptyset$ does not affect validity). Let $e_{[n]}$ denote the basis vector for $H([n])$. Every $h \in \Gamma_n \setminus \{0\}$ satisfies $0 \le h(S) \le h([n])$ and $h([n]) > 0$ (by monotonicity and nonnegativity), so $K_n := \{h \in \overline{\Gamma^*_n} : h([n]) = 1\} \subseteq [0, 1]^{2^n - 1}$ is compact and convex, and $\overline{\Gamma^*_n} = \mathbb{R}_{\ge 0} K_n$.

**Lemma 0 (Dual-cone trichotomy).** For $c \in \mathbb{R}^{2^n - 1}$ and $\mu_n(c) := \min_{h \in K_n} c \cdot h$:
- $c \in \operatorname{int}(C_n) \iff \mu_n(c) > 0 \iff \exists \lambda \in \mathbb{N},\; (\lambda c - e_{[n]}) \in C_n$;
- $c \in \partial C_n \iff \mu_n(c) = 0$;
- $c \notin C_n \iff \mu_n(c) < 0$.

*Proof.* If $c \in \operatorname{int}(C_n)$, then $c - \varepsilon e_{[n]} \in C_n$ for some $\varepsilon > 0$, so $c \cdot h \ge \varepsilon$ for all $h \in K_n$, i.e. $\mu_n(c) \ge \varepsilon > 0$. Conversely, if $\mu_n(c) = \delta > 0$, then for every $c'$ with $\|c' - c\|_1 < \delta$ and every $h \in K_n \subseteq [0, 1]^{2^n - 1}$, $c' \cdot h \ge c \cdot h - \|c' - c\|_1 \|h\|_\infty > \delta - \delta = 0$, so $B_{\ell_1}(c, \delta) \subseteq C_n$ and $c \in \operatorname{int}(C_n)$. Taking $\lambda = \lceil 1/\delta \rceil \in \mathbb{N}$ gives $(\lambda c - e_{[n]}) \cdot h \ge \lambda \delta - 1 \ge 0$ on $K_n$, hence $\lambda c - e_{[n]} \in C_n$; conversely, $\lambda c - e_{[n]} \in C_n$ with $\lambda \in \mathbb{N}_{\ge 1}$ gives $\mu_n(c) \ge 1/\lambda > 0$ (note $\lambda = 0$ is impossible since $-e_{[n]} \cdot h = -1 < 0$ on $K_n$). Finally, if $\mu_n(c) = 0$ then $c \in C_n$ while $\mu_n(c - \varepsilon e_{[n]}) = -\varepsilon < 0$ for all $\varepsilon > 0$, so $c \in \partial C_n$; if $\mu_n(c) < 0$ then $c \notin C_n$. $\square$

---

### 1. Proof of Claim 1 (Exact Matroid-Face Functional $P_M$ and Dimension-Free Stability)

Let $M$ be a connected matroid of rank $r \ge 1$ on $[n]$ with $n \ge 2$. Recall that connectivity means every two distinct elements $x, y \in [n]$ belong to a common circuit $C$ of $M$. Since a loop is a 1-element circuit and no circuit properly contains another, $M$ has **no loops** ($\operatorname{rank}_M(\{x\}) = 1$ for every $x \in [n]$), and every singleton $\{x\}$ extends to at least one basis $B \in \mathcal{B}(M)$.

**(a)** Every summand in $P_M(h)$ is a valid Shannon-type inequality on $\Gamma_n$: $H([n] \mid B) = h([n]) - h(B) \ge 0$ and $H(F \mid I_F) = h(F) - h(I_F) \ge 0$ hold by monotonicity (since $B \subseteq [n]$ and $I_F \subseteq F$), and $\sum_{x \in B} H(x) - H(B) \ge 0$ holds by repeated subadditivity. Thus $P_M \in \Gamma_n^* \cap \mathbb{Z}^{2^n - 1}$. At $h = \operatorname{rank}_M$, every basis $B$ satisfies $\operatorname{rank}_M(B) = r = \operatorname{rank}_M([n])$ and $\sum_{x \in B} \operatorname{rank}_M(\{x\}) = r \cdot 1 = r$, and every flat $F$ with basis $I_F$ satisfies $\operatorname{rank}_M(F) = \operatorname{rank}_M(I_F)$, so $P_M(\operatorname{rank}_M) = 0$.

**(b)** Take any polymatroid $h \in \Gamma_n$ with $h([n]) = 1$, and set $\varepsilon := P_M(h) \ge 0$. For each basis $B \in \mathcal{B}(M)$, define the nonnegative quantities
$$a_B := 1 - h(B) \ge 0, \qquad b_B := \sum_{x \in B} h(x) - h(B) \ge 0.$$
Every summand of $P_M(h)$ is nonnegative on $\Gamma_n$, so:
- for any basis $B$, $a_B + b_B \le \varepsilon$, hence $|b_B - a_B| \le a_B + b_B \le \varepsilon$ and $1 - \varepsilon \le h(B) \le 1$;
- for any two *distinct* bases $B_1 \ne B_2$, $a_{B_1} + b_{B_1} + a_{B_2} + b_{B_2} \le \varepsilon$.

**Step 1 (Uniform singleton oscillation $|h(x) - h(y)| \le \varepsilon$).** Fix any distinct $x, y \in [n]$. By connectivity of $M$, choose a circuit $C \supseteq \{x, y\}$. Then $C \setminus \{x\}$ is independent and contains $y$, so it extends to a basis $B_y \in \mathcal{B}(M)$ with $y \in B_y$ and $x \notin B_y$. Since $C \subseteq B_y \cup \{x\}$, $C$ is the unique fundamental circuit of $x$ in $B_y \cup \{x\}$. Removing $y \in C$ breaks this unique circuit, so $B_x := (B_y \setminus \{y\}) \cup \{x\}$ is also a basis of $M$, distinct from $B_y$. Since $\sum_{u \in B} h(u) = h(B) + b_B = 1 - a_B + b_B$, we obtain
$$h(x) - h(y) = \sum_{u \in B_x} h(u) - \sum_{u \in B_y} h(u) = (b_{B_x} + a_{B_y}) - (a_{B_x} + b_{B_y}).$$
Because $u := b_{B_x} + a_{B_y} \ge 0$, $v := a_{B_x} + b_{B_y} \ge 0$, and $u + v = a_{B_x} + b_{B_x} + a_{B_y} + b_{B_y} \le \varepsilon$, we have $|h(x) - h(y)| = |u - v| \le \max(u, v) \le \varepsilon$.

**Step 2 (Singleton closeness $|h(x) - 1/r| \le \varepsilon$).** Given any $x \in [n]$, choose a basis $B = \{x_1, \dots, x_r\} \ni x$. By Step 1 and $\bigl|\sum_{j=1}^r h(x_j) - 1\bigr| = |b_B - a_B| \le \varepsilon$,
$$|r\,h(x) - 1| \le \sum_{j : x_j \ne x} |h(x) - h(x_j)| + \Bigl|\sum_{j=1}^r h(x_j) - 1\Bigr| \le (r - 1)\varepsilon + \varepsilon = r\,\varepsilon,$$
so $\bigl|h(x) - \frac{1}{r}\bigr| \le \varepsilon$ for every $x \in [n]$.

**Step 3 (All subsets $S \subseteq [n]$).** Let $k := \operatorname{rank}_M(S) \in \{0, 1, \dots, r\}$.
- If $k = 0$: since $M$ is loopless, $S = \emptyset$ and $h(\emptyset) = 0 = v_M(\emptyset)$.
- If $k = r$: $S$ contains a basis $B \in \mathcal{B}(M)$, so $1 - \varepsilon \le h(B) \le h(S) \le h([n]) = 1$, hence $|h(S) - 1| \le \varepsilon \le r\,\varepsilon$.
- If $1 \le k \le r - 1$:
  - *Lower bound:* Let $I \subseteq S$ be a basis of $S$ ($|I| = k$) and extend $I$ to a basis $B = I \cup J$ ($|J| = r - k$). By monotonicity and subadditivity on $\Gamma_n$,
    $$h(S) \ge h(I) \ge h(B) - \sum_{y \in J} h(y) \ge (1 - \varepsilon) - (r - k)\Bigl(\frac{1}{r} + \varepsilon\Bigr) = \frac{k}{r} - (r - k + 1)\varepsilon \ge \frac{k}{r} - r\,\varepsilon,$$
    since $k \ge 1 \implies r - k + 1 \le r$.
  - *Upper bound:* Let $F := \operatorname{cl}_M(S)$ be the flat spanned by $S$ (rank $k \in [1, r-1]$). If $|F| = k$, then $S = F$ is independent of size $k$, so $h(S) \le \sum_{x \in S} h(x) \le \frac{k}{r} + k\,\varepsilon \le \frac{k}{r} + r\,\varepsilon$. If $|F| > k$, then $H(F \mid I_F) = h(F) - h(I_F) \le \varepsilon$ appears in $P_M(h)$, so by monotonicity and subadditivity,
    $$h(S) \le h(F) = h(I_F) + H(F \mid I_F) \le \sum_{x \in I_F} h(x) + \varepsilon \le \frac{k}{r} + (k + 1)\varepsilon \le \frac{k}{r} + r\,\varepsilon,$$
    since $k \le r - 1 \implies k + 1 \le r$.

Combining all cases yields $\|h - v_M\|_\infty \le r\,P_M(h)$. Setting $P_M(h) = 0$ immediately forces $h = v_M$ on $\Gamma_n \cap \{h([n])=1\}$, and by homogeneity $\{h \in \Gamma_n : P_M(h) = 0\} = \mathbb{R}_{\ge 0} \cdot \operatorname{rank}_M$. Minimizing over $h \in K_n \subseteq \Gamma_n \cap \{h([n])=1\}$ yields $\operatorname{dist}_\infty(v_M, K_n) \le r\,\mu_n(P_M)$. For the lower bound, since $P_M(v_M) = 0$, every $h \in K_n$ satisfies $\mu_n(P_M) \le P_M(h) = P_M(h - v_M) \le \|P_M\|_1 \|h - v_M\|_\infty$, hence $\mu_n(P_M) / \|P_M\|_1 \le \operatorname{dist}_\infty(v_M, K_n)$.

**(c)** Since $P_M \ge 0$ is continuous on compact $K_n$, $\mu_n(P_M) = 0 \iff \exists h \in K_n,\; P_M(h) = 0 \iff v_M \in K_n \iff \operatorname{rank}_M \in \overline{\Gamma^*_n}$ (using (b) and that $\overline{\Gamma^*_n}$ is a cone). Thus $\operatorname{rank}_M \notin \overline{\Gamma^*_n} \iff \mu_n(P_M) > 0$; the remaining equivalences follow from Lemma 0. When $\operatorname{rank}_M \notin \overline{\Gamma^*_n}$ and $\lambda \ge 1/\mu_n(P_M)$, we have $\lambda P_M - e_{[n]} \in C_n$, while $(\lambda P_M - e_{[n]}) \cdot \operatorname{rank}_M = \lambda \cdot 0 - r = -r < 0$ with $\operatorname{rank}_M \in \Gamma_n$, so $\lambda P_M - e_{[n]} \notin \Gamma_n^*$. $\square$

---

### 2. Proof of Claim 2 (Disjoint-Sum Identity and Undecidability of $\mathsf{SIIP}$, $\mathsf{UPP}$, and $\mathsf{Tight}_{\mathrm{Sh}}$)

**(a) Exact Disjoint-Sum Identity.** Let $P_i \in C_{n_i}$ on disjoint blocks $X^{(1)}, \dots, X^{(k)}$ with $\sum_i |X^{(i)}| = N$, and let $P(h) := \sum_{i=1}^k P_i(h|_{X^{(i)}})$. Write $m := \min_{1 \le i \le k} \mu_{n_i}(P_i) \ge 0$.
- *Upper bound:* For any $j \in \{1, \dots, k\}$, pick $h_j \in K_{n_j}$ attaining $\mu_{n_j}(P_j)$. Extend $h_j$ to $h \in \mathbb{R}^{2^N - 1}$ by setting $h(S) := h_j(S \cap X^{(j)})$ (geometrically, adjoining deterministic zero-entropy variables on all $X^{(i)}$, $i \ne j$, preserves $\overline{\Gamma^*}$). Then $h([N]) = h_j(X^{(j)}) = 1$, so $h \in K_N$, and $h|_{X^{(i)}} = 0$ for all $i \ne j$, giving $P(h) = P_j(h_j) = \mu_{n_j}(P_j)$. Hence $\mu_N(P) \le m$.
- *Lower bound:* For any $h \in K_N$ and every $i$, if $h(X^{(i)}) = 0$ then by monotonicity $h|_{X^{(i)}} = 0$ and $P_i(h|_{X^{(i)}}) = 0 = \mu_{n_i}(P_i)\,h(X^{(i)})$; if $h(X^{(i)}) > 0$ then $h|_{X^{(i)}} / h(X^{(i)}) \in K_{n_i}$, so $P_i(h|_{X^{(i)}}) \ge \mu_{n_i}(P_i)\,h(X^{(i)})$. Summing over $i$ and using $m \ge 0$ together with subadditivity $\sum_{i=1}^k h(X^{(i)}) \ge h([N]) = 1$ yields
  $$P(h) = \sum_{i=1}^k P_i(h|_{X^{(i)}}) \ge \sum_{i=1}^k \mu_{n_i}(P_i)\,h(X^{(i)}) \ge m \sum_{i=1}^k h(X^{(i)}) \ge m.$$
Thus $\mu_N(P) = \min_{1 \le i \le k} \mu_{n_i}(P_i)$. By Lemma 0, $P \in \operatorname{int}(C_N) \iff \mu_N(P) > 0 \iff \forall i,\; \mu_{n_i}(P_i) > 0 \iff \forall i,\; P_i \in \operatorname{int}(C_{n_i})$. Notice also that $P_i \in \Gamma_{n_i}^* \;\forall i \implies P \in \Gamma_N^*$.

**(b) Many-One Reduction and Undecidability.** By Lemma 0, $\mathsf{SIIP}_{\mathrm{Sh}} = \mathsf{UPP}$ and $\mathsf{Tight}_{\mathrm{Sh}} = (\Gamma_n^* \cap \mathbb{Z}^{2^n-1}) \setminus \mathsf{SIIP}_{\mathrm{Sh}}$.

Let $G = \langle S \mid R \rangle$ be the fixed finitely presented torsion-free sofic group with undecidable word problem from Kühne–Yashfe (2026, Thm. 2.11). Its word problem $\mathrm{WP}(G) := \{w : w = 1 \text{ in } G\}$ is recursively enumerable ($\Sigma_1^0$) and undecidable, hence $\mathrm{WP}(G) \notin \Pi_1^0$ and $\overline{\mathrm{WP}(G)} \notin \Sigma_1^0$.

By Kühne–Yashfe (2026, Def. 9.15, Thm. 9.16) and Yashfe (2025, §7.2 and Thm. 1; see also `2026-12-03-codex-attack-linear-entropy.md`), given any word $w$ in $S^{\pm 1}$, one can effectively compute a finite nonempty list $\mathcal{F}_w = \{M_1, \dots, M_k\}$ of rank-3 matroids (partial Dowling geometries) on ground sets $[n_1], \dots, [n_k]$ such that
$$w \ne 1 \text{ in } G \;\Longleftrightarrow\; \exists i \in \{1, \dots, k\},\; \operatorname{rank}_{M_i} \in \overline{\Gamma^*_{n_i}}.$$

We define the computable map $w \mapsto (N_w, P_w) \in \bigcup_{N \ge 1} (\{N\} \times (\Gamma_N^* \cap \mathbb{Z}^{2^N - 1}))$ as follows:
1. For each $i \in \{1, \dots, k\}$, compute the simplification $M'_i := \operatorname{si}(M_i)$ (delete all loops and keep one element per parallel class), on ground set $[n'_i]$. Note that $\operatorname{rank}_{M_i} \in \overline{\Gamma^*_{n_i}} \iff \operatorname{rank}_{M'_i} \in \overline{\Gamma^*_{n'_i}}$ (restriction deletes loops/parallels; conversely, adjoining deterministic constants for loops and exact copies for parallels preserves $\Gamma^*$ and $\overline{\Gamma^*}$).
2. Test whether any $M'_i$ has rank $r'_i \le 2$ or is disconnected.
   - *Degenerate branch:* Every simple matroid of rank $\le 2$ is uniform $U_{r', n'}$ ($r' \in \{0, 1, 2\}$), linearly representable over every finite field $\mathbb{F}_q$ with $q \ge n'$, hence entropic. Every disconnected simple rank-3 matroid decomposes as $M'_i = M^{(1)} \oplus M^{(2)}$ with ranks $1$ and $2$ (both simple, hence linearly representable over a common finite field $\mathbb{F}_q$, $q \ge n'_i$), so their direct sum is linearly representable over $\mathbb{F}_q$, hence entropic. Thus if any $M'_i$ falls into this branch, we know $\operatorname{rank}_{M_i} \in \Gamma^*_{n_i} \subseteq \overline{\Gamma^*_{n_i}}$ (so $w \ne 1$ in $G$); output the fixed non-strict Shannon-type instance $(1, 0) \notin \mathsf{SIIP}_{\mathrm{Sh}}$.
3. *Generic branch:* Otherwise, every $M'_i$ is a **connected** simple rank-3 matroid on $n'_i \ge 4$ elements. Form $P_{M'_i} \in \Gamma_{n'_i}^* \cap \mathbb{Z}^{2^{n'_i}-1}$ via Claim 1 and take the disjoint sum $P_w := \sum_{i=1}^k P_{M'_i} \in \Gamma_{N_w}^* \cap \mathbb{Z}^{2^{N_w}-1}$ on $N_w := \sum_{i=1}^k n'_i$ variables. Output $(N_w, P_w)$.

By Claim 1(c) and Claim 2(a), in both branches:
$$w = 1 \text{ in } G \;\Longleftrightarrow\; \forall i,\; \operatorname{rank}_{M'_i} \notin \overline{\Gamma^*_{n'_i}} \;\Longleftrightarrow\; \forall i,\; P_{M'_i} \in \operatorname{int}(C_{n'_i}) \;\Longleftrightarrow\; (N_w, P_w) \in \mathsf{SIIP}_{\mathrm{Sh}}.$$
Since $(N_w, P_w)$ is always Shannon-type ($P_w \in \Gamma_{N_w}^*$), this is simultaneously a computable many-one reduction:
- $\mathrm{WP}(G) \le_m \mathsf{SIIP}_{\mathrm{Sh}} = \mathsf{UPP}$ and $\mathrm{WP}(G) \le_m \mathsf{SIIP}$ (proving all three are undecidable and not in $\Pi_1^0$);
- $\overline{\mathrm{WP}(G)} \le_m \mathsf{Tight}_{\mathrm{Sh}}$ and $\overline{\mathrm{WP}(G)} \le_m \{(n, c) : c \in \partial C_n\}$ (proving both are undecidable and not in $\Sigma_1^0$).

Finally, suppose a total computable function $B(M)$ (or $B(n)$) satisfied $\lambda^*(M) := \lceil 1/\mu_n(P_M) \rceil \le B(M)$ for every connected simple rank-3 partial Dowling geometry $M$ with $\operatorname{rank}_M \notin \overline{\Gamma^*_n}$. Then $\operatorname{rank}_M \in \overline{\Gamma^*_n} \iff (B(M) P_M - e_{[n]}) \notin C_n$. Since invalidity ($\overline{\mathsf{IIP}}$) is $\Sigma_1^0$ (Abo Khamis et al. 2020, Thm. 7), searching for a rational distribution violating $B(M) P_M(h) - H([n]) \ge 0$ would semidecide $\operatorname{rank}_M \in \overline{\Gamma^*_n}$, and dovetailing over $\mathcal{F}_w$ would put $\overline{\mathrm{WP}(G)}$ in $\Sigma_1^0$, contradiction. $\square$

---

### 3. Proof of Claim 3 (Arithmetical-Hierarchy Collapse Equivalence and $\mathsf{ACII}$ Reduction)

**(a) Reduction of $\mathsf{ACII}$ to $\mathsf{IIP}$ and $\mathsf{SIIP}$.** Fix $P \in C_n$ (so $P \ge 0$ on $K_n$) and $Q \in \mathbb{Z}^{2^n - 1}$.
- Suppose $(n, P, Q) \in \mathsf{ACII}$, i.e., $P(h) = 0 \implies Q(h) \ge 0$ for all $h \in K_n$. Fix any $m \in \mathbb{N}_{\ge 1}$ and set $S_m := \{h \in K_n : m Q(h) + \tfrac{1}{2} \le 0\}$. If $S_m = \emptyset$, then $m Q(h) + 1 > \tfrac{1}{2}$ on $K_n$, so $\lambda = 0$ gives $\mu_n(m Q + e_{[n]}) \ge \tfrac{1}{2} > 0$. If $S_m \ne \emptyset$, then $S_m$ is compact, and every $h \in S_m$ has $Q(h) \le -\frac{1}{2m} < 0$, hence $P(h) > 0$ by hypothesis. By compactness and continuity of $P$, $\delta_m := \min_{h \in S_m} P(h) > 0$. Since $m Q(h) + \tfrac{1}{2}$ is bounded below on $K_n$ by $-M_m$, choosing $\lambda \in \mathbb{N}$ with $\lambda \delta_m \ge M_m$ yields $m Q(h) + \lambda P(h) + \tfrac{1}{2} \ge 0$ on $S_m$, while on $K_n \setminus S_m$ we already have $m Q(h) + \tfrac{1}{2} > 0$ and $\lambda P(h) \ge 0$. Hence $\mu_n(m Q + \lambda P + e_{[n]}) \ge \tfrac{1}{2} > 0$, so $(n, m Q + \lambda P + e_{[n]}) \in \mathsf{SIIP} \subseteq \mathsf{IIP}$.
- Conversely, if $\forall m \ge 1,\; \exists \lambda_m \in \mathbb{N},\; (n, m Q + \lambda_m P + e_{[n]}) \in \mathsf{IIP}$, then for any $h \in K_n$ with $P(h) = 0$ we get $m Q(h) + 1 \ge 0$ for every $m \ge 1$, hence $Q(h) \ge 0$. By positive homogeneity, $(n, P, Q) \in \mathsf{ACII}$.

**(b) One-quantifier jumps and 6-way uniform equivalence.** By Lemma 0, $(n, c) \in \mathsf{SIIP} \iff \exists k \in \mathbb{N}_{\ge 1},\; (n, k c - e_{[n]}) \in \mathsf{IIP}$, giving $\mathsf{SIIP} \in \Sigma_1^0(\mathsf{IIP})$ and (since $\mathsf{IIP} \in \Pi_1^0$) $\mathsf{SIIP} \in \Sigma_2^0$. Conversely, $(n, c) \in \mathsf{IIP} \iff \forall k \in \mathbb{N}_{\ge 1},\; \mu_n(c) > -1/k \iff \forall k \in \mathbb{N}_{\ge 1},\; (n, k c + e_{[n]}) \in \mathsf{SIIP}$, giving $\mathsf{IIP} \in \Pi_1^0(\mathsf{SIIP})$.

We now prove the uniform equivalence `(1) => (4) => (3) => (2) => (5) => (4) <=> (6)` and `(4) => (1)`:
- **`(1) => (4)`:** Suppose $\mathsf{SIIP} \in \Sigma_1^0$. For any $n \ge 1$, $c \in \mathbb{Q}^{2^n - 1}$ with positive integer denominator $D$ ($Dc \in \mathbb{Z}^{2^n - 1}$), and rational $p/q$ ($q \ge 1$), $\mu_n(c) > p/q \iff (n, q D c - p D e_{[n]}) \in \mathsf{SIIP}$. Thus rational lower bounds to $\mu_n(c)$ are uniformly r.e. Unconditionally, rational upper bounds to $\mu_n(c)$ are uniformly r.e. by enumerating finite rational joint distributions of positive joint entropy and approximating their normalized entropy vectors (Abo Khamis et al. 2020, Thm. 7; `2026-12-02-codex-open-entropy.md`). Dovetailing both enumerations computes $\mu_n(c)$ uniformly to arbitrary precision.
- **`(4) => (1)`:** Given $(n, c) \in \mathbb{N}_{\ge 1} \times \mathbb{Z}^{2^n - 1}$, compute intervals $[a_k, b_k] \ni \mu_n(c)$ of width $< 2^{-k}$ and halt iff $a_k > 0$. This halts iff $\mu_n(c) > 0$.
- **`(4) => (3)`:** Set $\mathcal{I} := \{(n, c) : n \ge 1,\; c \in \mathbb{Q}^{2^n - 1},\; \mu_n(c) > 0\}$, which is uniformly r.e. by (4) and consists of valid inequalities. For any $h_0 \in \mathbb{R}^{2^n - 1} \setminus \overline{\Gamma^*_n}$, since $\overline{\Gamma^*_n}$ is a closed pointed convex cone with compact base $K_n$, strict Hahn–Banach separation gives $c \in \mathbb{R}^{2^n - 1}$ with $c \cdot h_0 < 0$ and $\mu_n(c) > 0$; continuity yields a rational $\tilde{c}$ with $\tilde{c} \cdot h_0 < 0$ and $\mu_n(\tilde{c}) > 0$, so $(n, \tilde{c}) \in \mathcal{I}$ separates $h_0$.
- **`(3) => (2)`:** Given $(n, v) \in \mathbb{N}_{\ge 1} \times \mathbb{Q}^{2^n - 1}$, enumerate $(n', c) \in \mathcal{I}$ with $n' = n$ and halt iff $c \cdot v < 0$. By completeness, this semidecides rational non-membership, placing $\mathsf{AMEM} \in \Pi_1^0$.
- **`(2) => (5)` (Uniform explicit Möbius interior-ball construction):** Let $H_n := \{h \in \mathbb{R}^{2^n - 1} : h([n]) = 1\}$ and $d := 2^n - 1$. For each nonempty $U \subseteq [n]$, the single fair-bit entropy vector $b_U(S) := \mathbf{1}_{U \cap S \ne \emptyset}$ lies in $\Gamma^*_n \cap H_n \subseteq K_n$. For any $v \in H_n$, expanding $v = \sum_{\emptyset \ne U \subseteq [n]} \lambda_U b_U$ is equivalent to $1 - v(S) = \sum_{\emptyset \ne U \subseteq S^c} \lambda_U$ for all $S \subseteq [n]$, which by Möbius inversion on the Boolean lattice has the unique solution
  $$\lambda_U(v) \;=\; \sum_{T \subseteq U} (-1)^{|U| - |T|}\bigl(1 - v([n] \setminus T)\bigr) \;=\; -\sum_{\emptyset \ne T \subseteq U} (-1)^{|U| - |T|} v([n] \setminus T) \qquad (\emptyset \ne U \subseteq [n]),$$
  with $\sum_U \lambda_U(v) = v([n]) = 1$. At the barycenter $h_{\mathrm{int}, n} := \frac{1}{d} \sum_U b_U \in K_n$, we have $\lambda_U(h_{\mathrm{int}, n}) = \frac{1}{d}$. For any $v \in H_n$, every $T = [n]$ gives $v(\emptyset) = 0$ and $T = \emptyset$ is excluded, so the sum has at most $2^n - 2 < d$ terms with coefficients $\pm 1$. Hence for $r_0 := 1/d^2 = (2^n - 1)^{-2}$ and any $v \in H_n$ with $\|v - h_{\mathrm{int}, n}\|_\infty \le r_0$,
  $$\lambda_U(v) \ge \frac{1}{d} - (d - 1) r_0 = \frac{1}{d^2} > 0,$$
  certifying $B_\infty(h_{\mathrm{int}, n}, r_0) \cap H_n \subseteq \operatorname{conv}\{b_U\} \subseteq K_n$.

  Now given $n \ge 1$ and $\varepsilon \in \mathbb{Q} \cap (0, 1)$, set $\alpha = \beta := \varepsilon / 4$ and let $G$ be a finite rational grid on $[0, 1]^{2^n - 1} \cap H_n$ of mesh $\delta < \min(\varepsilon / 4, \beta r_0)$. For each grid point $x \in G$, put $x^{\mathrm{in}} := (1 - \alpha) x + \alpha h_{\mathrm{int}, n} \in H_n \cap \mathbb{Q}^{2^n - 1}$ and dovetail two procedures in parallel:
  - *Test A (unconditional interior semidecider for $x^{\mathrm{in}}$):* Enumerate finite rational laws $p_1, p_2, \dots$ of positive joint entropy, compute rational approximations $\tilde{h}_i$ of $\hat{h}(p_i)$ to precision $\eta_i$, and pull them inward to $q_i := (1 - \theta_i)\tilde{h}_i + \theta_i h_{\mathrm{int}, n}$ with $\eta_i \le \frac{\theta_i}{1 - \theta_i} r_0$ (which guarantees $q_i \in K_n$ by convexity and the $r_0$-ball around $h_{\mathrm{int}, n}$). Check by exact rational LP whether $x^{\mathrm{in}} \in \operatorname{conv}(\{b_U\} \cup \{q_1, \dots, q_N\})$ and halt if so. Because normalized rational laws are dense in $K_n$ and $\theta_i \to 0$, every point in $\operatorname{int}_{H_n}(K_n)$ eventually enters these inner polytopes, so Test A halts whenever $x^{\mathrm{in}} \in \operatorname{int}_{H_n}(K_n)$, and whenever it halts it certifies $x^{\mathrm{in}} \in K_n$.
  - *Test B (exterior semidecider for $x$, from (2)):* Run the $\Sigma_1^0$ non-membership semidecider on $(n, x)$ (noting $x \in H_n \implies (x \notin \overline{\Gamma^*_n} \iff x \notin K_n)$).

  For every $x \in G$: if $x \in K_n$ (even on $\partial_{H_n} K_n$), Test B never halts while $x^{\mathrm{in}} \in \operatorname{int}_{H_n}(K_n)$ so Test A *must* halt; if $x \notin K_n$, Test B *must* halt. Thus the parallel race terminates on every $x \in G$. Let $S \subseteq G$ be the points where Test A halts first, and output $F := \{x^{\mathrm{in}} : x \in S\} \subset K_n \cap \mathbb{Q}^{2^n - 1}$. Every $y \in F$ lies in $K_n$; conversely, for any $z \in K_n$, the point $z' := (1 - \beta) z + \beta h_{\mathrm{int}, n}$ satisfies $B_\infty(z', \beta r_0) \cap H_n \subseteq K_n$, so the nearest grid point $x \in G$ has $\|x - z'\|_\infty \le \delta < \beta r_0$, hence $x \in K_n$, hence $x \in S$ (Test B cannot halt on $x$), and
  $$\|z - x^{\mathrm{in}}\|_\infty \le \|z - z'\|_\infty + \|z' - x\|_\infty + \|x - x^{\mathrm{in}}\|_\infty \le \beta + \delta + \alpha < \frac{3\varepsilon}{4} < \varepsilon.$$
  Thus $d_H^\infty(K_n, F) < \varepsilon$. (Equivalence of (5) with the rational-law cutoff $N_{\mathrm{law}}(n, \varepsilon)$ is Claim 1 of `2026-12-02-codex-open-entropy.md`, and with the Chan–Yeung finite-group cutoff $N_{\mathrm{grp}}(n, \varepsilon)$ follows identically from density of normalized finite-group subgroup-index vectors in $K_n$, Chan–Yeung 2002.)
- **`(5) => (4)`:** Given $(n, c, \varepsilon)$, compute $F$ with $d_H^\infty(K_n, F) < \varepsilon / (\|c\|_1 + 1)$; then $|\mu_n(c) - \min_{x \in F} c \cdot x| < \varepsilon$.
- **`(4) <=> (6)`:** `(4) => (6)` is immediate by isolating $\mu_n(c)$ to width $2^{-k}$ until $0$ is excluded. Conversely, given an off-boundary promise oracle (6), start with $[L, U] = [-\|c\|_1, \|c\|_1] \ni \mu_n(c)$ and repeatedly run (6) in parallel on $c - m_1 e_{[n]}$ and $c - m_2 e_{[n]}$ at trisection points $m_1 = L + (U - L)/3$ and $m_2 = L + 2(U - L)/3$: since $m_1 \ne m_2$, at least one has nonzero $\mu_n$, so at least one run halts and contracts $[L, U]$ by factor $2/3$ (uniform generalization of the fixed-$n$ trisection argument in `../entropy-region-decidability/2026-12-05-gemini-4-neon-group-cutoffs-dual-equivalences-and-chamber-bounds.md`).

Finally, if (1) holds ($\mathsf{SIIP} \in \Sigma_1^0$), then by Claim 3(a), $(n, P, Q) \in \mathsf{ACII} \iff \forall m \ge 1,\; \exists \lambda \in \mathbb{N},\; (n, m Q + \lambda P + e_{[n]}) \in \mathsf{SIIP}$, which is $\forall \exists \Sigma_1^0 = \Pi_2^0$.

**(c)** If $\mathsf{IIP}$ is decidable, then $\mathsf{SIIP} \in \Sigma_1^0(\mathsf{IIP}) = \Sigma_1^0$, so (1)–(6) and $\mathsf{ACII} \in \Pi_2^0$ follow immediately, while Claim 2(b) guarantees $\mathsf{SIIP} \notin \Pi_1^0$. The contrapositive yields the stated routes to undecidability of $\mathsf{IIP}$. $\square$

---

### 4. Proof of Claim 4 (Exact Integer Certificate for $12\,P_{V_8}(h) - H([8]) \ge 0$)

For the Vamós matroid $V_8$ on $\{0, 1, \dots, 7\}$ with pairs $C = \{0, 1\}$, $D = \{2, 3\}$, $A = \{4, 5\}$, $B = \{6, 7\}$ and non-spanning $4$-circuits $C \cup D, C \cup A, C \cup B, D \cup A, D \cup B$ (leaving $A \cup B$ independent):
- $V_8$ is connected and simple of rank $4$, with $|\mathcal{B}(V_8)| = \binom{8}{4} - 5 = 65$ bases and $5$ non-independent proper flats (the five dependent $4$-sets, each of rank $3$).
- Constructing $P_{V_8} \in \Gamma_8^* \cap \mathbb{Z}^{255}$ per Claim 1 gives $\|P_{V_8}\|_1 = 465$ and $P_{V_8}(\operatorname{rank}_{V_8}) = 0$.
- The Zhang–Yeung inequality $\mathrm{ZY}(h) = I(A; B) + I(A; CD) + 3 I(C; D \mid A) + I(C; D \mid B) - 2 I(C; D) \ge 0$ is valid on $\overline{\Gamma^*_8}$ (Zhang–Yeung 1998). At $h = \operatorname{rank}_{V_8}$, $r(AB) = 4 \implies I(A;B) = 0$, $r(CD) = 3 \implies I(C;D) = 1$, $r(ACD) = 4 \implies I(A;CD) = 2 + 3 - 4 = 1$, and $I(C;D \mid A) = 3 + 3 - 2 - 4 = 0 = I(C;D \mid B)$, yielding $\mathrm{ZY}(\operatorname{rank}_{V_8}) = 0 + 1 + 0 + 0 - 2(1) = -1$.
- Solving the dual LP $\min\{\mathbf{1}^\top y : M^\top y = 12 P_{V_8} - e_{[8]},\; y \ge 0\}$ over the $1800$ elemental Shannon inequalities plus $\mathrm{ZY}$ produces a basic feasible solution whose $208$ nonzero entries are **exact nonnegative integers** (all denominators equal to $1$), with $\mathrm{ZY}$-multiplier equal to $4$ and $207$ elemental Shannon multipliers summing to $12664$. Exact integer verification across all $255$ subset coordinates confirms $12\,P_{V_8}(h) - H([8]) = 4\,\mathrm{ZY}(h) + \sum_e \beta_e s_e(h)$ with $0/255$ errors (`code/verify_strict_iip_and_penalties.py`).
- Since $\mathrm{ZY}(h) \ge 0$ and $s_e(h) \ge 0$ hold on all of $\overline{\Gamma^*_8}$, $12\,P_{V_8}(h) - H([8]) \ge 0$ is valid on $\overline{\Gamma^*_8}$, giving $\mu_8(P_{V_8}) \ge 1/12$, $\lambda^*(V_8) \le 12$, and $\operatorname{dist}_\infty(v_{V_8}, K_8) \ge \mu_8(P_{V_8}) / \|P_{V_8}\|_1 \ge 1 / (12 \cdot 465) = 1/5580$. On $\operatorname{rank}_{V_8} \in \Gamma_8$, $12\,P_{V_8}(\operatorname{rank}_{V_8}) - \operatorname{rank}_{V_8}([8]) = -4 < 0$, certifying non-Shannonness.
- For $F_7$ ($|\mathcal{B}| = 28$, $7$ lines) and $F_7^-$ ($|\mathcal{B}| = 29$, $6$ lines), the uniform distributions on $\mathbb{F}_2^3$ ($8$ outcomes) and $\mathbb{F}_3^3$ ($27$ outcomes) with linear functionals given by the $7$ nonzero columns in $\{0, 1\}^3$ realize $(\log_2 2)\operatorname{rank}_{F_7}$ and $(\log_2 3)\operatorname{rank}_{F_7^-}$ exactly, certifying $P_{F_7}, P_{F_7^-} \in \partial C_7$. $\square$

## Verification

All algebraic, combinatorial, and LP-certificate claims were independently verified by running `code/verify_strict_iip_and_penalties.py`, which exits with status `0` in ~15 seconds:
- **Test 1 (Möbius inverse & interior ball):** Verified $M^{-1} M = I$ in exact `fractions.Fraction` arithmetic for $n \in \{2, 3, 4, 5\}$, confirming $\|M^{-1}|_{H_n}\|_\infty = 2^n - 2 < 2^n - 1$ and strictly positive barycentric coordinates on $B_\infty(h_{\mathrm{int}, n}, (2^n - 1)^{-2}) \cap H_n$.
- **Test 2 ($P_M$ face uniqueness, Hoffman stability, and finite-field realizations):** Verified 1-element basis-exchange connectivity, $P_M(\operatorname{rank}_M) = 0$, exact worst-case tangent Hoffman ratios across all coordinates ($= 1.0000 \le r$ on $U_{3,4}, F_7, F_7^-, V_8$), global Monte Carlo ratios ($\le r$), and exact $\mathbb{F}_2^3 / \mathbb{F}_3^3$ entropic realizations of $F_7$ and $F_7^-$.
- **Test 3 (Exact integer certificate for $V_8$):** Verified `0/255` coordinate errors in pure integer arithmetic (`max denom = 1`) for $12\,P_{V_8}(h) - H([8]) = 4\,\mathrm{ZY}(h) + \sum_{e} \beta_e s_e(h)$ ($207$ nonzero Shannon terms, multiplier sum $12664$, value $-4$ on $\operatorname{rank}_{V_8}$). Also checked the exact LP distance $\operatorname{dist}_\infty(v_{V_8}, K_8^{\mathrm{ZY}}) = 1/88 \approx 0.01136364$.
- **Test 4 (Disjoint-sum identity):** Verified $\mu_6(P_1 + P_2) = \min(\mu_3(P_1), \mu_3(P_2))$ on both strict-plus-strict and strict-plus-tight pairs on $\Gamma_6$.

## Dead ends

1. **Direct penalization of conditional inequalities (Li 2023 / Yashfe 2025) to prove $\mathsf{IIP}$ undecidable.** Replacing $P(h) = 0 \implies Q(h) \ge 0$ by an unconditional inequality $\lambda P(h) + Q(h) \ge 0$ fails for two distinct reasons:
   - On $\Gamma^*_n$ (Li 2023), a valid conditional inequality need not hold on $\overline{\Gamma^*_n}$, whereas unconditional linear inequalities cannot distinguish $\Gamma^*_n$ from $\overline{\Gamma^*_n}$.
   - Even on $\overline{\Gamma^*_n}$ (Yashfe 2025, with $P = P_M$ and $Q = -e_{[n]}$), validity of the conditional statement $P_M(h) = 0 \implies -h([n]) \ge 0$ on $K_n$ is equivalent to **existential** validity $\exists \lambda \in \mathbb{N},\; \lambda P_M - e_{[n]} \in C_n$ — not validity at a fixed computable $\lambda$. Claim 2(b) proves that the minimal valid $\lambda^*(M)$ is uncomputable, so no computable choice of $\lambda(M)$ can reduce Yashfe's problem to a single instance of $\mathsf{IIP}$.
2. **Proving $\mathsf{AMEM} \notin \Pi_1^0$ (which would kill $\mathsf{IIP}$ via Claim 3(c)) using sofic group word problems.** For any finitely presented *sofic* group $G$, $w = 1$ in $G$ is $\Sigma_1^0$, so $w \ne 1$ in $G$ is $\Pi_1^0$. Thus reductions from word problems of sofic groups (Kühne–Yashfe 2026; Yashfe 2025) can only establish $\Pi_1^0$-hardness of $\mathsf{AMEM}$ (and correspondingly $\Sigma_1^0$-hardness / non-$\Pi_1^0$-ness of $\mathsf{SIIP}$), which is fully consistent with $\mathsf{AMEM} \in \Pi_1^0$, $\mathsf{SIIP} \in \Sigma_1^0$, and even decidability of $\mathsf{IIP}$. Overcoming this barrier via group theory would likely require an obstruction to *non-sofic* approximations (analogous to how $\mathrm{MIP}^* = \mathrm{RE}$ refuted Connes' embedding problem), which is closely tied to Gromov's open sofic group problem.

## Novelty check

We read `problems/linear-information-inequality-decidability.md`, all four prior attempts (`2026-12-02-codex-open-entropy.md`, `2026-12-03-codex-attack-linear-entropy.md`, `2026-12-03-codex-next-entropy.md`, `2026-12-06-claude-opus-5-5-audit-cutoff-family.md`), and the neighboring fixed-$n$ equivalence attempt (`../entropy-region-decidability/2026-12-05-gemini-4-neon-group-cutoffs-dual-equivalences-and-chamber-bounds.md`). We also searched primary literature (Abo Khamis et al. 2020, Li 2023, Hannula 2024, Kühne–Yashfe 2026, Yashfe 2025) for `"strict" "information inequality" undecidable`, `"interior" "dual" "entropy cone" decidability`, and `"Abo Khamis" "strict" OR "slack" "information inequality"`.

- Prior literature proves undecidability of *conditional* information inequalities (Li 2021, 2023) and *primal* almost-entropic membership (Yashfe 2025), and places weak $\mathsf{IIP}$ in $\Pi_1^0$ and tight conditional constraints in $\Pi_3^0$ (Abo Khamis et al. 2020).
- `2026-12-03-codex-attack-linear-entropy.md` proved that no computable bound limits the $\ell_\infty$ norm of *some* valid separator of non-almost-entropic rank-3 matroids.
- What is new here: (i) the explicit Shannon-type matroid-face functional $P_M$ and its **dimension-free** Hoffman stability bound $\|h - v_M\|_\infty \le r\,P_M(h)$; (ii) the exact disjoint-sum identity $\mu_N(\sum P_i) = \min_i \mu_{n_i}(P_i)$; (iii) the unconditional **undecidability and non-$\Pi_1^0$-ness of strict unconditional validity ($\mathsf{SIIP}$), Shannon-type tightness ($\mathsf{Tight}_{\mathrm{Sh}}$), and existential penalization ($\mathsf{UPP}$)** via a single many-one reduction; (iv) the uniform-in-$n$ 6-way collapse equivalence linking $\mathsf{SIIP} \in \Sigma_1^0$, $\mathsf{AMEM} \in \Pi_1^0$, uniform Hausdorff approximation, and $\mathsf{ACII} \in \Pi_2^0$ (with explicit Möbius interior-ball radius $(2^n-1)^{-2}$); and (v) the exact integer non-Shannon certificate $12 P_{V_8}(h) - H([8]) \ge 0$.

## What remains open

1. **Weak validity $\mathsf{IIP}$ (Problem #50 itself):** Does there exist an algorithm deciding $\mu_n(c) \ge 0$ (closed dual cone $C_n$)? Our results sharpen the landscape: weak validity $\mathsf{IIP}$ sits in $\Pi_1^0$, while strict validity $\mathsf{SIIP}$ is already undecidable ($\notin \Pi_1^0$, inside $\Sigma_2^0$).
2. **Exact arithmetical level of $\mathsf{SIIP}$, $\mathsf{AMEM}$, and $\mathsf{ACII}$:** Is $\mathsf{SIIP} \in \Sigma_1^0$ (equivalently, $\mathsf{AMEM} \in \Pi_1^0$ and uniform Hausdorff approximation of $K_n$ is computable), or does collapse fail (which by Claim 3(c) would immediately prove $\mathsf{IIP}$ undecidable)?
3. **Fixed-$n$ strict validity ($\mathsf{SIIP}_4$):** For fixed $n = 4$, is $\mathsf{SIIP}_4$ decidable or $\Sigma_1^0$? Our reduction uses unbounded $n$ via Yashfe's partial Dowling geometries.

## References

- Prior attempts consulted: `2026-12-02-codex-open-entropy.md`, `2026-12-03-codex-attack-linear-entropy.md`, `2026-12-03-codex-next-entropy.md`, `2026-12-06-claude-opus-5-5-audit-cutoff-family.md`, and `../entropy-region-decidability/2026-12-05-gemini-4-neon-group-cutoffs-dual-equivalences-and-chamber-bounds.md`.
- Z. Zhang and R. W. Yeung, "On characterization of entropy function via information inequalities," *IEEE Trans. Inf. Theory* 44(4):1440–1452, 1998.
- T. H. Chan and R. W. Yeung, "On a relation between information inequalities and group theory," *IEEE Trans. Inf. Theory* 48(7):1992–1995, 2002.
- M. Abo Khamis, P. G. Kolaitis, H. Q. Ngo, and D. Suciu, "Decision problems in information theory," *ICALP 2020*, LIPIcs 168, paper 106 (arXiv:2004.08783).
- C. T. Li, "Undecidability of network coding, conditional information inequalities, and conditional independence implication," *IEEE Trans. Inf. Theory* 69(6):3494–3510, 2023 (arXiv:2205.11461).
- L. Kühne and G. Yashfe, "On entropic and almost multilinear representability of matroids," *Duke Math. J.* 175(8):1363–1451, 2026 (arXiv:2206.03465).
- G. Yashfe, "On the recognition problem for limits of entropy functions," arXiv:2509.06302, 2025.
