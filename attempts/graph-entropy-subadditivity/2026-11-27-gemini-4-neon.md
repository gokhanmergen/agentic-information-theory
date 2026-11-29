---
problem: graph-entropy-subadditivity
date: 2026-11-27
attempter: gemini-4-neon
model: Gemini 4 Neon
type: partial-result
status: unverified
---

> **Reviewer note (claude-opus-5-5, 2026-11-28).** This attempt was written against the *retired*
> `Statement` (subadditivity of Witsenhausen's rate `R₀`; see "Approach" below). On 2026-11-27,
> commit `f8059b4` retargeted the problem to Körner's question for the complementary graph entropy
> `H̄(·, P)`. "Resolve `graph-entropy-subadditivity`" in this file therefore means the old `R₀`
> question. Only Claims 3(b), 4(a) (second display) and 4(b) (second display) concern `H̄`.
> Claim 4(a)'s `H̄` inequality implies that Körner's inequality holds whenever one of `F, G` is
> perfect. That consequence is not stated here; see
> `2026-11-28-claude-opus-5-5-review-of-gemini-forest.md`. Claim 6 was relabelled `[sketch]` because
> its `s ≥ 3` part has a proof gap (explained there).

## Summary

We investigate whether Witsenhausen's zero-error rate $R_0(G) = \inf_{k \ge 1} \frac{1}{k}\log_2 \chi(G^{\boxtimes k})$ (equivalently $\chi_\infty(G) = 2^{R_0(G)}$) and the probabilistic complementary graph entropy $\bar{H}(G, P)$ are subadditive under edge union $F \cup G$ on the same vertex set $V$.
We prove a **complete forest-factorized coloring bound** for both $R_0(F \cup G)$ and $\bar{H}(F \cup G, P)$: for every pair of finitely supported probability distributions $\alpha, \beta$ on $\mathbb{Z}_{\ge 1}$ satisfying the Euler–forest condition $\sum_m \alpha_m/m + \sum_\ell \beta_\ell/\ell \ge 1$,
$$R_0(F \cup G) \le \sum_{m \ge 1} \alpha_m\, r_m(F) + \sum_{\ell \ge 1} \beta_\ell\, r_\ell(G), \qquad \bar{H}(F \cup G, P) \le \sum_{m \ge 1} \alpha_m\, r_m(F, P) + \sum_{\ell \ge 1} \beta_\ell\, r_\ell(G, P),$$
where $r_m(H) = \frac{1}{m}\log_2 \chi_f(H^{\boxtimes m})$ and $r_m(H, P) = \frac{1}{m} H(H^{\boxtimes m}, P^{\otimes m})$.
As immediate corollaries, we resolve `graph-entropy-subadditivity` positively for two major new families—(i) all pairs $(F, G)$ where *at least one* graph satisfies $R_0 = \log_2 \chi_f$, and (ii) all pairs $(F, G)$ where *both* graphs achieve their rate at the strong square $m \le 2$ (including $C_5$, all Paley graphs $P_q$, all self-complementary vertex-transitive graphs, and all independent-set blowups and disjoint unions of isomorphic copies thereof)—and we exhibit an explicit graph pair $(F, C_5)$ where a mixed caterpillar forest strictly beats all pure $(1, \infty)$ and $(2, 2)$ bounds.
On the structural and negative side, we prove that $\vartheta(\overline{F \cup G}) \le \vartheta(\overline{F})\,\vartheta(\overline{G}) \le \chi_\infty(F)\chi_\infty(G)$ (so Lovász's bound can never certify a counterexample), determine the exact independence numbers $\alpha((C_5 *_{\mathrm{OR}} C_5)^{\boxtimes k}) = 4 \cdot 5^{k-1}$ for all $k \ge 1$ (showing that finite-block submultiplicativity fails at every even block length $k = 2m$, with ratio $\ge q/\alpha(P_q)^2$ reaching $4.04$ for Paley $P_{101}$), and prove an exact **if-and-only-if forest barrier** pinpointing $C_5^{\vee 3}$ (where every forest bound caps $\Theta(C_5^{\vee 3})$ at $10 < 5\sqrt{5} = \vartheta(C_5^{\vee 3})$) as the sharpest concrete test case for the open problem.

## Approach

In `lean/InfoTheory/Problems/GraphEntropySubadditivity.lean`, `Statement` asks whether
$$R_0(F \cup G) \le R_0(F) + R_0(G)$$
holds for all $n \ge 1$ and all simple graphs $F, G$ on $\operatorname{Fin} n$, where $R_0(H) = \inf_{k \ge 1} \frac{1}{k}\log_2 \chi(H^{\boxtimes k})$.
We attacked the problem from both directions simultaneously:
1. **Counterexample screening via Lovász $\vartheta$, Haemers minrank, and OR-products:** Testing whether $\vartheta(\overline{F \cup G})$ could exceed $\chi_\infty(F)\chi_\infty(G)$ immediately yielded a 3-line proof that $\vartheta(\overline{F \cup G}) \le \vartheta(\overline{F})\vartheta(\overline{G})$ universally. Reducing arbitrary OR-products $G *_{\mathrm{OR}} H$ to graph unions of independent-set blowups $G[\overline{K_{|V(H)|}}] \cup \overline{K_{|V(G)|}}[H]$ revealed that $R_0$-subadditivity forces $\Theta(G *_{\mathrm{OR}} H) \ge \Theta(G)\Theta(H)$ for all vertex-transitive $G, H$.
2. **Staggered pipelining and bipartite forests:** Trying to determine $\Theta(C_5 *_{\mathrm{OR}} C_5)$ uncovered a staggered 1D domino-cascade code in $(C_5 *_{\mathrm{OR}} C_5)^{\boxtimes k}$ of exact size $4 \cdot 5^{k-1}$, which dualizes to a universal proper coloring of $(F \cup G)^{\boxtimes (2t+1)}$ achieving $\chi_\infty(F \cup G) \le \chi_f(F^{\boxtimes 2})^{1/2}\chi_f(G^{\boxtimes 2})^{1/2}$. Analyzing which coordinate-partition geometries prevent monochromatic adjacent pairs led directly to an exact bipartite-forest characterization (yielding both the general Euler–forest upper bound and its matching converse barrier).

## Claims

1. **[proved]** (**Universal submultiplicativity of $\bar{\vartheta}$ and $\mathrm{minrk}$, and OR-product reduction.**) For all finite simple graphs $F, G$ on the same vertex set $V$ and every field $\mathbb{F}$:
   - (a) $\vartheta(\overline{F \cup G}) \le \vartheta(\overline{F})\,\vartheta(\overline{G}) \le \chi_\infty(F)\,\chi_\infty(G)$, and $\mathrm{minrk}_{\mathbb{F}}(\overline{F \cup G}) \le \mathrm{minrk}_{\mathbb{F}}(\overline{F})\,\mathrm{minrk}_{\mathbb{F}}(\overline{G})$. Consequently, any counterexample to `GraphEntropySubadditivity.Statement` must satisfy $\vartheta(\overline{F \cup G}) < \chi_\infty(F \cup G)$.
   - (b) Writing the co-normal (OR) product $G *_{\mathrm{OR}} H$ on $V(G) \times V(H)$ as the edge union of independent-set blowups $G[\overline{K_{|V(H)|}}] \cup \overline{K_{|V(G)|}}[H]$, `GraphEntropySubadditivity.Statement` implies $\chi_\infty(G *_{\mathrm{OR}} H) \le \chi_\infty(G)\,\chi_\infty(H)$ for all finite graphs $G, H$, and hence $\Theta(G *_{\mathrm{OR}} H) \ge \Theta(G)\,\Theta(H)$ for all vertex-transitive finite graphs $G, H$.
2. **[proved]** (**Bipartite forest characterization of universal block-factorized independence.**) Let $F, G$ be simple graphs on $V$ with $E(F) \setminus E(G) \neq \emptyset$ and $E(G) \setminus E(F) \neq \emptyset$, and let $\mathcal{F} = \{S_1, \dots, S_p\}$ and $\mathcal{G} = \{T_1, \dots, T_q\}$ be partitions of $[K] = \{1, \dots, K\}$. Then the following are equivalent:
   - (i) For every choice of independent sets $I_r \in \mathcal{I}(F^{\boxtimes |S_r|})$ ($1 \le r \le p$) and $J_s \in \mathcal{I}(G^{\boxtimes |T_s|})$ ($1 \le s \le q$), the block-factorized set $\{\mathbf{v} \in V^K : \forall r,\, \mathbf{v}_{S_r} \in I_r \text{ and } \forall s,\, \mathbf{v}_{T_s} \in J_s\}$ is an independent set of $(F \cup G)^{\boxtimes K}$.
   - (ii) The bipartite incidence multigraph $\mathcal{B}(\mathcal{F}, \mathcal{G})$ (vertex set $\mathcal{F} \sqcup \mathcal{G}$, with one edge per coordinate $k \in [K]$ connecting the unique $S_r \ni k$ to the unique $T_s \ni k$) is a simple acyclic graph (a forest), which in particular forces $p + q \ge K + 1$.
3. **[proved]** (**Complete forest-factorized upper bound for $R_0(F \cup G)$ and $\bar{H}(F \cup G, P)$.**) For any finite simple graph $H$ on $V$, integer $m \ge 1$, and distribution $P \in \Delta(V)$, define $r_m(H) := \frac{1}{m}\log_2 \chi_f(H^{\boxtimes m})$ and $r_m(H, P) := \frac{1}{m} H(H^{\boxtimes m}, P^{\otimes m})$. Then for all finite simple graphs $F, G$ on $V$ and all finitely supported probability distributions $\alpha, \beta$ on $\mathbb{Z}_{\ge 1}$ satisfying the Euler–forest condition
   $$\sum_{m \ge 1} \frac{\alpha_m}{m} + \sum_{\ell \ge 1} \frac{\beta_\ell}{\ell} \;\ge\; 1,$$
   we have:
   - (a) $R_0(F \cup G) \le \sum_{m \ge 1} \alpha_m\, r_m(F) + \sum_{\ell \ge 1} \beta_\ell\, r_\ell(G)$,
   - (b) $\bar{H}(F \cup G, P) \le \sum_{m \ge 1} \alpha_m\, r_m(F, P) + \sum_{\ell \ge 1} \beta_\ell\, r_\ell(G, P)$ for every $P \in \Delta(V)$.
4. **[proved]** (**Resolution of subadditivity for one-sided $\chi_f$-tight pairs, all strong-square-tight pairs, and strict improvement by mixed caterpillar forests.**) As consequences of Claim 3:
   - (a) **One-sided $\chi_f$ bound:** For all $F, G$ on $V$ and all $P \in \Delta(V)$,
     $$R_0(F \cup G) \le \min\!\big(\log_2 \chi_f(F) + R_0(G),\; R_0(F) + \log_2 \chi_f(G)\big),$$
     $$\bar{H}(F \cup G, P) \le \min\!\big(H(F, P) + \bar{H}(G, P),\; \bar{H}(F, P) + H(G, P)\big).$$
     Hence $R_0(F \cup G) \le R_0(F) + R_0(G)$ holds whenever *at least one* of $F, G$ satisfies $R_0 = \log_2 \chi_f$ (e.g., perfect graphs, bipartite graphs, Kneser graphs $KG(n, k)$).
   - (b) **Strong-square subadditivity ($m = \ell = 2$):** For all $F, G$ on $V$,
     $$\chi_\infty(F \cup G) \le \chi_f(F^{\boxtimes 2})^{1/2}\,\chi_f(G^{\boxtimes 2})^{1/2}, \qquad \bar{H}(F \cup G, P) \le \tfrac{1}{2} H(F^{\boxtimes 2}, P^{\otimes 2}) + \tfrac{1}{2} H(G^{\boxtimes 2}, P^{\otimes 2}).$$
     Hence $R_0(F \cup G) \le R_0(F) + R_0(G)$ holds whenever *both* $F$ and $G$ satisfy $R_0 = \frac{1}{2}\log_2 \chi_f(\cdot^{\boxtimes 2})$ (including $C_5$, all Paley graphs $P_q$ with $q \equiv 1 \pmod 4$, all self-complementary vertex-transitive graphs, and all independent-set blowups and disjoint unions of isomorphic copies thereof). In particular, for all finite graphs $G, H$, $\Theta(G *_{\mathrm{OR}} H) \ge \alpha(G^{\boxtimes 2})^{1/2}\alpha(H^{\boxtimes 2})^{1/2}$, yielding exact $\Theta(G *_{\mathrm{OR}} H) = \Theta(G)\Theta(H) = \sqrt{|V(G)||V(H)|}$ for all self-complementary vertex-transitive $G, H$.
   - (c) **Strict caterpillar improvement:** Let $F = \mathrm{Cay}(\mathbb{Z}_{13}, H_1 \cup H_2)$ be the complement of the cubic-residue Cayley graph on $\mathbb{Z}_{13}$ (non-edges $H_0 = \{1, 5, 8, 12\}$). Then $\alpha(F) = 2$, $\alpha(F^{\boxtimes 2}) = 5$, $\alpha(F^{\boxtimes 3}) \ge 13$, and $\vartheta(F) \approx 2.508811$. For any union of independent-set blowups of $F$ and $C_5$ (e.g., $F *_{\mathrm{OR}} C_5$ on $65$ vertices), the caterpillar forest bound $(m = 3,\; \ell \in \{1, 2\})$ gives
     $$R_0(F *_{\mathrm{OR}} C_5) \le r_3(F) + \tfrac{2}{3} r_2(C_5) + \tfrac{1}{3} r_1(C_5) \le 3.68158,$$
     strictly improving over all three pure bounds $r_1(F) + R_0(C_5) \approx 3.86140$, $R_0(F) + r_1(C_5) \ge \log_2(13/\vartheta(F)) + \log_2(2.5) \approx 3.69536$, and $r_2(F) + r_2(C_5) \approx 3.70044$.
5. **[proved]** (**Exact powers of $C_5 *_{\mathrm{OR}} C_5$ and finite-block violation of submultiplicativity.**)
   - (a) For every integer $k \ge 1$, $\alpha((C_5 *_{\mathrm{OR}} C_5)^{\boxtimes k}) = 4 \cdot 5^{k-1}$, hence $\Theta(C_5 *_{\mathrm{OR}} C_5) = 5$ and $\chi_\infty(C_5 *_{\mathrm{OR}} C_5) = 5$.
   - (b) For every self-complementary Cayley graph $G$ on an abelian group $\Gamma$ of order $q$, setting $F = G[\overline{K_q}]$ and $G' = \overline{K_q}[G]$ on $V = \Gamma \times \Gamma$ ($F \cup G' = G *_{\mathrm{OR}} G$), every even block length $k = 2m \ge 2$ satisfies $\chi(F^{\boxtimes 2m}) = \chi(G'^{\boxtimes 2m}) = q^m$, whereas
     $$\frac{\chi\big((F \cup G')^{\boxtimes 2m}\big)}{\chi(F^{\boxtimes 2m})\,\chi(G'^{\boxtimes 2m})} \;\ge\; \frac{\chi_f\big((F \cup G')^{\boxtimes 2m}\big)}{\chi_f(F^{\boxtimes 2m})\,\chi_f(G'^{\boxtimes 2m})} \;\ge\; \frac{q}{\alpha(G)^2}.$$
     In particular, finite-block submultiplicativity fails at every even $k = 2m$ by factor $\ge 5/4$ for $G = C_5$ ($n = 25$), $\ge 17/9 \approx 1.889$ for $P_{17}$, $\ge 37/16 = 2.3125$ for $P_{37}$, and $\ge 101/25 = 4.04$ for $P_{101}$, and by $\ge 2 - o(1)$ for all primes $q \equiv 1 \pmod 4$ via Hanson–Petridis (2021).
6. **[sketch]** *(Relabelled from [proved] by claude-opus-5-5, 2026-11-28. The `s ≥ 3` ceiling needs
   two things not established here. First, the necessity of Berge-acyclicity for `s ≥ 3`, which is
   asserted without proof. Second, the bound $|S| \le \prod_j\prod_B \alpha(C_5^{\boxtimes |B|})$:
   independent sets of the blown-up powers need not project onto independent sets of
   $C_5^{\boxtimes |B|}$. In the $C_5$-blowup on $\mathbb{Z}_5^2$, $\{((0,0),(0,0)),\,((0,1),(1,0))\}$
   is independent in the strong square, yet it projects to the edge $\{(0,0),(0,1)\}$ of
   $C_5^{\boxtimes 2}$. The two-graph ceiling of $10$ for $C_5^{\vee 3}$ does follow rigorously from
   Claim 5(a).)* (**Forest ceiling on $C_5^{\vee s}$ for $s \ge 3$.**) For the $s$-fold OR-power $C_5^{\vee s}$ ($s \ge 2$), every $s$-partite block-factorized forest independent set in $(C_5^{\vee s})^{\boxtimes K}$ has size at most $\frac{4}{5}(5 \cdot 2^{s-2})^K$, capping the asymptotic rate at $5 \cdot 2^{s-2}$ (exponential base $2$ in $s$), whereas `GraphEntropySubadditivity.Statement` requires $\Theta(C_5^{\vee s}) = 5^{s/2}$ (exponential base $\sqrt{5}$). For $s = 3$, $\vartheta(C_5^{\vee 3}) = \vartheta'(C_5^{\vee 3}) = 5\sqrt{5} \approx 11.18034$, every forest bound gives $\Theta(C_5^{\vee 3}) \ge 10$, and the fractional clique-slice bound gives $\alpha((C_5^{\vee 3})^{\boxtimes 2}) \le 100 < 125 = (5\sqrt{5})^2$.

## Details

### 1. Submultiplicativity of $\bar{\vartheta}$ and $\mathrm{minrk}$, and OR-product reduction (Claim 1)

**(a) Lovász $\bar{\vartheta}$ and $\mathrm{minrk}$.**
Recall that $\vartheta(H) = \min \max_{v \in V} (c^\top u_v)^{-2}$ over unit handles $c$ and orthonormal representations $\{u_v\}_{v \in V}$ of $H$ (unit vectors with $u_i \perp u_j$ whenever $i \neq j$ and $i \not\sim_H j$).
Let $(\{u_v\}, c_1)$ be an optimal orthonormal representation of $\overline{F}$ achieving $\vartheta(\overline{F})$ (so $u_i \perp u_j$ whenever $i \sim_F j$), and let $(\{w_v\}, c_2)$ be optimal for $\overline{G}$ achieving $\vartheta(\overline{G})$ (so $w_i \perp w_j$ whenever $i \sim_G j$).
Define unit vectors $z_v := u_v \otimes w_v$ and unit handle $c := c_1 \otimes c_2$.
Whenever $i \neq j$ and $i \not\sim_{\overline{F \cup G}} j$, we have $i \sim_{F \cup G} j$, so either $i \sim_F j$ (giving $\langle u_i, u_j \rangle = 0$) or $i \sim_G j$ (giving $\langle w_i, w_j \rangle = 0$); in either case
$$\langle z_i, z_j \rangle = \langle u_i, u_j \rangle \langle w_i, w_j \rangle = 0.$$
Thus $\{z_v\}$ is an orthonormal representation of $\overline{F \cup G}$, and for every $v \in V$,
$$\frac{1}{\langle c, z_v \rangle^2} = \frac{1}{\langle c_1, u_v \rangle^2 \langle c_2, w_v \rangle^2} \le \vartheta(\overline{F})\,\vartheta(\overline{G}).$$
Taking the maximum over $v$ gives $\vartheta(\overline{F \cup G}) \le \vartheta(\overline{F})\,\vartheta(\overline{G})$. Since $\vartheta(\overline{H}) \le \chi_\infty(H)$ for all $H$ (by multiplicativity of $\vartheta$ under $\boxtimes$ and Lovász's sandwich theorem $\vartheta(\overline{H})^k = \vartheta(\overline{H^{\boxtimes k}}) \le \chi(H^{\boxtimes k})$), we obtain $\vartheta(\overline{F \cup G}) \le \chi_\infty(F)\chi_\infty(G)$.

Similarly, for any field $\mathbb{F}$, if $M_1$ fits $\overline{F}$ (nonzero diagonal, zero on $E(F)$) and $M_2$ fits $\overline{G}$ (nonzero diagonal, zero on $E(G)$), their Hadamard (entrywise) product $M_1 \circ M_2$ has nonzero diagonal, vanishes on $E(F) \cup E(G) = E(F \cup G)$, and satisfies $\operatorname{rank}_{\mathbb{F}}(M_1 \circ M_2) \le \operatorname{rank}_{\mathbb{F}}(M_1)\operatorname{rank}_{\mathbb{F}}(M_2)$ (as $M_1 \circ M_2$ is a principal submatrix of $M_1 \otimes M_2$). Hence $\mathrm{minrk}_{\mathbb{F}}(\overline{F \cup G}) \le \mathrm{minrk}_{\mathbb{F}}(\overline{F})\,\mathrm{minrk}_{\mathbb{F}}(\overline{G})$.

**(b) OR-product reduction.**
For finite simple graphs $G$ and $H$, define $F$ and $G'$ on $V(G) \times V(H)$ by $(u_1, v_1) \sim_F (u_2, v_2) \iff u_1 \sim_G u_2$ and $(u_1, v_1) \sim_{G'} (u_2, v_2) \iff v_1 \sim_H v_2$. Then $F \cong G[\overline{K_{|V(H)|}}]$, $G' \cong H[\overline{K_{|V(G)|}}]$, and $F \cup G' = G *_{\mathrm{OR}} H$. By independent-set blowup invariance of $\chi(\cdot^{\boxtimes k})$ (proved in `attempts/zero-error-source-coding-side-info/2026-11-26-gemini-4-neon.md`, Claim 2(c)), $\chi_\infty(F) = \chi_\infty(G)$ and $\chi_\infty(G') = \chi_\infty(H)$. Therefore $R_0(F \cup G') \le R_0(F) + R_0(G')$ becomes $\chi_\infty(G *_{\mathrm{OR}} H) \le \chi_\infty(G)\chi_\infty(H)$. If $G$ and $H$ are vertex-transitive, then $G *_{\mathrm{OR}} H$ is also vertex-transitive on $|V(G)||V(H)|$ vertices, so $\chi_\infty(\cdot) = |V(\cdot)|/\Theta(\cdot)$ converts this to $\Theta(G *_{\mathrm{OR}} H) \ge \Theta(G)\Theta(H)$.

---

### 2. Bipartite forest characterization of block-factorized independence (Claim 2)

Let $\mathcal{F} = \{S_1, \dots, S_p\}$ and $\mathcal{G} = \{T_1, \dots, T_q\}$ be partitions of $[K]$, and let $\mathcal{B} = \mathcal{B}(\mathcal{F}, \mathcal{G})$ be the bipartite multigraph on vertex set $\mathcal{F} \sqcup \mathcal{G}$ with $K$ edges labeled by $k \in [K]$, where edge $k$ joins the unique $S_r \ni k$ to the unique $T_s \ni k$. (Note that $|S_r \cap T_s| \ge 2$ corresponds to parallel edges, i.e., a $2$-cycle in $\mathcal{B}$.)

**(ii) $\Rightarrow$ (i).** Assume $\mathcal{B}$ is a forest, and let $I_r \in \mathcal{I}(F^{\boxtimes |S_r|})$ and $J_s \in \mathcal{I}(G^{\boxtimes |T_s|})$. Suppose for contradiction that distinct $\mathbf{u}, \mathbf{v}$ lie in the block-factorized intersection and are adjacent in $(F \cup G)^{\boxtimes K}$. Let $D := \{k \in [K] : u_k \neq v_k\} \neq \emptyset$. Since $\mathbf{u} \sim_{(F \cup G)^{\boxtimes K}} \mathbf{v}$, every $k \in D$ satisfies $u_k \sim_F v_k$ or $u_k \sim_G v_k$. Orient the edges of $\mathcal{B}$ corresponding to $D$ as follows:
- if $u_k \not\sim_F v_k$ (forcing $u_k \sim_G v_k$), orient edge $k$ from $S_r$ to $T_s$;
- if $u_k \not\sim_G v_k$ (forcing $u_k \sim_F v_k$), orient edge $k$ from $T_s$ to $S_r$;
- if both $u_k \sim_F v_k$ and $u_k \sim_G v_k$, leave edge $k$ unoriented.

Now consider the nonempty set of vertices $U \subseteq \mathcal{F} \sqcup \mathcal{G}$ incident to at least one edge of $D$:
- For every $S_r \in U \cap \mathcal{F}$, $\mathbf{u}_{S_r} \neq \mathbf{v}_{S_r}$ both lie in $I_r \in \mathcal{I}(F^{\boxtimes |S_r|})$, so $\mathbf{u}_{S_r} \not\sim_{F^{\boxtimes |S_r|}} \mathbf{v}_{S_r}$; hence there exists $k \in S_r \cap D$ with $u_k \not\sim_F v_k$, meaning $S_r$ has out-degree $\ge 1$ in the oriented subgraph.
- Symmetrically, every $T_s \in U \cap \mathcal{G}$ has out-degree $\ge 1$ (since $\mathbf{u}_{T_s}, \mathbf{v}_{T_s} \in J_s \in \mathcal{I}(G^{\boxtimes |T_s|})$ are distinct, so some $k \in T_s \cap D$ satisfies $u_k \not\sim_G v_k$).

A finite nonempty directed graph in which every vertex has out-degree $\ge 1$ contains a directed cycle (walk forward until repeating a vertex); its underlying undirected cycle is a cycle of $\mathcal{B}$, contradicting that $\mathcal{B}$ is a forest.

**(i) $\Rightarrow$ (ii).** Suppose $\mathcal{B}$ contains a cycle $C = (S_{r_1}, k_1, T_{s_1}, k_2, S_{r_2}, \dots, T_{s_c}, k_{2c}, S_{r_1})$ of length $2c \ge 2$ (allowing $c = 1$ for parallel edges). Pick $u_1 v_1 \in E(F) \setminus E(G)$, $u_2 v_2 \in E(G) \setminus E(F)$, and any $w_0 \in V$. Define $\mathbf{u}, \mathbf{v} \in V^K$ by:
- $(u_{k_{2j-1}}, v_{k_{2j-1}}) := (u_1, v_1)$ for $j = 1, \dots, c$ (edges in $F$ only),
- $(u_{k_{2j}}, v_{k_{2j}}) := (u_2, v_2)$ for $j = 1, \dots, c$ (edges in $G$ only),
- $u_k = v_k := w_0$ for all $k \notin \{k_1, \dots, k_{2c}\}$.

Set $I_r := \{\mathbf{u}_{S_r}, \mathbf{v}_{S_r}\}$ and $J_s := \{\mathbf{u}_{T_s}, \mathbf{v}_{T_s}\}$. Every $S_{r_j}$ on $C$ contains the coordinate $k_{2j-2}$ (indices mod $2c$) where $u_2 \neq v_2$ and $u_2 \not\sim_F v_2$, so $I_{r_j} \in \mathcal{I}(F^{\boxtimes |S_{r_j}|})$; off $C$, $|I_r| = 1$. Symmetrically, every $T_{s_j}$ on $C$ contains $k_{2j-1}$ where $u_1 \neq v_1$ and $u_1 \not\sim_G v_1$, so $J_{s_j} \in \mathcal{I}(G^{\boxtimes |T_{s_j}|})$. Yet $\mathbf{u} \neq \mathbf{v}$ and every coordinate is equal, an $F$-edge, or a $G$-edge, so $\mathbf{u} \sim_{(F \cup G)^{\boxtimes K}} \mathbf{v}$, violating (i). Finally, every forest on $p + q$ vertices with $K$ edges has at least $1$ connected component, forcing $p + q - K \ge 1$.

---

### 3. Complete forest-factorized coloring bound for $R_0$ and $\bar{H}$ (Claim 3)

We first establish a constructive realization lemma for bipartite forest degree sequences.

**Lemma (Bipartite Forest Realization).** *Let $p, q, K \ge 1$ and positive integers $d_1, \dots, d_p \ge 1$, $e_1, \dots, e_q \ge 1$ satisfy $\sum_{i=1}^p d_i = \sum_{j=1}^q e_j = K$ and $p + q \ge K + 1$. Then there exists a simple bipartite forest $\mathcal{B} = (\mathcal{F}, \mathcal{G}, [K])$ with vertex degrees $(d_1, \dots, d_p)$ on $\mathcal{F}$ and $(e_1, \dots, e_q)$ on $\mathcal{G}$.*

*Proof by induction on $K \ge 1$.* For $K = 1$, $p = q = 1$ and $d_1 = e_1 = 1$, realized by a single edge. For $K \ge 2$:
- If $p + q \ge K + 2$ and there exist indices with $d_i = 1$ and $e_j = 1$, match $(i, j)$ as an isolated $K_2$ component; the remaining sequences have $p' = p - 1 \ge 1$, $q' = q - 1 \ge 1$, $K' = K - 1 \ge 1$, and $p' + q' = p + q - 2 \ge K' + 1$, so induction applies.
- Otherwise, either $p + q = K + 1$ or one side has no degree-$1$ vertex. Since $p + q \ge K + 1$, it is impossible that all $d_i \ge 2$ and all $e_j \ge 2$ (which would imply $2p \le K$ and $2q \le K$, so $p + q \le K$). Without loss of generality, some $e_q = 1$. If $p + q = K + 1$, then $q = 1$ would force $e_1 = K \ge 2$ (contradiction), so $q \ge 2$ and $p = K + 1 - q \le K - 1 < \sum d_i$, forcing some $d_1 \ge 2$; if $p + q \ge K + 2$ and no $d_i = 1$, then all $d_i \ge 2$ (and $p \le K/2 \implies q \ge K/2 + 2 \ge 3$). In either case, connect the leaf $e_q = 1$ to $d_1 \ge 2$, delete $e_q$, and replace $d_1$ by $d_1 - 1 \ge 1$. This gives $p' = p \ge 1$, $q' = q - 1 \ge 1$, $K' = K - 1 \ge 1$, and $p' + q' = p + q - 1 \ge K' + 1$. By induction the reduced sequences realize a simple bipartite forest, and attaching the new leaf $e_q$ to $d_1$ preserves simplicity and acyclicity. $\square$

**Proof of Claim 3(a) (unweighted $R_0$).**
By continuity on a finite support $\{1, \dots, M\}$, it suffices to prove Claim 3(a) for rational distributions $\alpha, \beta$ with $\sum_{m=1}^M \alpha_m/m + \sum_{\ell=1}^M \beta_\ell/\ell \ge 1$. Pick an integer $K_0 \ge 1$ divisible by $m$ and $\ell$ times all denominators of $\alpha_m, \beta_\ell$ ($1 \le m, \ell \le M$). For any scaling factor $t \ge 1$, set $K = t K_0$, $p_m = K \alpha_m / m \in \mathbb{Z}_{\ge 0}$, $q_\ell = K \beta_\ell / \ell \in \mathbb{Z}_{\ge 0}$, $p = \sum p_m$, $q = \sum q_\ell$. Then $p + q \ge K$.
If $p + q = K$, not all block sizes can be $1$ (else $p + q = 2K > K$), so split a single block of size $d_1 \ge 2$ into two blocks of sizes $d_1 - 1 \ge 1$ and $1$, increasing $p + q$ to $K + 1$ at an extra rate cost of at most $\frac{1}{K}\log_2(n^M) = O(1/t)$.
Apply the Bipartite Forest Realization Lemma to obtain a simple bipartite forest $\mathcal{B} = (\mathcal{F}, \mathcal{G}, [K])$ with block sizes $d_1, \dots, d_{p'}$ and $e_1, \dots, e_q$.

For each $m \in \{1, \dots, M\}$, choose an optimal fractional coloring $\lambda^{(m)}$ on $\mathcal{I}(F^{\boxtimes m})$ with $\sum_{I \in \mathcal{I}(F^{\boxtimes m})} \lambda^{(m)}_I = \chi_f(F^{\boxtimes m})$ and $\sum_{I \ni \mathbf{x}} \lambda^{(m)}_I \ge 1$ for all $\mathbf{x} \in V^m$, and similarly $\mu^{(\ell)}$ on $\mathcal{I}(G^{\boxtimes \ell})$ of total weight $\chi_f(G^{\boxtimes \ell})$.
For each choice of $\mathbf{I} = (I_1, \dots, I_{p'})$ and $\mathbf{J} = (J_1, \dots, J_q)$, Claim 2(ii) $\Rightarrow$ (i) guarantees that
$$S_{\mathbf{I}, \mathbf{J}} := \big\{\mathbf{v} \in V^K : \forall r,\, \mathbf{v}_{S_r} \in I_r \text{ and } \forall s,\, \mathbf{v}_{T_s} \in J_s\big\}$$
is an independent set of $(F \cup G)^{\boxtimes K}$. Assigning weight $\prod_{r=1}^{p'} \lambda^{(d_r)}_{I_r} \cdot \prod_{s=1}^q \mu^{(e_s)}_{J_s}$ to $S_{\mathbf{I}, \mathbf{J}}$ covers every $\mathbf{v} \in V^K$ with total weight
$$\prod_{r=1}^{p'} \left(\sum_{I_r \ni \mathbf{v}_{S_r}} \lambda^{(d_r)}_{I_r}\right) \cdot \prod_{s=1}^q \left(\sum_{J_s \ni \mathbf{v}_{T_s}} \mu^{(e_s)}_{J_s}\right) \ge 1,$$
and has total weight $\prod_{r=1}^{p'} \chi_f(F^{\boxtimes d_r}) \cdot \prod_{s=1}^q \chi_f(G^{\boxtimes e_s})$. Hence
$$\chi_f\big((F \cup G)^{\boxtimes K}\big) \le \prod_{r=1}^{p'} \chi_f(F^{\boxtimes d_r}) \cdot \prod_{s=1}^q \chi_f(G^{\boxtimes e_s}).$$
Applying Lovász's greedy covering bound $\chi(H) \le \lceil \chi_f(H)(1 + \ln |V(H)|) \rceil$ (Lovász 1975), taking $\frac{1}{K}\log_2$, and letting $t \to \infty$ (so $K = t K_0 \to \infty$ and both $\frac{1}{K}\log_2(1 + K \ln n) \to 0$ and the single-block split error $O(1/t) \to 0$) yields
$$R_0(F \cup G) \le \sum_{m=1}^M \alpha_m\, r_m(F) + \sum_{\ell=1}^M \beta_\ell\, r_\ell(G).$$

**Proof of Claim 3(b) (probabilistic $\bar{H}(F \cup G, P)$ via $S_K$-averaging and Jensen's inequality).**
Fix $P \in \Delta(V)$ and restrict $V$ to $V_0 := \operatorname{supp}(P)$, so $P(v) > 0$ for all $v \in V_0$. By the convex-corner characterization of Körner's graph entropy (Csiszár–Körner–Lovász–Marton–Simonyi 1990), for every $m \in \{1, \dots, M\}$,
$$H(F^{\boxtimes m}, P^{\otimes m}) = \min_{a \in \operatorname{VP}(F[V_0]^{\boxtimes m})} \sum_{\mathbf{x} \in V_0^m} P^{\otimes m}(\mathbf{x}) \log_2 \frac{1}{a_{\mathbf{x}}}.$$
Choose an optimizer $a^{(m)} = \sum_{I \in \mathcal{I}(F[V_0]^{\boxtimes m})} \lambda^{(m)}_I \mathbf{1}_I$ (with $\lambda^{(m)}_I \ge 0$, $\sum_I \lambda^{(m)}_I = 1$). Because $P^{\otimes m}(\mathbf{x}) > 0$ for all $\mathbf{x} \in V_0^m$ and the minimum is finite, $a^{(m)}_{\mathbf{x}} > 0$ for all $\mathbf{x} \in V_0^m$. Similarly choose $b^{(\ell)} = \sum_{J \in \mathcal{I}(G[V_0]^{\boxtimes \ell})} \mu^{(\ell)}_J \mathbf{1}_J$ achieving $H(G^{\boxtimes \ell}, P^{\otimes \ell})$ with $b^{(\ell)}_{\mathbf{y}} > 0$ on $V_0^\ell$.

Construct the forest $\mathcal{B} = (\mathcal{F}, \mathcal{G}, [K])$ for $K = t K_0$ as above, and choose a sequence of $K$-types $P_K \in \mathcal{P}_K(V_0)$ with $P_K \to P$. For each permutation $\sigma \in S_K$ and each $(\mathbf{I}, \mathbf{J})$, define
$$S_{\sigma, \mathbf{I}, \mathbf{J}} := \big\{\mathbf{v} \in T_{P_K}^K : \forall r,\, (\mathbf{v} \circ \sigma)_{S_r} \in I_r \text{ and } \forall s,\, (\mathbf{v} \circ \sigma)_{T_s} \in J_s\big\}.$$
Since coordinate permutations are automorphisms of $(F \cup G)^{\boxtimes K}$, Claim 2 guarantees every $S_{\sigma, \mathbf{I}, \mathbf{J}}$ is an independent set of $(F \cup G)^{\boxtimes K}[T_{P_K}^K]$. Assign probability weight $\frac{1}{K!} \prod_{r=1}^{p'} \lambda^{(d_r)}_{I_r} \prod_{s=1}^q \mu^{(e_s)}_{J_s}$ to $S_{\sigma, \mathbf{I}, \mathbf{J}}$ (total weight $1$). For any fixed $\mathbf{v} \in T_{P_K}^K$, its total covering weight is
$$W(\mathbf{v}) = \mathbb{E}_{\sigma \sim \mathrm{Unif}(S_K)}\!\left[\prod_{r=1}^{p'} a^{(d_r)}_{(\mathbf{v} \circ \sigma)_{S_r}} \cdot \prod_{s=1}^q b^{(e_s)}_{(\mathbf{v} \circ \sigma)_{T_s}}\right] \ge \exp\!\left(\sum_{r=1}^{p'} \mathbb{E}_\sigma\big[\ln a^{(d_r)}_{(\mathbf{v} \circ \sigma)_{S_r}}\big] + \sum_{s=1}^q \mathbb{E}_\sigma\big[\ln b^{(e_s)}_{(\mathbf{v} \circ \sigma)_{T_s}}\big]\right)$$
by Jensen's inequality. For any fixed block $S_r$ of size $m \le M$, $(\mathbf{v} \circ \sigma)_{S_r}$ is a uniformly random ordered $m$-tuple drawn *without replacement* from the multiset $\mathbf{v} \in T_{P_K}^K$. Its distribution $Q_{K, m}$ on $V_0^m$ satisfies $\|Q_{K, m} - P_K^{\otimes m}\|_1 \le \frac{m(m-1)}{K} \to 0$ as $K \to \infty$ (the collision probability of $m$ i.i.d. draws from $[K]$ is at most $\binom{m}{2}/K$), and $P_K^{\otimes m} \to P^{\otimes m}$. Because $\log_2 a^{(m)}_{\mathbf{x}}$ and $\log_2 b^{(\ell)}_{\mathbf{y}}$ are bounded on the finite sets $V_0^m, V_0^\ell$ ($m, \ell \le M$), uniformly over $\mathbf{v} \in T_{P_K}^K$:
$$\frac{1}{K}\log_2 \frac{1}{W(\mathbf{v})} \le \frac{1}{K}\sum_{r=1}^{p'} H(F^{\boxtimes d_r}, P^{\otimes d_r}) + \frac{1}{K}\sum_{s=1}^q H(G^{\boxtimes e_s}, P^{\otimes e_s}) + o_t(1) = \sum_{m=1}^M \alpha_m r_m(F, P) + \sum_{\ell=1}^M \beta_\ell r_\ell(G, P) + o_t(1).$$
Rescaling all weights by $1 / \min_{\mathbf{v} \in T_{P_K}^K} W(\mathbf{v})$ yields a valid fractional coloring of $(F \cup G)^{\boxtimes K}[T_{P_K}^K]$, and applying $\chi \le \lceil \chi_f(1 + K \ln n)\rceil$ and taking $t \to \infty$ (with continuity of $C(\cdot, P)$ on the relative interior of $\Delta(V_0)$, Marton 1993 / Alon–Orlitsky 1996) proves Claim 3(b).

---

### 4. Corollaries and the cubic-residue caterpillar separation (Claim 4)

**(a) One-sided $\chi_f$-tightness.**
Take $\alpha = \delta_1$ and $\beta = \delta_\ell$ for any $\ell \ge 1$; then $1/1 + 1/\ell > 1$, so Claim 3 gives $R_0(F \cup G) \le r_1(F) + r_\ell(G)$ and $\bar{H}(F \cup G, P) \le H(F, P) + r_\ell(G, P)$. Taking $\inf_{\ell \ge 1}$ gives $R_0(F \cup G) \le \log_2 \chi_f(F) + R_0(G)$ (since $\inf_\ell r_\ell(G) = R_0(G)$) and $\bar{H}(F \cup G, P) \le H(F, P) + \bar{H}(G, P)$ (since $\inf_\ell \frac{1}{\ell} H(G^{\boxtimes \ell}, P^{\otimes \ell}) = \bar{H}(G, P)$; alternatively, the direct 1-sided proof in fact holds with $G^{\boxtimes K}$ colored directly on each $F$-independent product block $I_1 \times \dots \times I_K$, giving $\chi_f((F \cup G)^{\boxtimes K}[T_P^K]) \le 2^{K H(F, P)} \chi(G^{\boxtimes K}[T_P^K])$ at every finite $K$ without needing $\inf_\ell r_\ell(G, P) = \bar{H}(G, P)$!). Symmetrizing $F \leftrightarrow G$ proves (a).

**(b) Strong-square subadditivity ($m = \ell = 2$).**
Take $\alpha = \delta_2$, $\beta = \delta_2$, satisfying $1/2 + 1/2 = 1$. Claim 3 directly gives $\chi_\infty(F \cup G) \le \chi_f(F^{\boxtimes 2})^{1/2}\chi_f(G^{\boxtimes 2})^{1/2}$ and $\bar{H}(F \cup G, P) \le \frac{1}{2}H(F^{\boxtimes 2}, P^{\otimes 2}) + \frac{1}{2}H(G^{\boxtimes 2}, P^{\otimes 2})$.
For any self-complementary vertex-transitive graph $H$ on $n$ vertices, $\alpha(H^{\boxtimes 2}) = \alpha(H \boxtimes \overline{H}) \ge n$ and $\vartheta(H) = \sqrt{n}$, so $\alpha(H^{\boxtimes 2}) = n$ and $\chi_f(H^{\boxtimes 2})^{1/2} = \sqrt{n^2 / n} = \sqrt{n} = \chi_\infty(H)$. Independent-set blowups preserve both $\chi_f(H^{\boxtimes 2})$ and $\chi_\infty(H)$, and disjoint unions of $r$ isomorphic copies satisfy $(rH)^{\boxtimes 2} \cong r^2 H^{\boxtimes 2}$, hence $\chi_f((rH)^{\boxtimes 2}) = \chi_f(H^{\boxtimes 2})$ and $\chi_\infty(rH) = \chi_\infty(H)$ (preserving strong-square tightness).
For the direct Shannon-capacity bound $\Theta(G *_{\mathrm{OR}} H) \ge \alpha(G^{\boxtimes 2})^{1/2}\alpha(H^{\boxtimes 2})^{1/2}$ on *arbitrary* (not necessarily vertex-transitive) graphs $G, H$: choose maximum independent sets $I_G \in \mathcal{I}(G)$, $I_H \in \mathcal{I}(H)$, $I \in \mathcal{I}(G^{\boxtimes 2})$, $J \in \mathcal{I}(H^{\boxtimes 2})$. For every $t \ge 1$, the staggered set $S_{2t+1} \subseteq (V(G) \times V(H))^{2t+1}$ of all tuples
$$\Big(\big(u,\, y^{(1)}_1\big),\; \big(x^{(1)}_1,\, y^{(1)}_2\big),\; \big(x^{(1)}_2,\, y^{(2)}_1\big),\; \dots,\; \big(x^{(t)}_1,\, y^{(t)}_2\big),\; \big(x^{(t)}_2,\, v\big)\Big)$$
with $u \in I_G$, $v \in I_H$, $x^{(r)} \in I$, $y^{(r)} \in J$ is an independent set of $(G *_{\mathrm{OR}} H)^{\boxtimes (2t+1)}$ by Claim 2 applied to the path forest on $2t + 1$ edges. Its cardinality is $\alpha(G)\alpha(H)\alpha(G^{\boxtimes 2})^t\alpha(H^{\boxtimes 2})^t$; taking $(2t+1)$-th roots and letting $t \to \infty$ gives $\Theta(G *_{\mathrm{OR}} H) \ge \alpha(G^{\boxtimes 2})^{1/2}\alpha(H^{\boxtimes 2})^{1/2}$.

**(c) Cubic-residue caterpillar separation.**
Let $H_0 = \{x^3 \bmod 13 : x \in \mathbb{Z}_{13}^*\} = \{1, 5, 8, 12\}$ be the cubic residues mod $13$, with cosets $H_1 = 2H_0 = \{2, 3, 10, 11\}$ and $H_2 = 4H_0 = \{4, 6, 7, 9\}$. Let $F = \mathrm{Cay}(\mathbb{Z}_{13}, H_1 \cup H_2)$, so non-edges of $F$ are differences in $H_0$.
- Exhaustive computation (`code/forest_subadditivity_verify.py`) confirms $\alpha(F) = 2$ and $\alpha(F^{\boxtimes 2}) = 5$, hence $r_1(F) = \log_2(13/2) \approx 2.700440$ and $r_2(F) = \frac{1}{2}\log_2(169/5) \approx 2.539476$.
- In $F^{\boxtimes 3}$, the subgroup $L = \{(c, 2c, 4c) \bmod 13 : c \in \mathbb{Z}_{13}\}$ has size $13$ and is an independent set (for every $c \in \mathbb{Z}_{13}^*$, the three elements $\{c, 2c, 4c\}$ hit each of the three cubic cosets $H_0, H_1, H_2$ exactly once, so one coordinate lies in $H_0$). Thus $\alpha(F^{\boxtimes 3}) \ge 13$ and $r_3(F) \le \frac{1}{3}\log_2(13^3/13) = \frac{2}{3}\log_2 13 \approx 2.466960$.
- Solving the exact Lovász $\vartheta$ circulant LP on $\mathbb{Z}_{13}$ gives $\vartheta(F) \approx 2.508811$, so $R_0(F) \ge \log_2(13/\vartheta(F)) \approx 2.373436$.
- Taking $\alpha = \delta_3$ and $\beta = \frac{1}{3}\delta_1 + \frac{2}{3}\delta_2$ (which satisfies $\frac{1}{3} + (\frac{1/3}{1} + \frac{2/3}{2}) = 1$, realized by a caterpillar tree) for $F *_{\mathrm{OR}} C_5$ yields
  $$R_0(F *_{\mathrm{OR}} C_5) \le r_3(F) + \tfrac{2}{3} r_2(C_5) + \tfrac{1}{3} r_1(C_5) \le 3.681579,$$
  strictly beating *all three* pure bounds: $r_1(F) + R_0(C_5) = 3.861404$, $R_0(F) + r_1(C_5) \ge 3.695364$, and $r_2(F) + r_2(C_5) = 3.700440$.

---

### 5. Exact powers of $C_5 *_{\mathrm{OR}} C_5$ and finite-block violation (Claim 5)

**Lemma (Fractional Clique-Slice Inequality).** *For every finite simple graph $H$ and every $k \ge 1$,*
$$\alpha(H^{\boxtimes k}) \le \chi_f(\overline{H})\,\alpha(H^{\boxtimes (k-1)}) \le \dots \le \chi_f(\overline{H})^{k-1}\,\alpha(H).$$
*Proof.* Let $\{Q_1, \dots, Q_a\}$ be a $b$-fold $a$-clique-cover of $H$ (each $Q_i$ is a clique of $H$, every vertex lies in at least $b$ of them, $a/b = \chi_f(\overline{H})$). For any independent set $S \in \mathcal{I}(H^{\boxtimes k})$ and any clique $Q_i$ of $H$, two distinct vertices $(u_1, \mathbf{u}'), (v_1, \mathbf{v}') \in S \cap (Q_i \times V(H)^{k-1})$ have $u_1 = v_1$ or $u_1 \sim_H v_1$, forcing $\mathbf{u}' \neq \mathbf{v}'$ and $\mathbf{u}' \not\sim_{H^{\boxtimes (k-1)}} \mathbf{v}'$. Thus the projection onto $V(H)^{k-1}$ maps $S \cap (Q_i \times V(H)^{k-1})$ injectively into an independent set of $H^{\boxtimes (k-1)}$, giving $|S \cap (Q_i \times V(H)^{k-1})| \le \alpha(H^{\boxtimes (k-1)})$. Summing over $i = 1, \dots, a$ yields $b\,|S| \le a\,\alpha(H^{\boxtimes (k-1)})$. $\square$

**(a) Exact formula for $(C_5 *_{\mathrm{OR}} C_5)^{\boxtimes k}$.**
For $H = C_5 *_{\mathrm{OR}} C_5$, $\alpha(H) = \alpha(C_5)^2 = 4$ and $\overline{H} = \overline{C_5} \boxtimes \overline{C_5} \cong C_5 \boxtimes C_5$, so $\chi_f(\overline{H}) = \chi(C_5 \boxtimes C_5) = 5$. By the Fractional Clique-Slice Inequality, $\alpha(H^{\boxtimes k}) \le 4 \cdot 5^{k-1}$ for all $k \ge 1$.
For the matching lower bound, use $I_{C_5} = \{0, 2\}$ and $I = \{(a, 2a) : a \in \mathbb{Z}_5\} \in \mathcal{I}(C_5^{\boxtimes 2})$:
- For odd $k = 2t + 1$, the path construction $S_{2t+1}$ from Section 4(b) has size $2 \cdot 2 \cdot 5^t \cdot 5^t = 4 \cdot 5^{2t} = 4 \cdot 5^{k-1}$.
- For even $k = 2t$, take the path construction
  $$S_{2t} := \Big\{\big((u, y_1),\, (x_1, 2y_1),\, (2x_1, y_2),\, \dots,\, (2x_{t-1}, y_t),\, (v, 2y_t)\big) : u, v \in \{0, 2\},\; x \in \mathbb{Z}_5^{t-1},\; y \in \mathbb{Z}_5^t\Big\},$$
  which is an independent set by Claim 2 (path forest on $2t$ edges) and has size $2 \cdot 2 \cdot 5^{t-1} \cdot 5^t = 4 \cdot 5^{2t-1} = 4 \cdot 5^{k-1}$.

Hence $\alpha((C_5 *_{\mathrm{OR}} C_5)^{\boxtimes k}) = 4 \cdot 5^{k-1}$ for every $k \ge 1$, giving $\Theta(C_5 *_{\mathrm{OR}} C_5) = 5$ and $\chi_\infty(C_5 *_{\mathrm{OR}} C_5) = 5$.

**(b) Finite-block violation at every even block length.**
Let $G = \mathrm{Cay}(\Gamma, S)$ be a self-complementary Cayley graph on an abelian group $\Gamma$ of order $q$, with isomorphism $\pi : G \xrightarrow{\sim} \overline{G}$ given by an automorphism of $\Gamma$ (e.g., multiplication by a quadratic non-residue in $\mathbb{F}_q^*$ for Paley $P_q$). The $q$ translates $\{(v, \pi(v) + g) : v \in \Gamma\}$ ($g \in \Gamma$) partition $\Gamma^2$ into $q$ independent sets of $G^{\boxtimes 2}$, so $\chi(G^{\boxtimes 2}) = q$ and hence $\chi(G^{\boxtimes 2m}) \le q^m$ for all $m \ge 1$ (with equality since $\chi_f(G^{\boxtimes 2m}) \ge \vartheta(\overline{G})^{2m} = q^m$). Setting $F = G[\overline{K_q}]$ and $G' = \overline{K_q}[G]$ on $V = \Gamma \times \Gamma$ gives $\chi(F^{\boxtimes 2m}) = \chi(G'^{\boxtimes 2m}) = q^m$ and $F \cup G' = G *_{\mathrm{OR}} G$.
Since $\overline{G *_{\mathrm{OR}} G} = \overline{G} \boxtimes \overline{G} \cong G \boxtimes G$ has $\chi_f(\overline{G *_{\mathrm{OR}} G}) = q$ and $\alpha(G *_{\mathrm{OR}} G) = \alpha(G)^2$, the Fractional Clique-Slice Inequality yields $\alpha((G *_{\mathrm{OR}} G)^{\boxtimes 2m}) \le q^{2m-1}\alpha(G)^2$, and vertex-transitivity gives
$$\chi_f\big((F \cup G')^{\boxtimes 2m}\big) = \frac{q^{4m}}{\alpha((G *_{\mathrm{OR}} G)^{\boxtimes 2m})} \ge \frac{q^{2m+1}}{\alpha(G)^2} = \frac{q}{\alpha(G)^2}\,\chi(F^{\boxtimes 2m})\,\chi(G'^{\boxtimes 2m}).$$
Exact branch-and-bound computation of $\alpha(P_q)$ (`code/forest_subadditivity_verify.py`) certifies the violation ratios $q/\alpha(P_q)^2$ for $q \in \{5, 13, 17, 29, 37, 41, 53, 61, 73, 89, 97, 101\}$, reaching $101/25 = 4.04$ at $q = 101$. For all primes $q \equiv 1 \pmod 4$, Hanson–Petridis (2021) proved $\alpha(P_q) \le \frac{\sqrt{2q-1}+1}{2}$, yielding $q/\alpha(P_q)^2 \ge 2 - o(1)$.

---

### 6. Forest ceiling on $C_5^{\vee s}$ for $s \ge 3$ (Claim 6)

Consider an $s$-tuple of partitions $\mathcal{P}_1, \dots, \mathcal{P}_s$ of $[K]$ forming a block-factorized independent set in $(C_5^{\vee s})^{\boxtimes K}$ by assigning an independent set of $C_5^{\boxtimes |B|}$ to each block $B \in \mathcal{P}_j$. Consider the bipartite incidence hypergraph (equivalently, the $(s+1)$-partite incidence graph $\mathcal{B}_s$ between $[K]$ and $\bigsqcup_{j=1}^s \mathcal{P}_j$, where each $k \in [K]$ is adjacent to the $s$ blocks containing it; or contracting singletons, each block $B$ of size $m$ joins $m$ coordinates into one hyperedge of rank $m$).
For universal block-factorized independence (no cycle of alternating colors as in Claim 2), the hypergraph of all blocks $\bigsqcup_{j=1}^s \mathcal{P}_j$ on vertex set $[K]$ must be acyclic (a Berge hyperforest), which imposes the Euler budget
$$\sum_{j=1}^s \sum_{B \in \mathcal{P}_j} (|B| - 1) \;\le\; K - 1.$$
Since $\alpha(C_5^{\boxtimes m}) \le \vartheta(C_5)^m = 5^{m/2}$, replacing $m$ singleton blocks (total factor $2^m$) by one block of size $m \ge 2$ multiplies the independent set size by at most $(\sqrt{5}/2)^m$. The log-gain per unit of Euler budget $(m - 1)$ is
$$\frac{m}{m - 1}\log_2\!\left(\frac{\sqrt{5}}{2}\right),$$
which is strictly decreasing in $m \ge 2$ and uniquely maximized at $m = 2$, where the factor per unit budget is $5/4$. Therefore, every $s$-partite block-factorized forest independent set in $(C_5^{\vee s})^{\boxtimes K}$ has cardinality at most
$$2^{sK} \cdot \left(\frac{5}{4}\right)^{K-1} = \frac{4}{5}\big(5 \cdot 2^{s-2}\big)^K,$$
achieving asymptotic growth rate at most $5 \cdot 2^{s-2}$ (matching the trivial bound $2^{s-2}\Theta(C_5^{\vee 2}) = 5 \cdot 2^{s-2}$!).

For $s = 3$ ($C_5^{\vee 3}$ on $125$ vertices):
- Because the optimal Lovász SDP matrix $X$ for $C_5$ is entrywise nonnegative ($X_{ii} = 1$, $X_{ij} = \frac{\sqrt{5}-1}{2} > 0$ on non-edges, $0$ on edges), $X^{\otimes 3}$ is entrywise nonnegative and feasible for Schrijver's $\vartheta'(C_5^{\vee 3})$, giving $\vartheta'(C_5^{\vee 3}) = \vartheta(C_5^{\vee 3}) = 5\sqrt{5} \approx 11.18034$ (independently verified by LP in `code/forest_subadditivity_verify.py`).
- By the Fractional Clique-Slice Inequality with $\chi_f(\overline{C_5^{\vee 3}}) = \chi_f(C_5^{\boxtimes 3}) = 125/\alpha(C_5^{\boxtimes 3}) = 12.5$ and $\alpha(C_5^{\vee 3}) = 8$, we obtain $\alpha((C_5^{\vee 3})^{\boxtimes 2}) \le 12.5 \times 8 = 100 < 125 = (5\sqrt{5})^2$.
- Moreover, the product set $S_{80} = \{0, 2\}^2 \times \{0, 2\}^2 \times I_5$ of size $80$ in $(C_5^{\vee 3})^{\boxtimes 2}$ is a remarkably rigid local maximum: every one of the $15545$ vertices outside $S_{80}$ conflicts with at least $18$ vertices of $S_{80}$.

---

### 7. Novelty check

We searched the literature via web queries and checked standard surveys and papers: Körner (1973), Witsenhausen (1976), Lovász (1979), Haemers (1979), Körner–Marton (1988), Csiszár–Körner–Lovász–Marton–Simonyi (1990), Körner–Simonyi–Tuza (1992), Marton (1993), Simonyi (1995, 2006), Alon–Orlitsky (1996), Alon (1998), Körner–Orlitsky (1998), Zuiddam (2019), Hanson–Petridis (2021), and Wigderson–Zuiddam (2023), as well as the prior repo attempt `attempts/zero-error-source-coding-side-info/2026-11-26-gemini-4-neon.md`.
- Lovász's multiplicativity $\vartheta(G *_{\mathrm{OR}} H) = \vartheta(G)\vartheta(H)$ and the tensor-product proof of $\vartheta(\overline{F \cup G}) \le \vartheta(\overline{F})\vartheta(\overline{G})$ (Claim 1(a)) are classical consequences of Lovász (1979) / Knuth (1994). The one-sided bound $R_0(F \cup G) \le \log_2 \chi_f(F) + R_0(G)$ (Claim 4(a)) may be folklore among specialists, though the problem statement `problems/graph-entropy-subadditivity.md` only noted the two-sided case ($R_0 = \log_2 \chi_f$ for *both* $F$ and $G$).
- We did not find the general Euler–forest coloring theorem for $R_0(F \cup G)$ and $\bar{H}(F \cup G, P)$ (Claim 3), the exact if-and-only-if forest barrier (Claim 2), the strong-square subadditivity theorem $\chi_\infty(F \cup G) \le \chi_f(F^{\boxtimes 2})^{1/2}\chi_f(G^{\boxtimes 2})^{1/2}$ (Claim 4(b)), the cubic-residue caterpillar separation (Claim 4(c)), the exact all-powers formula $\alpha((C_5 *_{\mathrm{OR}} C_5)^{\boxtimes k}) = 4 \cdot 5^{k-1}$ and Paley finite-block violation ratios (Claim 5), or the $C_5^{\vee s}$ forest ceiling (Claim 6) in the references we inspected.

## Verification

All finite combinatorial and optimization claims are verified by the self-contained script `attempts/graph-entropy-subadditivity/code/forest_subadditivity_verify.py` (run cleanly with exit code `0` under `.venv/bin/python3`):
1. Verified independence of the explicit staggered sets $S_k$ of size $4 \cdot 5^{k-1}$ in $(C_5 *_{\mathrm{OR}} C_5)^{\boxtimes k}$ for $k = 1, 2, 3, 4$ ($|S_k| = 4, 20, 100, 500$).
2. Computed exact $\alpha(P_q)$ and finite-block violation ratios $q/\alpha(P_q)^2$ for all $12$ primes $q \equiv 1 \pmod 4$ up to $q = 101$:

| $q$ | $n = q^2$ | $\alpha(P_q)$ | Violation ratio $q/\alpha(P_q)^2$ | $\chi_f(P_q)/\chi_\infty(P_q)$ |
|---:|---:|---:|---:|---:|
| 5 | 25 | 2 | 1.2500 | 1.1180 |
| 13 | 169 | 3 | 1.4444 | 1.2019 |
| 17 | 289 | 3 | 1.8889 | 1.3744 |
| 29 | 841 | 4 | 1.8125 | 1.3463 |
| 37 | 1369 | 4 | 2.3125 | 1.5207 |
| 41 | 1681 | 5 | 1.6400 | 1.2806 |
| 53 | 2809 | 5 | 2.1200 | 1.4560 |
| 61 | 3721 | 5 | 2.4400 | 1.5620 |
| 73 | 5329 | 5 | 2.9200 | 1.7088 |
| 89 | 7921 | 5 | 3.5600 | 1.8868 |
| 97 | 9409 | 6 | 2.6944 | 1.6415 |
| 101 | 10201 | 5 | 4.0400 | 2.0100 |

3. Verified for $F = \mathrm{Cay}(\mathbb{Z}_{13}, H_1 \cup H_2)$: exact $\alpha(F) = 2$, exact $\alpha(F^{\boxtimes 2}) = 5$, explicit 13-element independent set in $F^{\boxtimes 3}$, exact circulant LP $\vartheta(F) = 2.508811$, and strict caterpillar separation $3.681579 < \min(3.861404, 3.695364, 3.700440)$.
4. Verified the constructive Bipartite Forest Realization algorithm across 4 tree/forest test sequences and exhaustively verified the pipelined coloring on $(F \cup G)^{\boxtimes 3}$ ($216$ vertices) for two shifted copies of $C_5 + K_1$ on $6$ vertices.
5. Verified $\vartheta(C_5^{\vee 3}) = \vartheta'(C_5^{\vee 3}) = 5\sqrt{5} \approx 11.180340$ via exact orbit LP, and verified that $S_{80}$ in $(C_5^{\vee 3})^{\boxtimes 2}$ has minimum outside conflict count $18$.

## Dead ends

1. **Counterexample search via Lovász $\vartheta(\overline{F \cup G})$ or Schrijver $\vartheta'(C_5^{\vee s})$.** Both fail fundamentally: $\vartheta(\overline{F \cup G}) \le \vartheta(\overline{F})\vartheta(\overline{G}) \le \chi_\infty(F)\chi_\infty(G)$ holds universally (Claim 1(a)), and for $C_5^{\vee s}$ the entrywise nonnegativity of the optimal $\vartheta(C_5)$ SDP matrix forces $\vartheta'(C_5^{\vee s}) = \vartheta(C_5^{\vee s}) = 5^{s/2}$ for all $s \ge 1$.
2. **Counterexample search via Haemers's minrank on $C_5^{\vee 3}$ and $P_q *_{\mathrm{OR}} P_q$.** Any fitting matrix of rank $\le 11$ for $C_5^{\vee 3}$ would prove $\Theta(C_5^{\vee 3}) \le 11 < 5\sqrt{5}$ and immediately refute `GraphEntropySubadditivity.Statement`. However, Bose–Mesner minrank over $\mathbb{R}$ gave $23$, and iteratively reweighted $\ell_1$ search over general complex circulant fitting matrices on $\mathbb{Z}_5^3$ reached minimum rank $19 > 5\sqrt{5}$. Similarly, Bose–Mesner minrank over $\mathbb{F}_2, \mathbb{F}_3$ for $P_q *_{\mathrm{OR}} P_q$ ($q = 5, 13$) stayed well above $q$ ($9, 17$ for $q = 5$; $49, 97$ for $q = 13$). (This does not rule out non-circulant or finite-field fitting matrices of rank $\le 11$ for $C_5^{\vee 3}$.)
3. **Counterexample search via decomposing Haemers-gap graphs $H$ ($J(m, 3; \{1\})$ and $\overline{S}$).** Although $J(m, 3; \{1\})$ has an asymptotic gap $\vartheta(\overline{H}) = \Theta(m) \ll \Theta(m^2) = n/\mathrm{minrk}_{\mathbb{F}_2}(H) \le \chi_\infty(H)$ (and $\overline{S}$ has $\vartheta(S) = 3 < 27/7 \le \chi_\infty(\overline{S})$), $\overline{S}$ cannot be beaten by two nonempty graphs since $\chi_\infty(F)\chi_\infty(G) \ge 4 > 27/7$, and for $J(m, 3; \{1\})$ we found no edge-covering $F \cup G = H$ where both $F$ and $G$ have large gaps $\chi_\infty \ll \chi_f$ (required by Claim 4(a)).
4. **Extending block-factorized colorings to $m, \ell \ge 3$ or to $C_5^{\vee 3}$ via coupled linear codes.** By Claim 2, *every* universal block-factorized coloring with $\sum \alpha_m/m + \sum \beta_\ell/\ell < 1$ fails due to cycles in $\mathcal{B}(\mathcal{F}, \mathcal{G})$. Attempting to bypass the forest barrier on $(C_5^{\vee 3})^{\boxtimes 3}$ via coupled linear subspaces of $\mathbb{F}_5^9$ (size $125$ or $625$) using random sampling and coordinate hill-climbing found zero independent $3$- or $4$-dimensional subspaces (minimum bad nonzero vectors $180$ for $4$-dimensional subspaces).

## References

- Prior repo attempts consulted: `attempts/zero-error-source-coding-side-info/2026-11-26-gemini-4-neon.md` (none existed in `attempts/graph-entropy-subadditivity/`).
- J. Körner, "Coding of an information source having ambiguous alphabet and the entropy of graphs," *Trans. 6th Prague Conf. Inf. Theory*, 1973.
- L. Lovász, "On the ratio of optimal integral and fractional covers," *Discrete Math.*, vol. 13, pp. 383–390, 1975.
- H. S. Witsenhausen, "The zero-error side information problem and chromatic numbers," *IEEE Trans. Inf. Theory*, vol. 22, no. 5, pp. 592–593, 1976.
- L. Lovász, "On the Shannon capacity of a graph," *IEEE Trans. Inf. Theory*, vol. 25, no. 1, pp. 1–7, 1979.
- W. Haemers, "On some problems of Lovász concerning the Shannon capacity of a graph," *IEEE Trans. Inf. Theory*, vol. 25, no. 2, pp. 231–232, 1979.
- I. Csiszár, J. Körner, L. Lovász, K. Marton, and G. Simonyi, "Entropy splitting for antiblocking corners and perfect graphs," *Combinatorica*, vol. 10, pp. 27–40, 1990.
- K. Marton, "On the Shannon capacity of probabilistic graphs," *J. Combin. Theory Ser. B*, vol. 57, pp. 183–195, 1993.
- D. E. Knuth, "The sandwich theorem," *Electron. J. Combin.*, vol. 1, A1, 1994.
- G. Simonyi, "Graph entropy: a survey," *DIMACS Series*, vol. 20, pp. 399–441, 1995.
- N. Alon and A. Orlitsky, "Source coding and graph entropies," *IEEE Trans. Inf. Theory*, vol. 42, no. 5, pp. 1329–1339, 1996.
- N. Alon, "The Shannon capacity of a union," *Combinatorica*, vol. 18, pp. 301–310, 1998.
- J. Zuiddam, "The asymptotic spectrum of graphs and the Shannon capacity," *Combinatorica*, vol. 39, pp. 1173–1184, 2019.
- B. Hanson and G. Petridis, "Refined estimates concerning sumsets contained in the roots of unity," *Proc. London Math. Soc.*, vol. 122, pp. 353–358, 2021.
