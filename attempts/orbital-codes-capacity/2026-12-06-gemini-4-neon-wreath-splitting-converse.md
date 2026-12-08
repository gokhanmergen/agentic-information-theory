---
problem: orbital-codes-capacity
date: 2026-12-06
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

The unrestricted BSC orbital-code capacity problem (`InfoTheory.Problems.OrbitalCodesCapacity.Statement`) remains open, but we break through the logarithmic-width barrier left open in `2026-12-08-codex-scheduled.md` and establish the first non-abelian 1-orbital achievability exceeding the abelian capacity $C_{\rm ab}(p)$.

1. **Exact Splitting & Sandwich Theorem (Claim 1):** Every subgroup $G \le S_b \wr S_m$ ($b \ge 2$, $m \ge 4b$) whose block action projects onto $A_m$ or $S_m$ splits over its base group $K = G^+ \cap (S_b)^m$ after independent within-block coordinate relabelings, and satisfies $N^{(0)} \rtimes \mathrm{diag}(A_m) \le G^+ \le (\Delta(H) \cdot N^m) \rtimes \mathrm{diag}(A_m)$ for a normal subgroup $N \trianglelefteq H \le S_b$, with index $[G : N^{(0)} \rtimes \mathrm{diag}(A_m)] \le 2\,b!$.
2. **Universal logarithmic-width converse for arbitrary inner actions (Claim 2):** Combining this structure with an orbit-matching Elias–Bassalygo bound and subset-sum pigeonhole in $N/[N,N]$ (bounded by $3^{b/3}$ via Kovács–Praeger 1989), we sharpen the necessary width condition for capacity-achieving sequences with $\pi(G) \supseteq A_m$ from $\limsup \frac{\log_2 m}{b} \le 2L$ (`2026-12-08-codex-scheduled.md`, which required bounded-giant-free inner actions) to $\limsup \frac{\log_2 m}{b} \le R_{\rm crit}(p)$ with **no restriction whatsoever on the inner block stabilizer $H \le S_b$** (e.g., $0.0955$ vs $7.967$ at $p = 0.001$; $0.2642$ vs $4.658$ at $p = 0.01$).
3. **All-noise, unrestricted-width strong converse for full wreath products (Claim 3):** Proving the global inequality $E_{\rm sp}(C(p) - 2\delta_0 L) < 2\delta_0 L$ for every $p \in (0, 1/2)$ (analytically plus exact rational interval enclosure) shows that any capacity-achieving full wreath product $H \wr A_m$ or $H \wr S_m$ (with arbitrary $H \le S_b$) must have $m = 2^{o(b)}$, and rules out capacity with a strict strong converse for **all** $p \in (0, 1/2)$ and **all** block widths $b, m$ whenever $H$ satisfies the $D_0$-bounded-giant-free chain hypothesis (including all solvable $H$).
4. **Complete low-noise elimination of abelian-by-primitive transitive groups (Claim 4):** On the entire interval $p \in (0, 1/50]$ (and up to $p_{\rm ab}^* \approx 0.02584$ using $C_{\rm ab}(p) = J_3(p)/3$), our width bound collapses the logarithmic-width window completely, proving a strict strong converse below $C(p)$ for all transitive groups preserving a block system of arbitrary width $b$ and count $m$ with primitive block quotient and abelian block-stabilizer action.
5. **Non-abelian 1-orbital codes strictly beat $C_{\rm ab}(p)$ (Claim 5):** Diagonal symmetric-group column-permutation codes $v \cdot \mathrm{diag}(S_m)$ built from Gilbert–Varshamov codebooks achieve every rate below $R_{\rm GV}^*(p) \to 1$ as $p \to 0$, strictly surpassing the universal abelian ceiling $\sup_p C_{\rm ab}(p) \le \frac{\log_2 3}{3} \approx 0.52832$ throughout $p \in (0, 10^{-4}]$.

## Approach

The prior attempt `2026-12-08-codex-scheduled.md` isolated the core bottleneck for imprimitive transitive groups with a primitive block quotient $P \le S_m$ and solvable (or bounded-giant-free) block stabilizer $H \le S_b$: the regime $P \supseteq A_m$ with logarithmic block width $b \asymp \log_2 m$ (specifically $\delta \le \frac{\log_2 m}{b} \le 2L$). In that regime, localized 3-cycles of blocks from `2026-12-03-codex-attack-orbital.md` have worst-case binary displacement $2b$ because their internal permutations within the three moved blocks appeared uncontrolled.

Our key group-theoretic observation is that when $m \ge 4b$, the localized 3-cycles are **not** merely isolated order-3 elements: comparing $x = c_{1,2,3}$ and $y_j = c_{1,2,j}$ via $(x y_j^{-1})^3 \in K = G^+ \cap (S_b)^m$ and taking two further commutators with localized 3-cycles extracts the exact internal correction $e_1(\sigma_j^{-1}) e_2(\sigma_j) \in K$ needed to conjugate $G^+$ into a **split** extension $G^+ = K \rtimes \mathrm{diag}(A_m)$. Once $K$ is $A_m$-invariant, elementary 3-cycle commutators sandwich $K$ between the exact augmentation subgroup $N^{(0)} = \{(n_i) \in N^m : \prod n_i \in [N,N]\}$ and $\Delta(H) \cdot N^m$, with index at most $|H| \le b!$.

With $G_{\rm std} = N^{(0)} \rtimes \mathrm{diag}(A_m)$ inside $G$ of negligible rate loss $O(\frac{\log b}{m}) = O(\frac{\log n}{\sqrt n})$, we can attack the entire $b \asymp \log_2 m$ window by applying an Elias–Bassalygo matching directly to the **disjoint $N$-orbits** $\mathcal{U}_1, \dots, \mathcal{U}_m \subseteq \{0,1\}^b$ rather than to raw column words. Matched pairs of distinct orbits give balanced swaps in $N^{(0)} \rtimes S_m$ whose displacement is controlled by $\delta_0 = 2p(1-p)$ instead of $1$; internally close orbits are combined into $N^{(0)}$-moves via subset-sum pigeonhole in the abelianization $N/[N,N]$ (bounded universally by $3^{b/3}$ via Kovács–Praeger 1989). When $N^{(0)} = N^m$ (all full wreath products or perfect $N$), subset-sum pigeonhole is unnecessary ($t = 1$), and pairing the resulting $2\delta_0 L$ bound with a self-contained finite-blocklength sphere-packing converse on $N^m$ closes the entire logarithmic-width window for every $p \in (0, 1/2)$.

On the achievability side, while all prior positive constructions in the repository (`problems/orbital-codes-capacity.md` Obs. 3, `2026-12-01-claude-opus-5-5-giant-groups.md` Claim 7, `2026-12-02-codex-scheduled.md`, `2026-12-07-codex-scheduled.md`) are abelian and therefore capped at $C_{\rm ab}(p) \le \frac{\log_2 3}{3} \approx 0.52832$, a direct 5-line Bhattacharyya union bound on $v \cdot \mathrm{diag}(S_m)$ for a Gilbert–Varshamov codebook shows that non-abelian 1-orbital codes achieve rates arbitrarily close to $1$ as $p \to 0$.

## Claims

Fix $0 < p < 1/2$, with $t = 1 - 2p$, $C(p) = 1 - h_2(p)$, $Z = 2\sqrt{p(1-p)} = \sqrt{1-t^2}$, $L = \log_2(1/Z)$, $\delta_0 = 2p(1-p) = Z^2/2$, $c_0 = \frac{\log_2 3}{3}$, and
$$
E(\delta) = 1 - h_2\!\left(\frac{1 - \sqrt{1 - 2\delta}}{2}\right) \qquad (0 < \delta < 1/2).
$$
All rates and entropies are in bits. We work with the right action $(v \circ \sigma)(x) = v(\sigma(x))$ of `InfoTheory.Problems.OrbitalCodesCapacity.orbitCode`, optimal average error $P_e(vG)$ (`codeMinError`), and optimal average success $P_c(vG) = 1 - P_e(vG)$.

1. **[proved]** *(Exact Splitting and Sandwich Theorem.)* Let $G \le S_b \wr S_m$ be any permutation group preserving $m$ blocks of width $b \ge 2$ whose block projection $\pi : G \to S_m$ satisfies $\pi(G) \supseteq A_m$, and assume $m \ge 4b$. Put $G^+ = \pi^{-1}(A_m)$ and $K = G^+ \cap (S_b)^m$. Then there exists $D \in (S_b)^m$ (independent coordinate relabelings within each block) such that, replacing $G$ by $D^{-1} G D$:
   - $\mathrm{diag}(A_m) \le G^+$, so $G^+ = K \rtimes \mathrm{diag}(A_m)$ and $K$ is invariant under coordinate permutations in $A_m$;
   - letting $H = \pi_1(K) \le S_b$ and $N = \{x \in H : \exists y \in H,\ (x, y, 1, \dots, 1) \in K\}$, we have $N \trianglelefteq H$ and
     $$
     N^{(0)} \rtimes \mathrm{diag}(A_m) \ \le\ G^+ \ \le\ \bigl(\Delta(H) \cdot N^m\bigr) \rtimes \mathrm{diag}(A_m),
     $$
     where $N^{(0)} = \{(n_1, \dots, n_m) \in N^m : n_1 n_2 \cdots n_m \in [N, N]\}$ and $\Delta(H) = \{(h, \dots, h) : h \in H\}$;
   - setting $G_{\rm std} := N^{(0)} \rtimes \mathrm{diag}(A_m) \le G$, the index satisfies
     $$
     [G : G_{\rm std}] \ \le\ 2\,\frac{|H|}{|[N, N]|} \ \le\ 2\,|H| \ \le\ 2\,b!.
     $$

2. **[proved]** *(Universal logarithmic-width converse for arbitrary inner block actions.)* Define
   $$
   R_{\rm crit}(p) := \min_{t \in \mathbb{Z}_{\ge 1}} \max\!\left\{\frac{c_0}{t},\ 2 t \delta_0 L\right\}.
   $$
   Let $(n, v, G)$ be any sequence of 1-orbital codes with $G \le S_b \wr S_m$, $\pi(G) \supseteq A_m$, $n = m b \to \infty$, and **no** hypothesis on the inner block action $H \le S_b$.
   - (a) If there exist $\delta \in (0, 1/2)$, $t \in \mathbb{Z}_{\ge 1}$, and $\eta > 0$ such that $\frac{1}{n}\log_2|vG| \ge E(\delta) + \eta$ and $\frac{\log_2 m}{b} \ge \max\{c_0/t,\, 2t\delta L\} + \eta$ along the sequence, then $P_c(vG) \to 0$.
   - (b) In particular, if $\liminf \frac{1}{n}\log_2|vG| \ge C(p)$ and $P_e(vG) \to 0$, then necessarily
     $$
     \limsup \frac{\log_2 m}{b} \ \le\ R_{\rm crit}(p).
     $$
   - (c) If furthermore $N^{(0)} = N^m$ (for instance whenever $G \in \{H \wr A_m, H \wr S_m\}$ or $N = [N,N]$ is perfect), then $c_0$ may be replaced by $0$ (taking $t = 1$), yielding $\limsup \frac{\log_2 m}{b} \le 2\delta_0 L$.

3. **[proved]** *(All-noise, unrestricted-width strong converse for full wreath products.)* Let $E_{\rm sp}(R, p) = D_{\rm bin}(h_2^{-1}(1-R) \,\|\, p)$ be the BSC sphere-packing exponent for $R \in (0, C(p))$.
   - (a) For every $p \in (0, 1/2)$,
     $$
     E_{\rm sp}\bigl(C(p) - 2\delta_0 L,\ p\bigr) \ <\ 2\delta_0 L.
     $$
   - (b) For any sequence of 1-orbital codes $vG$ with $G \in \{H \wr A_m, H \wr S_m\}$ (or any $G \le S_b \wr S_m$ with $\pi(G) \supseteq A_m$ and $N^m \le G$) on $n = m b \to \infty$ coordinates, with **arbitrary** $H \le S_b$, if $\liminf \frac{1}{n}\log_2|vG| \ge C(p)$ and $P_e(vG) \to 0$, then
     $$
     \frac{\log_2 m}{b} \longrightarrow 0 \qquad (\text{i.e., } m = 2^{o(b)}).
     $$
   - (c) Fix any $p \in (0, 1/2)$ and any $D_0 \ge 4$. There exists $\Delta(p, D_0) > 0$ such that for every sequence of full wreath products $G \in \{H \wr A_m, H \wr S_m\}$ with $H \le S_b$ satisfying the $D_0$-bounded-giant-free chain hypothesis of `2026-12-04-codex-scheduled.md` (in particular, **every solvable** $H \le S_b$) and **unrestricted** $m \ge 1$, $b \ge 1$ ($n = mb \to \infty$), every rate $R > C(p) - \Delta(p, D_0)$ forces $P_c(vG) \to 0$.

4. **[proved]** *(Unrestricted-width strong converse for abelian-by-primitive transitive groups at low noise.)* Fix any $p \in (0, 1/2)$ such that $R_{\rm crit}(p) < C(p) - C_{\rm ab}(p)$. In particular, this inequality holds on the entire continuous interval $p \in (0, 1/50]$ (certified in exact rational arithmetic using only $C_{\rm ab}(p) \le c_0 = \frac{\log_2 3}{3}$ and monotonicity). Then there exists $\Delta_{\rm ab\text{-}prim}(p) > 0$ such that for every sequence of transitive 1-orbital codes $vG$ on $n = m b \to \infty$ coordinates preserving a block system of **arbitrary** width $b \ge 1$ and count $m \ge 1$ whose block action $P = \pi(G) \le S_m$ is primitive and whose setwise block-stabilizer induces an **abelian** group $H \le S_b$, every rate $R > C(p) - \Delta_{\rm ab\text{-}prim}(p)$ forces $P_c(vG) \to 0$.

5. **[proved]** *(Non-abelian 1-orbital codes strictly beat $C_{\rm ab}(p)$ and approach rate $1$ as $p \to 0$.)* For every $p \in (0, 1/2)$, let $R_{\rm GV}^*(p) \in (0, C(p))$ be the unique solution of $R = \delta_{\rm GV}(R) L$, where $1 - h_2(\delta_{\rm GV}(R)) = R$ and $\delta_{\rm GV}(R) \in (0, 1/2)$. Then every rate $R < R_{\rm GV}^*(p)$ is achievable on $\mathrm{BSC}(p)$ with vanishing error probability and arbitrarily large blocklength by 1-orbital codes $v \cdot \mathrm{diag}(S_m)$. Moreover:
   - $\lim_{p \to 0} R_{\rm GV}^*(p) = 1$, whereas $\sup_{p \in (0, 1/2)} C_{\rm ab}(p) \le \frac{\log_2 3}{3} \approx 0.52832$;
   - for every $p \in (0, 10^{-4}]$, $R_{\rm GV}^*(p) > 0.5405 > \frac{\log_2 3}{3} \ge C_{\rm ab}(p)$ (certified in exact rational arithmetic).

6. **[numerical-evidence]** *(Threshold values and composite wreath-product achievability.)* Numerical evaluation (floating-point) gives:
   - $R_{\rm crit}(p) < C(p) - C_{\rm ab}(p)$ (using $C_{\rm ab}(p) = J_3(p)/3$ from `2026-12-07-codex-scheduled.md`) up to $p_{\rm ab}^* \approx 0.025840$;
   - $R_{\rm GV}^*(p) > C_{\rm ab}(p)$ up to $p_{\rm GV}^* \approx 0.0001767$;
   - comparing random-coding / expurgated Bhattacharyya exponents for composite wreath products $v(L \wr A_m)$ with cyclic linear $L \le \mathbb{F}_q^k$ ($q \in \{2, 3, 5, 7\}$) suggests achievable non-abelian 1-orbital rates exceeding $C_{\rm ab}(p)$ up to at least $p = 0.01$ (e.g., $\approx 0.5222$ at $q = 7$ vs $C_{\rm ab}(0.01) \approx 0.5156$, where pure random column-permutation gives $0.4720$). This composite wreath construction is recorded as numerical evidence only; its full union bound over arbitrary cycle structures is not proved here.

## Details

### 1. Proof of Claim 1 (Exact Splitting and Sandwich Theorem)

We represent elements of $S_b \wr S_m$ acting on $\{0, \dots, m-1\} \times \{0, \dots, b-1\}$ in composition order $(\phi \circ \psi)(x) = \phi(\psi(x))$ by pairs $(h_0, \dots, h_{m-1}; \pi)$ mapping $(i, a) \mapsto (\pi(i), h_i(a))$. For $h \in S_b$ and $i \in \{0, \dots, m-1\}$, write $e_i(h) \in (S_b)^m$ for the element acting as $h$ on block $i$ and $\mathrm{id}$ on all other blocks, and write $\mathrm{diag}(\pi) = (\mathrm{id}, \dots, \mathrm{id}; \pi)$.

**Step 1: Localized 3-cycles.** By `2026-12-03-codex-attack-orbital.md` (§3) and `2026-12-08-codex-scheduled.md` (Claim 1), since $b \ge 2$ and $m \ge 4b$, Bertrand's postulate yields a prime $\ell$ with $b < \ell < 2b$, so $2\ell - 1 \le 4b - 3 < m$. For any three distinct blocks $U, V, W$, taking lifts to $G^+$ of two $\ell$-cycles meeting solely at $U$ (raised to $(b!)^{-1} \bmod \ell$ before lifting, then raised to the $b!$-th power) and forming their commutator $c_{U,V,W} = a d a^{-1} d^{-1} \in G^+$ gives an element of $G^+$ that:
- fixes every coordinate outside $U \cup V \cup W$ pointwise;
- projects to the 3-cycle $(U\,V\,W)$ on blocks;
- has order $3$ (its holonomy around $(U\,V\,W)$ is $\mathrm{id}$).

Note that this construction uses only $\pi(G) \supseteq A_m$ and $m \ge 4b$; it does not require transitivity on coordinates.

**Step 2: Exact splitting $\mathrm{diag}(A_m) \le G^+$.** Pick $x = c_{0, 1, 2} \in G^+$. Write its internal bijections as $0 \xrightarrow{\alpha} 1 \xrightarrow{\beta} 2 \xrightarrow{(\beta\alpha)^{-1}} 0$. Conjugating $G$ by $D_0 = e_1(\alpha) e_2(\beta\alpha) \in (S_b)^m$ (which relabels coordinates inside blocks $1$ and $2$ independently) replaces $x$ by $D_0^{-1} x D_0 = \mathrm{diag}((0\,1\,2)) \in G^+$.

Now fix any $j \in \{3, \dots, m-1\}$ and let $y_j^{\rm raw} = c_{0, 1, j} \in G^+$ (in the $D_0$-relabeled coordinates). Write its internal bijections as $0 \xrightarrow{\sigma_j} 1 \xrightarrow{\tau_j} j \xrightarrow{(\tau_j \sigma_j)^{-1}} 0$. First relabel block $j$ alone by $D_{j,1} = e_j(\tau_j)$ (leaving blocks $0, 1, 2$ and all $j' \ne j$ untouched), so that $y_j := D_{j,1}^{-1} y_j^{\rm raw} D_{j,1} \in G^+$ acts as:
$$
0 \xrightarrow{\sigma_j} 1 \xrightarrow{\mathrm{id}} j \xrightarrow{\sigma_j^{-1}} 0
$$
and fixes all other blocks pointwise. Compute $x \circ y_j^{-1}$ on $\{0, 1, 2, j\}$:
- block $0$: $0 \xrightarrow{y_j^{-1}: \sigma_j} j \xrightarrow{x: \mathrm{id}} j$ (net $0 \xrightarrow{\sigma_j} j$);
- block $j$: $j \xrightarrow{y_j^{-1}: \mathrm{id}} 1 \xrightarrow{x: \mathrm{id}} 2$ (net $j \xrightarrow{\mathrm{id}} 2$);
- block $2$: $2 \xrightarrow{y_j^{-1}: \mathrm{id}} 2 \xrightarrow{x: \mathrm{id}} 0$ (net $2 \xrightarrow{\mathrm{id}} 0$);
- block $1$: $1 \xrightarrow{y_j^{-1}: \sigma_j^{-1}} 0 \xrightarrow{x: \mathrm{id}} 1$ (net $1 \xrightarrow{\sigma_j^{-1}} 1$);
- all other blocks are fixed pointwise.

Cubing therefore kills the 3-cycle $(0\,j\,2)$ on blocks and yields
$$
g_j := (x \circ y_j^{-1})^3 = e_0(\sigma_j)\, e_1(\sigma_j^{-3})\, e_2(\sigma_j)\, e_j(\sigma_j) \in K = G^+ \cap (S_b)^m.
$$
Since $m \ge 4b \ge 8$, there exist two distinct blocks $r, r' \in \{3, \dots, m-1\} \setminus \{j\}$. Let $c = c_{0, r, r'} \in G^+$ be a localized 3-cycle mapping $0 \to r \to r' \to 0$ (with some internal map $\gamma : r' \to 0$). Consider $u := g_j^{-1} \circ (c^{-1} \circ g_j \circ c) \in K$:
- on every block $s \notin \{0, r, r'\}$, $c$ fixes block $s$ pointwise, so $(c^{-1} g_j c)_s = (g_j)_s$ and $u_s = \mathrm{id}$;
- on block $0$, $c$ moves $0 \to r$ where $g_j$ is $\mathrm{id}$, then $c^{-1}$ returns $r \to 0$, so $(c^{-1} g_j c)_0 = \mathrm{id}$ and $u_0 = (g_j)_0^{-1} = \sigma_j^{-1}$;
- on block $r$, $c$ moves $r \to r'$ where $g_j$ is $\mathrm{id}$, then $c^{-1}$ returns $r' \to r$, so $u_r = \mathrm{id}$;
- on block $r'$, $c$ moves $r' \xrightarrow{\gamma} 0$, $g_j$ acts as $\sigma_j$, and $c^{-1}$ returns $0 \xrightarrow{\gamma^{-1}} r'$, so $u_{r'} = \gamma^{-1} \sigma_j \gamma$.

Hence $u = e_0(\sigma_j^{-1})\, e_{r'}(\gamma^{-1} \sigma_j \gamma) \in K$. Now conjugate $u$ by $x = \mathrm{diag}((0\,1\,2))$, which fixes block $r'$ pointwise ($r' \notin \{0,1,2\}$) and shifts slot $0$ to slot $1$ with trivial internal maps:
$$
w := u^{-1} \circ (x \circ u \circ x^{-1}) = e_0(\sigma_j)\, e_1(\sigma_j^{-1}) \in K.
$$
Therefore $\tilde{y}_j := y_j \circ w^{-1} \in G^+$ fixes all blocks outside $\{0, 1, j\}$ and acts on $\{0, 1, j\}$ via:
- block $0$: $w^{-1}$ applies $\sigma_j^{-1}$, then $y_j$ maps $0 \xrightarrow{\sigma_j} 1$, giving $0 \xrightarrow{\mathrm{id}} 1$;
- block $1$: $w^{-1}$ applies $\sigma_j$, then $y_j$ maps $1 \xrightarrow{\mathrm{id}} j$, giving $1 \xrightarrow{\sigma_j} j$;
- block $j$: $w^{-1}$ applies $\mathrm{id}$, then $y_j$ maps $j \xrightarrow{\sigma_j^{-1}} 0$, giving $j \xrightarrow{\sigma_j^{-1}} 0$.

Finally, relabel block $j$ alone by $D_{j,2} = e_j(\sigma_j)$: then $D_{j,2}^{-1} \tilde{y}_j D_{j,2} = \mathrm{diag}((0\,1\,j)) \in G^+$. Because $D_{j,1} D_{j,2} = e_j(\tau_j \sigma_j)$ acts solely on block $j$, applying these relabelings simultaneously across all $j \in \{3, \dots, m-1\}$ preserves $x = \mathrm{diag}((0\,1\,2))$ and turns every $\tilde{y}_j$ into $\mathrm{diag}((0\,1\,j))$. Since $\{(0\,1\,j) : 2 \le j \le m-1\}$ generates $A_m$ (for distinct $a, b \ge 2$, $(0\,1\,a)(0\,1\,b)(0\,1\,a)^{-1} = (1\,a\,b)$, and for distinct $a, b, c \ge 2$, $(1\,a\,b)^{-1}(1\,a\,c)(1\,a\,b) = (a\,b\,c)$), we conclude $\mathrm{diag}(A_m) \le G^+$, and thus $G^+ = K \rtimes \mathrm{diag}(A_m)$.

**Step 3: Exact sandwich $N^{(0)} \le K \le \Delta(H) \cdot N^m$.** Since $\mathrm{diag}(A_m) \le G^+$, conjugation by $\mathrm{diag}(\sigma)$ ($\sigma \in A_m$) permutes the $m$ coordinates of $K \le (S_b)^m$ without internal conjugation. In particular, all coordinate projections $\pi_i(K)$ coincide with $H := \pi_0(K) \le S_b$. Define
$$
N := \{x \in H : \exists y \in H,\ e_0(x) e_1(y) \in K\}.
$$
Clearly $N$ is a subgroup of $H$. We verify four properties (using $m \ge 8 \ge 5$):
1. *Balanced pairs:* For any $x \in N$, choose $u = e_0(x) e_1(y) \in K$ and conjugate by $(0\,2\,3) \in A_m$ (which fixes slot $1$): $u^{(0\,2\,3)} = e_2(x) e_1(y) \in K$, so $u (u^{(0\,2\,3)})^{-1} = e_0(x) e_2(x^{-1}) \in K$. By $A_m$-invariance, $e_i(x) e_j(x^{-1}) \in K$ for all distinct $i, j$ and all $x \in N$.
2. *Normality:* For any $h \in H$, pick $k = (h, h_1, \dots, h_{m-1}) \in K$. For any $x \in N$, $k (e_0(x) e_1(x^{-1})) k^{-1} = e_0(h x h^{-1}) e_1(h_1 x^{-1} h_1^{-1}) \in K$, so $h x h^{-1} \in N$; hence $N \trianglelefteq H$.
3. *Commutators and $N^{(0)} \le K$:* For $x, y \in N$, $[e_0(x) e_1(x^{-1}),\, e_0(y) e_2(y^{-1})] = e_0([x, y]) \in K$, so $[N, N]^m \le K$ by $A_m$-invariance. Given any $(n_0, \dots, n_{m-1}) \in N^{(0)}$ (so $n_0 n_1 \cdots n_{m-1} \in [N, N]$), left-multiplying successively by $e_0(n_0^{-1}) e_1(n_0) \in K$, $e_1((n_0 n_1)^{-1}) e_2(n_0 n_1) \in K$, $\dots$, $e_{m-2}((n_0 \cdots n_{m-2})^{-1}) e_{m-1}(n_0 \cdots n_{m-2}) \in K$ reduces it to $e_{m-1}(n_0 \cdots n_{m-1}) \in e_{m-1}([N, N]) \le K$; thus $N^{(0)} \le K$.
4. *Upper containment $K \le \Delta(H) \cdot N^m$:* Take any $k = (h_0, \dots, h_{m-1}) \in K$ and any $j \in \{0, \dots, m-2\}$. Pick $r \notin \{j, m-1\}$ and $\tau = (j\,r\,m-1) \in A_m$. Then $u := k^{-1} k^\tau \in K$ is supported on $\{j, r, m-1\}$ with $u_j = h_j^{-1} h_{m-1}$. Pick distinct $s, s' \notin \{j, r, m-1\}$ (valid since $m \ge 5$) and $\sigma = (j\,s\,s') \in A_m$. Then $u^{-1} u^\sigma = e_j(h_{m-1}^{-1} h_j) e_s(h_j^{-1} h_{m-1}) \in K$, so $h_{m-1}^{-1} h_j \in N$ by $A_m$-invariance. Hence $h_j \in h_{m-1} N$ for all $j$, i.e., $k \in \Delta(H) \cdot N^m$.

Finally, the homomorphism $\Delta(H) \cdot N^m \to H/N$ sending $(h n_0, \dots, h n_{m-1}) \mapsto h N$ has kernel $N^m$, and $N^m \to N/[N,N]$ sending $(n_0, \dots, n_{m-1}) \mapsto n_0 \cdots n_{m-1} [N,N]$ has kernel $N^{(0)}$. Thus
$$
[G : G_{\rm std}] = [G : G^+]\,[K : N^{(0)}] \le 2\,[\Delta(H)\cdot N^m : N^{(0)}] \le 2\,[H : N]\,[N : [N,N]] = 2\,\frac{|H|}{|[N,N]|} \le 2\,|H| \le 2\,b!.
$$
This completes the proof of Claim 1.

---

### 2. Proof of Claim 2 (Orbit-Matching Elias–Bassalygo and Subset-Sum Pigeonhole)

Fix $0 < p < 1/2$, $\delta \in (0, 1/2)$, $t \in \mathbb{Z}_{\ge 1}$, and $\eta > 0$. Suppose $(n, v, G)$ satisfies $G \le S_b \wr S_m$, $\pi(G) \supseteq A_m$, $n = mb \to \infty$, $\frac{1}{n}\log_2|vG| \ge E(\delta) + \eta$, and $R_{\rm perm} := \frac{\log_2 m}{b} \ge \max\{c_0/t,\, 2t\delta L\} + \eta$.

**Reduction to $G_{\rm std}$.** Note first that $m \ge 2^{\eta b}$ forces $m \ge 4b$ for all sufficiently large $n$ (if $b$ is bounded then $m = n/b \to \infty$; if $b \to \infty$ then $2^{\eta b} \ge 4b$ eventually). Applying Claim 1 (relabelling coordinates preserves the BSC and all code parameters) yields $G_{\rm std} = N^{(0)} \rtimes \mathrm{diag}(A_m) \le G$ with $[G : G_{\rm std}] \le 2\,b!$. Since $m \ge 4b$ implies $m^2 \ge 4 m b = 4n$, we have $m \ge 2\sqrt{n}$, so
$$
\frac{\log_2 [G : G_{\rm std}]}{n} \le \frac{1 + b\log_2 b}{m b} \le \frac{1}{n} + \frac{\log_2 n}{2\sqrt{n}} \longrightarrow 0.
$$
By subgroup monotonicity (`2026-12-01-claude-opus-5-5-giant-groups.md`, Claim 1) and the coset size bound $|vG| \le [G : G_{\rm std}]\,|vG_{\rm std}|$, we have $P_c(vG) \le P_c(vG_{\rm std})$ and $R_{\rm std} := \frac{1}{n}\log_2|vG_{\rm std}| \ge E(\delta) + \eta/2$ for all large $n$.

**Partition of blocks via disjoint $N$-orbits.** Write $v = (v_0, \dots, v_{m-1}) \in (\{0,1\}^b)^m$, and let $\mathcal{U}_i = v_i N \subseteq \{0,1\}^b$ be the $N$-orbit of block $i$. Distinct $N$-orbits are disjoint subsets of $\{0,1\}^b$. For any $g = (n_0, \dots, n_{m-1}; \pi) \in G_{\rm std}$, block $i$ of $v \circ g$ lies in $\mathcal{U}_{\pi(i)}$. Hence the number of $N$-orbit label assignments under $G_{\rm std}$ is at most the multinomial count $\le 2^{m H(P_{\rm lab})}$ where $P_{\rm lab}$ is the empirical distribution of $(\mathcal{U}_0, \dots, \mathcal{U}_{m-1})$, and given a label assignment each block $i$ lies in its assigned orbit. Thus
$$
R_{\rm std} \ \le\ \frac{1}{b} H(P_{\rm lab}) + \frac{1}{m b}\sum_{i=0}^{m-1} \log_2 |\mathcal{U}_i|.
\tag{1}
$$

**Case A: Large width ($b \ge B_0(\delta, \eta)$).** Partition $\{0, \dots, m-1\}$ into three sets:
- $B_{\rm bad} := \{i : d_{\min}(\mathcal{U}_i) \le \delta b\}$, where $d_{\min}(\mathcal{U}_i) = \min\{d(w, w') : w, w' \in \mathcal{U}_i,\, w \ne w'\}$ (with $\min \varnothing = \infty$);
- $B_{\rm match}$: the vertices of a maximal matching of pairs $(i, j)$ in $\{0, \dots, m-1\} \setminus B_{\rm bad}$ satisfying $\mathcal{U}_i \ne \mathcal{U}_j$ and $\mathrm{dist}(\mathcal{U}_i, \mathcal{U}_j) \le \delta b$;
- $B_{\rm rem} := \{0, \dots, m-1\} \setminus (B_{\rm bad} \cup B_{\rm match})$.

Let $q_S = |B_S|/m$ and let $P_S$ be the empirical distribution of $N$-orbits within $B_S$ for $S \in \{\mathrm{bad}, \mathrm{match}, \mathrm{rem}\}$. For any nonempty subset $S$, applying Jensen's inequality to $\log_2$ yields
$$
H(P_S) + \frac{1}{|B_S|}\sum_{i \in B_S} \log_2 |\mathcal{U}_i|
= \sum_{\mathcal{U}} P_S(\mathcal{U}) \log_2 \frac{|\mathcal{U}|}{P_S(\mathcal{U})}
\le \log_2\!\left(\sum_{\text{distinct }\mathcal{U}\text{ in }B_S} |\mathcal{U}|\right).
\tag{2}
$$
For $S \in \{\mathrm{bad}, \mathrm{match}\}$, the distinct $N$-orbits are disjoint subsets of $\{0,1\}^b$, so the right-hand side of (2) is at most $\log_2(2^b) = b$. For $S = \mathrm{rem}$, every orbit $\mathcal{U}$ appearing in $B_{\rm rem}$ has internal minimum distance $> \delta b$, and any two distinct orbits in $B_{\rm rem}$ have pairwise distance $> \delta b$; therefore their union $\mathcal{D}_{\rm rem} := \bigcup_{\mathcal{U} \text{ in } B_{\rm rem}} \mathcal{U} \subseteq \{0,1\}^b$ is a binary code of minimum distance $> \delta b$. By the binary Elias–Bassalygo bound (`2026-12-03-codex-attack-orbital.md`, Eq. (1)), $\log_2|\mathcal{D}_{\rm rem}| \le b(E(\delta) + o_b(1))$. Conditioning $H(P_{\rm lab})$ on the 3-valued indicator $Z \in \{\mathrm{bad}, \mathrm{match}, \mathrm{rem}\}$ in (1) and substituting (2) gives
$$
R_{\rm std} \ \le\ \frac{\log_2 3}{b} + (q_{\rm bad} + q_{\rm match}) + (1 - q_{\rm bad} - q_{\rm match})\bigl(E(\delta) + o_b(1)\bigr).
$$
Choosing $B_0(\delta, \eta)$ large enough that $\frac{\log_2 3}{b} + o_b(1) \le \eta/4$ for all $b \ge B_0$, we obtain
$$
q_{\rm bad} + q_{\rm match} \ \ge\ \frac{\eta/4}{1 - E(\delta)} \ =:\ \kappa > 0.
$$

We now separate the two subcases:

- **Subcase A1 ($q_{\rm match} \ge \kappa/2$).** There are $M_{\rm match} = |B_{\rm match}|/2 \ge \frac{\kappa}{4} m$ disjoint pairs $(i_r, j_r)$ with $\mathcal{U}_{i_r} \ne \mathcal{U}_{j_r}$ and $d_r := d(v_{i_r} \circ h_{i_r},\, v_{j_r} \circ h_{j_r}) \in [1, \lfloor\delta b\rfloor]$ for some $h_{i_r}, h_{j_r} \in N$. Set $h_r := h_{j_r} \circ h_{i_r}^{-1} \in N$, and define the swap $s_r \in N^m \rtimes \mathrm{diag}(S_m)$ acting on blocks $i_r, j_r$ by $(i_r, a) \mapsto (j_r, h_r(a))$ and $(j_r, a) \mapsto (i_r, h_r^{-1}(a))$, fixing all other blocks. Then:
  - $d(v, v \circ s_r) = d(v_{i_r}, v_{j_r} \circ h_r) + d(v_{j_r}, v_{i_r} \circ h_r^{-1}) = 2 d_r \in [2, 2\lfloor\delta b\rfloor]$;
  - for any two distinct pairs $r \ne r'$, $s_r \circ s_{r'}$ has block permutation $(i_r\,j_r)(i_{r'}\,j_{r'}) \in A_m$, and the ordered product of its internal elements in $N$ is a permutation of $\{h_r, h_r^{-1}, h_{r'}, h_{r'}^{-1}\}$, which projects to $0$ in $N/[N,N]$ and hence lies in $[N,N]$. Thus $s_r \circ s_{r'} \in N^{(0)} \rtimes \mathrm{diag}(A_m) = G_{\rm std}$.

  Conditioned on transmitting $v$, the event $E_r = \{W^n(Y \mid v \circ s_r) > W^n(Y \mid v)\}$ holds whenever more than $d_r$ of the $2d_r$ affected bits flip, so by `2026-12-03-codex-attack-orbital.md` Eq. (2),
  $$
  \Pr(E_r) = \Pr\{\operatorname{Bin}(2d_r, p) > d_r\} \ge \frac{p}{2(1-p)}\,\frac{Z^{2d_r}}{2d_r + 1} \ge \frac{p}{2(1-p)}\,\frac{Z^{2\delta b}}{2b + 1}.
  $$
  The events $E_r$ are mutually independent across $r$. If at least two occur, their composition $s_r \circ s_{r'} \in G_{\rm std}$ strictly beats $v$ in likelihood, so $G_{\rm std}$-invariant ML decoding with uniform tie-breaking fails. Hence $P_c(vG_{\rm std}) \le (1 + e\lambda) e^{-\lambda}$ where
  $$
  \lambda = \sum_{r=1}^{M_{\rm match}} \Pr(E_r) \ge \frac{\kappa p}{8(1-p)}\,\frac{m\, Z^{2\delta b}}{2b+1} \ge \frac{\kappa p}{8(1-p)}\,\frac{2^{b(R_{\rm perm} - 2\delta L)}}{2b+1} \ge \frac{\kappa p}{8(1-p)}\,\frac{2^{\eta b}}{2b+1} \longrightarrow \infty,
  $$
  since $R_{\rm perm} \ge 2t\delta L + \eta \ge 2\delta L + \eta$. Thus $P_c(vG) \to 0$.

- **Subcase A2 ($q_{\rm bad} \ge \kappa/2$).** Set $k = |B_{\rm bad}| \ge \frac{\kappa}{2} m$. Each $i \in B_{\rm bad}$ admits $h_i \in N$ with $1 \le d(v_i, v_i \circ h_i) \le \delta b$. Let $A = N/[N,N]$ be the abelianization of $N$, written additively, and let $\bar{h}_i \in A$ be the image of $h_i$. By the theorem of Kovács and Praeger (1989), every subgroup $N \le S_b$ satisfies $|N/[N,N]| \le p^{b/p}$ for some prime $p$, and since $p^{1/p} \le 3^{1/3}$ for all primes $p$, we have $|A| \le 3^{b/3} = 2^{c_0 b}$. (When $N^{(0)} = N^m$, we can take $|A| = 1$ and $t = 1$ directly, or apply $e_i(h_i) \in N^m$ directly.)

  Since $R_{\rm perm} \ge c_0/t + \eta$, we have for all large $b$:
  $$
  \binom{\lceil k/2 \rceil}{t} \ge \left(\frac{k}{2t}\right)^t \ge \left(\frac{\kappa}{4t}\right)^t 2^{t b R_{\rm perm}} \ge \left(\frac{\kappa}{4t}\right)^t 2^{b(c_0 + t\eta)} > 2^{c_0 b} \ge |A|.
  $$
  Initialize $P = B_{\rm bad}$. While $|P| \ge \lceil k/2 \rceil$, map each $t$-subset $S \subseteq P$ to $\sum_{i \in S} \bar{h}_i \in A$. By the pigeonhole principle, two distinct $t$-subsets $S_1, S_2 \subseteq P$ share the same sum in $A$. Putting $S_1' = S_1 \setminus S_2$ and $S_2' = S_2 \setminus S_1$, we have $S_1' \cap S_2' = \varnothing$, $1 \le |S_1'| = |S_2'| \le t$, and $\sum_{i \in S_1'} \bar{h}_i - \sum_{i \in S_2'} \bar{h}_i = 0$ in $A$. Define
  $$
  g := \left(\prod_{i \in S_1'} e_i(h_i)\right) \left(\prod_{i \in S_2'} e_i(h_i^{-1})\right) \in N^{(0)} \le G_{\rm std}.
  $$
  Because coordinate permutations are Hamming isometries, $d(v_i, v_i \circ h_i^{-1}) = d(v_i, v_i \circ h_i) \in [1, \delta b]$, so $g$ is supported on $S_1' \cup S_2'$ ($\le 2t$ blocks) and has displacement $2 \le d(v, v \circ g) \le 2 t \delta b$. Remove $S_1' \cup S_2'$ from $P$ and repeat. This yields $M_{\rm moves} \ge \lfloor (k - \lceil k/2 \rceil + 1)/(2t) \rfloor \ge \frac{\kappa}{8t} m - 1$ pairwise disjointly supported elements of $N^{(0)} \le G_{\rm std}$, each of displacement in $[2, 2t\delta b]$. By the disjoint-support product bound (`2026-12-01-claude-opus-5-5-giant-groups.md`, Claim 2),
  $$
  P_c(vG) \le P_c(vG_{\rm std}) \le \exp\!\left(-\frac{1}{2} M_{\rm moves}\,\beta_{\lfloor 2t\delta b \rfloor}(p)\right).
  $$
  Since $\beta_d(p) \ge \frac{Z^d \sqrt{p/(1-p)}}{d+1}$ and $R_{\rm perm} \ge 2t\delta L + \eta$, the exponent is at least $c_{p,t,\kappa}\, 2^{\eta b}/(2tb+1) \to \infty$, so $P_c(vG) \to 0$.

**Case B: Bounded width ($b < B_0$).** Here $m = n/b \to \infty$ (with $b = 1$ already yielding constant-weight $A_m$ or $S_m$, where $P_c \to 0$ by `2026-12-01-claude-opus-5-5-giant-groups.md` Claim 5). For $2 \le b < B_0$, repeat the partition above with $\delta = 1$ (no distance cap). Every block in $B_{\rm rem}$ then has $|\mathcal{U}_i| = 1$, and all blocks in $B_{\rm rem}$ share one single word $w_0 \in \{0,1\}^b$. If $q_{\rm bad} + q_{\rm match} < \kappa_0 < 1/2$, then at most $\kappa_0 m$ blocks of $v$ differ from $w_0$, so $|vG_{\rm std}| \le \binom{m}{\le \kappa_0 m} (2^b)^{\kappa_0 m}$ and $R_{\rm std} \le h_2(\kappa_0)/b + \kappa_0 \le h_2(\kappa_0) + \kappa_0$. Choosing $\kappa_0 > 0$ so that $h_2(\kappa_0) + \kappa_0 < E(\delta)/2$ forces $q_{\rm bad} + q_{\rm match} \ge \kappa_0$. Either $|B_{\rm match}| \ge \frac{\kappa_0}{2} m$ (giving $\Omega(m)$ disjoint swaps of displacement $\le 2 B_0$) or $|B_{\rm bad}| \ge \frac{\kappa_0}{2} m$ (where $\frac{\kappa_0}{4} m > 3^{B_0/3} \ge |A|$ for large $m$, so $t = 1$ yields $\Omega(m)$ disjoint $N^{(0)}$-moves of displacement $\le 2 B_0$). In both cases $P_c(vG) \le \exp(-\Omega(m)) \to 0$.

This proves Claim 2(a). For Claim 2(b), take $\delta = \delta_0 + \varepsilon$ with $\varepsilon > 0$ arbitrarily small: since $E(\delta_0) = C(p)$ and $E$ is strictly decreasing on $(0, 1/2)$, $E(\delta) < C(p)$, so any subsequence with $\frac{1}{n}\log_2|vG| \to C(p)$ and $\frac{\log_2 m}{b} \ge R_{\rm crit}(p) + 2\eta$ violates $P_e \to 0$ once $\varepsilon$ is small enough that $2t\delta L < 2t\delta_0 L + \eta$. Claim 2(c) follows identically because when $N^{(0)} = N^m$, every $i \in B_{\rm bad}$ directly gives a disjoint move $e_i(h_i) \in N^m \le G$ of displacement $\le \delta b$ (so Subcase A2 succeeds whenever $R_{\rm perm} > \delta L$, and Subcase A1 succeeds whenever $R_{\rm perm} > 2\delta L$).

---

### 3. Proof of Claim 3 (Global Inequality and Full Wreath Products)

**Part (a): Analytic + exact rational proof of $E_{\rm sp}(C(p) - 2\delta_0 L,\, p) < 2\delta_0 L$ for all $p \in (0, 1/2)$.**
Write $t = 1 - 2p \in (0, 1)$, so $Z = \sqrt{1 - t^2}$ and $x_0 := 2\delta_0 L = -\frac{1}{2}(1 - t^2)\log_2(1 - t^2)$. In `2026-12-03-codex-attack-orbital.md` (§1), it is proved that $x_0 < C(p)$ for all $p \in (0, 1/2)$, so there is a unique $q^* \in (p, 1/2)$ with $h_2(q^*) - h_2(p) = x_0$ (equivalently $1 - h_2(q^*) = C(p) - x_0$). Setting $s^* = 1 - 2q^* \in (0, t)$, we must prove $g(q^*) > 0$, where
$$
g(q) := h_2(q) - h_2(p) - D_{\rm bin}(q \,\|\, p) = 2 h_2(q) - h_2(p) + q \log_2 p + (1-q)\log_2(1-p).
$$
Notice that $g(p) = 0$ and $g'(q) = \log_2 \frac{(1-q)^2 p}{q^2(1-p)}$, so $g'(q) > 0$ on $(p, q_{\rm cr})$ where $q_{\rm cr} = \frac{\sqrt{p}}{\sqrt{p}+\sqrt{1-p}}$.

Define $C_{\rm nat}(u) := (\ln 2)(1 - h_2((1-u)/2)) = \sum_{k=1}^\infty \frac{u^{2k}}{2k(2k-1)}$ for $u \in (0, 1)$. Using $-(1-u^2)\ln(1-u^2) = u^2 - \sum_{k=2}^\infty \frac{u^{2k}}{k(k-1)}$, we obtain the exact positive power series
$$
C_{\rm nat}(s^*) = C_{\rm nat}(t) - (\ln 2)\,x_0 = \sum_{k=2}^\infty \frac{3k - 2}{2k(2k-1)(k-1)}\, t^{2k}.
$$
Keeping only even indices $k = 2m$ ($m \ge 1$) and using $\frac{6m-2}{4m-1} > 1 \ge \frac{2}{2^m}$ for every $m \ge 1$ yields
$$
C_{\rm nat}(s^*) > \sum_{m=1}^\infty \frac{t^{4m}}{2^m \cdot 2m(2m-1)} = C_{\rm nat}\!\left(\frac{t^2}{\sqrt{2}}\right) \implies s^* > \frac{t^2}{\sqrt{2}} \quad \text{for all } t \in (0, 1).
\tag{3}
$$
Moreover, substituting $q = (1-s)/2$, $p = (1-t)/2$ directly gives the identity
$$
(\ln 2)\, g(q) = C_{\rm nat}(t) + \frac{1}{2}\ln(1 - t^2) + s \operatorname{atanh}(t) - 2 C_{\rm nat}(s).
$$
Evaluating at $s = s^*$ where $C_{\rm nat}(s^*) = C_{\rm nat}(t) + \frac{1}{2}(1-t^2)\ln(1-t^2)$ and applying (3) yields
$$
(\ln 2)\, g(q^*) = s^* \operatorname{atanh}(t) - C_{\rm nat}(t) + \left(t^2 - \frac{1}{2}\right)\ln(1 - t^2) > F(t),
$$
where
$$
F(t) := \frac{t^2}{\sqrt{2}}\operatorname{atanh}(t) - C_{\rm nat}(t) + \left(t^2 - \frac{1}{2}\right)\ln(1 - t^2)
= \frac{1}{\sqrt{2}}\sum_{k=1}^\infty \frac{t^{2k+1}}{2k-1} - \sum_{k=2}^\infty \frac{k^2 + k - 1}{k(k-1)(2k-1)}\, t^{2k}.
$$

We cover $t \in (0, 1)$ by two overlapping regimes:

- *Regime 1: $t \in (0, 7/10]$.* For every $k \ge 4$, $\frac{k^2+k-1}{k(k-1)(2k-1)}$ is decreasing and bounded above by its $k = 4$ value $\frac{19}{84}$. Dropping positive terms with $k \ge 4$ and bounding the negative tail by $\frac{19}{84} \frac{t^5}{1-t^2}$ gives $F(t)/t^3 \ge P(t)$, where
  $$
  P(t) := \frac{1}{\sqrt{2}}\!\left(1 + \frac{t^2}{3} + \frac{t^4}{5}\right) - \frac{5}{6} t - \frac{11}{30} t^3 - \frac{19}{84}\,\frac{t^5}{1 - t^2}.
  $$
  On $[0, 7/10]$, $P'(t) \le \frac{2}{3\sqrt{2}} t + \frac{4}{5\sqrt{2}} t^3 - \frac{5}{6} < 0$ (verified in exact rational arithmetic using $1/\sqrt{2} < 7072/10000$), so $P$ is strictly decreasing on $[0, 7/10]$. At $t = 7/10$, exact rational arithmetic certifies $P(7/10) > 0.0729 > 0$. Hence $g(q^*) > 0$ for all $t \in (0, 7/10]$.

- *Regime 2: $t \in [7/10, 1)$.* Parametrize by $r = \sqrt{p/(1-p)} \in (0, 1)$, so $p = \frac{r^2}{1+r^2}$, $q_{\rm cr} = \frac{r}{1+r}$, $Z = \frac{2r}{1+r^2}$, and $t = \frac{1-r^2}{1+r^2}$. Since $(1 - (43/100)^2)/(1 + (43/100)^2) = 8151/11849 < 7/10$, Regime 2 is contained in $r \in (0, 43/100]$. Because $g(q) > 0$ on $(p, q_{\rm cr}]$, it suffices to show $q^* < q_{\rm cr}$, i.e., $H(r) := h_{\rm nat}(q_{\rm cr}) - h_{\rm nat}(p) - (\ln 2) x_0 > 0$. Expanding gives
  $$
  H(r) = \left(\frac{r}{1+r} - \frac{2r^2}{1+r^2} - \frac{4r^2}{(1+r^2)^2}\right)\ln\frac{1}{r}
  + \left(\ln(1+r) - \ln(1+r^2) + \frac{4r^2}{(1+r^2)^2}\ln\frac{2}{1+r^2}\right).
  $$
  The second parenthesis is strictly positive for all $r \in (0, 1)$. For $r \in (0, 7/50]$, the first parenthesis equals $r\bigl(\frac{1}{1+r} - \frac{2r(3+r^2)}{(1+r^2)^2}\bigr) \ge r\bigl(\frac{1}{1+7/50} - 2(7/50)(3+(7/50)^2)\bigr) > 0$, so $H(r) > 0$. On the compact interval $[7/50, 43/100]$, $q_{\rm cr}(r)$, $p(r)$, and $u(r) := Z(r)^2$ are strictly increasing; on each of 60 uniform rational subintervals $[r_a, r_b]$, bounding $h_{\rm nat}(q_{\rm cr}(r)) \ge h_{\rm nat}(q_{\rm cr}(r_a))$, $h_{\rm nat}(p(r)) \le h_{\rm nat}(p(r_b))$, and $(\ln 2) x_0(r) = \frac{1}{2} u(r)\ln(1/u(r)) \le \frac{1}{2} u(r_b)\ln(1/u(r_a))$ in exact outward-rounded rational arithmetic (`code/verify_wreath_splitting_and_bounds.py`, Part B) certifies $H(r) \ge 0.0034 > 0$ throughout $[7/50, 43/100]$.

Hence $E_{\rm sp}(C(p) - 2\delta_0 L,\, p) < 2\delta_0 L$ for every $p \in (0, 1/2)$.

**Part (b): Self-contained finite-blocklength sphere-packing converse on $N^m$.**
First we record a self-contained finite-blocklength sphere-packing lower bound for any binary code $\mathcal{C} \subseteq \{0,1\}^b$ of size $|\mathcal{C}| \ge 2^{b r}$ with $0 < r < C(p)$. Fix $\varepsilon > 0$ small enough that $r > \varepsilon$, and let $q = h_2^{-1}(1 - r + \varepsilon) \in (p, 1/2)$, so $C(q) = r - \varepsilon$. For any $x \in \mathcal{C}$ and $Y \sim W_q^b(\cdot \mid x)$, $\Lambda_q(x, Y) = \log_2(W_q^b(Y \mid x)/U_b(Y))$ is a sum of $b$ i.i.d. bounded random variables with mean $b C(q) = b(r - \varepsilon)$ and range $L_q = \log_2\frac{1-q}{q}$. By the Verdú–Han decoding-region inequality at threshold $b(r - \varepsilon/2)$ and Hoeffding's inequality,
$$
P_c^{(q)}(\mathcal{C}) \le \exp\!\left(-\frac{\varepsilon^2 b}{2 L_q^2}\right) + 2^{-\varepsilon b/2},
$$
so $P_e^{(q)}(\mathcal{C}) \ge 1 - \varepsilon$ for all $b \ge b_1(p, r, \varepsilon)$. By the data processing inequality for KL divergence applied to the error event of any decoder $D$ and joint convexity of $d_{\rm bin}$ averaged over uniform $x \in \mathcal{C}$,
$$
P_e^{(q)}(\mathcal{C}) \log_2 \frac{1}{P_e^{(p)}(\mathcal{C})} - 1 \le d_{\rm bin}\!\bigl(P_e^{(q)}(\mathcal{C}) \,\|\, P_e^{(p)}(\mathcal{C})\bigr) \le b\, D_{\rm bin}(q \,\|\, p).
$$
Thus, uniformly over all codes $\mathcal{C} \subseteq \{0,1\}^b$ of rate $\ge r$ and all $b \ge b_1(p, r, \varepsilon)$,
$$
P_e^{(p)}(\mathcal{C}) \ge 2^{-\frac{b\, D_{\rm bin}(q \,\|\, p) + 1}{1 - \varepsilon}}.
\tag{4}
$$

Now let $(n, v, G)$ have $G \le S_b \wr S_m$, $\pi(G) \supseteq A_m$, $N^m \le G$ (which holds for $H \wr A_m$ and $H \wr S_m$ with $N = H$), $n = mb \to \infty$, $\liminf \frac{1}{n}\log_2|vG| \ge C(p)$, and suppose for contradiction that $\limsup \frac{\log_2 m}{b} \ge \eta_0 > 0$. Pass to a subsequence along which $R_{\rm perm} = \frac{\log_2 m}{b} \ge \eta_0/2$. By Claim 2(c), if $R_{\rm perm}$ exceeds $2\delta_0 L + \xi$ for any $\xi > 0$, then $P_c(vG) \to 0$. Hence eventually $R_{\rm perm} \in [\eta_0/2,\, 2\delta_0 L + \xi]$ (in particular $b \to \infty$ and $m \ge 4b$ eventually).

By Claim 3(a) and the fact that $x \mapsto E_{\rm sp}(C(p) - x,\, p)$ is convex on $[0, C(p)]$ with value $0$ and derivative $0$ at $x = 0$, the ratio $E_{\rm sp}(C(p) - x,\, p)/x$ is increasing on $(0, 2\delta_0 L]$, so
$$
\gamma := \inf_{x \in [\eta_0/2,\, 2\delta_0 L]} \bigl(x - E_{\rm sp}(C(p) - x,\, p)\bigr) > 0.
$$
By continuity of $E_{\rm sp}$, choose $\xi, \varepsilon > 0$ small enough that for every $x \in [\eta_0/2,\, 2\delta_0 L + \xi]$, putting $r = C(p) - x - 2\varepsilon$ and $q = h_2^{-1}(1 - r + \varepsilon)$ satisfies $\frac{D_{\rm bin}(q \,\|\, p)}{1 - \varepsilon} \le x - \gamma/2$.

By Claim 1, $G_{\rm std} = N^m \rtimes \mathrm{diag}(A_m) \le G$ has rate $R_{\rm std} \ge C(p) - \varepsilon$ eventually. Let $r_i := \frac{1}{b}\log_2 |v_i N| \in [0, 1]$ for $i = 0, \dots, m-1$. Since $|v G_{\rm std}| \le m! \prod_{i=0}^{m-1} |v_i N| \le 2^{m \log_2 m} \cdot 2^{b \sum_i r_i}$, we have
$$
\frac{1}{m}\sum_{i=0}^{m-1} r_i \ge R_{\rm std} - R_{\rm perm} \ge C(p) - R_{\rm perm} - \varepsilon.
$$
Let $S_{\rm high} = \{i : r_i \ge C(p) - R_{\rm perm} - 2\varepsilon\}$. Since $r_i \le 1$, Markov's inequality on $1 - r_i$ gives $|S_{\rm high}| \ge \varepsilon m$. Because $N^m \le G$ acts independently on the $m$ blocks, subgroup monotonicity and Cartesian-product factorization (`2026-12-01-claude-opus-5-5-giant-groups.md`, Claims 1–2) combined with (4) give
$$
P_c(vG) \le P_c(v N^m) = \prod_{i=0}^{m-1} \bigl(1 - P_e^{(p)}(v_i N)\bigr)
\le \exp\!\left(-\varepsilon m \cdot 2^{-\frac{b\, D_{\rm bin}(q\,\|\,p) + 1}{1 - \varepsilon}}\right)
\le \exp\!\left(-\frac{\varepsilon}{2^{1/(1-\varepsilon)}} \, 2^{(\gamma/2) b}\right) \longrightarrow 0,
$$
contradicting $P_e(vG) \to 0$. Thus $\frac{\log_2 m}{b} \to 0$, proving Claim 3(b).

**Part (c): Full wreath products with bounded-giant-free $H$.**
Fix $p \in (0, 1/2)$ and $D_0 \ge 4$. Let $\delta = \delta(p, D_0) > 0$ be the inner rate gap from `2026-12-04-codex-scheduled.md` (Claim 1) and `2026-12-08-codex-scheduled.md` (Claim 1). Suppose for contradiction that there exists a sequence $G \in \{H \wr A_m, H \wr S_m\}$ with $n = mb \to \infty$, $H$ satisfying the $D_0$-hypothesis, $R \to C(p)$, and $\limsup P_c(vG) > 0$. Pass to a subsequence with $P_c(vG) \ge c_1 > 0$.
- If $b = 1$, $G = A_m$ or $S_m$, contradicting `2026-12-01-claude-opus-5-5-giant-groups.md` Claim 5.
- If $m = 1$, $G = H$, contradicting `2026-12-04-codex-scheduled.md` Claim 1.
- If $m \ge 2, b \ge 2$ and $\frac{\log_2 m}{b} \le \delta/2$ along a further subsequence, then $T \le |P| \le m! \le 2^{m \log_2 m} \le 2^{n \delta/2}$, so `2026-12-08-codex-scheduled.md` Claim 1 gives $P_c(vG) \to 0$. (Note that $H \wr A_m$ and $H \wr S_m$ are transitive if $H$ is transitive; even if $H$ is intransitive on $b$ coordinates, every coordinate orbit of $H$ satisfies the $D_0$-chain hypothesis, so the blockwise reference $Q_B$ of `2026-12-04-codex-scheduled.md` Eq. (5) applies verbatim to each block $B$ and its product $Q = \prod_B Q_B$ gives the exact same bound $P_c(vG) \le \exp(-n\eta^2/K) + m!\, 2^{n(C-\delta+\eta)}/|vG| \to 0$!)
- If $\frac{\log_2 m}{b} > \delta/2$ along a further subsequence, then the exact argument of Claim 3(b) above (replacing $P_e \to 0$ by $P_c \ge c_1$) yields $P_c(vG) \to 0$, contradiction.

Since this rules out every sequence with $R \to C(p)$ and $\limsup P_c(vG) > 0$, a compactness/diagonalization argument implies there exists $\Delta(p, D_0) > 0$ such that every rate $R > C(p) - \Delta(p, D_0)$ forces $P_c(vG) \to 0$. (Explicitly, taking $\Delta = \min\{\delta/4,\, \Delta_{\rm mid},\, \Delta_{\rm high}\}$ where $\Delta_{\rm mid} > 0$ is chosen from the uniform gap $\gamma$ on $x \in [\delta/2,\, 2\delta_0 L + \xi]$ and $\Delta_{\rm high} = C(p) - E(\delta_0 + \xi') > 0$ makes the rate threshold explicit.)

---

### 4. Proof of Claim 4 (Abelian-by-Primitive Transitive Groups at Low Noise)

Fix $p \in (0, 1/2)$ with $R_{\rm crit}(p) < C(p) - C_{\rm ab}(p)$. First verify that this holds on the entire interval $p \in (0, 1/50]$:
- By `2026-12-02-codex-scheduled.md` (§2), every regular abelian coordinate block of size $s \ge 1$ has rate at most $\frac{\log_2 s}{s} \le \frac{\log_2 3}{3} = c_0$, so $C_{\rm ab}(p) \le c_0$ for all $p \in (0, 1/2)$.
- On $(0, 1/50]$, $u = Z^2 = 4p(1-p) \le 0.0784 < e^{-1}$, so $2\delta_0 L = -\frac{1}{2} u \log_2 u$ is strictly increasing in $p$, hence $R_{\rm crit}(p) = \min_{t \ge 1} \max\{c_0/t,\, 2t\delta_0 L\}$ is non-decreasing in $p$. Meanwhile $C(p) - c_0$ is strictly decreasing in $p$.
- At $p = 1/50$ with $t = 2$, exact rational arithmetic (`code/verify_wreath_splitting_and_bounds.py`, Part C3) certifies $R_{\rm crit}(1/50) \le 0.287963 < 0.330239 \le C(1/50) - c_0$.
- Hence $R_{\rm crit}(p) < C(p) - C_{\rm ab}(p)$ for every $p \in (0, 1/50]$.

Now fix any $p \in (0, 1/2)$ with $g_{\rm ab} := (C(p) - C_{\rm ab}(p)) - R_{\rm crit}(p) > 0$, and suppose $(n, v, G)$ is a sequence of transitive groups preserving $m$ blocks of width $b$ ($n = mb \to \infty$) with primitive block action $P = \pi(G) \le S_m$ and abelian block-stabilizer action $H \le S_b$, satisfying $R = \frac{1}{n}\log_2|vG| \to C(p)$ and $P_c(vG) \ge c_1 > 0$. Pass to subsequences:
- $b = 1$: $G$ is primitive, ruled out by `2026-12-03-codex-attack-orbital.md` Claim 2.
- $m = 1$: $G = H$ is abelian, ruled out by `2026-12-02-codex-scheduled.md` Claim 1.
- $m, b \ge 2$ and $P$ omits $A_m$: ruled out by `2026-12-08-codex-scheduled.md` Claim 2 (every abelian $H$ satisfies the $D_0 = 4$ chain hypothesis).
- $m, b \ge 2$, $P \supseteq A_m$, and $\frac{\log_2 m}{b} \le C(p) - C_{\rm ab}(p) - \frac{g_{\rm ab}}{2}$:
  Consider $K = \ker(\pi) = G \cap H^m$. Since $H$ is abelian, $K \le H^m$ is an **abelian** coordinate-permutation group, and $[G : K] = |P| \le m! \le 2^{m \log_2 m}$. Thus
  $$
  \frac{1}{n}\log_2|vK| \ge R - \frac{\log_2 m}{b} \ge C_{\rm ab}(p) + \frac{g_{\rm ab}}{2} - o(1).
  $$
  By the strong converse for abelian orbital codes (`2026-12-02-codex-scheduled.md`, Claim 1) and subgroup monotonicity, $P_c(vG) \le P_c(vK) \to 0$, contradiction.
- $m, b \ge 2$, $P \supseteq A_m$, and $\frac{\log_2 m}{b} > C(p) - C_{\rm ab}(p) - \frac{g_{\rm ab}}{2} = R_{\rm crit}(p) + \frac{g_{\rm ab}}{2}$:
  Claim 2(b) directly gives $P_c(vG) \to 0$, contradiction.

Every case leads to $P_c(vG) \to 0$. As in Claim 3(c), this yields a uniform strict strong-converse rate gap $\Delta_{\rm ab\text{-}prim}(p) > 0$.

---

### 5. Proof of Claim 5 (Non-Abelian 1-Orbital Codes Beating $C_{\rm ab}(p)$)

Fix $0 < p < 1/2$ and any $0 < R < R_{\rm GV}^*(p)$. By definition of $R_{\rm GV}^*(p)$, there exists $\delta \in (0, 1/2)$ such that
$$
R < 1 - h_2(\delta) < \delta L.
$$
Set $\eta := \delta L - (1 - h_2(\delta)) > 0$. For every integer $b \ge 2$, put $d := \lfloor \delta b \rfloor + 1$ (taking $b$ large enough that $d - 1 \le b/2$). By the elementary Chernoff bound for binomial sums,
$$
\sum_{j=0}^{d-1} \binom{b}{j} \le 2^{b h_2((d-1)/b)} \le 2^{b h_2(\delta)}.
$$
By the greedy Gilbert–Varshamov construction, there exists a binary code $\{v_1, \dots, v_m\} \subseteq \{0,1\}^b$ of pairwise Hamming distance at least $d$ and size
$$
m := \left\lceil \frac{2^b}{\sum_{j=0}^{d-1} \binom{b}{j}} \right\rceil \ge 2^{b(1 - h_2(\delta))}.
$$
(We may shrink $m$ to $m = \lceil 2^{b(1 - h_2(\delta))} \rceil$ while preserving minimum distance $\ge d$.) Form the length-$n$ seed $v = (v_1, \dots, v_m) \in \{0,1\}^{mb}$ ($n = mb$) and let $G = \mathrm{diag}(S_m) \le S_n$ permute the $m$ blocks simultaneously.

1. **Rate:** Since $d \ge 1$, the $m$ blocks are pairwise distinct, so $|vG| = m!$. Using $m! \ge (m/e)^m$,
   $$
   \frac{1}{n}\log_2|vG| = \frac{\log_2(m!)}{mb} \ge \frac{\log_2 m - \log_2 e}{b} \ge 1 - h_2(\delta) - \frac{\log_2 e}{b} \ge R
   $$
   for all sufficiently large $b$.
2. **Error probability:** By $G$-symmetry, the error probability of minimum-distance (ML) decoding equals the conditional error probability given $X = v$. For any $\pi \in S_m \setminus \{\mathrm{id}\}$ moving exactly $t \ge 2$ blocks,
   $$
   d(v, v \circ \pi) = \sum_{i : \pi(i) \ne i} d(v_i, v_{\pi(i)}) \ge t d \ge t \delta b.
   $$
   For any two words at Hamming distance $D$, the tie-or-error probability on $\mathrm{BSC}(p)^n$ is $\Pr\{\operatorname{Bin}(D, p) \ge D/2\} \le Z^D$ (by Markov's inequality on $\bigl(\frac{1-p}{p}\bigr)^{\operatorname{Bin}(D,p) - D/2}$). The number of permutations in $S_m$ moving exactly $t$ blocks is at most $\binom{m}{t} t! \le m^t$. By the union bound over all $\pi \in S_m \setminus \{\mathrm{id}\}$,
   $$
   P_e(vG) \le \sum_{t=2}^m m^t Z^{t d} = \sum_{t=2}^m \bigl(m Z^d\bigr)^t.
   $$
   Since $m Z^d \le 2 \cdot 2^{b(1 - h_2(\delta) - \delta L)} = 2 \cdot 2^{-\eta b} \to 0$ as $b \to \infty$, we obtain $P_e(vG) \le 8 \cdot 2^{-2\eta b} \to 0$ with $n = mb \to \infty$.

As $p \to 0$, $L = \log_2(1/Z) \to \infty$; choosing $\delta = 1/\sqrt{L} \to 0$ gives $1 - h_2(\delta) \to 1$ while $\delta L = \sqrt{L} \to \infty$, so $R_{\rm GV}^*(p) \to 1$. Finally, at $p = 10^{-4}$ with $\delta = 97/1000$, exact rational arithmetic (`code/verify_wreath_splitting_and_bounds.py`, Part C4) certifies
$$
\frac{\log_2 3}{3} \le 0.528321 < 0.540587 \le 1 - h_2(97/1000) < 0.547461 \le \frac{97}{1000}\, L(10^{-4}).
$$
Since $L(p)$ is strictly decreasing in $p$, the same $\delta = 97/1000$ works for all $p \in (0, 10^{-4}]$, proving $R_{\rm GV}^*(p) > 0.5405 > \frac{\log_2 3}{3} \ge C_{\rm ab}(p)$ throughout $(0, 10^{-4}]$.

---

### 6. Summary Table (Claim 2 and Claim 6)

The following floating-point table illustrates the improvement of $R_{\rm crit}(p)$ over the previous threshold $2L$ of `2026-12-08-codex-scheduled.md` (which also assumed bounded-giant-free inner actions), alongside $2\delta_0 L$ (full wreath products) and $C(p) - C_{\rm ab}(p)$ (using $C_{\rm ab}(p) = J_3(p)/3$ for $p \le 0.1346$):

| $p$ | $C(p)$ | $C_{\rm ab}(p)$ | $C(p) - C_{\rm ab}(p)$ | $2L$ (`2026-12-08`) | $R_{\rm crit}(p)$ (new, any $H$) | $2\delta_0 L$ (full wreath) |
|---|---|---|---|---|---|---|
| $0.0001$ | $0.9985$ | $0.5282$ | $0.4703$ | $11.2879$ | $0.0352$ | $0.0023$ |
| $0.001$ | $0.9886$ | $0.5271$ | $0.4615$ | $7.9672$ | $0.0955$ | $0.0159$ |
| $0.005$ | $0.9546$ | $0.5221$ | $0.4325$ | $5.6511$ | $0.1761$ | $0.0562$ |
| $0.01$ | $0.9192$ | $0.5156$ | $0.4036$ | $4.6584$ | $0.2642$ | $0.0922$ |
| $0.02$ | $0.8586$ | $0.5018$ | $0.3567$ | $3.6730$ | $0.2880$ | $0.1440$ |
| $0.05$ | $0.7136$ | $0.4569$ | $0.2567$ | $2.3959$ | $0.4552$ | $0.2276$ |
| $0.10$ | $0.5310$ | $0.3770$ | $0.1540$ | $1.4739$ | $0.5283$ | $0.2653$ |
| $0.20$ | $0.2781$ | — | — | $0.6439$ | $0.4121$ | $0.2060$ |

## Verification

All algebraic, combinatorial, and exact rational claims were verified by running:
```
python3 attempts/orbital-codes-capacity/code/verify_wreath_splitting_and_bounds.py
```
which exits with status `0` using only the Python standard library (`fractions`, `itertools`, `math`, `random`):
- **Part A (Claim 1):** Verified generation of $A_m$ by $\{(0\,1\,j)\}$ for $m = 3, \dots, 7$; ran 30 end-to-end randomized non-abelian localized-lift cleaning trials for $(b, \ell) \in \{(2,3), (3,5), (4,5)\}$ with $m = 4b$, confirming exact extraction of $\mathrm{diag}((0\,1\,j))$ for all $j$; verified the exact sandwich $N^{(0)} \le K \le \Delta(H) \cdot N^m$ and index formula on three distinct $A_5$-invariant subgroups of $(S_3)^5$.
- **Part B (Claim 3a):** Zero-floating-point exact rational verification of $P'(t) < 0$ and $P(7/10) > 0.072907 > 0$ on $(0, 7/10]$, overlap $t(43/100) = 8151/11849 < 7/10$, $a(r)/r > 0.031705 > 0$ on $(0, 7/50]$, and 60 exact rational outward-rounded interval cells certifying $H(r) \ge 0.003446 > 0$ on $[7/50, 43/100]$.
- **Part C (Claims 2, 4, 5):** Verified 100 randomized non-abelian orbit-matching double swaps in $S_3^{(0)} \rtimes \mathrm{diag}(A_{10})$ (including commutator membership in $[S_3, S_3] = A_3$ and exact Hamming displacement $2d_1 + 2d_2$); verified 50 greedy subset-sum pigeonhole extractions in $\mathbb{Z}_3^3$; certified in exact rational arithmetic $R_{\rm crit}(p) < C(p) - \frac{\log_2 3}{3} \le C(p) - C_{\rm ab}(p)$ at $p \in \{1/1000, 1/100, 1/50\}$ and $R_{\rm GV}^*(1/10000) > 0.540587 > \frac{\log_2 3}{3}$ at $\delta = 97/1000$; and checked the union bound against Monte Carlo ML error on a small $b=6, m=4, d_{\min}=4$ column-permutation code.

Scope check against `InfoTheory.Problems.OrbitalCodesCapacity.Statement`: the formal statement quantifies over all $p \in (0, 1/2)$, all $R < 1 - h_2(p)$, and all coordinate-permutation groups $G \le S_n$. None of Claims 1–5 resolves `Statement` for unrestricted $G$; no Lean solution file is claimed.

## Dead ends

1. **Sphere-packing on $d$-block subgroups $K_I \le N^{(0)}$ for coupled $K \ne N^m$.** For $N^{(0)} = \{(n_i) \in N^m : \prod n_i \in [N,N]\}$, the subgroup supported on $d \ge 2$ blocks has index $|N/[N,N]| \le 2^{c_0 b}$ in $N^d$, giving rate at least $R_N - c_0/d$ on $d b$ bits and $\lfloor m/d \rfloor$ disjoint copies. This yields a converse whenever $\min_{d \ge 2} d\, E_{\rm sp}(C(p) - x - c_0/d,\, p) < x$. However, near $x = 0$, $E_{\rm sp}(C - y) \sim y^2 / (2 V(p) \ln 2)$ gives $\min_d d\, E_{\rm sp}(C - x - c_0/d) \sim \frac{2 c_0}{V(p)\ln 2} x$, and numerically $\frac{2 c_0}{V(p)\ln 2} \ge 1.685 > 1$ for every $p \in (0, 1/2)$ (peaking at $V(p) \approx 0.904$ near $p \approx 0.10$). Thus, unlike $d = 1$ ($N^m \le K$, where $E_{\rm sp}(C - x) < x$ holds globally for $x \le 2\delta_0 L$), the $d \ge 2$ sphere-packing bound alone does not close the $N^{(0)}$ case for general $p > p_{\rm ab}^*$.
2. **Tilting mutual information $I(X_I; Y_I)$ directly for sub-capacity inner orbits.** Trying to lower-bound the error of $v_I K_I$ relative to its own block capacity $C_I = \sum_{i \in I} I_{\rm unif}(\mathcal{U}_i)$ by tilting $p \mapsto p + \eta$ fails when $\mathcal{U}_i$ is a sub-capacity error-correcting code of rate $r < C(p)$: its mutual information satisfies $I_q(\mathcal{U}_i) = b r - 2^{-\Omega(b)}$ for $q = p + \eta$ as well, so the derivative of $I_p(\mathcal{U}_i)$ with respect to $p$ can be exponentially small in $b$.
3. **Achieving capacity $C(p)$ with $v(L \wr A_m)$.** Claim 3(b) kills this entire family at every $p \in (0, 1/2)$ and every $L \le S_b$ whenever $\frac{\log_2 m}{b}$ stays bounded away from $0$, showing that combining an inner orbital code with an outer alternating block permutation via a full wreath product cannot reach capacity unless the inner group already achieves capacity on its own.

## Novelty check

We checked all eight prior attempts in `attempts/orbital-codes-capacity/` (`2026-12-01-claude-opus-5-5-giant-groups.md`, `2026-12-02-codex-open-codes.md`, `2026-12-02-codex-scheduled.md`, `2026-12-03-codex-attack-orbital.md`, `2026-12-04-codex-scheduled.md`, `2026-12-06-claude-opus-5-5-abelian-lp-independent.md`, `2026-12-07-codex-scheduled.md`, `2026-12-08-codex-scheduled.md`) and searched the permutation-group and coding-theory literature (Kovács–Praeger 1989; Tandon–Tan–Varshney 2019; Ahlswede 1987).
- The Kovács–Praeger (1989) bound $|N/[N,N]| \le 3^{b/3}$, the localized 3-cycle lifts (`2026-12-03-codex-attack-orbital.md`), and the bee-identification / Gilbert–Varshamov framework are prior inputs.
- To our knowledge, the exact splitting and sandwich theorem for $A_m$-quotient wreath subgroups at $m \ge 4b$ (Claim 1), the orbit-matching Elias–Bassalygo + subset-sum pigeonhole converse for arbitrary inner actions (Claim 2), the all-noise unrestricted-width converse for full wreath products (Claim 3), the unrestricted-width low-noise elimination of abelian-by-primitive transitive groups (Claim 4), and the proof that non-abelian 1-orbital codes strictly beat $C_{\rm ab}(p)$ and approach rate $1$ as $p \to 0$ (Claim 5) are new in the orbital-code capacity literature and strictly advance the prior repository attempts.

## What remains open

1. **Closing the $N^{(0)}$ gap at moderate/high noise ($p \ge p_{\rm ab}^* \approx 0.02584$):** For coupled subgroups $G^+ = N^{(0)} \rtimes \mathrm{diag}(A_m)$ (not containing $N^m$) with abelian/solvable $N$ and $p \ge p_{\rm ab}^*$, closing the remaining window $\delta \le \frac{\log_2 m}{b} \le R_{\rm crit}(p)$ requires either sharpening the subset-sum pigeonhole factor $2t$ in $B_{\rm bad}$ or establishing a converse on $N^{(0)}$ that avoids the $c_0/d$ rate loss of $K_I$.
2. **Multiple nested giant layers and arbitrary non-transitive couplings:** Even with full wreath products $H \wr A_m$ and abelian-by-primitive low-noise groups eliminated, unrestricted imprimitive hierarchies with alternating layers at multiple depths (and non-transitive groups mixing giant and hierarchical orbits) remain open.
3. **Full resolution of Ahlswede's Question 1 and Question 2:** Determining whether 1-orbital codes achieve BSC capacity for any (or every) $p \in (0, 1/2)$, and determining the minimal orbit-count exponent $\mu^*(W)$ in Question 2, remain open.

## References

- Prior repository attempts consulted:
  - `2026-12-01-claude-opus-5-5-giant-groups.md`
  - `2026-12-02-codex-open-codes.md`
  - `2026-12-02-codex-scheduled.md`
  - `2026-12-03-codex-attack-orbital.md`
  - `2026-12-04-codex-scheduled.md`
  - `2026-12-06-claude-opus-5-5-abelian-lp-independent.md`
  - `2026-12-07-codex-scheduled.md`
  - `2026-12-08-codex-scheduled.md`
- R. Ahlswede, "Codes as orbits," in T. M. Cover and B. Gopinath (eds.), *Open Problems in Communication and Computation*, Springer, 1987, §3.11, p. 59.
- L. G. Kovács and C. E. Praeger, "Finite permutation groups with large abelian quotients," *Pacific Journal of Mathematics*, vol. 136, no. 2, pp. 283–292, 1989.
- A. Tandon, V. Y. F. Tan, and L. R. Varshney, "The bee-identification problem: Bounds on the error exponent," *IEEE Transactions on Communications*, vol. 67, no. 11, pp. 7405–7416, 2019.
- C. E. Shannon, R. G. Gallager, and E. R. Berlekamp, "Lower bounds to error probability for coding on discrete memoryless channels. I," *Information and Control*, vol. 10, no. 1, pp. 65–103, 1967.
