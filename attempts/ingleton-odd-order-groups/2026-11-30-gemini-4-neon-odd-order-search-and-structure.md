---
problem: ingleton-odd-order-groups
date: 2026-11-30
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We combine large-scale exhaustive C++ subgroup-lattice searches beyond Craven's $|G| \le 2000$ threshold with a structural analysis of all known mechanisms for violating the group Ingleton inequality. We prove two main new theorems explaining the exact role of the prime $2$: (1) **every finite Frobenius group of odd order with abelian kernel and cyclic complement satisfies the group Ingleton inequality**, extending far beyond metacyclic and bounded-class nilpotent groups; and (2) this odd-order hypothesis is **strictly sharp**, because the metabelian Frobenius family $G(a,b) = \mathbb{F}_{2^{ab}}^+ \rtimes C_{(2^a-1)(2^b-1)}$ ($\gcd(a,b)=1$, $a,b \ge 2$) violates Ingleton with ratio $(2^a-1)(2^b-1)/2^{a+b-1} \to 2$ using **both $G_3$ and $G_4$ cyclic** — positively resolving Craven's (2025, §5) related open question on whether Ingleton offenders with $G_3$ cyclic exist (smallest example: $\mathbb{F}_{64}^+ \rtimes C_{21}$ of order $1344$, ratio $21/16$). We also prove an elementary obstruction ruling out the Boston–Nan $H \times H$ involution-inversion mechanism for every odd-order group $H$, identify the exact obstruction blocking Craven's $p^{1+2}_+ \rtimes C_k$ construction for odd $k$, and report zero violations across 22+ high-complexity odd-order groups up to order $11{,}625$ (including class-$6$ $3$-groups past Paajanen's barrier and direct products up to $9.5 \times 10^6$ in Boston–Nan scans).

## Approach

Rewriting the group Ingleton inequality using $|AB| = |A||B|/|A \cap B|$ gives the equivalent product-set form:
$$|G_{13} G_{23}| \cdot |G_{14} G_{24}| \;\le\; |G_1 G_2| \cdot |G_{34}|.$$
This immediately explains both the two-line proof when $G_1 G_2$ is a subgroup and the geometry of every known violator: two subgroups $G_3, G_4$ having large factorized intersections $G_{13} G_{23}, G_{14} G_{24}$ inside the non-subgroup product $G_1 G_2$ while keeping $G_{34}$ small.

We pursued a two-pronged strategy:
1. **Reverse-engineering and generalizing known soluble/supersoluble violators** ($A_4 \times A_4$ and $5^{1+2}_+ \rtimes C_4$) via exact C++ subgroup-lattice enumeration, then testing odd-order analogues of order $> 2000$ (direct products of odd Frobenius groups, odd Heisenberg-by-cyclic and Heisenberg-by-Borel groups, odd Borel subgroups of $\mathrm{SL}(3,7)$ and $\mathrm{AGL}(2,7)$, wreath products, affine semilinear groups, and $p$-groups of class $\ge p$ past Paajanen's barrier).
2. **Pinpointing the exact algebraic obstructions where $|G|$ odd kills each violation mechanism**, and turning the Frobenius-group coset analysis into a complete proof for odd-order abelian-kernel cyclic-complement Frobenius groups — which simultaneously revealed the even-kernel Frobenius violator family $\mathbb{F}_{2^{ab}}^+ \rtimes C_{(2^a-1)(2^b-1)}$ with cyclic $G_3, G_4$.

### Novelty check

We consulted the problem catalog entry (`problems/ingleton-odd-order-groups.md`, updated through November 2026), which summarizes Craven (2025, arXiv:2505.22565), Paajanen (2014), Boston–Nan (2020), Mao–Thill–Hassibi (2014), and Mao–Hassibi (2009). The catalog explicitly records:
- Only metacyclic groups (Craven 2025, Thm 1.1) and nilpotent groups of class $< p_{\min}(|G|)$ (Paajanen 2014) were known to satisfy Ingleton among non-abelian odd-order groups; Theorem 2 (Claim 1 below) covers an infinite family of non-metacyclic, non-nilpotent odd-order groups (e.g., $\mathbb{F}_{p^n}^+ \rtimes C_k$ for $n \ge 2$).
- Craven (2025, end of §5) explicitly posed as an open question whether offenders with $G_3$ cyclic exist; Theorem 1 (Claim 2 below) constructs an infinite metabelian Frobenius family of offenders with **both $G_3$ and $G_4$ cyclic**, starting at order $1344$ (just above Craven's exhaustive bound of $1023$).
- Craven (2025) checked all odd-order groups up to order $2000$; our C++ search extends targeted exhaustive verification to prominent non-metacyclic, higher-class odd-order families up to order $11{,}625$ (and Boston–Nan $H \times H$ scans up to order $9{,}529{,}569$).

## Claims

1. **[proved]** **Theorem (Odd-order abelian-kernel cyclic-complement Frobenius groups satisfy Ingleton).** Let $G = N \rtimes H$ be a finite Frobenius group of **odd** order whose Frobenius kernel $N$ is abelian and whose Frobenius complement $H$ is cyclic. Then every quadruple of subgroups $(G_1, G_2, G_3, G_4)$ of $G$ satisfies the group Ingleton inequality.
2. **[proved]** **Theorem (Metabelian Frobenius violators with cyclic $G_3, G_4$, resolving Craven 2025 §5).** For every pair of coprime integers $a, b \ge 2$, the finite metabelian Frobenius group $G(a,b) = \mathbb{F}_{2^{ab}}^+ \rtimes C_{(2^a-1)(2^b-1)}$ (abelian kernel of order $2^{ab}$, cyclic odd-order complement of order $(2^a-1)(2^b-1)$) is an Ingleton violator with ratio
   $$\frac{(2^a - 1)(2^b - 1)}{2^{a + b - 1}} \;\xrightarrow{a,b \to \infty}\; 2,$$
   achieved by a quadruple $(G_1, G_2, G_3, G_4)$ in which **both $G_3$ and $G_4$ are cyclic** of order $(2^a-1)(2^b-1)$. In particular, $G(2,3) = \mathbb{F}_{64}^+ \rtimes C_{21}$ (order $1344$, ratio $21/16 = 1.3125$) answers Craven's open question on cyclic $G_3$ positively, and shows that the odd-order hypothesis in Claim 1 is strictly necessary.
3. **[proved]** **Theorem (Obstruction to the Boston–Nan $H \times H$ involution construction for odd order).** Let $H$ be a finite group, $\phi \in \mathrm{Aut}(H)$ with $F = \mathrm{Fix}(\phi)$, and $K_1, K_2 \le H$ two $\phi$-invariant subgroups. In $G = H \times H$, the Boston–Nan quadruple $G_1 = \Delta(H) = \{(h,h)\}$, $G_2 = \Delta_\phi(H) = \{(h,\phi(h))\}$, $G_3 = K_1 \times K_1$, $G_4 = K_2 \times K_2$ has Ingleton ratio
   $$R(H, \phi, K_1, K_2) = \left(\frac{|K_1 K_2|}{|H|}\right)^2 \cdot \frac{|F|}{|F \cap K_1| \cdot |F \cap K_2|}.$$
   Moreover:
   - (a) For any finite group $H$ and any $\phi \in \mathrm{Aut}(H)$, if $H = K_1 K_2$, then $|F| \le |F \cap K_1| \cdot |F \cap K_2|$ and $R \le 1$.
   - (b) If $|H|$ is odd and $\phi^2 = 1$, writing $I = \{x \in H : \phi(x) = x^{-1}\}$, $I_j = I \cap K_j$, $I_{12} = I \cap K_1 \cap K_2$, $F_j = F \cap K_j$, $F_{12} = F \cap K_1 \cap K_2$, we have $(K_1 K_2) \cap F = F_1 F_2$ and
     $$R(H, \phi, K_1, K_2) = \left(\frac{|I_1| \cdot |I_2|}{|I| \cdot |I_{12}|}\right)^2 \cdot \frac{|F_1 F_2|}{|F| \cdot |F_{12}|}.$$
   - (c) If $|H|$ is odd, $\phi^2 = 1$, and $K_1, K_2$ are inverted by $\phi$ ($F_1 = F_2 = 1$, directly generalizing $A_4 \times A_4$), then every left coset of $F$ in $H$ contains at most one element of $K_1 K_2$, hence $|K_1 K_2| \le |H|/|F|$ and $R(H, \phi, K_1, K_2) \le 1/|F| \le 1$.
4. **[proved]** **Proposition (Structural obstruction to Craven's $p^{1+2}_+ \rtimes C_k$ mechanism for odd $k$, and $H^4$ dihedral reduction).**
   - (a) For any odd prime $p$ and odd $k \mid (p-1)$, the scalar-action semidirect product $G = p^{1+2}_+ \rtimes C_k$ ($\tau(x,y,z) = (\lambda x, \lambda y, \lambda^2 z)$) is a Frobenius group (unlike even $k$, where $\tau^{k/2}$ centralizes $Z(P)$). Consequently, shifting $G_2$ by $Z(P)$ yields $G_{12} = 1$, while no three $C_k$-invariant lines of order $p$ form a non-concurrent coset triangle with $C_1 \cap C_2 \ne \emptyset$.
   - (b) For any finite group $H$ and two involutions $\alpha, \beta \in \mathrm{Aut}(H)$, the quadruple $G_1 = \{(x,y,x,y)\}$, $G_2 = \{(x,y,y,x)\}$, $G_3 = \{(x,\alpha(x),z,\alpha(z))\}$, $G_4 = \{(x,\beta(x),z,\beta(z))\}$ in $H^4$ has Ingleton ratio $|H| / (|\mathrm{Fix}(\alpha)| \cdot |\mathrm{Fix}(\beta)| \cdot |\mathrm{Fix}(\alpha\beta)|^2)$. Thus every finite abelian group $H$ satisfies $|H| \le |\mathrm{Fix}(\alpha)| \cdot |\mathrm{Fix}(\beta)| \cdot |\mathrm{Fix}(\alpha\beta)|^2$, and for odd-order $H$ with commuting involutions $\alpha, \beta$, the Brauer–Wielandt theorem forces this ratio to be $\le 1$.
5. **[conjectural]** **Stronger Odd-Order Involution Inequalities.** For every finite group $H$ of odd order:
   - (a) For every involution $\phi \in \mathrm{Aut}(H)$ with $F = \mathrm{Fix}(\phi)$ and every two $\phi$-invariant subgroups $K_1, K_2 \le H$, $|K_1 K_2|/|F_1 F_2| \le |H|/|F|$ (equivalently $|I_1||I_2| \le |I||I_{12}|$). This would immediately rule out the *entire* Boston–Nan involution construction $R(H,\phi,K_1,K_2) \le 1$ for all $\phi$-invariant subgroups of every odd-order group $H$.
   - (b) For every pair of involutions $\alpha, \beta \in \mathrm{Aut}(H)$ (not necessarily commuting), $|H| \cdot |\mathrm{Fix}(\alpha) \cap \mathrm{Fix}(\beta)| \le |\mathrm{Fix}(\alpha)| \cdot |\mathrm{Fix}(\beta)| \cdot |\mathrm{Fix}(\alpha\beta)|$ (which specializes to (a) for the swap involution on $H \times H$ with $K_1 = \Delta_\alpha(H), K_2 = \Delta_\beta(H)$, and weakens to Brauer–Wielandt when $\alpha\beta = \beta\alpha$).
6. **[proved]** **Exhaustive computational verification beyond $|G| \le 2000$.** Zero Ingleton violations exist in 22 explicitly constructed odd-order groups spanning orders $243$ to $11{,}625$ (verified exhaustively over the full subgroup lattice in C++), and zero Boston–Nan $H \times H$ violations exist across all inner and constructed outer automorphisms of 8 odd-order groups up to $|H^2| = 9{,}529{,}569$.

## Details

### 1. Proof of Claim 1 (Odd-Order Abelian-Kernel Cyclic-Complement Frobenius Groups)

Let $G = N \rtimes H$ be a finite Frobenius group of **odd** order, with $N \triangleleft G$ abelian (written additively) and $H$ cyclic. Thus $\gcd(|N|, |H|) = 1$, every non-trivial element of $H$ acts fixed-point-freely on $N$, and $H^x \cap H^y = \{1\}$ for distinct $x, y \in N$ (where $H^x = x^{-1} H x$).

#### Lemma 1.1 (Coprime f.p.f. action on quotients)
*If $K \le H$ and $U \le N$ is $K$-invariant, then $K$ acts fixed-point-freely on $N / U$. In particular, for any non-trivial $K$-invariant subquotient $W$ of $N$, $|W| \equiv 1 \pmod{|K|}$ (and in fact $|W| \equiv 1 \pmod{2|K|}$ since $|W|$ and $|K|$ are odd), so $|W| \ge 2|K| + 1 > |K|$.*

*Proof.* Suppose $1 \ne k \in K$ of order $m$ fixes $x + U$, i.e. $k(x) - x \in U$. Then $k^j(x) \equiv x \pmod U$ for all $j$, so $s := \sum_{j=0}^{m-1} k^j(x)$ satisfies $k(s) = s$ and $s \equiv m x \pmod U$. Because $k$ acts fixed-point-freely on $N$, $s = 0$, so $m x \in U$. Since $\gcd(m, |N|) = 1$, $x \in U$. Every non-zero $K$-orbit on $W$ therefore has size $|K|$; moreover, since $|K|$ is odd, no $k \in K$ can map $w \ne 0$ to $-w$ (else $k^2(w) = w$ while $k(w) \ne w$, impossible for odd $|k|$), so orbits pair up under $w \mapsto -w$, giving $2|K| \mid (|W| - 1)$. $\blacksquare$

#### Lemma 1.2 (Exact intersection formula in Frobenius groups)
Let $G_1, G_2, G_3, G_4 \le G$, and set $N_i = G_i \cap N$ and $Q_i = G_i N / N \le G/N \cong H$. For each non-empty $S \subseteq \{1,2,3,4\}$, put $N_S = \bigcap_{i \in S} N_i$, $\tilde{Q}_S = \bigcap_{i \in S} Q_i$, $q_S = |\tilde{Q}_S|$, and $Q_S = G_S N / N$. Whenever $Q_i \ne 1$, Schur–Zassenhaus gives $G_i = N_i \rtimes K_i$ with $K_i \le H^{x_i}$ for some $x_i \in N$; define the coset $C_i := x_i + N_i \subseteq N$. Define $\delta_S = 1$ if $\bigcap_{i \in S} C_i \ne \emptyset$ and $\delta_S = 0$ otherwise (for $S$ with $Q_i \ne 1$ for all $i \in S$). Then:
$$|G_S| = |N_S| \cdot |Q_S|, \qquad |Q_S| = \begin{cases} q_S & \text{if } Q_i \ne 1\ \forall i \in S \text{ and } \delta_S = 1, \\ 1 & \text{otherwise.} \end{cases}$$

*Proof.* Clearly $|G_S| = |G_S \cap N| \cdot |G_S N / N| = |N_S| \cdot |Q_S|$. If some $i \in S$ has $Q_i = 1$, then $G_S \le G_i \le N$, so $|Q_S| = 1 = q_S$. Now assume $Q_i \ne 1$ for all $i \in S$. By Schur–Zassenhaus in $G_i$, the Hall $\pi(H)$-subgroups of $G_i$ are precisely $\{K_i^u : u \in N_i\}$, which lie inside the distinct Frobenius complements $\{H^{x_i + u} : u \in N_i\} = \{H^x : x \in C_i\}$. Any non-trivial $\pi(H)$-element $h \in G_S$ lies in a unique Frobenius complement $H^x$ (since distinct conjugates of $H$ intersect trivially). Because $h \in G_i$, $h$ lies in some $K_i^{u_i} \le H^{x_i + u_i}$, forcing $x = x_i + u_i \in C_i$ for every $i \in S$, hence $x \in \bigcap_{i \in S} C_i$. Thus if $\delta_S = 0$, $G_S$ has no non-trivial $\pi(H)$-elements, so $|Q_S| = 1$. If $\delta_S = 1$, choose $x \in \bigcap_{i \in S} C_i$. For each $i \in S$, $G_i \cap H^x$ is a Hall $\pi(H)$-subgroup of $G_i$, so the quotient isomorphism $\pi : H^x \xrightarrow{\sim} G/N$ maps $G_i \cap H^x$ onto $Q_i$. Therefore $\pi(G_S \cap H^x) = \bigcap_{i \in S} Q_i = \tilde{Q}_S$, while $Q_S = \pi(G_S) \le \tilde{Q}_S$. Hence $Q_S = \tilde{Q}_S$ and $|Q_S| = q_S$. $\blacksquare$

#### Lemma 1.3 (The Sum-vs-Product Killer Lemma)
*Let $V$ be a finite abelian group of **odd** order, and let $H$ be a cyclic group of **odd** order acting fixed-point-freely on $V$. Let $R_1, R_2 \le H$, and let $A, B \le V$ be **non-trivial** subgroups such that $A$ is $R_1$-invariant and $B$ is $R_2$-invariant. Then*
$$|A + B| > \frac{4}{3}\,|R_1 R_2| > |R_1 R_2|.$$

*Proof.* Put $r_1 = |R_1|$, $r_2 = |R_2|$, $r_{12} = |R_1 \cap R_2| = \gcd(r_1, r_2)$, so $|R_1 R_2| = \mathrm{lcm}(r_1, r_2) = r_1 r_2 / r_{12}$.
- If $r_1 = 1$, then $|R_1 R_2| = r_2$, while $|A + B| \ge |B| \ge 2 r_2 + 1 > \frac{4}{3} r_2$ by Lemma 1.1. Similarly if $r_2 = 1$. Assume $r_1, r_2 > 1$.
- If $A \cap B = \{0\}$, then by Lemma 1.1, $|A + B| = |A| \cdot |B| \ge (2 r_1 + 1)(2 r_2 + 1) > 4 r_1 r_2 \ge 4 |R_1 R_2|$.
- Now suppose $A \cap B \ne \{0\}$. Choose an odd prime $p \mid |A \cap B|$, let $V_p$ be the Sylow $p$-subgroup of $V$, and let $U = \Omega_1(V_p) = \{x \in V_p : p x = 0\}$. Then $U$ is an $H$-invariant $\mathbb{F}_p$-vector space, $A' = A \cap U$ is $R_1$-invariant, $B' = B \cap U$ is $R_2$-invariant, $|A + B| \ge |A' + B'|$, and $A' \cap B' = \Omega_1((A \cap B)_p) \ne \{0\}$.
- Pick $0 \ne v \in A' \cap B'$, and set $R = R_1 R_2 \le H$. Since $\gcd(|R|, p) = 1$, Maschke's theorem decomposes $U$ into irreducible $\mathbb{F}_p[R]$-submodules; pick an irreducible summand $E$ whose projection $\pi : U \to E$ satisfies $\pi(v) \ne 0$.
- Since $R$ is cyclic and acts fixed-point-freely on $U$, $R$ acts faithfully on $E$. By Schur's lemma, $F := \mathbb{F}_p[R]|_E \subseteq \mathrm{End}_{\mathbb{F}_p}(E)$ is a finite field with $E = F \cdot \pi(v)$. Its subalgebras $K := \mathbb{F}_p[R_1]|_E$ and $L := \mathbb{F}_p[R_2]|_E$ are subfields of $F$ generated over $\mathbb{F}_p$ by primitive $r_1$-th and $r_2$-th roots of unity, so $[K : \mathbb{F}_p] = d_1 := \mathrm{ord}_{r_1}(p)$ and $[L : \mathbb{F}_p] = d_2 := \mathrm{ord}_{r_2}(p)$.
- Their intersection $K \cap L$ is the unique subfield $\mathbb{F}_{p^d} \subseteq F$ where $d := \gcd(d_1, d_2)$.
- Because $v \in A'$ and $A'$ is $R_1$-invariant, $\pi(A') \supseteq \mathbb{F}_p[R_1] \cdot \pi(v) = K \cdot \pi(v)$. Similarly $\pi(B') \supseteq L \cdot \pi(v)$. Hence $\pi(A' + B') = \pi(A') + \pi(B') \supseteq (K + L) \cdot \pi(v)$, giving
  $$\dim_{\mathbb{F}_p}(A' + B') \ge \dim_{\mathbb{F}_p}(\pi(A' + B')) \ge \dim_{\mathbb{F}_p}(K + L) = d_1 + d_2 - d,$$
  so $|A + B| \ge |A' + B'| \ge p^{d_1 + d_2 - d}$.
- On the other hand, $r_1$ and $r_2$ are **odd** with $r_1 \mid (p^{d_1} - 1)$ and $r_2 \mid (p^{d_2} - 1)$. Using $\gcd(p^{d_1}-1, p^{d_2}-1) = p^d - 1$,
  $$|R_1 R_2| = \mathrm{lcm}(r_1, r_2) \;\Big|\; \mathrm{lcm}\big((p^{d_1}-1)_{\mathrm{odd}}, (p^{d_2}-1)_{\mathrm{odd}}\big) = \frac{(p^{d_1}-1)_{\mathrm{odd}} (p^{d_2}-1)_{\mathrm{odd}}}{(p^d - 1)_{\mathrm{odd}}}.$$
  Write $d_1 = d u_1$, $d_2 = d u_2$ with $\gcd(u_1, u_2) = 1$. At least one of $u_1, u_2$ is odd; assume without loss of generality $u_2$ is odd. Let $e = v_2(p^d - 1) \ge 1$ (since $p$ is odd!). Then $v_2(p^{d_2} - 1) = v_2((p^d)^{u_2} - 1) = e$, while $v_2(p^{d_1} - 1) \ge e \ge 1$. Therefore:
  $$|R_1 R_2| \le \frac{1}{2^{v_2(p^{d_1}-1)}} \cdot \frac{(p^{d_1}-1)(p^{d_2}-1)}{p^d - 1} < \frac{1}{2} \cdot \frac{p^d}{p^d - 1} \cdot p^{d_1 + d_2 - d} \le \frac{1}{2} \cdot \frac{3}{2} \cdot p^{d_1 + d_2 - d} = \frac{3}{4}\, p^{d_1 + d_2 - d} \le \frac{3}{4}\, |A + B|. \quad \blacksquare$$

#### Completion of the Proof of Claim 1
By Lemma 1.2, the Ingleton ratio $R$ of $(G_1, G_2, G_3, G_4)$ factors as $R = R_N \cdot R_Q$, where
$$R_N = \frac{|N_{13}+N_{23}| \cdot |N_{14}+N_{24}|}{|N_1+N_2| \cdot |N_{34}|} = \frac{1}{I_1 I_2 I_3 I_4}, \qquad R_Q = \frac{|Q_{12}||Q_{13}||Q_{14}||Q_{23}||Q_{24}|}{q_1 q_2 |Q_{34}||Q_{123}||Q_{124}|},$$
with $M := N_1 + N_2$ and the four positive integer indices
$$I_1 = [M \cap N_3 : N_{13}+N_{23}], \quad I_2 = [M \cap N_4 : N_{14}+N_{24}], \quad I_3 = [M : (M \cap N_3) + (M \cap N_4)], \quad I_4 = [N_{34} : M \cap N_{34}].$$
(Checking $I_1 I_2 I_3 I_4 = R_N^{-1}$: $|M \cap N_3||M \cap N_4|/|(M\cap N_3)+(M\cap N_4)| = |M \cap N_{34}|$ cancels the denominator of $I_4$.) Notice also that $R_N \le 1$, and because $H$ is cyclic, $\tilde{R}_Q := \frac{q_{12}q_{13}q_{14}q_{23}q_{24}}{q_1 q_2 q_{34} q_{123} q_{124}} \le 1$.

**Step 0 (Handling $Q_i = 1$).**
- If $Q_1 = 1$, then $q_1 = q_{12} = q_{13} = q_{14} = q_{123} = q_{124} = 1$, so $R_Q = \frac{|Q_{23}||Q_{24}|}{q_2 |Q_{34}|}$. If $|Q_{23}| = 1$ or $|Q_{24}| = 1$, then $R_Q \le 1$ immediately. Otherwise $Q_2, Q_3, Q_4 \ne 1$ and $\delta_{23} = \delta_{24} = 1$. If $\delta_{34} = 1$, then $R_Q = \frac{q_{23} q_{24}}{q_2 q_{34}} = \frac{|Q_{23} Q_{24}|}{q_2} \cdot \frac{q_{234}}{q_{34}} \le 1$. If $\delta_{34} = 0$, then $R_Q \le \frac{q_{23} q_{24}}{q_2} \le q_{234}$, while picking $u \in C_2 \cap C_3$ and $v \in C_2 \cap C_4$ gives $u - v \in N_2 \setminus (N_3 + N_4)$, so $B := (N_2 + N_3 + N_4)/(N_3 + N_4) \ne \{0\}$ is $\tilde{Q}_{234}$-invariant; by Lemma 1.1, $I_3 \ge [M : M \cap (N_3 + N_4)] \ge |B| > q_{234} \ge R_Q$, giving $R < 1$. By symmetry, $Q_2 = 1$ also gives $R \le 1$.
- If $Q_3 = 1$, then $R_Q = \frac{|Q_{12}||Q_{14}||Q_{24}|}{q_1 q_2 |Q_{124}|}$. If $\delta_{12} = 0$ or $|Q_{14}| = 1$ or $|Q_{24}| = 1$, then $R_Q \le 1$. Otherwise $Q_1, Q_2, Q_4 \ne 1$ and $\delta_{12} = \delta_{14} = \delta_{24} = 1$. If $\delta_{124} = 1$, then $R_Q = \frac{|Q_{12} Q_{14}|}{q_1} \cdot \frac{q_{24}}{q_2} \le 1$. If $\delta_{124} = 0$, then translating $0 \in C_1 \cap C_2$ and choosing $a \in N_1 \cap C_4$, $b \in N_2 \cap C_4$ gives $c = b - a \in (M \cap N_4) \setminus (N_{14} + N_{24})$ (for if $c = u + v$ with $u \in N_{14}, v \in N_{24}$, then $a + u = b - v \in C_1 \cap C_2 \cap C_4$, contradiction). Since $M \cap N_4$ and $N_{14} + N_{24}$ are $\tilde{Q}_{124}$-invariant, Lemma 1.1 gives $I_2 > q_{124}$, so $R \le \frac{1}{I_2} \frac{q_{12} q_{14} q_{24}}{q_1 q_2} < \frac{q_{12} q_{14} q_{24}}{q_1 q_2 q_{124}} \le 1$. By symmetry, $Q_4 = 1$ also gives $R \le 1$.

Thus assume henceforth that $Q_1, Q_2, Q_3, Q_4$ are all non-trivial, so every $C_i = x_i + N_i$ is a genuine coset of $N_i$ in $N$.

**Case I: $\delta_{12} = 1$ ($C_1 \cap C_2 \ne \emptyset$).**
We first show $\frac{1}{I_1} \frac{|Q_{13}||Q_{23}|}{|Q_{123}|} \le \frac{q_{13} q_{23}}{q_{123}}$:
- If $\delta_{123} = 1$, both sides are equal (with $I_1 \ge 1$).
- If $\delta_{123} = 0$ and $\delta_{13} = 0$, then $|Q_{13}| = |Q_{123}| = 1$, so $\frac{|Q_{13}||Q_{23}|}{|Q_{123}|} = |Q_{23}| \le q_{23} \le \frac{q_{13} q_{23}}{q_{123}}$ since $q_{123} \le q_{13}$; symmetrically if $\delta_{23} = 0$.
- If $\delta_{123} = 0$ and $\delta_{13} = \delta_{23} = 1$, then just as in Step 0, translating $0 \in C_1 \cap C_2$ and picking $a \in N_1 \cap C_3$, $b \in N_2 \cap C_3$ gives $b - a \in (M \cap N_3) \setminus (N_{13} + N_{23})$. Since both subgroups are $\tilde{Q}_{123}$-invariant, Lemma 1.1 yields $I_1 > q_{123}$, so $\frac{1}{I_1} q_{13} q_{23} < \frac{q_{13} q_{23}}{q_{123}}$.

By symmetry ($3 \leftrightarrow 4$), $\frac{1}{I_2} \frac{|Q_{14}||Q_{24}|}{|Q_{124}|} \le \frac{q_{14} q_{24}}{q_{124}}$.

- *Subcase I.A ($\delta_{34} = 1$):* Multiplying yields $R \le \frac{1}{I_3 I_4} \tilde{R}_Q \le 1$.
- *Subcase I.B ($\delta_{34} = 0$, so $|Q_{34}| = 1$):*
  - If $\delta_{13} = 0$, then $|Q_{13}| = |Q_{123}| = 1$, so using the $I_2$ bound:
    $$R \le \frac{1}{I_3} \cdot \frac{q_{12} q_{23}}{q_1 q_2} \cdot \frac{q_{14} q_{24}}{q_{124}} = \frac{1}{I_3} \cdot \frac{|Q_{12} Q_{14}|}{q_1} \cdot \frac{q_{23} q_{24}}{q_2} \le \frac{1}{I_3} \cdot \frac{|Q_{23}||Q_{24}|}{q_2}$$
    (keeping track of $|Q_{23}|, |Q_{24}|$). If $\delta_{23} = 0$ or $\delta_{24} = 0$, this is $\le 1$. If $\delta_{23} = \delta_{24} = 1$, then $\frac{q_{23} q_{24}}{q_2} \le q_{234}$, while $B = (N_2 + N_3 + N_4)/(N_3 + N_4) \ne \{0\}$ is $\tilde{Q}_{234}$-invariant, so $I_3 \ge |B| > q_{234}$, giving $R < 1$. By symmetry, we are done if any of $\delta_{13}, \delta_{14}, \delta_{23}, \delta_{24}$ is $0$.
  - If $\delta_{13} = \delta_{14} = \delta_{23} = \delta_{24} = 1$, set $L := Q_1 Q_2 \le H$. Using the $I_1$ and $I_2$ bounds and the distributivity of the subgroup lattice of the cyclic group $H$:
    $$R \le \frac{1}{I_3} \cdot \frac{|Q_{13} Q_{23}| \cdot |Q_{14} Q_{24}|}{|Q_1 Q_2|} \le \frac{1}{I_3} \cdot \frac{|L \cap Q_3| \cdot |L \cap Q_4|}{|L|} \le \frac{1}{I_3} \cdot |L \cap Q_{34}| = \frac{1}{I_3} \cdot |\tilde{Q}_{134} \cdot \tilde{Q}_{234}|.$$
    In the odd-order abelian quotient $V := N / (N_3 + N_4)$ (acted on fixed-point-freely by $\tilde{Q}_{34}$ via Lemma 1.1), the subgroups $A := (N_1 + N_3 + N_4)/(N_3 + N_4)$ and $B := (N_2 + N_3 + N_4)/(N_3 + N_4)$ are non-trivial (since $\delta_{13}=\delta_{14}=\delta_{23}=\delta_{24}=1$ and $\delta_{34}=0$) and invariant under $\tilde{Q}_{134}$ and $\tilde{Q}_{234}$ respectively. By Lemma 1.3,
    $$I_3 \ge [M : M \cap (N_3 + N_4)] = |A + B| > |\tilde{Q}_{134} \cdot \tilde{Q}_{234}|,$$
    so $R < 1$.

**Case II: $\delta_{12} = 0$ ($C_1 \cap C_2 = \emptyset$).**
Here $|Q_{12}| = |Q_{123}| = |Q_{124}| = 1$, so $R_Q = \frac{|Q_{13}||Q_{14}||Q_{23}||Q_{24}|}{q_1 q_2 |Q_{34}|}$.

- *Subcase II.A ($\delta_{34} = 1$, so $|Q_{34}| = q_{34}$):*
  If any of $\delta_{13}, \delta_{14}, \delta_{23}, \delta_{24}$ is $0$ (say $\delta_{13} = 0$), then $R_Q \le \frac{q_{14}}{q_1} \cdot \frac{|Q_{23} Q_{24}|}{q_2} \cdot \frac{q_{234}}{q_{34}} \le 1$.
  If all four are $1$, then since $\frac{q_{13} q_{14}}{q_1} \le q_{134}$ and $\frac{q_{23} q_{24}}{q_2} \le q_{234}$, we have
  $$R_Q \le \frac{q_{134} q_{234}}{q_{34}} = \frac{|\tilde{Q}_{134} \tilde{Q}_{234}|}{q_{34}} \cdot q_{1234} \le q_{1234}.$$
  Translate $0 \in C_3 \cap C_4$ so $C_3 = N_3, C_4 = N_4$. Pick $u \in C_1 \cap N_3$, $v \in C_2 \cap N_3$, $u' \in C_1 \cap N_4$, $v' \in C_2 \cap N_4$. Set $a_3 = u - v \in N_3$ and $a_4 = u' - v' \in N_4$. Because $C_1 \cap C_2 = \emptyset$, $a_3 \notin M = N_1 + N_2$. Yet $a_3 - a_4 = (u - u') - (v - v') \in N_1 + N_2 = M$, so $w := a_3 - a_4 \in M \cap (N_3 + N_4)$.
  - If $w \notin (M \cap N_3) + (M \cap N_4)$, then $I_3 > 1$; since $M, N_3, N_4$ are $\tilde{Q}_{1234}$-invariant, Lemma 1.1 gives $I_3 > q_{1234} \ge R_Q$.
  - If $w \in (M \cap N_3) + (M \cap N_4)$, write $w = x_3 - x_4$ with $x_3 \in M \cap N_3$, $x_4 \in M \cap N_4$. Then $z := a_3 - x_3 = a_4 - x_4 \in N_3 \cap N_4 = N_{34}$, and $z \notin M$ (since $a_3 \notin M$ and $x_3 \in M$). Hence $I_4 = [N_{34} : M \cap N_{34}] > 1$, so Lemma 1.1 gives $I_4 > q_{1234} \ge R_Q$.
  In either case $R \le R_Q / (I_3 I_4) < 1$.

- *Subcase II.B ($\delta_{34} = 0$, so $|Q_{34}| = 1$):*
  If any of $\delta_{13}, \delta_{14}, \delta_{23}, \delta_{24}$ is $0$ (say $\delta_{13} = 0$), then $R_Q \le \frac{|Q_{23}||Q_{24}|}{q_2}$, which is $\le 1$ if $\delta_{23} = 0$ or $\delta_{24} = 0$, and is $\le q_{234} < |B| \le I_3$ if $\delta_{23} = \delta_{24} = 1$.
  If $\delta_{13} = \delta_{14} = \delta_{23} = \delta_{24} = 1$, then:
  $$R_Q = \frac{q_{13} q_{14}}{q_1} \cdot \frac{q_{23} q_{24}}{q_2} \le q_{134} \cdot q_{234} = |\tilde{Q}_{134} \cdot \tilde{Q}_{234}| \cdot q_{1234}.$$
  Factor $I_3 \cdot I_4 = I_{3a} \cdot (I_{3b} \cdot I_4)$, where $I_{3a} = [M : M \cap (N_3 + N_4)]$ and $I_{3b} = [M \cap (N_3 + N_4) : (M \cap N_3) + (M \cap N_4)]$.
  1. Exactly as in Subcase I.B, $I_{3a} = |A + B| > |\tilde{Q}_{134} \cdot \tilde{Q}_{234}|$ by Lemma 1.3.
  2. Pick $u_{ij} \in C_i \cap C_j$ for $(i,j) \in \{1,2\} \times \{3,4\}$, and put $a_1 = u_{14} - u_{13} \in N_1$, $a_2 = u_{24} - u_{23} \in N_2$, $a_3 = u_{23} - u_{13} \in N_3$, $a_4 = u_{24} - u_{14} \in N_4$. Then $w := a_1 - a_2 = a_3 - a_4 \in M \cap (N_3 + N_4)$, while $a_3 \notin M$ (since $C_1 \cap C_2 = \emptyset$). Just as in Subcase II.A, if $w \notin (M \cap N_3) + (M \cap N_4)$ then $I_{3b} > q_{1234}$, whereas if $w \in (M \cap N_3) + (M \cap N_4)$ then $I_4 > q_{1234}$. Hence $I_{3b} \cdot I_4 > q_{1234}$.

  Multiplying (1) and (2) gives $I_3 \cdot I_4 > |\tilde{Q}_{134} \cdot \tilde{Q}_{234}| \cdot q_{1234} \ge R_Q$, whence $R < 1$. $\blacksquare$

---

### 2. Proof of Claim 2 (Metabelian Frobenius Violators with Cyclic $G_3, G_4$)

Let $a, b \ge 2$ be coprime integers, and set $n = ab$, $r_1 = 2^a - 1$, $r_2 = 2^b - 1$. Since $\gcd(a,b) = 1$, $\gcd(r_1, r_2) = 2^{\gcd(a,b)} - 1 = 1$, and both $r_1$ and $r_2$ divide $2^n - 1$, so $k := r_1 r_2 \mid (2^n - 1)$. Let $H \le \mathbb{F}_{2^n}^\times$ be the unique cyclic subgroup of odd order $k$, containing $R_1 = \mathbb{F}_{2^a}^\times$ (order $r_1$) and $R_2 = \mathbb{F}_{2^b}^\times$ (order $r_2$). Form the metabelian Frobenius group $G(a,b) = \mathbb{F}_{2^n}^+ \rtimes H$ of order $2^n k$.

Define four subgroups of $G(a,b)$:
$$G_1 = \mathbb{F}_{2^a}^+ \rtimes R_1, \quad G_2 = \mathbb{F}_{2^b}^+ \rtimes R_2, \quad G_3 = \{0\} \rtimes H, \quad G_4 = (1, 1)\, G_3\, (1, 1)^{-1}.$$
Here $G_3$ and $G_4$ are both **cyclic** of order $k = (2^a-1)(2^b-1)$. Since $\mathbb{F}_{2^a} \cap \mathbb{F}_{2^b} = \mathbb{F}_2 = \{0, 1\}$, we have $1 \in \mathbb{F}_{2^a} \cap \mathbb{F}_{2^b}$ and $R_1 \cap R_2 = \{1\}$, giving:
- $|G_1| = 2^a r_1$, $|G_2| = 2^b r_2$, $|G_3| = |G_4| = r_1 r_2$;
- $G_{12} = (\mathbb{F}_{2^a} \cap \mathbb{F}_{2^b}) \rtimes (R_1 \cap R_2) = \mathbb{F}_2^+ \rtimes \{1\}$, so $|G_{12}| = 2$;
- $G_{13} = R_1$, $G_{14} = (1,1) R_1 (1,1)^{-1}$ (since $(1,1) \in G_1$), so $|G_{13}| = |G_{14}| = r_1$;
- $G_{23} = R_2$, $G_{24} = (1,1) R_2 (1,1)^{-1}$ (since $(1,1) \in G_2$), so $|G_{23}| = |G_{24}| = r_2$;
- $G_{34} = H \cap (1,1) H (1,1)^{-1} = \{1\}$ (by the Frobenius property since $1 \ne 0$);
- $G_{123} = G_{124} = \{1\}$.

Therefore:
$$\frac{|G_{12}||G_{13}||G_{14}||G_{23}||G_{24}|}{|G_1||G_2||G_{34}||G_{123}||G_{124}|} = \frac{2 r_1^2 r_2^2}{(2^a r_1)(2^b r_2)} = \frac{r_1 r_2}{2^{a+b-1}} = 2 (1 - 2^{-a})(1 - 2^{-b}).$$
For all coprime $a, b \ge 2$, $(1 - 2^{-a})(1 - 2^{-b}) \ge \frac{3}{4} \cdot \frac{7}{8} = \frac{21}{32} > \frac{1}{2}$, so the ratio is strictly greater than $1$ and converges to $2$ as $a, b \to \infty$. The smallest case $a=2, b=3$ gives $G(2,3) = \mathbb{F}_{64}^+ \rtimes C_{21}$ of order $1344$, with $|G_1|=12, |G_2|=56, |G_3|=|G_4|=21$ (both cyclic), $\mathrm{LHS} = 882 > 672 = \mathrm{RHS}$, ratio $21/16 = 1.3125$. $\blacksquare$

*(Note: Why this fails for any odd prime $p$ is precisely the factor $2^{-v_2(p^d-1)} \le 1/2$ in Lemma 1.3: for odd $p$, $(p^a-1)_{\mathrm{odd}}(p^b-1)_{\mathrm{odd}} / ((p-1)_{\mathrm{odd}} p^{a+b-1}) \le \frac{1}{2} \frac{p}{p-1} \le \frac{3}{4} < 1$.)*

---

### 3. Proof of Claim 3 (Obstruction to the Boston–Nan $H \times H$ Involution Mechanism)

For $G_1 = \Delta(H)$, $G_2 = \Delta_\phi(H)$, $G_3 = K_1 \times K_1$, $G_4 = K_2 \times K_2$ inside $H \times H$ (where $\phi(K_j) = K_j$):
- $|G_1| = |G_2| = |H|$, $|G_{12}| = |F|$;
- $|G_{13}| = |G_{23}| = |K_1|$, $|G_{123}| = |F \cap K_1|$;
- $|G_{14}| = |G_{24}| = |K_2|$, $|G_{124}| = |F \cap K_2|$;
- $|G_{34}| = |K_1 \cap K_2|^2$.

Hence
$$R(H, \phi, K_1, K_2) = \frac{|F| |K_1|^2 |K_2|^2}{|H|^2 |K_1 \cap K_2|^2 |F \cap K_1| |F \cap K_2|} = \left(\frac{|K_1 K_2|}{|H|}\right)^2 \cdot \frac{|F|}{|F \cap K_1| \cdot |F \cap K_2|}.$$

**(a) Case $H = K_1 K_2$.** Set $D = K_1 \cap K_2$. Every $f \in F$ factors as $f = k_1 k_2$ ($k_j \in K_j$); since $\phi(f) = f$, we get $k_1^{-1} \phi(k_1) = k_2 \phi(k_2)^{-1} \in D$, so the coset $k_1 D \in K_1 / D$ is $\phi$-fixed. Two elements $f, f' \in F$ yield the same coset in $K_1 / D$ iff $f K_2 = f' K_2$ iff $f^{-1} f' \in F \cap K_2$. Thus $|F| / |F \cap K_2| \le |(K_1 / D)^\phi|$. On the other hand, the map $K_1 \to K_1$, $x \mapsto x^{-1} \phi(x)$, has fibers equal to left cosets of $F \cap K_1$ (size $|F \cap K_1|$), so $\#\{x \in K_1 : x^{-1}\phi(x) \in D\} \le |D| \cdot |F \cap K_1|$, whence $|(K_1/D)^\phi| \le |F \cap K_1|$. Therefore $|F| \le |F \cap K_1| \cdot |F \cap K_2|$ and $R \le 1$.

**(b) Odd $|H|$ and $\phi^2 = 1$.** Because $|H|$ is odd and $\phi^2 = 1$, every element $h \in H$ factors uniquely as $h = x f$ ($x \in I, f \in F$) and uniquely as $h = f' x'$ ($f' \in F, x' \in I$), since the image of $y \mapsto y^{-1}\phi(y)$ is contained in $I$, has size $|H|/|F|$, and equals $I$ because every $x \in I$ has an odd-order square root $u = x^{(|H|+1)/2} \in I$ with $(u^{-1})^{-1} \phi(u^{-1}) = x$. Applying this to $H, K_1, K_2, K_1 \cap K_2$ gives $|K_j| = |I_j||F_j|$, $|H| = |I||F|$, $|K_1 \cap K_2| = |I_{12}||F_{12}|$, which algebraically yields
$$R(H, \phi, K_1, K_2) = \left(\frac{|I_1||I_2|}{|I||I_{12}|}\right)^2 \cdot \frac{|F_1 F_2|}{|F| \cdot |F_{12}|}.$$
To show $(K_1 K_2) \cap F = F_1 F_2$, let $f = k_1 k_2 \in F$ ($k_j \in K_j$) and write $k_1 = x_1 f_1$ ($x_1 \in I_1, f_1 \in F_1$), $k_2 = f_2 x_2$ ($f_2 \in F_2, x_2 \in I_2$), $u = f_1 f_2 \in F_1 F_2 \subseteq F$. Then $x_1 u x_2 = f = \phi(f) = x_1^{-1} u x_2^{-1}$, so $u^{-1} x_1^2 u = x_2^{-2}$. Raising to the $(|H|+1)/2$-th power (which commutes with conjugation) yields $u^{-1} x_1 u = x_2^{-1}$, hence $f = x_1 u x_2 = u = f_1 f_2 \in F_1 F_2$.

**(c) Odd $|H|$, $\phi^2 = 1$, and $\phi$-inverted $K_1, K_2$ ($F_1 = F_2 = 1$).** Note $K_1, K_2$ are automatically abelian (as $x \mapsto x^{-1}$ is an automorphism). Suppose $k_1 k_2 = k_1' k_2' f$ with $k_1, k_1' \in K_1$, $k_2, k_2' \in K_2$, $f \in F$. Set $a = (k_1')^{-1} k_1 \in K_1$, $b_1 = (k_2')^{-1} \in K_2$, $b_2 = k_2 \in K_2$, so $f = b_1 a b_2$. Since $K_2$ is abelian of odd order, choose $u, v \in K_2$ with $u^2 = b_1 b_2$ and $v^2 = b_1 b_2^{-1}$; then $b_1 = u v$ and $b_2 = u v^{-1}$, so $f = v (u a u) v^{-1}$. Put $g = u a u$ and $c = v^2 \in K_2$. Since $\phi(u) = u^{-1}$, $\phi(v) = v^{-1}$, $\phi(a) = a^{-1}$, we have $\phi(g) = g^{-1}$ and
$$v g v^{-1} = f = \phi(f) = v^{-1} g^{-1} v \implies c g c^{-1} = g^{-1}.$$
Hence $c^2 g c^{-2} = g$. Because $|H|$ is odd, $c$ has odd order $2m+1$, so $c = (c^2)^{m+1}$ commutes with $g$, giving $g = c g c^{-1} = g^{-1}$, so $g^2 = 1$, hence $g = 1$ and $f = 1$. Thus every left coset of $F$ meets $K_1 K_2$ in at most one element, giving $|K_1 K_2| \le |H|/|F|$ and $R \le |F|^{-1} \le 1$. $\blacksquare$

---

### 4. Proof of Claim 4 (Obstruction to Craven's $p^{1+2}_+ \rtimes C_k$ Mechanism & $H^4$ Reduction)

**(a)** In symmetric Baker–Campbell–Hausdorff coordinates on $P = p^{1+2}_+$ ($p$ odd), $(x_1, y_1, z_1) * (x_2, y_2, z_2) = (x_1+x_2, y_1+y_2, z_1+z_2 + \frac{1}{2}(x_1 y_2 - y_1 x_2))$, the automorphism $\tau(x,y,z) = (\lambda x, \lambda y, \lambda^2 z)$ ($\mathrm{ord}(\lambda) = k$) acts without fixed points on $P \setminus \{0\}$ whenever $k$ is odd (since $\gcd(2,k)=1$ implies $\lambda^{2t} = 1 \iff k \mid t$). Thus $P \rtimes C_k$ is a Frobenius group: shifting $G_2$ by any $0 \ne z_0 \in Z(P)$ forces $G_1 \cap G_2 = \{1\}$. Moreover, the $C_k$-invariant lines of order $p$ in $P \setminus Z(P)$ are precisely $\{(ta, tb, 0) : t \in \mathbb{F}_p\}$ ($z = 0$). For two non-commuting such lines $N_1, N_2$ with $C_1 = N_1, C_2 = N_2$, any $u_1 \in N_1 \setminus \{0\}, u_2 \in N_2 \setminus \{0\}$ has $u_1^{-1} * u_2$ with $z$-coordinate $\frac{1}{2}\det(u_1, u_2) \ne 0$, so $\langle u_1^{-1} * u_2 \rangle$ is never $C_k$-invariant; hence no order-$pk$ subgroup $G_3$ can form a non-concurrent coset triangle with $C_1, C_2$.

**(b)** Direct counting in $H^4$ for $G_1 = \{(x,y,x,y)\}$, $G_2 = \{(x,y,y,x)\}$, $G_3 = \{(x,\alpha(x),z,\alpha(z))\}$, $G_4 = \{(x,\beta(x),z,\beta(z))\}$ (using $\alpha^2 = \beta^2 = 1$): $|G_1| = |G_2| = |H|^2$, $|G_{12}| = |G_{13}| = |G_{14}| = |G_{23}| = |G_{24}| = |H|$, $|G_{34}| = |\mathrm{Fix}(\alpha\beta)|^2$, $|G_{123}| = |\mathrm{Fix}(\alpha)|$, $|G_{124}| = |\mathrm{Fix}(\beta)|$. Thus $\mathrm{LHS}/\mathrm{RHS} = |H| / (|\mathrm{Fix}(\alpha)| |\mathrm{Fix}(\beta)| |\mathrm{Fix}(\alpha\beta)|^2)$. When $H$ is abelian, $H^4$ is abelian so Ingleton yields $|H| \le |\mathrm{Fix}(\alpha)| |\mathrm{Fix}(\beta)| |\mathrm{Fix}(\alpha\beta)|^2$. When $|H|$ is odd and $\alpha\beta = \beta\alpha$ ($\alpha \ne \beta$), $\langle \alpha, \beta \rangle \cong C_2^2$ acts coprimely on $H$, and the Brauer–Wielandt theorem gives $|H| \cdot |C_H(\alpha,\beta)|^2 = |\mathrm{Fix}(\alpha)||\mathrm{Fix}(\beta)||\mathrm{Fix}(\alpha\beta)|$, making the ratio $(|C_H(\alpha,\beta)|^2 |\mathrm{Fix}(\alpha\beta)|)^{-1} \le 1$. $\blacksquare$

---

### 5. Computational Results (Claim 6)

All C++ programs (`clang++ -O3 -std=c++17`) use exact conjugacy-class BFS subgroup enumeration (verified by identity, inverse, and associativity checks) combined with exact $G_1$-conjugacy-class and $G_1$-orbit reduction on $G_2$ and exact upper-bound pruning $s(G_3) s(G_4) > |G_1 G_2|$ where $s(G_3) = |G_{13} G_{23}|$.

#### Table 1: Exhaustive Subgroup-Lattice Verification of Odd-Order Groups (0 Violations Found)

| Group $G$ | $|G|$ | Family / Structural Note | `#subs` | `#ncnn` | Violations | Source |
|---|---:|---|---:|---:|---:|---|
| $(C_7 \rtimes C_3)^2$ | 441 | Odd Frobenius direct product | 276 | 133 | 0 | `search_odd.cpp` |
| $U_4(3)$ | 729 | $3$-group, class $3 = p$ (Paajanen barrier) | 1,552 | 1,215 | 0 | `fast_search_odd.cpp` |
| $\mathrm{MaxClass}(3^5)$ | 243 | $3$-group, class $4 > p$ | 144 | 39 | 0 | `fast_search_odd.cpp` |
| $3^{1+4}_+ \rtimes C_5$ | 1,215 | Extraspecial-by-cyclic ($\le \mathrm{Sp}(4,3)$) | 856 | — | 0 | `probe_structure.cpp` |
| $(C_{13} \rtimes C_3)^2$ | 1,521 | Odd Frobenius direct product | 816 | 403 | 0 | `fast_search_odd.cpp` |
| $\mathrm{MaxClass}(3^7)$ | **2,187** | **$3$-group, class $6 \gg p$** | 1,169 | 378 | 0 | `fast_search_odd.cpp` |
| $C_9 \wr C_3$ | **2,187** | $3$-group wreath product, class $4$ | 845 | 507 | 0 | `fast_search_odd.cpp` |
| $(C_{11} \rtimes C_5)^2$ | **3,025** | Odd Frobenius direct product | 892 | 341 | 0 | `fast_search_odd.cpp` |
| $\mathrm{SL}(3,7)$ odd Borel | **3,087** | $7^{1+2}_+ \rtimes C_3^2$ (supersoluble) | 3,498 | 2,331 | 0 | `fast_search_odd.cpp` |
| $\mathrm{AGL}(2,7)$ odd Borel | **3,087** | $\mathbb{F}_7^2 \rtimes (C_7 \rtimes C_3^2)$ | 1,866 | 1,161 | 0 | `fast_search_odd.cpp` |
| $(C_{19} \rtimes C_3)^2$ | **3,249** | Odd Frobenius direct product | 1,644 | 817 | 0 | `fast_search_odd.cpp` |
| $\mathbb{F}_{125}^+ \rtimes C_{31}$ | **3,875** | Odd Frobenius (also covered by Claim 1) | 190 | 31 | 0 | `fast_search_odd.cpp` |
| $C_{11} \wr C_3$ | **3,993** | Odd wreath product | 512 | 132 | 0 | `fast_search_odd.cpp` |
| $(C_5^2 \rtimes C_3)^2$ | **5,625** | **Exact odd analogue of $A_4 \times A_4$** | 4,764 | 2,997 | 0 | `search_odd.cpp` |
| $\mathbb{F}_{343}^+ \rtimes C_{19}$ | **6,517** | Odd Frobenius (also covered by Claim 1) | 460 | 57 | 0 | `fast_search_odd.cpp` |
| $13^{1+2}_+ \rtimes C_3$ ($r=1,2$) | **6,591** | Odd Craven-type supersoluble | 5,114 / 590 | 2,717 / 64 | 0 | `fast_search_odd.cpp` |
| $11^{1+2}_+ \rtimes C_5$ ($r=1,2,3$) | **6,655** | Odd Craven-type supersoluble | 3,184 / 1,864 | 1,705 / 395 | 0 | `fast_search_odd.cpp` |
| $7^{1+2}_+ \rtimes (C_7 \rtimes C_3)$ ($b=0,1,2$) | **7,203** | Heisenberg-by-non-abelian Borel, class-$3$ Sylow | 4,452 / 1,806 / 2,148 | — | 0 | `probe_structure.cpp` |
| $\mathbb{F}_{125}^+ \rtimes (C_{31} \rtimes C_3)$ | **11,625** | Affine semilinear, non-abelian complement | 1,928 | 218 | 0 | `fast_search_odd.cpp` |

#### Table 2: Boston–Nan $H \times H$ Scans (Claim 3 & Conjecture 5(a))

Across all inner automorphisms (one per conjugacy class of $H$) and explicit outer automorphisms (including involutions) in `bn_and_extra.cpp`:

| $H$ | $|H|$ | $|H \times H|$ | `#auts` tested | $\max R(H,\phi,K_1,K_2)$ | $\max |I_1||I_2|/(|I||I_{12}|)$ (invols) |
|---|---:|---:|---:|---:|---:|
| $C_3 \wr C_3$ | 81 | 6,561 | 16 | $1.00000$ | $1.00000$ |
| $\mathrm{MaxClass}(3^5)$ | 243 | 59,049 | 34 | $1.00000$ | $1.00000$ |
| $\mathbb{F}_{27} \rtimes C_{13}$ | 351 | 123,201 | 14 | $1.00000$ | — |
| $U_4(3)$ | 729 | 531,441 | 56 | $1.00000$ | $1.00000$ |
| $7^{1+2}_+ \rtimes C_3$ ($r=1$) | 1,029 | 1,058,841 | 23 | $1.00000$ | $1.00000$ |
| $\mathbb{F}_{27} \rtimes (C_{13} \rtimes C_3)$ | 1,053 | 1,108,809 | 12 | $1.00000$ | — |
| $\mathrm{MaxClass}(3^7)$ | 2,187 | 4,782,969 | 250 | $1.00000$ | $1.00000$ |
| $\mathrm{SL}(3,7)$ odd Borel | 3,087 | 9,529,569 | 60 | $1.00000$ | — |

#### Table 3: Exhaustive All-Involutions Dihedral Automorphism Scan for $H^4$ (Claim 4(b) & Conjecture 5(b))

In `search_dihedral_aut.cpp` and `/tmp/test_bw.cpp`, we enumerated **every** involutory automorphism $\alpha \in \mathrm{Aut}(H)$ and tested all pairs $(\alpha, \beta)$:

| $H$ | $|H|$ | `#invol_auts` | $\max \frac{|H|}{|\mathrm{Fix}(\alpha)||\mathrm{Fix}(\beta)||\mathrm{Fix}(\alpha\beta)|^2}$ | $\max \frac{|H|\cdot|\mathrm{Fix}(\alpha)\cap\mathrm{Fix}(\beta)|}{|\mathrm{Fix}(\alpha)||\mathrm{Fix}(\beta)||\mathrm{Fix}(\alpha\beta)|}$ |
|---|---:|---:|---:|---:|
| $C_7 \rtimes C_3$ | 21 | 8 | $0.04762$ | $0.33333$ |
| $3^{1+2}_+$ | 27 | 46 | $0.33333$ | $1.00000$ |
| $C_{13} \rtimes C_3$ | 39 | 14 | $0.03704$ | — |
| $C_{11} \rtimes C_5$ | 55 | 12 | $0.01818$ | — |
| $\mathbb{F}_5^2 \rtimes C_3$ | 75 | 56 | $0.33333$ | $1.00000$ |
| $C_3 \wr C_3$ | 81 | 28 | $0.33333$ | $1.00000$ |
| $(C_9 \times C_3) \rtimes C_3$ (2 actions) | 81 | 28 | $0.33333$ | — |
| $5^{1+2}_+$ | 125 | 176 | $0.20000$ | $1.00000$ |
| $\mathrm{MaxClass}(3^5)$ | 243 | 244 | $0.33333$ | $1.00000$ |

## Verification

1. **Calibration against known violators (`code/analyze_known.cpp`):** Independently reproduced the exact offenders in $A_4 \times A_4$ (order $144$, ratio $9/8 = 1.125$, $|G_1|=|G_2|=12, |G_3|=|G_4|=9, |G_{12}|=2, |G_{13}|=|G_{14}|=|G_{23}|=|G_{24}|=3, |G_{34}|=|G_{123}|=|G_{124}|=1$) and $5^{1+2}_+ \rtimes C_4$ ($r=1$, order $500$, ratio $1.28 = 512/400$, $|G_i|=20, |G_{12}|=2, |G_{13}|=|G_{14}|=|G_{23}|=|G_{24}|=4, |G_{34}|=|G_{123}|=|G_{124}|=1$, and $0$ violations for $r = 0, 2, 3$).
2. **Exact integer verification of Claim 2 (`code/verify_frobenius_cyclic_offender.py`):** Independently verified with exact Python integer arithmetic over $\mathbb{F}_{2^n}$:
   - $G(2,3) = \mathbb{F}_{64}^+ \rtimes C_{21}$ (order $1344$): full group closure/inverse/identity checks on all four subgroups, explicit cyclicity check on $G_3$ and $G_4$ (both cyclic of order $21$), exact intersection orders giving $\mathrm{LHS} = 882 > 672 = \mathrm{RHS}$ (ratio $21/16 = 1.3125$).
   - $G(2,5) = \mathbb{F}_{1024}^+ \rtimes C_{93}$ (order $95{,}232$): $\mathrm{LHS} = 17{,}298 > 11{,}904 = \mathrm{RHS}$ (ratio $93/64 = 1.453125$).
   - $G(3,4) = \mathbb{F}_{4096}^+ \rtimes C_{105}$ (order $430{,}080$): $\mathrm{LHS} = 22{,}050 > 13{,}440 = \mathrm{RHS}$ (ratio $105/64 = 1.640625$).
3. **Proof audit of Claims 1–4:** Every step of Claim 1 (including the $Q_i = 1$ boundary cases, the $r_i = 1$ and reducible-module cases of Lemma 1.3 via projection $\pi(A' + B') = \pi(A') + \pi(B')$, and all 4 subcases of $\delta_{12}, \delta_{34}$) was checked against hostile edge cases; Claim 3(b)–(c) was tested numerically across all involutions in Table 2.
4. **Reproducible code in `attempts/ingleton-odd-order-groups/code/`:**
   - `analyze_known.cpp`
   - `search_odd.cpp`
   - `fast_search_odd.cpp`
   - `probe_structure.cpp`
   - `bn_and_extra.cpp`
   - `search_dihedral_aut.cpp`
   - `verify_frobenius_cyclic_offender.py`

## Dead ends

1. **Direct odd-order analogues of $A_4 \times A_4$ via $H \times H$ with involution $\phi \in \mathrm{Aut}(H)$:**
   - *Attempt:* Generalize Boston–Nan's $A_4 \times A_4$ construction to $(V \rtimes K)^2$ (e.g., $(C_5^2 \rtimes C_3)^2$ of order $5625$, $(\mathbb{F}_{27} \rtimes C_{13})^2$ of order $123{,}201$) or $H \times H$ for non-abelian odd-order $H$ with an involution $\phi \in \mathrm{Aut}(H)$ inverting $K_1, K_2$.
   - *Precise obstruction:* Proved in Claim 3(c). Any collision $k_1 k_2 = k_1' k_2' f$ ($f \in F$) reduces to $c g c^{-1} = g^{-1}$ for $c \in K_2$, which in odd order forces $g = 1$ and $f = 1$. Thus $|K_1 K_2| \le |H|/|F|$ and $R \le 1/|F| \le 1$. (In $A_4$, the obstruction fails precisely because $g^2 = 1$ admits a non-trivial involution $g \in F$.)
2. **Direct odd-order analogues of Craven's $p^{1+2}_+ \rtimes C_{p-1}$ via higher-class $P \rtimes C_k$ (e.g. class $5$, $d = 5 \mid k$):**
   - *Attempt:* Replace weight-$2$ center $Z(p^{1+2}_+)$ (which gives $|G_{12}| = 2$ for even $k$) by a weight-$d$ center $Z_d$ ($d = 5 \mid k$ odd, e.g. $p = 31, k = 15$) so that shifting $G_2$ by $c \in Z_5$ leaves $|G_{12}| = 5$, yielding $k^2 \cdot 5 = 1125 > 961 = 31^2$.
   - *Precise obstruction:* For $G_3 = L_3 \rtimes g_3 C_k g_3^{-1}$ to intersect both $G_1$ and $G_2$ in order $k$, there must exist $a \in L_2, b \in L_1, w \in L_3$ with $a * b * w = c \in Z_5 \setminus \{0\}$. Projecting to weight $1$ gives $w = -(a + b)$ (forcing $L_1, L_2, L_3$ to share a single $\tau$-eigenspace $V_\lambda$), and then the weight-$2$ BCH term of $a * b * (-(a+b))$ is $\frac{1}{2}[a,b]$, which vanishes iff $[a,b] = 0$, in which case $a, b, w$ all commute and $a * b * w = 0 \ne c$.
3. **Odd-order Frobenius groups with abelian kernel via subfield intersections $\mathbb{F}_{p^a}, \mathbb{F}_{p^b} \subset \mathbb{F}_{p^{ab}}$:**
   - *Attempt:* Replicate the $G(a,b) = \mathbb{F}_{2^{ab}}^+ \rtimes C_{(2^a-1)(2^b-1)}$ violator for odd prime $p$.
   - *Precise obstruction:* Proved in Lemma 1.3 and Claim 1. Because $p$ is odd, $v_2(p^d - 1) \ge 1$, losing at least a factor of $1/2$ in the odd part of $\mathrm{lcm}(p^{d_1}-1, p^{d_2}-1)$, which strictly caps $|R_1 R_2| / |A + B| < \frac{3}{4} < 1$.
4. **Non-Frobenius odd-order affine groups $N \rtimes H$ ($H \le \mathrm{GL}(n, p)$ odd) with $G_1 = N_1 \rtimes R_1$, $G_2 = N_2 \rtimes R_2$, $G_3 = H$, $G_4 = v H v^{-1}$:**
   - *Attempt:* Relax the Frobenius hypothesis to $C_H(v) = \{1\}$ (or small $C_H(v)$) in $U_n(3)$ or $\mathrm{GL}(n, 3)$ to get $|R_1 R_2| > |N_1 + N_2| \cdot |C_H(v)|$.
   - *Precise obstruction:* The exact ratio factors as $\frac{|C_1 C_2|}{|C_H(v)|} \cdot \frac{|R_1 \cdot v|}{|N_1|} \cdot \frac{|R_2 \cdot v|}{|N_2|} \cdot \frac{|N_1 \cap N_2|}{|(R_1 \cap R_2) \cdot v|}$. When $C_H(v) = 1$, $(R_1 \cap R_2)\cdot v = (R_1 \cdot v) \cap (R_2 \cdot v)$. For unipotent $p$-groups, $R_i \cdot v$ are affine hyperplanes $v + W_i$ of density $1/p$, whose intersection $v + (W_1 \cap W_2)$ has size $|N_1 \cap N_2|/p$, giving ratio $\le 1/p$. For Singer-type odd-order orbits of density $\approx 1/2$, any subspace $U = N_1 \cap N_2$ contains $(|U|-1)/2$ points of each orbit; arranging $(R_1 \cdot v) \cap (R_2 \cdot v) = \{v\}$ forces non-commuting conjugates whose generated group $H = \langle R_1, R_2 \rangle$ acquires even order (non-soluble $\mathrm{SL}$).
5. **$H^4$ dihedral-automorphism construction via Lazard $p$-groups (class $c < p$):**
   - *Attempt:* Build a nilpotent Lie algebra $\mathfrak{g}$ over $\mathbb{F}_p$ ($c < p$) with involutions $\alpha, \beta \in \mathrm{Aut}_{\mathrm{Lie}}(\mathfrak{g})$ satisfying $\dim \mathrm{Fix}(\alpha) + \dim \mathrm{Fix}(\beta) + 2 \dim \mathrm{Fix}(\alpha\beta) < \dim \mathfrak{g}$.
   - *Precise obstruction:* Impossible even for arbitrary linear involutions $\alpha, \beta \in \mathrm{GL}(V)$ (ignoring the Lie bracket), because the abelian group $(V, +)$ satisfies Claim 4(b) (equivalently, Paajanen's theorem already rules out $H^4$ of class $< p$). Only non-linear (non-coprime $H^1$) actions on $p$-groups of class $\ge p$ could evade this, and exhaustive checks over all involutory automorphisms of $C_3 \wr C_3$, $\mathrm{MaxClass}(3^5)$, and $(C_9 \times C_3) \rtimes C_3$ gave max ratio $1/3$.

## References

- Problem statement and catalog summary: `problems/ingleton-odd-order-groups.md`.
- D. A. Craven, "The Ingleton inequality holds for metacyclic groups and fails for supersoluble groups," arXiv:2505.22565, May 2025; *Archiv der Mathematik*, 2026, doi:10.1007/s00013-026-02308-0.
- N. Boston and T.-T. Nan, "Violations of the Ingleton inequality and revising the four-atom conjecture," *Kybernetika* 56(5):916–933, 2020.
- P. Paajanen, "Finite $p$-groups, entropy vectors, and the Ingleton inequality for nilpotent groups," *IEEE Trans. Inf. Theory* 60(7):3821–3824, 2014.
- W. Mao and B. Hassibi, "Violating the Ingleton inequality with finite groups," *47th Annual Allerton Conference*, 2009, pp. 1053–1060.
- R. Brauer and H. Wielandt (1958), *Fixed-point order formula for coprime $C_2 \times C_2$-actions on odd-order groups* (see e.g. D. Gorenstein, *Finite Groups*, Ch. 6).
