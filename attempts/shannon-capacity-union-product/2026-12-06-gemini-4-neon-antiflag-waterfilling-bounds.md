---
problem: shannon-capacity-union-product
date: 2026-12-06
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We establish three results on Alon's uniform boundedness problem for the Shannon capacity of disjoint unions and strong products: (1) an elementary, sharp $m$-fold water-filling quantitative equivalence between $\Theta(\bigsqcup_{i=1}^m G_i)$ and $\Theta(\boxtimes_{i=1}^m G_i)$ refining Schrijver (2022) without invoking Zuiddam's duality; (2) universality and exact Lovász theta $\vartheta(A_{r,q}) = 1 + (q^{r-1}-1)/((q-1)q^{(r-2)/2})$ for the projective antiflag graph $A_{r,q}$ over every finite field $\mathbb{F}_q$ and rank $r \ge 2$, yielding uniform product/union bounds whenever one factor has bounded $\mathbb{F}_q$-minrank for a fixed finite field and extending the capacity-three Lovász divergence of `2026-12-03-codex-attack-shannon-unions.md` to every prime power $q$ at the universal maximum; and (3) explicit strict supermultiplicativity and superadditivity lower bounds at the symmetric threshold $C = 6$ ($P(6) \ge 41 > 36$, $U(6) \ge 13 > 12$) via the 36-vertex orthogonal graph $\overline{\mathrm{NO}_5^-(3)}$, together with an improved unpadded construction at $C = 7$ ($P(7) \ge 63 > 49$, $U(7) \ge 6\sqrt{7} > 14$) via the 63-vertex symplectic graph $S_{63}$.

## Approach

Direct resolution of Alon's uniform boundedness statement at $C = 3$ stalled for two complementary reasons documented in Dead ends: forbidding any fixed finite family of odd cycles cannot bound even single-graph capacities (by the superexponential growth of multicolor odd-cycle Ramsey numbers), and we currently lack a field-independent lower bound on the fractional Haemers bound $\mathcal{H}_f(G; \mathbb{F})$ across distinct characteristics at constant capacity $C = 3$.

We therefore pursued three tractable structural questions directly governing the uniform envelopes
$$U(C) := \sup_{\Theta(G),\,\Theta(H) \le C} \Theta(G \sqcup H), \qquad P(C) := \sup_{\Theta(G),\,\Theta(H) \le C} \Theta(G \boxtimes H)$$
and their asymmetric/$m$-fold counterparts:
1. Pinning down the exact quantitative relation between union and strong-product capacities by purely elementary multinomial and supermultiplicativity arguments.
2. Classifying the maximum possible Lovász theta and fractional clique-cover number among all graphs with bounded finite-field minrank $\operatorname{minrk}_{\mathbb{F}_q}(G) \le r$, via the universal projective antiflag graph $A_{r,q}$.
3. Pushing down the smallest symmetric capacity threshold $C$ at which $P(C) > C^2$ and $U(C) > 2C$ are proved, using finite-geometry strongly regular graphs whose Haemers rank beats their Lovász number.

Throughout, graphs are finite, simple, and nonempty; $\bar G$ denotes the complement, $G \sqcup H$ the disjoint union, $G \boxtimes H$ the strong product, and $G^{\boxtimes k}$ the $k$-th strong power (with $G^{\boxtimes 0} := K_1$).

## Claims

1. **[proved]** *(Elementary $m$-fold water-filling equivalence.)* Let $G_1, \dots, G_m$ ($m \ge 2$) be nonempty finite simple graphs ordered so that $1 \le a_1 \le a_2 \le \dots \le a_m$, where $a_i = \Theta(G_i)$. Put $P_m = \Theta(\boxtimes_{i=1}^m G_i)$, $U_m = \Theta(\bigsqcup_{i=1}^m G_i)$, and $R = P_m / \prod_{i=1}^m a_i \ge 1$. Let $t \in \{1, \dots, m\}$ be the smallest index such that $\tau_t := (a_1 \cdots a_t R)^{1/t} \le a_{t+1}$ (with $a_{m+1} := +\infty$). Then
   $$t \tau_t + \sum_{i=t+1}^m a_i \;\le\; U_m \;\le\; \sum_{i=1}^m a_i + a_m (R - 1).$$
   Both bounds are sharp as functions of $(a_1, \dots, a_m, P_m)$ over Zuiddam's asymptotic spectrum $\mathbf{X}$. For $m = 2$ ($a \le b$, $P = \Theta(G_1 \boxtimes G_2)$), this reads
   $$\Phi(b, P) \;\le\; \Theta(G_1 \sqcup G_2) \;\le\; a + \frac{P}{a}, \qquad \Phi(b, P) := \begin{cases} b + P/b & \text{if } P \le b^2, \\ 2\sqrt{P} & \text{if } P \ge b^2. \end{cases}$$
   Consequently, for every $C > 2$,
   $$2\sqrt{P(C)} \;\le\; U(C) \;\le\; \max\!\left(2 + C,\; 2 + \frac{P(C)}{2}\right),$$
   and $m$-fold uniform boundedness holds for all $m \ge 2$ if and only if $2$-fold uniform boundedness holds.

2. **[proved]** *(Universality and exact Lovász theta of projective antiflag graphs.)* For every integer $r \ge 2$ and every prime power $q \ge 2$, let $F_{r,q}$ be the graph whose vertices are the antiflags $(p, h)$ of $\mathrm{PG}(r-1, q)$ (point $p$, hyperplane $h$, $p \notin h$), with $(p_1, h_1) \sim_{F_{r,q}} (p_2, h_2)$ iff $p_1 \in h_2$ and $p_2 \in h_1$, and let $A_{r,q} := \overline{F_{r,q}}$. Then:
   - (a) Every finite simple graph $G$ with $\operatorname{minrk}_{\mathbb{F}_q}(G) \le r$ admits a cohomomorphism $G \to A_{r,q}$, and $\alpha(A_{r,q}) = \Theta(A_{r,q}) = \operatorname{minrk}_{\mathbb{F}_q}(A_{r,q}) = r$.
   - (b) $F_{r,q}$ is vertex- and edge-transitive of order $n = q^{r-1}\frac{q^r-1}{q-1}$, degree $d = q^{r-2}\frac{q^{r-1}-1}{q-1}$, and smallest adjacency eigenvalue $\lambda_{\min}(F_{r,q}) = -q^{\frac{3}{2}(r-2)}$. Hence
     $$\max_{\operatorname{minrk}_{\mathbb{F}_q}(G) \le r} \vartheta(G) \;=\; \vartheta(A_{r,q}) \;=\; 1 + \frac{q^{r-1} - 1}{(q - 1)\,q^{(r-2)/2}} \;=\; 1 + \sum_{j=0}^{r-2} q^{j - \frac{r-2}{2}}.$$
   - (c) Every graph $G$ with $\operatorname{minrk}_{\mathbb{F}_q}(G) \le r$ satisfies $\bar{\chi}_f(G) \le \bar{\chi}_f(A_{r,q}) \le \frac{q^{r-1}}{2 q^{r-1} - 1}\frac{q^r - 1}{q - 1}$, so for every nonempty finite graph $H$,
     $$\Theta(G \boxtimes H) \;\le\; \bar{\chi}_f(A_{r,q})\,\Theta(H), \qquad \Theta(G \sqcup H) \;\le\; \bar{\chi}_f(A_{r,q}) + \Theta(H).$$
     At $r = 3$, for every prime power $q \ge 2$ (arbitrary characteristic), $\Theta(A_{3,q}) = 3$, $\vartheta(A_{3,q}) = 1 + \sqrt{q} + 1/\sqrt{q}$, and the universal envelopes of `2026-12-03-codex-attack-shannon-unions.md` satisfy $U(A_{3,q}) = A(A_{3,q}) \ge 1 + \sqrt{q} + 1/\sqrt{q}$.

3. **[proved]** *(Explicit strict supermultiplicativity and superadditivity at $C = 6$ and $C = 7$.)* Let $G_{36} := \overline{\mathrm{NO}_5^-(3)}$ be the 36-vertex graph on projective points $[u] \in \mathrm{PG}(4, 3)$ with $u \cdot u \equiv 2 \pmod 3$, where distinct $[u], [v]$ are non-adjacent iff $u \cdot v \equiv 0 \pmod 3$. Then $\Theta(G_{36}) \le \operatorname{minrk}_{\mathbb{F}_3}(G_{36}) \le 5$, $\Theta(\overline{G_{36}}) \le \vartheta(\overline{G_{36}}) = 6$, $\alpha(\overline{G_{36}}) \ge 5$, $\Theta(G_{36} \boxtimes \overline{G_{36}}) \ge 36 > 30$, and $\Theta(G_{36} \sqcup \overline{G_{36}}) \ge 12 > 11$. Padding $G' := G_{36} \sqcup K_1$ ($\Theta(G') \le 6$) with $H' := \overline{G_{36}}$ ($\Theta(H') \le 6$) yields
   $$P(6) \;\ge\; \alpha(G' \boxtimes H') \;\ge\; 41 \;>\; 36, \qquad U(6) \;\ge\; \Theta(G' \sqcup H') \;\ge\; 13 \;>\; 12.$$
   Moreover, $\operatorname{minrk}_{\mathbb{F}_2}(\overline{G_{36}}) \le 7$, giving a cross-characteristic fractional Haemers separation $\mathcal{H}_f(G_{36}; \mathbb{F}_2) \ge 36/7 > 5 \ge \mathcal{H}_f(G_{36}; \mathbb{F}_3)$. At $C = 7$, the 63-vertex symplectic graph $S_{63}$ on $\mathbb{F}_2^6 \setminus \{0\}$ (non-adjacent iff $\langle u, v \rangle_{\mathrm{symp}} = 1$) satisfies $\Theta(S_{63}) \le 7$ and $\Theta(\overline{S_{63}}) \le \vartheta(\overline{S_{63}}) = 7$, giving the unpadded bounds
   $$P(7) \;\ge\; \alpha(S_{63} \boxtimes \overline{S_{63}}) \;=\; 63 \;>\; 49, \qquad U(7) \;\ge\; \Theta(S_{63} \sqcup \overline{S_{63}}) \;\ge\; 6\sqrt{7} \approx 15.8745 \;>\; 14.$$

## Details

### 1. Elementary $m$-fold water-filling equivalence

**Existence and well-definedness of the cutoff $t$.** For $s \in \{1, \dots, m\}$, set $\tau_s := (a_1 \cdots a_s R)^{1/s}$. Since $R \ge 1$, $\tau_1 = a_1 R \ge a_1$. For each $1 \le s \le m-1$, the identity $\tau_{s+1}^{s+1} = \tau_s^s a_{s+1}$ implies $\tau_s > a_{s+1} \iff \tau_s > \tau_{s+1} > a_{s+1}$ and $\tau_s \le a_{s+1} \iff \tau_s \le \tau_{s+1} \le a_{s+1}$. Let $t$ be the smallest index in $\{1, \dots, m\}$ with $\tau_t \le a_{t+1}$ (which exists because $a_{m+1} = +\infty$). If $t = 1$, then $a_1 \le \tau_1 \le a_2$; if $t > 1$, minimality gives $\tau_{t-1} > a_t$, hence $a_t < \tau_t \le a_{t+1}$.

**Lower bound on $U_m$.** Set $W := t \tau_t + \sum_{i=t+1}^m a_i$ and define the probability vector $\lambda = (\lambda_1, \dots, \lambda_m)$ by
$$\lambda_i := \frac{\tau_t}{W} \quad (1 \le i \le t), \qquad \lambda_i := \frac{a_i}{W} \quad (t+1 \le i \le m).$$
Since $\tau_t \le a_{t+1} \le \dots \le a_m$, we have $\lambda_{\min} := \min_i \lambda_i = \tau_t / W > 0$. For each $k \ge 1$, choose nonnegative integers $j_1, \dots, j_m$ summing to $k$ with $|j_i - \lambda_i k| \le m$ for all $i$, and put $j_{\min} := \min_i j_i$. Then $j_i / k \to \lambda_i$ and $j_{\min}/k \to \lambda_{\min}$ as $k \to \infty$.

In $(\bigsqcup_{i=1}^m G_i)^{\boxtimes k}$, there are $\binom{k}{j_1, \dots, j_m}$ pairwise non-adjacent isomorphic copies of
$$G_1^{\boxtimes j_1} \boxtimes \dots \boxtimes G_m^{\boxtimes j_m} \;\cong\; \left(\boxtimes_{i=1}^m G_i\right)^{\boxtimes j_{\min}} \boxtimes \bigboxtimes_{i=1}^m G_i^{\boxtimes (j_i - j_{\min})}.$$
By supermultiplicativity of $\alpha$,
$$\alpha\!\left(\left(\bigsqcup_{i=1}^m G_i\right)^{\boxtimes k}\right) \;\ge\; \binom{k}{j_1, \dots, j_m}\,\alpha\!\left(\left(\boxtimes_{i=1}^m G_i\right)^{\boxtimes j_{\min}}\right) \prod_{i=1}^m \alpha\!\left(G_i^{\boxtimes (j_i - j_{\min})}\right).$$
Since $j_{\min} \to \infty$, $\alpha((\boxtimes_{i=1}^m G_i)^{\boxtimes j_{\min}})^{1/k} \to P_m^{\lambda_{\min}}$. For each $i$, if $\lambda_i > \lambda_{\min}$ then $j_i - j_{\min} \to \infty$ and $\alpha(G_i^{\boxtimes (j_i - j_{\min})})^{1/k} \to a_i^{\lambda_i - \lambda_{\min}}$; if $\lambda_i = \lambda_{\min}$ then $1 \le \alpha(G_i^{\boxtimes (j_i - j_{\min})}) \le a_i^{j_i - j_{\min}}$ with $(j_i - j_{\min})/k \to 0$, so $\alpha(G_i^{\boxtimes (j_i - j_{\min})})^{1/k} \to 1 = a_i^{\lambda_i - \lambda_{\min}}$. By Stirling's formula, $\binom{k}{j_1, \dots, j_m}^{1/k} \to \prod_{i=1}^m \lambda_i^{-\lambda_i}$. Taking $k$-th roots and letting $k \to \infty$ yields
$$U_m \;\ge\; \frac{P_m^{\lambda_{\min}} \prod_{i=1}^m a_i^{\lambda_i - \lambda_{\min}}}{\prod_{i=1}^m \lambda_i^{\lambda_i}} \;=\; \frac{R^{\lambda_{\min}} \prod_{i=1}^m a_i^{\lambda_i}}{\prod_{i=1}^m \lambda_i^{\lambda_i}}.$$
Substituting $\lambda_i = \tau_t / W$ ($i \le t$), $\lambda_i = a_i / W$ ($i > t$), and $\lambda_{\min} = \tau_t / W$:
$$\frac{R^{\tau_t/W} \left(\prod_{i=1}^t a_i\right)^{\tau_t/W} \prod_{i=t+1}^m a_i^{a_i/W}}{(\tau_t / W)^{t \tau_t / W} \prod_{i=t+1}^m (a_i / W)^{a_i / W}} \;=\; \frac{(\tau_t^t)^{\tau_t/W}\, W^{(t \tau_t + \sum_{i>t} a_i)/W}}{\tau_t^{t \tau_t / W}} \;=\; W.$$

**Upper bound on $U_m$.** For every $k \ge 1$ and every composition $(j_1, \dots, j_m)$ with $\sum_{i=1}^m j_i = k$, let $j_{\max} := \max_i j_i$. By $\alpha(\cdot) \le \Theta(\cdot)$ and supermultiplicativity of $\Theta$,
$$\alpha\!\left(\bigboxtimes_{i=1}^m G_i^{\boxtimes j_i}\right) \;\le\; \Theta\!\left(\bigboxtimes_{i=1}^m G_i^{\boxtimes j_i}\right) \;\le\; \frac{\Theta\!\left(\left(\boxtimes_{i=1}^m G_i\right)^{\boxtimes j_{\max}}\right)}{\prod_{i=1}^m \Theta(G_i)^{j_{\max} - j_i}} \;=\; \frac{P_m^{j_{\max}}}{\prod_{i=1}^m a_i^{j_{\max} - j_i}} \;=\; R^{j_{\max}} \prod_{i=1}^m a_i^{j_i}.$$
Since $R \ge 1$, $R^{j_{\max}} = \max_{1 \le r \le m} R^{j_r} \le \sum_{r=1}^m R^{j_r}$. Summing over all compositions via the multinomial theorem gives
$$\alpha\!\left(\left(\bigsqcup_{i=1}^m G_i\right)^{\boxtimes k}\right) \;\le\; \sum_{r=1}^m \sum_{j_1 + \dots + j_m = k} \binom{k}{j_1, \dots, j_m} (a_r R)^{j_r} \prod_{i \ne r} a_i^{j_i} \;=\; \sum_{r=1}^m \left(a_r R + \sum_{i \ne r} a_i\right)^k \;\le\; m \left(\sum_{i=1}^m a_i + a_m(R - 1)\right)^k.$$
Taking $k$-th roots and letting $k \to \infty$ gives $U_m \le \sum_{i=1}^m a_i + a_m(R - 1)$.

**Sharpness in the abstract spectral model and consequences.** Over any abstract compact spectral subset $S \subset [1, \infty)^m$, every point $x = (x_1, \dots, x_m) \in S$ satisfies $x_i \ge a_i$ and $\prod_i x_i \ge P_m$. Minimizing $\sum_i x_i$ over this convex region (in $\log x_i$) is solved uniquely by water-filling $x_i = \tau_t$ ($i \le t$), $x_i = a_i$ ($i > t$), which attains $W$ on a spectrum consisting of this point plus $m$ points achieving each $a_i$ with large other coordinates. The upper bound is attained by the two-point spectrum $\{(a_1, \dots, a_{m-1}, a_m R),\ (M, \dots, M, a_m)\}$ for large $M$. (This establishes tightness among bounds derivable purely from the semiring/spectral axioms, not realizability of arbitrary $(a_i, P_m)$ by graphs.)

For $m = 2$ with $a \le b$: $t = 1$ holds iff $a R = P / b \le b$ (i.e. $P \le b^2$), giving $W = b + P/b$; otherwise $t = 2$ gives $W = 2\sqrt{abR} = 2\sqrt{P}$. The upper bound is $a + b + b(P/(ab) - 1) = a + P/a$. For Alon's envelopes at $C > 2$, consider any nonempty $G, H$ with $\Theta(G) \le \Theta(H) \le C$: if $a := \Theta(G) \le 2$, then $\Theta(G \sqcup H) = a + \Theta(H) \le 2 + C$ by `2026-11-28-m7mdd77-capacity-two.md`; if $a > 2$, then $\Theta(G \sqcup H) \le a + P(C)/a \le \max(2 + P(C)/2,\ C + P(C)/C) \le \max(2 + C,\ 2 + P(C)/2)$ unconditionally (if $P(C) \le 2C$ then $C + P(C)/C \le 2 + C$; if $P(C) \ge 2C$ then $(2 + P(C)/2) - (C + P(C)/C) = (C - 2)(P(C)/(2C) - 1) \ge 0$). Conversely, $U(C) \ge 2\sqrt{P(C)}$ follows from $\Phi(b, P) \ge 2\sqrt{P}$ (for $P \le b^2$, $b + P/b \ge 2\sqrt{P}$ by AM-GM). Finally, global $2$-fold uniform boundedness (across all $C$) implies global $m$-fold uniform boundedness by induction on $m$: $\Theta(G_1 \sqcup \dots \sqcup G_m) \le U(\max(U_{m-1}(C), C))$.

---

### 2. Universality and exact Lovász theta of projective antiflag graphs $A_{r,q}$

Let $\mathcal{P}$ and $\mathcal{H}$ be the sets of points ($1$-subspaces) and hyperplanes ($(r-1)$-subspaces) of $\mathrm{PG}(r-1, q)$, so $|\mathcal{P}| = |\mathcal{H}| = N := (q^r - 1)/(q - 1)$. Each point lies in $k := (q^{r-1} - 1)/(q - 1)$ hyperplanes and misses $N - k = q^{r-1}$ hyperplanes, so the set of antiflags $\mathcal{A} = \{(p, h) \in \mathcal{P} \times \mathcal{H} : p \notin h\}$ has size $n = N q^{r-1}$.

**(a) Universality and exact capacity.** Let $M \in \mathbb{F}_q^{V \times V}$ be a fitting matrix of rank at most $r$ for $G$. Factor $M = U W^T$ with $U, W \in \mathbb{F}_q^{V \times r}$ having rows $u_v, w_v \in \mathbb{F}_q^r$. Since $u_v \cdot w_v = M_{vv} \ne 0$, both $u_v$ and $w_v$ are nonzero and the point $p_v := \operatorname{span}(u_v) \in \mathcal{P}$ does not lie in the hyperplane $h_v := w_v^\perp \in \mathcal{H}$, so $\psi(v) := (p_v, h_v) \in \mathcal{A}$. If $x, y \in V(G)$ are distinct and non-adjacent in $G$, then $M_{xy} = M_{yx} = 0$, so $p_x \in h_y$ and $p_y \in h_x$. Since $p_x \notin h_x$, this forces $\psi(x) \ne \psi(y)$ and $\psi(x) \sim_{F_{r,q}} \psi(y)$, meaning $\psi(x)$ and $\psi(y)$ are distinct non-neighbors in $A_{r,q}$. Thus $\psi$ is a cohomomorphism $G \to A_{r,q}$, so $\phi(G) \le \phi(A_{r,q})$ for every $\phi \in \mathbf{X}$ (in particular $\vartheta$ and $\bar{\chi}_f$).

For $A_{r,q}$ itself, picking one nonzero vector $u_p \in p$ for each $p \in \mathcal{P}$ and one nonzero linear functional $w_h$ with $\ker w_h = h$ for each $h \in \mathcal{H}$ gives a fitting matrix $M_{(p_1, h_1), (p_2, h_2)} = w_{h_2}(u_{p_1})$ of rank at most $r$ over $\mathbb{F}_q$. Meanwhile, the $r$ standard-basis antiflags $(\operatorname{span}(e_i), e_i^\perp)$ ($1 \le i \le r$) are pairwise adjacent in $F_{r,q}$, hence form an independent set of size $r$ in $A_{r,q}$. Thus $r \le \alpha(A_{r,q}) \le \Theta(A_{r,q}) \le \operatorname{minrk}_{\mathbb{F}_q}(A_{r,q}) \le r$.

**(b) Transitivity, exact smallest eigenvalue, and $\vartheta(A_{r,q})$.** Given $(p_1, h_1) \in \mathcal{A}$, there are $k = (q^{r-1}-1)/(q-1)$ points $p_2 \in h_1$; each satisfies $p_2 \ne p_1$, so of the $k$ hyperplanes through $p_1$, exactly $(q^{r-2}-1)/(q-1)$ also contain $p_2$, leaving $q^{r-2}$ hyperplanes $h_2$ with $p_1 \in h_2$ and $p_2 \notin h_2$. Thus $F_{r,q}$ is $d$-regular with $d = k q^{r-2}$.

The group $\mathrm{GL}(r, q)$ acts transitively on $\mathcal{A}$ (every antiflag is a decomposition $\mathbb{F}_q^r = p \oplus h$) and transitively on oriented edges of $F_{r,q}$: if $(p_1, h_1) \sim_{F_{r,q}} (p_2, h_2)$, then $h_1 \ne h_2$ (as $p_1 \in h_2 \setminus h_1$), so $U := h_1 \cap h_2$ has dimension $r - 2$. If $v_1 \in p_1, v_2 \in p_2, w \in U$ satisfy $v_1 + v_2 + w = 0$, then $v_1 = -(v_2 + w) \in h_1$, forcing $v_1 = 0$, and then $v_2 = -w \in h_2$, forcing $v_2 = w = 0$. Hence $\mathbb{F}_q^r = p_1 \oplus p_2 \oplus U$ with $h_1 = p_2 \oplus U$ and $h_2 = p_1 \oplus U$, and $\mathrm{GL}(r, q)$ maps any two such decompositions to one another.

Let $A$ be the adjacency matrix of $F_{r,q}$, and let $W \subseteq \mathbb{R}^{\mathcal{A}}$ be the span of the point-fiber indicators $f_p(p', h') := \mathbf{1}[p' = p]$ ($p \in \mathcal{P}$) and hyperplane-fiber indicators $g_h(p', h') := \mathbf{1}[h' = h]$ ($h \in \mathcal{H}$). For any $(p_1, h_1) \in \mathcal{A}$ and $p \in \mathcal{P}$,
$$(A f_p)(p_1, h_1) = \#\{h_2 \in \mathcal{H} : p \notin h_2,\ p_1 \in h_2,\ p \in h_1\} = q^{r-2} \mathbf{1}[p \in h_1] = q^{r-2} \sum_{h : p \in h} g_h(p_1, h_1),$$
and symmetrically $(A g_h)(p_1, h_1) = q^{r-2} \sum_{p : p \in h} f_p(p_1, h_1)$. Thus $W$ and $W^\perp$ are $A$-invariant.

Let $I_{\mathrm{inc}} \in \{0, 1\}^{\mathcal{P} \times \mathcal{H}}$ be the point-hyperplane incidence matrix ($I_{\mathrm{inc}}(p, h) = \mathbf{1}[p \in h]$). Since two distinct points lie in $(q^{r-2}-1)/(q-1)$ common hyperplanes (with $0$ when $r = 2$),
$$I_{\mathrm{inc}} I_{\mathrm{inc}}^T = q^{r-2} I_N + \frac{q^{r-2} - 1}{q - 1} J_N.$$
Hence $I_{\mathrm{inc}}$ has singular value $\sigma_0 = k$ on $\mathbf{1}$ and singular value $\sigma_1 = q^{(r-2)/2}$ with multiplicity $N - 1$ on $\mathbf{1}^\perp$. For any pair of unit singular vectors $(u, v) \in \mathbf{1}^\perp \times \mathbf{1}^\perp$ with $I_{\mathrm{inc}} v = \sigma_1 u$ and $I_{\mathrm{inc}}^T u = \sigma_1 v$, put $\phi_u := \sum_p u(p) f_p$ and $\psi_v := \sum_h v(h) g_h$. Then $A \phi_u = q^{r-2}\sigma_1 \psi_v = q^{\frac{3}{2}(r-2)} \psi_v$ and $A \psi_v = q^{\frac{3}{2}(r-2)} \phi_u$, so
$$A(\phi_u \pm \psi_v) = \pm\, q^{\frac{3}{2}(r-2)}(\phi_u \pm \psi_v).$$
Moreover, $\|\phi_u\|^2 = \|\psi_v\|^2 = q^{r-1}$ and $\langle \phi_u, \psi_v \rangle = \sum_{p,h} (1 - I_{\mathrm{inc}}(p, h)) u(p) v(h) = -u^T I_{\mathrm{inc}} v = -q^{(r-2)/2}$, giving $\|\phi_u \pm \psi_v\|^2 = 2 q^{r-1} \mp 2 q^{(r-2)/2} > 0$ for all $r \ge 2, q \ge 2$. Together with $\mathbf{1}_{\mathcal{A}}$ (eigenvalue $d$), these span all $2N - 1 = \dim W$ dimensions of $W$, so the eigenvalues of $A|_W$ are $d$ (mult $1$) and $\pm q^{\frac{3}{2}(r-2)}$ (each mult $N - 1$).

To bound $A|_{W^\perp}$, consider the symmetric operator $T$ on $\mathbb{R}^{\mathcal{P}} \otimes \mathbb{R}^{\mathcal{H}}$ given by $(T \Phi)(p_1, h_1) = \sum_{p_2, h_2} I_{\mathrm{inc}}(p_1, h_2) I_{\mathrm{inc}}(p_2, h_1) \Phi(p_2, h_2)$, i.e., $T(u \otimes v) = (I_{\mathrm{inc}} v) \otimes (I_{\mathrm{inc}}^T u)$. In an orthonormal singular-vector basis $\{u_i \otimes v_j\}_{0 \le i, j \le N-1}$ (with $u_0 = N^{-1/2}\mathbf{1}_{\mathcal{P}}, v_0 = N^{-1/2}\mathbf{1}_{\mathcal{H}}$), $T(u_i \otimes v_j) = \sigma_i \sigma_j (u_j \otimes v_i)$, so every eigenvalue of $T$ on $V_{11} := \operatorname{span}\{u_i \otimes v_j : 1 \le i, j \le N-1\}$ is $\pm \sigma_1^2 = \pm q^{r-2}$. Given any $\psi \in W^\perp$, extend $\psi$ by $0$ on flags to $\widetilde{\psi} \in \mathbb{R}^{\mathcal{P} \times \mathcal{H}}$. Since $\langle \psi, f_p \rangle = 0$ for every $p$ and $\langle \psi, g_h \rangle = 0$ for every $h$, all row and column sums of $\widetilde{\psi}$ vanish, so $\widetilde{\psi} \in V_{11}$. Since $T$ restricts to $A$ on $\mathcal{A} \times \mathcal{A}$,
$$|\langle \psi, A \psi \rangle| = |\langle \widetilde{\psi}, T \widetilde{\psi} \rangle| \;\le\; q^{r-2} \|\widetilde{\psi}\|^2 = q^{r-2} \|\psi\|^2.$$
Because $q^{r-2} \le q^{\frac{3}{2}(r-2)}$ for all $r \ge 2$ (strictly for $r \ge 3$), we conclude $\lambda_{\min}(F_{r,q}) = -q^{\frac{3}{2}(r-2)}$.

Since $F_{r,q}$ is vertex- and edge-transitive, averaging any primal-optimal matrix $X$ for $\vartheta(A_{r,q}) = \max\{\langle J, X \rangle : \operatorname{tr}(X) = 1,\ X \succeq 0,\ X_{uv} = 0 \text{ on } E(A_{r,q})\}$ over $\mathrm{Aut}(F_{r,q})$ produces a feasible optimum of the form $\bar X = \frac{1}{n}(I + z A)$ with $\langle J, \bar X \rangle = 1 + d z$. Positive semidefiniteness requires $1 + z \lambda_{\min}(F_{r,q}) \ge 0 \iff z \le 1/(-\lambda_{\min}(F_{r,q}))$, with equality feasible. Hence
$$\vartheta(A_{r,q}) = 1 + \frac{d}{-\lambda_{\min}(F_{r,q})} = 1 + \frac{q^{r-2}(q^{r-1} - 1)/(q - 1)}{q^{\frac{3}{2}(r-2)}} = 1 + \frac{q^{r-1} - 1}{(q - 1)\,q^{(r-2)/2}}.$$

**(c) Fractional clique-cover bound and capacity-three consequences.** Fix any antiflag $(p_0, h_0) \in \mathcal{A}$ and set $S := \{(p_0, h) \in \mathcal{A}\} \cup \{(p, h_0) \in \mathcal{A}\}$. Since $p_0 \notin h_0$, no two elements of $S$ can satisfy $p_1 \in h_2$ and $p_2 \in h_1$, so $S$ is an independent set in $F_{r,q}$ (a clique in $A_{r,q}$) of size $q^{r-1} + q^{r-1} - 1 = 2 q^{r-1} - 1$. By vertex-transitivity of $A_{r,q}$,
$$\bar{\chi}_f(A_{r,q}) = \frac{n}{\alpha(F_{r,q})} \;\le\; \frac{q^{r-1}\frac{q^r - 1}{q - 1}}{2 q^{r-1} - 1}.$$
By part (a) and the elementary inequality $\Theta(G \boxtimes H) \le \bar{\chi}_f(G)\Theta(H)$ (and $\Theta(G \sqcup H) \le \bar{\chi}_f(G) + \Theta(H)$, via product clique covers of $G^{\boxtimes k}$), this yields the stated uniform bounds for every $G$ with $\operatorname{minrk}_{\mathbb{F}_q}(G) \le r$.

At $r = 3$, $\Theta(A_{3,q}) = 3$ and $\vartheta(A_{3,q}) = 1 + \sqrt{q} + 1/\sqrt{q}$ for every prime power $q \ge 2$. By vertex-transitivity of $A_{3,q}$ and Claim 1 of `2026-12-03-codex-attack-shannon-unions.md`,
$$U(A_{3,q}) = A(A_{3,q}) \;\ge\; \frac{n}{\Theta(F_{3,q})} \;\ge\; \frac{n}{\vartheta(F_{3,q})} \;=\; \vartheta(A_{3,q}) \;=\; 1 + \sqrt{q} + \frac{1}{\sqrt{q}}.$$
In particular, $(A_{3,q}, F_{3,q})$ is strictly supermultiplicative for every prime power $q \ge 2$, since $(1 + \sqrt{q} + 1/\sqrt{q})/3 > 1$ for all $q \ge 2$.

---

### 3. Explicit constructions at $C = 6$ and $C = 7$

**The 36-vertex graph $G_{36} = \overline{\mathrm{NO}_5^-(3)}$ at $C = 6$.** Let $V$ be the set of projective points $[u] \in \mathrm{PG}(4, 3)$ with $u \cdot u \equiv 2 \pmod 3$. For $u \in \mathbb{F}_3^5$, $u \cdot u \equiv \operatorname{wt}(u) \pmod 3$, so the vectors with $u \cdot u \equiv 2 \pmod 3$ are those of Hamming weight $2$ ($\binom{5}{2} 2^2 = 40$) and weight $5$ ($2^5 = 32$); identifying $\pm u$ gives $|V| = (40 + 32)/2 = 36$. Define $\overline{G_{36}}$ by $[u] \sim [v] \iff u \cdot v \equiv 0 \pmod 3$.

We verify analytically that $\overline{G_{36}} = \mathrm{srg}(36, 15, 6, 6)$:
- By Witt's theorem, $\mathrm{O}(5, 3)$ acts transitively on norm-$2$ vectors; fix $u_0 = (1, 1, 0, 0, 0)$. Elements of $u_0^\perp$ have the form $(x, -x, y_1, y_2, y_3)$ with norm $2x^2 + \sum y_i^2 \pmod 3$. This equals $2 \pmod 3$ for $x = 0, \operatorname{wt}(y) = 2$ ($12$ vectors) and for $x \in \{1, 2\}, \operatorname{wt}(y) \in \{0, 3\}$ ($2 \cdot (1 + 8) = 18$ vectors), yielding $(12 + 18)/2 = 15$ neighbors.
- For an adjacent pair $u_0 = (1, 1, 0, 0, 0)$ and $v_0 = (0, 0, 1, 1, 0)$, elements of $u_0^\perp \cap v_0^\perp$ are $(x, -x, y, -y, z)$ with norm $2x^2 + 2y^2 + z^2 \equiv 2 \pmod 3$: either exactly one of $x, y$ is nonzero and $z = 0$ ($4$ vectors), or both $x, y$ are nonzero and $z \in \{1, 2\}$ ($8$ vectors), giving $\lambda = (4 + 8)/2 = 6$.
- Every non-adjacent projective pair $[u], [v]$ can be rescaled so $u \cdot v \equiv 1 \pmod 3$, giving identical Gram matrix $\begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$ and hence a single $\mathrm{O}(5, 3)$-orbit. Taking $u_0 = (1, 1, 0, 0, 0)$ and $v_1 = (1, 0, 1, 0, 0)$ gives $u_0^\perp \cap v_1^\perp = \{(x, -x, -x, y, z)\}$ with norm $3x^2 + y^2 + z^2 \equiv y^2 + z^2 \pmod 3$, which equals $2$ iff $y, z \in \{1, 2\}$ and $x \in \mathbb{F}_3$ ($12$ vectors), giving $\mu = 12/2 = 6$.

The adjacency eigenvalues of $\mathrm{srg}(36, 15, 6, 6)$ are $k = 15$ (mult $1$) and the roots of $x^2 - (\lambda - \mu)x - (k - \mu) = x^2 - 9 = 0$, namely $+3$ (mult $15$) and $-3$ (mult $20$). By Hoffman's bound, $\Theta(\overline{G_{36}}) \le \vartheta(\overline{G_{36}}) = \frac{36 \cdot 3}{15 + 3} = 6$. Meanwhile, choosing one representative $u \in \mathbb{F}_3^5$ per vertex, the matrix $M_{[u],[v]} := u \cdot v \pmod 3$ fits $G_{36}$ (nonzero diagonal $2$, zero on edges of $\overline{G_{36}}$) and has rank $5$ over $\mathbb{F}_3$, so $\Theta(G_{36}) \le \operatorname{minrk}_{\mathbb{F}_3}(G_{36}) \le 5$.

The five explicit projective points $(1,1,0,0,0)$, $(1,0,1,0,0)$, $(1,0,0,1,0)$, $(1,0,0,0,1)$, and $(1,1,1,1,1)$ all have norm $2 \pmod 3$ and pairwise dot products $1$ or $2 \pmod 3$, so they form an independent set of size $5$ in $\overline{G_{36}}$ (and $(1,1,0,0,0), (1,2,0,0,0), (0,0,1,1,0), (0,0,1,2,0)$ form an independent set of size $4$ in $G_{36}$). Thus:
- $\Theta(G_{36} \boxtimes \overline{G_{36}}) \ge \alpha(G_{36} \boxtimes \overline{G_{36}}) \ge 36 > 30 = 5 \cdot 6$ (with equality $\alpha = 36$ by vertex-transitivity, $\alpha \le \vartheta(G_{36})\vartheta(\overline{G_{36}}) = 36$), and Claim 1 ($b = \Theta(\overline{G_{36}}) \le 6$, so $P \ge 36 \ge b^2$) gives $\Theta(G_{36} \sqcup \overline{G_{36}}) \ge 2\sqrt{36} = 12 > 11 = 5 + 6$.
- Setting $G' := G_{36} \sqcup K_1$ and $H' := \overline{G_{36}}$, additivity of $K_1$ gives $\Theta(G') = \Theta(G_{36}) + 1 \le 6$ and $\Theta(H') \le 6$, while
  $$\alpha(G' \boxtimes H') = \alpha(G_{36} \boxtimes \overline{G_{36}}) + \alpha(\overline{G_{36}}) \;\ge\; 36 + 5 = 41 \;>\; 36,$$
  $$\Theta(G' \sqcup H') = \Theta(G_{36} \sqcup \overline{G_{36}}) + 1 \;\ge\; 12 + 1 = 13 \;>\; 12.$$
- In addition, direct Gaussian elimination over $\mathbb{F}_2$ (corresponding to the classical isomorphism $\mathrm{NO}_5^-(3) \cong \mathrm{NO}_6^-(2)$ on the 36 non-singular points of $Q^-(5, 2)$) shows $\operatorname{rank}_{\mathbb{F}_2}(A(\overline{G_{36}}) + I) = 7$. Since $A(\overline{G_{36}}) + I$ fits $\overline{G_{36}}$, multiplicativity of $\mathcal{H}_f(\cdot; \mathbb{F}_2)$ gives $\mathcal{H}_f(G_{36}; \mathbb{F}_2) \ge 36 / \mathcal{H}_f(\overline{G_{36}}; \mathbb{F}_2) \ge 36 / 7 > 5 \ge \mathcal{H}_f(G_{36}; \mathbb{F}_3)$.

**The 63-vertex symplectic graph $S_{63}$ at $C = 7$.** More generally, for any $m \ge 2$, let $S_{4^m - 1}$ have vertex set $\mathbb{F}_2^{2m} \setminus \{0\}$, with distinct $u, v$ non-adjacent iff the standard symplectic form $\langle u, v \rangle_{\mathrm{symp}} = \sum_{t=1}^m (u_{2t-1} v_{2t} + u_{2t} v_{2t-1}) \pmod 2$ equals $1$. Because $\langle u, u \rangle_{\mathrm{symp}} = 0$, the matrix $M_{u,v} := 1 + \langle u, v \rangle_{\mathrm{symp}}$ over $\mathbb{F}_2$ fits $S_{4^m - 1}$ and has rank at most $2m + 1$ (in fact exactly $2m + 1$), so $\Theta(S_{4^m - 1}) \le 2m + 1$.

In $\overline{S_{4^m - 1}}$, each nonzero $u$ has $2^{2m-1}$ neighbors ($\langle u, w \rangle = 1$), and for any two distinct nonzero $u, v \in \mathbb{F}_2^{2m}$, the two linearly independent equations $\langle u, w \rangle = 1$ and $\langle v, w \rangle = 1$ have $2^{2m-2}$ solutions $w$, none of which is $0$, $u$, or $v$ (as $\langle u, u \rangle = \langle v, v \rangle = 0$). Hence $\overline{S_{4^m - 1}} = \mathrm{srg}(4^m - 1, 2^{2m-1}, 2^{2m-2}, 2^{2m-2})$, whose adjacency eigenvalues are $2^{2m-1}$ and $\pm 2^{m-1}$, giving $\Theta(\overline{S_{4^m - 1}}) \le \vartheta(\overline{S_{4^m - 1}}) = \frac{(4^m - 1) 2^{m-1}}{2^{2m-1} + 2^{m-1}} = 2^m - 1$. At $m = 3$, both $S_{63}$ and $\overline{S_{63}}$ have Shannon capacity at most $7$, while $\alpha(S_{63} \boxtimes \overline{S_{63}}) = 63 > 49$ and Claim 1 yields $\Theta(S_{63} \sqcup \overline{S_{63}}) \ge 2\sqrt{63} = 6\sqrt{7} \approx 15.8745 > 14$ (improving on the padded Schläfli bounds $P(7) \ge 60$ and $U(7) \ge 1 + 6\sqrt{6} \approx 15.6969$).

## Verification

All claims are supported by complete analytic proofs above and independently verified by the reproducible Python script `code/verify_union_product_bounds.py` (uses only `numpy` and the Python standard library; exits with status `0`):
- **Claim 1:** Tested on $500$ random finite spectral subsets of $[1, 10]^m$ for each $m \in \{2, 3, 4, 5\}$ (zero violations; maximum numerical residual $\le 3.6 \times 10^{-15}$), plus explicit verification of the sharpness-attaining spectra for both the water-filling lower bound and the linear upper bound.
- **Claim 2:** Constructed $F_{r,q}$ explicitly for $(r, q) \in \{(2, 2), (2, 3), (2, 5), (3, 2), (3, 3), (3, 4), (3, 5), (4, 2)\}$ and verified exact vertex count, regularity, smallest eigenvalue $-q^{\frac{3}{2}(r-2)}$ and multiplicity $N - 1$, operator norm bound $\|A|_{W^\perp}\| \le q^{r-2}$, exact $\vartheta(A_{r,q})$, the explicit $r$-element independent set in $A_{r,q}$, and the explicit $(2 q^{r-1} - 1)$-element independent set in $F_{r,q}$.
- **Claim 3:** Constructed $G_{36}$ and verified exhaustively all $\binom{36}{2}$ pairs for $\mathrm{srg}(36, 15, 6, 6)$, exact eigenvalues $\{-3^{(20)}, 3^{(15)}, 15^{(1)}\}$, exact $\mathbb{F}_3$-rank $5$ of $M_{\mathbb{F}_3}$, the explicit $4$- and $5$-element independent sets, all $\binom{41}{2}$ pairs of the $41$-word independent set in $(G_{36} \sqcup K_1) \boxtimes \overline{G_{36}}$, exact $\mathbb{F}_2$-rank $7$ of $A(\overline{G_{36}}) + I$, and the symplectic family $S_{4^m - 1}$ for $m \in \{2, 3, 4\}$.

Run command from repository root:
```sh
python3 attempts/shannon-capacity-union-product/code/verify_union_product_bounds.py
```

## Dead ends

1. **Odd-girth / forbidden short odd cycle bounds for $C \in (2, \sqrt{5})$:** When $\Theta(G) < \sqrt{5}$, $\bar G$ has no $C_3$ and no $C_5$ (odd girth $\ge 7$); more generally, as $C \to 2^+$, Bohman–Holzman forces $\operatorname{oddgirth}(\bar G) \to \infty$. We checked whether $k$-color Ramsey numbers $R_k(\{C_3, \dots, C_{2p+1}\})$ grow exponentially in $k$, which would bound $\Theta(G \boxtimes H)$ for $C < 3$ (and $C < \sqrt{5}$). However, recent results on multicolor odd-cycle Ramsey numbers (following the superexponential lower bound for $R_k(C_3)$ and its extension to $\mathcal{O}_p = \{C_3, \dots, C_{2p+1}\}$) show that $R_k(\mathcal{O}_p)^{1/k} \to \infty$ for every fixed $p$, so forbidding any finite family of odd cycles cannot even bound single-graph capacity $\Theta(G)$.
2. **Simultaneous divergence of all fractional Haemers bounds at $C = 3$:** To test whether every known element of $\mathbf{X}$ fails to bound $\Theta(G \boxtimes H)$ at $C = 3$, we investigated bounding $\mathcal{H}_f(G; \mathbb{F})$ from below via $|V(G)| / \operatorname{minrk}_{\mathbb{F}}(\bar G)$ for rank-3 graphs $G$ ($O_q$, $D_q$, $A_{3,q}$) over fields $\mathbb{F}$ of different characteristic. Checking linear combinations $A(\bar G) + cI$ over small primes $\ell \ne \operatorname{char}(\mathbb{F}_q)$ gave ranks $\approx |V|/2$ (due to the two large $\pm \sqrt{q}$-scale eigenspaces of $\bar G$), yielding only trivial ratios $< 2$. Proving $\inf_{\operatorname{char}(\mathbb{F}) \ne p} \mathcal{H}_f(G_q; \mathbb{F}) \to \infty$ for a capacity-3 family over $\mathbb{F}_{p^e}$ remains an open barrier.
3. **Pushing $P(C) > C^2$ below $C = 6$ via induced subgraphs of $G_{36}$ and $O^-(4, 5)$:** Every $m$-vertex induced subgraph $F$ of $G_{36}$ has $\Theta(F) \le 5$, so finding $m \ge 26$ with $\vartheta(\bar F) \le 5$ would beat $C = 5$. However, restricting the optimal primal SDP matrix $X = \frac{1}{36}(I + \frac{1}{4} A(G_{36}))$ to $F$ forces $\vartheta(\bar F) \ge 1 + \bar d_{G_{36}[F]} / 4$, and greedy dense subgraphs of $\overline{G_{36}}$ on $m = 26, \dots, 30$ vertices still had $\vartheta(\bar F) \ge 5.57 > \sqrt{m}$ (and similarly dense subgraphs of $O^-(4, 5)$ of rank $\le 4$ on $m = 17, \dots, 30$ vertices had $4 \vartheta(\bar F) > m$). An exhaustive SRG parameter scan for $17 \le v \le 45$ and $\vartheta(\bar G) \le 5.5$ also produced no smaller-threshold pair where a Haemers rank beats $\vartheta(G)$.

## Novelty check

We checked all five prior attempts in `attempts/shannon-capacity-union-product/` (`2026-11-28-m7mdd77-capacity-two.md`, `2026-12-02-codex-open-codes.md`, `2026-12-02-codex-scheduled.md`, `2026-12-03-codex-attack-shannon-unions.md`, `2026-12-06-claude-opus-5-5-review-capacity-two.md`), Alon (1998), Schrijver (2022/2023), Wigderson–Zuiddam (2023), Peeters (1996), Bukh–Cox (2019), and Lavi–Sason (2026).
- **Claim 1:** Schrijver (2022) proved the qualitative two-factor equivalence $\Theta(G \sqcup H) > \Theta(G)+\Theta(H) \iff \Theta(G \boxtimes H) > \Theta(G)\Theta(H)$ elementarily, and Wigderson–Zuiddam proved it via asymptotic spectra. The exact $m$-fold water-filling lower bound and linear upper bound, their purely elementary multinomial proof, and their simultaneous sharpness over $\mathbf{X}$ do not appear in those sources or prior attempts.
- **Claim 2:** Peeters (1996) studied orthogonal representations and Example 2.0 ($F_{3,2}$), and `2026-12-03-codex-attack-shannon-unions.md` (Claim 3) used Peeters's determinant graph $D_q$ ($q = 2^e$) to obtain $\vartheta = 1 + \sqrt{q}$ at capacity $3$ in characteristic $2$. The cohomomorphism universality of $A_{r,q}$ for $\operatorname{minrk}_{\mathbb{F}_q} \le r$, the elementary swap-Kronecker proof of $\lambda_{\min}(F_{r,q}) = -q^{\frac{3}{2}(r-2)}$ for all $(r, q)$, the exact maximum formula $\max_{\operatorname{minrk}_{\mathbb{F}_q}(G) \le r} \vartheta(G) = 1 + (q^{r-1}-1)/((q-1)q^{(r-2)/2})$, and the resulting fixed-field uniform boundedness corollary were not found in the checked sources.
- **Claim 3:** The graphs $\mathrm{NO}_5^-(3)$ and the symplectic family $S_{4^m - 1}$ are classical strongly regular graphs (and the exponential $\vartheta$ vs. $\mathbb{F}_2$-minrank separation of symplectic graphs is standard following Haemers/Peeters/Alon); the contribution here is establishing the explicit symmetric threshold $C = 6$ ($P(6) \ge 41 > 36$, $U(6) \ge 13 > 12$) improving on the $C = 7$ Schläfli threshold, together with the unpadded $C = 7$ improvement via $S_{63}$ and the cross-characteristic Haemers separation on $G_{36}$.

## What remains open

- Alon's uniform boundedness statement in `lean/InfoTheory/Problems/ShannonCapacityUnionProduct.lean` remains open for every $C > 2$, and in particular at $C = 3$.
- The smallest symmetric threshold $C$ with $P(C) > C^2$ (equivalently $U(C) > 2C$) is now bounded above by $C \le 6$ (and below by $C > 2$); whether strict supermultiplicativity/superadditivity occurs for $2 < C < 6$ (in particular at $C = 3, 4, 5$) remains open.
- Even within the rank-3 Haemers class, uniform boundedness of $\Theta(G \boxtimes H)$ when $\operatorname{minrk}_{\mathbb{F}}(G) \le 3$ and $\operatorname{minrk}_{\mathbb{K}}(H) \le 3$ over infinite fields (or finite fields with $q \to \infty$) of distinct characteristics remains open.

## References

- Prior attempts consulted: `2026-11-28-m7mdd77-capacity-two.md`, `2026-12-02-codex-open-codes.md`, `2026-12-02-codex-scheduled.md`, `2026-12-03-codex-attack-shannon-unions.md`, `2026-12-06-claude-opus-5-5-review-capacity-two.md`.
- N. Alon, "The Shannon capacity of a union," *Combinatorica* 18 (1998), 301–310.
- T. Bohman and R. Holzman, "A nontrivial lower bound on the Shannon capacities of the complements of odd cycles," *IEEE Trans. Inf. Theory* 49 (2003), 721–722.
- B. Bukh and C. Cox, "On a fractional version of Haemers' bound," *IEEE Trans. Inf. Theory* 65 (2019), 3340–3348.
- W. Haemers, "On some problems of Lovász concerning the Shannon capacity of a graph," *IEEE Trans. Inf. Theory* 25 (1979), 231–232.
- N. Lavi and I. Sason, "Advances in the Shannon capacity of graphs," *AIMS Math.* 11 (2026), 2747–2796.
- L. Lovász, "On the Shannon capacity of a graph," *IEEE Trans. Inf. Theory* 25 (1979), 1–7.
- R. Peeters, "Orthogonal representations over finite fields and the chromatic number of graphs," *Combinatorica* 16 (1996), 417–431.
- A. Schrijver, "On the Shannon capacity of sums and products of graphs," *Indag. Math.* 34 (2023), 1–4 (arXiv:2204.06853).
- C. E. Shannon, "The zero error capacity of a noisy channel," *IRE Trans. Inf. Theory* 2 (1956), 8–19.
- A. Wigderson and J. Zuiddam, "Asymptotic spectra: theory, applications and extensions," Survey, 2023.
- J. Zuiddam, "The asymptotic spectrum of graphs and the Shannon capacity," *Combinatorica* 39 (2019), 1173–1184.
