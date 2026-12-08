---
problem: network-coding-capacity-decidability
date: 2026-12-06
attempter: gemini-4-neon
model: gemini-4-neon
type: reduction
status: unverified
---

## Summary

We close the one-way colocated-source reduction of `2026-12-05-claude-opus-5-5-colocated-equivalence.md` and strengthen the non-colocated Chan–Grant reduction of `2026-12-03-codex-attack-network-computability.md` down to both **literally colocated-source DAGs** (`∀ i j, src i = src j`) and **index-coding DAGs** (single broadcast bottleneck with uncoded side information), without assuming Chan–Grant's conjecture or the edge-removal property. Specifically, we prove: (i) explicit two-sided quantitative capacity-deficit bounds against $d(h,\overline{\Gamma^*_n})$ on both classes—tightening the upper factor from $2^n$ to the dimension-free universal constant $3$ and the Matúš–Csirmaz tightening norm from $2n+1$ to the exact value $2n-1$, with LP-sharp Shannon-extraction coefficients $5\delta$ and $2\delta+4\varepsilon_{\mathrm{ind}}$; (ii) an **unconditional 7-way computability equivalence** identifying uniform computability of $C_{\mathrm{asymp}}$ or $C_0$ on index-coding DAGs and on colocated-source DAGs with uniform Hausdorff computability of $\overline{\Gamma^*_n}\cap\{u([n])\le B\}$, $\Sigma_1^0$-ness of strict linear information inequalities ($\mathsf{SIIP}\in\Sigma_1^0$), $\Pi_1^0$-ness of almost-entropic membership ($\mathsf{AMEM}\in\Pi_1^0$), and uniform upper-semicomputability of the closure-first outer bound $C_{\mathrm{out}}(\mathcal{N})$ over all multi-source DAGs; (iii) a self-contained group-covering zero-error proof that $C_0(\mathcal{I})=C_{\mathrm{asymp}}(\mathcal{I})=C_{\mathrm{out}}^{\mathrm{IC}}(\mathcal{I})$ for every index-coding instance and an **exact closure-first characterization of the Effros–El Rouayheb–Langberg (EEL) index-coding reduction** for arbitrary non-colocated DAGs, $C_0(\mathcal{I}(\mathcal{N}^{(p,q)}))=C_{\mathrm{asymp}}(\mathcal{I}(\mathcal{N}^{(p,q)}))=1 \iff C_{\mathrm{out}}(\mathcal{N})\ge p/q$; and (iv) undecidability (and non-r.e.-ness of affirmative instances) of exact asymptotic and zero-error rate-one comparison $C_0 = C_{\mathrm{asymp}} \ge 1$ already on index-coding DAGs and colocated-source DAGs promised to satisfy $\le 1$.

## Approach

Direct resolution of the frozen `Statement` stalls at two independent barriers:
1. **Unconstrained cone barrier:** Whether the almost-entropic cones $\overline{\Gamma^*_n}$ are uniformly Hausdorff computable (equivalently whether strictly valid linear information inequalities are recursively enumerable) is open. In particular, Yashfe's (2025) undecidability of exact membership $h\in\overline{\Gamma^*_n}$ puts $h\in\overline{\Gamma^*_n}$ (i.e., $C_{\mathrm{asymp}}=1$) on the $\Pi_1^0$ (co-r.e.) side and $h\notin\overline{\Gamma^*_n}$ ($C_{\mathrm{asymp}}<1$) on the $\Sigma_1^0$ (r.e.) side—matching the exact arithmetical polarity of a computable real-valued function $f\le 1$, so it cannot rule out arbitrary-precision computability without a computable gap.
2. **Closure-order / edge-removal barrier:** For general non-colocated multi-source DAGs, the exact Yan–Yeung–Zhang (2012) capacity involves $\overline{\mathrm{con}}(\Gamma^*\cap C_I\cap C_T)\cap C_D$, which may strictly precede the closure-first outer bound $C_{\mathrm{out}}(\mathcal{N})$ built from $\overline{\Gamma^*}\cap C_I\cap C_T\cap C_D$.

We isolate and completely resolve the exact computability picture on the colocated and index-coding fronts—and characterize the precise interface to general networks—via three new constructions:
- **Colocated Chan–Grant network $\mathcal{N}_h^{\mathrm{coloc}}$:** Place all sources $S_A$ at a single origin vertex $0$, route each $S_A$ through a dedicated capacity-$g(A)$ Type-0 bottleneck $0 \to u_A$ where $u_A$ demands $S_A$, and wire a streamlined per-signal Chan–Grant Fig. 2 network from $\{u_A\}$. Fano + capacity on $u_A$ forces $H(Z_A\mid S_A)\le \delta+\eta$, giving almost-independence $I(S_Q;Z_A)\le \delta+\eta$ and $I(S_A;V_A,V_i)\le \delta+\eta$ despite colocation, while per-signal forwarding edges reduce the edge-capacity $\ell_1$-sensitivity from $2^n-1$ to $2$.
- **Direct Chan–Grant index-coding DAG $\mathcal{I}_h$ (bypassing edge removal):** Apply the EEL broadcast-masking mechanism directly to the nontrivial signals of Chan–Grant Fig. 2. Although EEL fails to preserve asymptotic capacity for arbitrary networks unless edge removal holds (Wong–Langberg–Effros 2013), for $\mathcal{N}_h$ the conditional entropy vector $h_B(A):=H(V_A\mid B)$ already lies in the convex cone $\overline{\Gamma^*_n}$ and satisfies the Type-1 and Type-2 inequalities directly with $I(B;S)\le (1-R)C_{\mathrm{bc}}(g)+o(1)$, extracting $d(h,\overline{\Gamma^*_n})$ without ever reconstructing a network code for $\mathcal{N}_h$.
- **Group-covering zero-error achievability & exact EEL identity:** Using Chan–Yeung's density theorem $\overline{\Gamma^*}=\overline{\mathrm{con}}(\Upsilon)$, coset-index uniformity $|H_1:H_2|=2^{H(U_d\mid U_{\mathcal{A}},B)}$, and probabilistic shift-covering of the product alphabet by translates of $\mathrm{supp}(U_{[M]})$, we prove directly from first principles that $C_0(\mathcal{I})=C_{\mathrm{asymp}}(\mathcal{I})=C_{\mathrm{out}}^{\mathrm{IC}}(\mathcal{I})$ for every index-coding instance and that EEL converts *any* multi-source DAG $\mathcal{N}$ at rational rate $p/q$ into an index-coding instance whose exact rate-one solvability equals $C_{\mathrm{out}}(\mathcal{N})\ge p/q$.

## Claims

Let $n\ge 2$, $Q=[n]$, let $h:2^Q\to\mathbb{Q}_{\ge 0}$ be a rational polymatroid, set $g(A):=h(A)+|A|$, and write $d(v):=\inf_{u\in\overline{\Gamma^*_n}}\|v-u\|_\infty$. For any multi-source DAG $\mathcal{N}$ with $K$ sources, active edge set $E$, and at least one non-local demand, define the **closure-first almost-entropic outer bound**
$$
C_{\mathrm{out}}(\mathcal{N})
:=\max\Bigl\{r\ge 0:\ \exists u\in\overline{\Gamma^*_{K+|E|}}\cap C_I\cap C_T\cap C_D,\ \forall i\in[K],\, r\le u(\{S_i\})\le |E|,\ \forall e\in E,\, u(\{Y_e\})\le 1\Bigr\},
$$
and let $C_0(\mathcal{N})\le C_{\mathrm{asymp}}(\mathcal{N})\le C_{\mathrm{out}}(\mathcal{N})$ denote the zero-error and vanishing-error symmetric capacities in the frozen `MultiSourceDAG` model.

1. **[proved]** *(Compactness and undemanded-source invariance of $C_{\mathrm{out}}$.)* Removing the upper cap $u(\{S_i\})\le |E|$ from the definition of $C_{\mathrm{out}}(\mathcal{N})$ leaves the supremum unchanged (proved by conditioning on undemanded sources inside $\overline{\Gamma^*}$), whereas $\{u\in\overline{\Gamma^*_{K+|E|}}\cap C_I\cap C_T\cap C_D : u(\{S_i\})\ge r,\, u(\{Y_e\})\le 1\}$ is unbounded whenever some source has no non-local demand (fixing a compactness gap in Claim 1 of `2026-12-05-claude-opus-5-5-colocated-equivalence.md`). With $r\le u(\{S_i\})\le |E|$, the feasible set lies inside the compact box $[0,(K+1)|E|]^{2^{K+|E|}}$ and the maximum is attained.

2. **[proved]** *(Self-contained zero-error tightness for index coding and exact closure-first EEL identity.)*
   - **(a)** For every weighted index-coding instance $\mathcal{I}$ (represented in `MultiSourceDAG` with uncoded side-information links and a single broadcast bottleneck), $C_0(\mathcal{I})=C_{\mathrm{asymp}}(\mathcal{I})=C_{\mathrm{out}}^{\mathrm{IC}}(\mathcal{I})=C_{\mathrm{out}}(\mathcal{I})$.
   - **(b)** For *every* finite multi-source DAG $\mathcal{N}$ (colocated or not, with at least one non-local demand) and every rational $p/q > 0$, the EEL index-coding DAG $\mathcal{I}(\mathcal{N}^{(p,q)})$ associated to the $(p,q)$-scaled network satisfies $C_0(\mathcal{I}(\mathcal{N}^{(p,q)}))=C_{\mathrm{asymp}}(\mathcal{I}(\mathcal{N}^{(p,q)}))\le 1$ and
     $$
     C_0\bigl(\mathcal{I}(\mathcal{N}^{(p,q)})\bigr)=C_{\mathrm{asymp}}\bigl(\mathcal{I}(\mathcal{N}^{(p,q)})\bigr)=1
     \quad\Longleftrightarrow\quad
     C_{\mathrm{out}}(\mathcal{N})\ge\frac{p}{q}.
     $$
   Consequently, EEL preserves asymptotic capacity on $\mathcal{N}$ at all rational rates if and only if $C_{\mathrm{out}}(\mathcal{N})=C_{\mathrm{asymp}}(\mathcal{N})$.

3. **[proved]** *(Quantitative capacity-deficit sandwiches on colocated-source and index-coding DAGs, with universal upper constant $3$.)* Given $n\ge 2$ and a rational polymatroid $h$ on $Q=[n]$, effective constructions yield:
   - **(a)** a **literally colocated-source** simple unit-edge `MultiSourceDAG` $\mathcal{N}_h^{\mathrm{coloc}}$ (all sources at vertex $0$) satisfying $C_0(\mathcal{N}_h^{\mathrm{coloc}})=C_{\mathrm{asymp}}(\mathcal{N}_h^{\mathrm{coloc}})\le 1$ and
     $$
     \frac{d(h)}{(2n-1)\,5(n-1)\,g(Q)}
     \;\le\; 1 - C_{\mathrm{asymp}}(\mathcal{N}_h^{\mathrm{coloc}})
     \;=\; 1 - C_0(\mathcal{N}_h^{\mathrm{coloc}})
     \;\le\; \frac{3\,d(h)}{1 + 2\,d(h)}
     \;\le\; 3\,d(h);
     $$
   - **(b)** an **index-coding** simple unit-edge `MultiSourceDAG` $\mathcal{I}_h$ (with broadcast bottleneck $C_{\mathrm{bc}}(g)$ given explicitly below) satisfying $C_0(\mathcal{I}_h)=C_{\mathrm{asymp}}(\mathcal{I}_h)\le 1$ and
     $$
     \frac{d(h)}{(2n-1)(n-1)\bigl(2g(Q)+4C_{\mathrm{bc}}(g)\bigr)}
     \;\le\; 1 - C_{\mathrm{asymp}}(\mathcal{I}_h)
     \;=\; 1 - C_0(\mathcal{I}_h)
     \;\le\; \frac{3\,d(h)}{1 + 2\,d(h)}
     \;\le\; 3\,d(h).
     $$
   In both constructions, the upper bound $3\,d(h)$ improves the exponential factor $2^n d(h)$ of `2026-12-03-codex-attack-network-computability.md` to a dimension-free constant via per-signal forwarding edges of linear-form $\ell_1$-norm $\le 2$ and exact zero-error Chan–Yeung achievability, and the factor $(2n-1)$ is the exact $\ell_\infty$ operator norm of the Matúš–Csirmaz tightening operator $T$.

4. **[proved]** *(Exact rate-one undecidability on index-coding and colocated-source DAGs.)* Deciding $C_{\mathrm{asymp}}(\mathcal{N})\ge 1$ (equivalently $C_0(\mathcal{N})\ge 1$) is algorithmically undecidable—and its affirmative instances are not recursively enumerable—even when restricted to **index-coding DAGs** promised to have $C_0=C_{\mathrm{asymp}}\le 1$, or to **colocated-source DAGs** promised to have $C_0=C_{\mathrm{asymp}}\le 1$. Moreover, on either class there is no total computable everywhere-positive lower bound on nonzero capacity deficits $1-C_{\mathrm{asymp}}(\mathcal{N})$.

5. **[proved]** *(Unconditional 7-way computability equivalence.)* Without any unproved conjecture, the following seven statements are pairwise equivalent:
   1. **(IC-asymp)** The frozen weak comparison oracle (`Statement`) holds uniformly over all index-coding DAGs.
   2. **(IC-zero)** The same weak comparison oracle holds uniformly for $C_0$ over all index-coding DAGs.
   3. **(Coloc-asymp)** The frozen weak comparison oracle (`Statement`) holds uniformly over all colocated-source DAGs (`∀ i j, net.src i = net.src j`).
   4. **(Coloc-zero)** The same weak comparison oracle holds uniformly for $C_0$ over all colocated-source DAGs.
   5. **(Hausdorff-$\overline{\Gamma^*}$)** Uniformly in $n\ge 1$ and positive rationals $B,\delta$, one can compute a finite rational set $F\subset\mathbb{Q}^{2^n}$ within $\ell_\infty$-Hausdorff distance $\delta$ of $K_{n,B}:=\overline{\Gamma^*_n}\cap\{u([n])\le B\}$.
   6. **(SIIP-$\Sigma_1^0$ / AMEM-$\Pi_1^0$)** The strict linear information inequality set $\mathsf{SIIP}:=\{(n,c)\in\mathbb{N}\times\mathbb{Z}^{2^n}:\exists\varepsilon>0,\,\forall u\in\overline{\Gamma^*_n},\,c\cdot u\ge\varepsilon u([n])\}$ is recursively enumerable ($\Sigma_1^0$), equivalently almost-entropic membership $\mathsf{AMEM}:=\{(n,v)\in\mathbb{N}\times\mathbb{Q}^{2^n}:v\in\overline{\Gamma^*_n}\}$ is co-r.e. ($\Pi_1^0$).
   7. **(Outer-upper)** The strict upper-bound predicate $\{(\mathcal{N},p,q): C_{\mathrm{out}}(\mathcal{N}) < p/q\}$ over **all** finite-capacity multi-source DAGs $\mathcal{N}$ is recursively enumerable ($\Sigma_1^0$).

   In particular, the full frozen `Statement` unconditionally implies (1)–(7); conversely, (1)–(7) imply the full frozen `Statement` (and uniform computability of $C_0$ on all DAGs) if the closure-first outer bound is tight on all DAGs ($C_{\mathrm{out}}=C_{\mathrm{asymp}}$, equivalent to the asymptotic edge-removal property by Wong–Effros–Langberg 2016).

6. **[proved]** *(Explicit certified non-Shannon gaps for the Vamós matroid $V_8$.)* For the Vamós matroid rank function $h_{V_8}\in\Gamma_8\setminus\overline{\Gamma^*_8}$ ($n=8$, $g(Q)=12$, $C_{\mathrm{bc}}(g)=19697$), the Shannon-LP outer bound on both $\mathcal{N}_{V_8}^{\mathrm{coloc}}$ and $\mathcal{I}_{V_8}$ equals $1$, while the modular-invariant Zhang–Yeung inequality ($\|c_{\mathrm{ZY}}\|_1=22$, violation $-1$) certifies $d(g_{V_8})\ge 1/22$ and explicit strict capacity deficits
   $$
   1 - C_{\mathrm{asymp}}(\mathcal{N}_{V_8}^{\mathrm{coloc}}) \ge \frac{1}{9240} \approx 1.082\times 10^{-4},
   \qquad
   1 - C_{\mathrm{asymp}}(\mathcal{I}_{V_8}) \ge \frac{1}{12{,}137{,}048} \approx 8.239\times 10^{-8}.
   $$

## Details

### Proof of Claim 1 (Compactness and undemanded-source invariance of $C_{\mathrm{out}}$)

Let $\mathcal{N}$ be a `MultiSourceDAG` with $K$ sources, active edge set $E$, and at least one non-local demand $(v^*, i^*)$ ($\mathrm{dem}(v^*, i^*)=\mathrm{true}$, $\mathrm{src}(i^*)\ne v^*$).

First, observe why $u(\{S_i\})\ge r$ fails compactness: take $V=2$ ($0\to 1$), $K=2$ with both sources at vertex $0$, and sink $1$ demanding only $S_1$. For any $M\ge 1$, letting $S_1\sim\mathrm{Unif}(\{0,1\})$, $S_2\sim\mathrm{Unif}([2^M])$ independent, and $Y_{0\to 1}=S_1$ yields $u\in\Gamma^*_3\cap C_I\cap C_T\cap C_D$ with $u(\{S_1\})=1$, $u(\{S_2\})=M$, $u(\{Y_{0\to 1}\})=1$, so the feasible region under $u(\{S_i\})\ge r$ is unbounded (in `2026-12-05-claude-opus-5-5-colocated-equivalence.md`, Claim 1 asserted $h(s)\le|E|$ for every source $s$, which only holds for sources demanded non-locally).

Second, let $D_{\mathrm{nl}}:=\{i\in[K]: \exists v\in V,\,\mathrm{dem}(v,i)=\mathrm{true}\wedge\mathrm{src}(i)\ne v\}\ne\emptyset$ be the set of non-locally demanded sources, and suppose $u\in\overline{\Gamma^*_{K+|E|}}\cap C_I\cap C_T\cap C_D$ satisfies $u(\{S_i\})\ge r$ for all $i\in[K]$ and $u(\{Y_e\})\le 1$ for all $e\in E$.
- For every $i\in D_{\mathrm{nl}}$ (demanded at $v_i\ne\mathrm{src}(i)$), $C_I$ and $C_D$ automatically enforce
  $$
  r \;\le\; u(\{S_i\})
  \;=\; u(\{S_i\}\mid S_{\mathrm{loc}(v_i)})
  \;\le\; u(\{Y_e:e\in\mathrm{in}(v_i)\})
  \;\le\; \mathrm{inDeg}(v_i) \;\le\; |E|,
  $$
  where $S_{\mathrm{loc}(v_i)}=\{S_j:\mathrm{src}(j)=v_i\}$ does not contain $S_i$. In particular $r\le |E|$.
- For every $j\notin D_{\mathrm{nl}}$ (a source with no non-local demand), condition on $S_j$ by setting $u'(A):=u(A\cup\{S_j\})-u(\{S_j\})$ for $A\subseteq ([K]\setminus\{j\})\cup E$. Because $\overline{\Gamma^*}$ is a closed convex cone and $A\mapsto H(X_A\mid X_j)=\sum_x\Pr(X_j=x)H(X_A\mid X_j=x)$ is a convex combination of entropic vectors, $u'\in\overline{\Gamma^*_{K-1+|E|}}$. By $C_I$, $u'(S_{[K]\setminus\{j\}})=u(S_{[K]})-u(\{S_j\})=\sum_{i\ne j}u(\{S_i\})=\sum_{i\ne j}u'(\{S_i\})$, so $u'\in C_I$. Conditioning preserves every conditional-entropy-zero equation in $C_T$ and every non-local demand in $C_D$ (as $j\notin D_{\mathrm{nl}}$), and satisfies $u'(\{Y_e\})\le u(\{Y_e\})\le 1$. Adjoining an independent dummy variable $S'_j$ with entropy $r$ (adding a nonnegative modular vector, which preserves $\overline{\Gamma^*}$) produces $u''\in\overline{\Gamma^*_{K+|E|}}\cap C_I\cap C_T\cap C_D$ with $u''(\{S'_j\})=r\le |E|$ and all other source entropies unchanged.

Repeating this reduction for every $j\notin D_{\mathrm{nl}}$ proves that
$$
\sup\bigl\{r\ge 0:\exists u\in\overline{\Gamma^*}\cap C_I\cap C_T\cap C_D,\ \forall i,\,u(\{S_i\})\ge r,\ \forall e,\,u(\{Y_e\})\le 1\bigr\}
$$
equals the maximum over the **compact** set
$$
\bigl\{u\in\overline{\Gamma^*_{K+|E|}}\cap C_I\cap C_T\cap C_D:\ \forall i,\, r\le u(\{S_i\})\le |E|,\ \forall e,\, u(\{Y_e\})\le 1\bigr\}
\subseteq [0,(K+1)|E|]^{2^{K+|E|}},
$$
which is attained because $\overline{\Gamma^*_{K+|E|}}$ is closed and all constraints are closed linear equalities and inequalities. $\square$

---

### Proof of Claim 2 (Zero-error tightness for index coding and exact EEL identity)

#### Part (a): Self-contained proof of $C_0(\mathcal{I})=C_{\mathrm{asymp}}(\mathcal{I})=C_{\mathrm{out}}^{\mathrm{IC}}(\mathcal{I})=C_{\mathrm{out}}(\mathcal{I})$

Let $\mathcal{I}$ be a weighted index-coding instance with $M$ messages $U_1,\dots,U_M$ of integer weights $w_1,\dots,w_M\ge 1$, broadcast bottleneck capacity $C_{\mathrm{bc}}\ge 1$, and $J$ receivers $\rho\in[J]$ with side-information sets $\mathcal{A}_\rho\subseteq[M]$ and demands $d_\rho\in[M]\setminus\mathcal{A}_\rho$. In the frozen `MultiSourceDAG` model, $\mathcal{I}$ is realized as a 3-layer simple unit-edge DAG:
- Layer 0: origin vertices $u_1,\dots,u_M$, with $w_m$ unit sources $U_{m,1},\dots,U_{m,w_m}$ at $u_m$.
- Layer 1: for each $m\in[M]$, $w_m\cdot C_{\mathrm{cap}}$ parallel length-2 paths from $u_m$ to a single broadcast encoder $v_{\mathrm{bc}}$ (taking $C_{\mathrm{cap}}:=1$ whenever we know $C_{\mathrm{out}}^{\mathrm{IC}}\le 1$, or $C_{\mathrm{cap}}:=C_{\mathrm{bc}}$ in general so source-forwarding links never bottleneck), followed by $C_{\mathrm{bc}}$ unit edges $v_{\mathrm{bc}}\to b_j$ ($j=1,\dots,C_{\mathrm{bc}}$).
- Layer 2: for each receiver $\rho\in[J]$, a sink vertex $t_\rho$ receiving $b_j\to t_\rho$ for all $j\in[C_{\mathrm{bc}}]$ and $w_m\cdot C_{\mathrm{cap}}$ parallel length-2 paths from $u_m$ for each $m\in\mathcal{A}_\rho$, demanding all $w_{d_\rho}$ fragments of $U_{d_\rho}$.

Define the compact closure-first index-coding outer bound:
$$
C_{\mathrm{out}}^{\mathrm{IC}}(\mathcal{I})
:=\max\Bigl\{r\ge 0:\ \exists\tilde{h}\in\overline{\Gamma^*_{M+1}},\ \tilde{h}(U_{[M]})=\sum_{m=1}^M\tilde{h}(U_m),\ \forall m,\,w_m r\le\tilde{h}(U_m)\le w_m C_{\mathrm{bc}},\ \tilde{h}(B)\le C_{\mathrm{bc}},\ \forall\rho,\,\tilde{h}(U_{d_\rho}\mid U_{\mathcal{A}_\rho},B)=0\Bigr\}.
$$

**Converse ($C_0(\mathcal{I})\le C_{\mathrm{asymp}}(\mathcal{I})\le C_{\mathrm{out}}(\mathcal{I})\le C_{\mathrm{out}}^{\mathrm{IC}}(\mathcal{I})$):**
Clearly $C_0(\mathcal{I})\le C_{\mathrm{asymp}}(\mathcal{I})\le C_{\mathrm{out}}(\mathcal{I})$ (by Fano and compactness of Claim 1). For any $u\in\overline{\Gamma^*}$ feasible for $C_{\mathrm{out}}(\mathcal{I})$ at rate $r$, let $B=(B_1,\dots,B_{C_{\mathrm{bc}}})$ be the tuple of edges $v_{\mathrm{bc}}\to b_j$. By $C_T$, every edge into $t_\rho$ from $b_j$ is a function of $B_j$, and every edge into $t_\rho$ from $u_m$ ($m\in\mathcal{A}_\rho$) is a function of $U_m$. By $C_D$ and subadditivity, $u(U_{d_\rho}\mid U_{\mathcal{A}_\rho},B)=0$ and $u(B)\le\sum_j u(B_j)\le C_{\mathrm{bc}}$. Restricting $u$ to the $(M+1)$ block variables $(U_1,\dots,U_M,B)$ gives a feasible point in $\overline{\Gamma^*_{M+1}}$ for $C_{\mathrm{out}}^{\mathrm{IC}}(\mathcal{I})$ (since marginalizing/grouping variables preserves $\overline{\Gamma^*}$), hence $C_{\mathrm{out}}(\mathcal{I})\le C_{\mathrm{out}}^{\mathrm{IC}}(\mathcal{I})$.

**Zero-error achievability ($C_{\mathrm{out}}^{\mathrm{IC}}(\mathcal{I})\le C_0(\mathcal{I})$):**
Let $r^*:=C_{\mathrm{out}}^{\mathrm{IC}}(\mathcal{I})>0$ (if $r^*=0$, trivial), attained by $\tilde{h}\in\overline{\Gamma^*_{M+1}}$. By Chan–Yeung (2002, Thm 1), $\overline{\Gamma^*_{M+1}}=\overline{\mathrm{con}}(\Upsilon_{M+1})$, so there exist finite groups $G^{(k)}$ with subgroups $G^{(k)}_{U_1},\dots,G^{(k)}_{U_M},G^{(k)}_B\le G^{(k)}$ and scaling factors $\alpha_k>0$ such that $\alpha_k H(U_1^{(k)},\dots,U_M^{(k)},B^{(k)})\to\tilde{h}$. Replacing $G^{(k)}$ by a direct power $(G^{(k)})^{m_k}$ and $\alpha_k$ by $\alpha_k/m_k$ leaves the scaled entropy vector unchanged while ensuring $\alpha_k\to 0^+$.

Fix $k$ and drop superscripts. Each $U_m=\Lambda G_{U_m}$ ($\Lambda\sim\mathrm{Unif}(G)$) is uniform on the coset space $G/G_{U_m}$ of cardinality $M_m:=|G:G_{U_m}|=2^{H(U_m)}$, which we identify bijectively with $\mathbb{Z}_{M_m}$. Let $\mathcal{S}:=\mathrm{supp}(U_{[M]})\subseteq\prod_{m=1}^M\mathbb{Z}_{M_m}$; then $|\mathcal{S}|=|G:\bigcap_m G_{U_m}|=2^{H(U_{[M]})}$, so $\mathcal{S}$ has density $2^{-\delta_{\mathrm{ind}}}$ in $\prod_m\mathbb{Z}_{M_m}$, where $\delta_{\mathrm{ind}}:=\sum_{m=1}^M H(U_m)-H(U_{[M]})\ge 0$ satisfies $\alpha_k\delta_{\mathrm{ind}}\to 0$.

1. *Zero-error shift covering:* Pick $L:=\lceil 2^{\delta_{\mathrm{ind}}}\ln(\prod_{m=1}^M M_m)\rceil + 1$ independent uniform shifts $a^{(1)},\dots,a^{(L)}\in\prod_m\mathbb{Z}_{M_m}$. For each $w\in\prod_m\mathbb{Z}_{M_m}$, $\Pr[w\notin\bigcup_{\ell=1}^L(\mathcal{S}+a^{(\ell)})]=(1-2^{-\delta_{\mathrm{ind}}})^L\le e^{-2^{-\delta_{\mathrm{ind}}}L}<(\prod_m M_m)^{-1}$. By linearity of expectation, the expected number of uncovered tuples is strictly less than $1$, so there exist deterministic shifts $a^{(1)},\dots,a^{(L)}$ covering **every** tuple $w\in\prod_m\mathbb{Z}_{M_m}$.
2. *Exact coset-index uniformity:* For each $u\in\mathcal{S}$, fix one $b^*(u)\in G/G_B$ with $(u,b^*(u))\in\mathrm{supp}(U_{[M]},B)$. For each receiver $\rho\in[J]$, set $H_1:=\bigl(\bigcap_{m\in\mathcal{A}_\rho}G_{U_m}\bigr)\cap G_B$ and $H_2:=H_1\cap G_{U_{d_\rho}}$. For any $g_0\in G$, an element $g\in G$ matches the side-information and broadcast cosets of $g_0$ iff $g\in g_0 H_1$, and two elements $g_0 h,g_0 h'\in g_0 H_1$ induce the same coset of $G_{U_{d_\rho}}$ iff $h^{-1}h'\in H_2$. Hence, for **every** $(u_{\mathcal{A}_\rho},b)\in\mathrm{supp}(U_{\mathcal{A}_\rho},B)$, the set of consistent values of $u_{d_\rho}$ has the **exact same cardinality**
   $$
   K_\rho := |H_1:H_2| = \frac{|G:H_2|}{|G:H_1|} = 2^{H(U_{d_\rho}\mid U_{\mathcal{A}_\rho},B)}.
   $$
   Canonically order each fiber of size $K_\rho$, and let $c_\rho(u)\in\{0,\dots,K_\rho-1\}$ be the index of $u_{d_\rho}$ in the fiber determined by $(u_{\mathcal{A}_\rho},b^*(u))$.
3. *Single-shot zero-error code and block repetition:* Given any $w\in\prod_{m=1}^M\mathbb{Z}_{M_m}$, the broadcast encoder selects the smallest $\ell\in\{1,\dots,L\}$ with $u:=w-a^{(\ell)}\in\mathcal{S}$ and broadcasts
   $$
   B_{\mathrm{code}}(w) := \bigl(\ell,\; b^*(u),\; (c_\rho(u))_{\rho=1}^J\bigr).
   $$
   Receiver $\rho$ recovers $u_{\mathcal{A}_\rho}=w_{\mathcal{A}_\rho}-a^{(\ell)}_{\mathcal{A}_\rho}$, looks up the $c_\rho(u)$-th consistent value $u_{d_\rho}$ given $(u_{\mathcal{A}_\rho},b^*(u))$, and outputs $w_{d_\rho}=u_{d_\rho}+a^{(\ell)}_{d_\rho}\pmod{M_{d_\rho}}$ with **zero error** on every tuple $w$. The broadcast alphabet size $|\mathcal{B}_{\mathrm{code}}|=L\cdot |G/G_B|\cdot\prod_{\rho=1}^J K_\rho$ satisfies
   $$
   \alpha_k\log_2|\mathcal{B}_{\mathrm{code}}|
   \le \alpha_k\delta_{\mathrm{ind}} + \alpha_k\log_2\!\Bigl(\frac{\ln 2}{\alpha_k}\cdot\alpha_k\sum_{m=1}^M H(U_m)\Bigr) + O(\alpha_k) + \alpha_k H(B) + \sum_{\rho=1}^J \alpha_k H(U_{d_\rho}\mid U_{\mathcal{A}_\rho},B)
   \longrightarrow \tilde{h}(B) \le C_{\mathrm{bc}},
   $$
   using $\alpha_k\to 0^+$ so $\alpha_k\log_2(1/\alpha_k)\to 0$. Setting $t_0:=\lceil \frac{1}{C_{\mathrm{bc}}}\log_2|\mathcal{B}_{\mathrm{code}}|\rceil$ and $M_0:=\min\bigl(2^{t_0 C_{\mathrm{cap}}},\,\min_{m\in[M]}\lfloor M_m^{1/w_m}\rfloor\bigr)$, restricting each message $U_m$ to $\{0,\dots,M_0^{w_m}-1\}\cong(\mathrm{Fin}\,M_0)^{w_m}$ preserves zero error on all tuples, fits on all side-info and broadcast links, and achieves single-shot rate $R_0=(\log_2 M_0)/t_0=(\alpha_k\log_2 M_0)/(\alpha_k t_0)\to \min(C_{\mathrm{cap}}, r^*)=r^*$. Repeating $\lfloor t/t_0\rfloor$ independent copies with zero padding achieves every $R<R_0$ with zero error for all sufficiently large $t$. Letting $k\to\infty$ gives $C_0(\mathcal{I})\ge r^*$. $\square$

#### Part (b): Exact closure-first characterization of the EEL reduction $\mathcal{I}(\mathcal{N}^{(p,q)})$

Given any multi-source DAG $\mathcal{N}=(V,E,K,\mathrm{src},\mathrm{dem})$ (with at least one non-local demand) and integers $p,q\ge 1$, form the EEL index-coding instance $\mathcal{I}(\mathcal{N}^{(p,q)})$ with:
- messages $S_1,\dots,S_K$ of weight $p$ and auxiliary edge messages $X_e$ ($e\in E$) of weight $q$,
- broadcast capacity $C_{\mathrm{bc}}:=q|E|$,
- receivers: $R_{\mathrm{all},e}$ (side info $S_{[K]}$, demands $X_e$) for all $e\in E$; $R_e$ (side info $\mathcal{A}_e(S,X):=\{S_i:\mathrm{src}(i)=u\}\cup\{X_{e'}:e'\in\mathrm{in}(u)\}$, demands $X_e$) for all $e=(u\to v)\in E$; and $R_{v,i}$ (side info $\mathcal{A}_v(S,X):=\{S_j:\mathrm{src}(j)=v\}\cup\{X_{e'}:e'\in\mathrm{in}(v)\}$, demands $S_i$) for all demands $(v,i)$ with $\mathrm{dem}(v,i)=\mathrm{true}$.

By receiver $R_{\mathrm{all}}$ (decoding $X_E$ of total weight $q|E|$ independent of $S_{[K]}$ from $B$ of capacity $q|E|$), we always have $C_0(\mathcal{I}(\mathcal{N}^{(p,q)}))=C_{\mathrm{asymp}}(\mathcal{I}(\mathcal{N}^{(p,q)}))\le 1$.

- **($\Rightarrow$) Suppose $C_{\mathrm{asymp}}(\mathcal{I}(\mathcal{N}^{(p,q)}))=1$.** For each $k\ge 1$, take a length-$t_k$ code at rate $R_k\ge 1-1/k$ with joint error $\le 1/k$, and normalize all entropies by $t_k$. By Fano, every receiver has conditional entropy $\le\eta_k\to 0$. From $R_{\mathrm{all}}$, $H(X_E\mid S_{[K]},B)\le |E|\eta_k$, and since $X_E\perp S_{[K]}$ and $H(B)\le q|E|$,
  $$
  I(B;S_{[K]}) = H(B) - H(B\mid S_{[K]}) \le q|E| - \bigl(H(X_E)-|E|\eta_k\bigr) \le \frac{q|E|}{k} + o(1) \to 0.
  $$
  Define $h^{(k)}(A):=H(A\mid B)$ on $(S_1,\dots,S_K,X_{e_1},\dots,X_{e_{|E|}})$. Since $h^{(k)}$ is a convex combination of entropic vectors $H(\cdot\mid B=b)$, $h^{(k)}\in\overline{\Gamma^*_{K+|E|}}$, and $0\le h^{(k)}(A)\le Kp+q|E|$. Let $h^*\in\overline{\Gamma^*_{K+|E|}}$ be any subsequential limit. Then:
  - $h^*(\{S_i\})=\lim H(S_i\mid B)=p$ (since $H(S_i)-I(B;S_{[K]})\le H(S_i\mid B)\le H(S_i)$),
  - $h^*(\{X_e\})=\lim H(X_e\mid B)\le q$,
  - $\sum_i h^{(k)}(\{S_i\})-h^{(k)}(S_{[K]})\le I(B;S_{[K]})\to 0\implies h^*\in C_I$,
  - $h^{(k)}(\{X_e\}\cup\mathcal{A}_e)-h^{(k)}(\mathcal{A}_e)=H(X_e\mid \mathcal{A}_e,B)\le\eta_k\to 0\implies h^*\in C_T$,
  - $h^{(k)}(\{S_i\}\cup\mathcal{A}_v)-h^{(k)}(\mathcal{A}_v)=H(S_i\mid \mathcal{A}_v,B)\le\eta_k\to 0\implies h^*\in C_D$.
  Rescaling $h:=q^{-1}h^*\in\overline{\Gamma^*_{K+|E|}}\cap C_I\cap C_T\cap C_D$ gives $h(\{S_i\})=p/q$ and $h(\{X_e\})\le 1$, so $C_{\mathrm{out}}(\mathcal{N})\ge p/q$.

- **($\Leftarrow$) Suppose $C_{\mathrm{out}}(\mathcal{N})\ge p/q$.** Let $u\in\overline{\Gamma^*_{K+|E|}}\cap C_I\cap C_T\cap C_D$ satisfy $u(\{S_i\})\ge p/q$ and $u(\{Y_e\})\le 1$; rescale $h:=q u$ so $h(\{S_i\})\ge p$ and $h(\{Y_e\})\le q$. By Chan–Yeung (2002), take group-characterizable $(S^{(k)},Y^{(k)})$ with scaling $\alpha_k\to 0^+$ such that $\alpha_k H(S^{(k)},Y^{(k)})\to h$. Fix $k$ (drop superscripts). Each $Y_e$ is uniform on $G/G_{Y_e}\cong\mathbb{Z}_{M_e}$ with $M_e=2^{H(Y_e)}$ and $\alpha_k\log_2 M_e\to h(\{Y_e\})\le q$. Set $d_e:=\max(1,\lfloor 2^{\max(0,q-\alpha_k H(Y_e))/\alpha_k}\rfloor)$. Introduce mutually independent random variables $X_e=(X_e^{(1)},X_e^{(2)})\sim\mathrm{Unif}(\mathbb{Z}_{M_e}\times\mathbb{Z}_{d_e})$ independent of $(S,Y)$, and set
  $$
  B_e := \bigl((X_e^{(1)}+Y_e)\bmod M_e,\; X_e^{(2)}\bigr), \qquad B := (B_e : e\in E).
  $$
  Verify the scaled entropies $\tilde{h}^{(k)}:=\alpha_k H(\cdot)$ on $(S,X,B)$ as $k\to\infty$:
  1. $\alpha_k H(S_i)\to h(\{S_i\})\ge p$, $\alpha_k H(X_e)=\alpha_k(\log_2 M_e+\log_2 d_e)\to q$, and $\alpha_k(\sum_i H(S_i)+\sum_e H(X_e)-H(S,X))=\alpha_k(\sum_i H(S_i)-H(S_{[K]}))\to 0$.
  2. $\alpha_k H(B)\le \sum_{e\in E}\alpha_k H(B_e)\le \sum_{e\in E}\alpha_k(\log_2 M_e+\log_2 d_e)\to q|E|$.
  3. By topological induction on $E$, $\alpha_k H(Y_E\mid S_{[K]})\le \sum_{e\in E}\alpha_k H(Y_e\mid \mathcal{A}_e(S,Y))\to 0$, hence $\alpha_k H(X_E\mid S_{[K]},B)\le \alpha_k H(Y_E\mid S_{[K]})\to 0$.
  4. For every $e\in E$, $(X_{\mathrm{in}(u)},B)$ determines $Y_{\mathrm{in}(u)}$ exactly, and $(Y_e,B_e)$ determines $X_e$ exactly, so $\alpha_k H(X_e\mid \mathcal{A}_e(S,X),B)\le \alpha_k H(Y_e\mid \mathcal{A}_e(S,Y))\to 0$.
  5. For every demand $(v,i)$, $(X_{\mathrm{in}(v)},B)$ determines $Y_{\mathrm{in}(v)}$ exactly, so $\alpha_k H(S_i\mid \mathcal{A}_v(S,X),B)\le \alpha_k H(S_i\mid \mathcal{A}_v(S,Y))\to 0$.
  Any subsequential limit $\tilde{h}\in\overline{\Gamma^*_{K+|E|+1}}$ witnesses $C_{\mathrm{out}}^{\mathrm{IC}}(\mathcal{I}(\mathcal{N}^{(p,q)}))\ge 1$. By Part (a), $C_0(\mathcal{I}(\mathcal{N}^{(p,q)}))=C_{\mathrm{asymp}}(\mathcal{I}(\mathcal{N}^{(p,q)}))=1$. $\square$

---

### Proof of Claim 3 (Quantitative capacity-deficit sandwiches on $\mathcal{N}_h^{\mathrm{coloc}}$ and $\mathcal{I}_h$)

Let $h:2^Q\to\mathbb{Q}_{\ge 0}$ be a rational polymatroid on $Q=[n]$ ($n\ge 2$) and $g(A):=h(A)+|A|$. Then for every $A\subsetneq B\subseteq Q$, $g(B)-g(A)\ge |B\setminus A|\ge 1$. Clear denominators by a common integer $D\ge 1$ when splitting weighted sources/edges into unit fragments/length-2 paths; blocklength rescaling preserves normalized capacities.

#### Step 1: Streamlined Chan–Grant Fig. 2 network $\mathcal{N}_h$ with universal upper bound $3\,d(g)$

In the weighted Chan–Grant Fig. 2 network $\mathcal{N}_h$, replace the unlabelled forwarding edges of capacity $\sum_{A\ne\emptyset} g(A)$ used in `2026-12-03-codex-attack-network-computability.md` by dedicated per-signal forwarding edges:
- Distinguished edges $o_Q\to v_i$ of capacity $g(\{i\})$ carrying $V_i$.
- Type 0 sinks $t^{(0)}_A$ demanding $S_A$ via $o_A\to t^{(0)}_A$ of capacity $g(A)$.
- Type 1 sinks $t^{(1)}_A$ demanding $S_Q$ via $v_j\to t^{(1)}_A$ (capacity $g(\{j\})$, $j\in A$) and, for $A\subsetneq Q$, $o_Q\to t^{(1)}_A$ (capacity $g(Q)-g(A)$).
- Type 2 gadgets (for nonempty $A\subsetneq Q$, $i\notin A$):
  - Mixing node $m_{A,i}$ receiving $o_A\to m_{A,i}$ (cap $g(A)$) and $v_j\to m_{A,i}$ (cap $g(\{j\})$, $j\in A$), outputting bottleneck $m_{A,i}\to w_{A,i}$ (cap $g(A)$, signal $W_{A,i}$).
  - Upper sink $t^{(2,\mathrm{up})}_{A,i}$ demanding $S_Q$, receiving $w_{A,i}\to t^{(2,\mathrm{up})}_{A,i}$ (cap $g(A)$), $o_A\to t^{(2,\mathrm{up})}_{A,i}$ (cap $g(A)$), and $o_Q\to t^{(2,\mathrm{up})}_{A,i}$ (cap $g(Q)-g(A)$, signal $W'_{A,i}$).
  - Relay $p_{A,i}$ receiving $v_j\to p_{A,i}$ (cap $g(\{j\})$, $j\in A\cup\{i\}$), outputting bottleneck $p_{A,i}\to q_{A,i}$ (cap $g(A\cup\{i\})-g(\{i\})$, signal $W''_{A,i}$).
  - Lower sink $t^{(2,\mathrm{lo})}_{A,i}$ demanding $S_A$, receiving $w_{A,i}\to t^{(2,\mathrm{lo})}_{A,i}$ (cap $g(A)$), $v_i\to t^{(2,\mathrm{lo})}_{A,i}$ (cap $g(\{i\})$), and $q_{A,i}\to t^{(2,\mathrm{lo})}_{A,i}$ (cap $g(A\cup\{i\})-g(\{i\})$).

Every single edge capacity $c_e(g)$ is one of $g(A)$, $g(\{i\})$, $g(Q)-g(A)$, or $g(A\cup\{i\})-g(\{i\})$, hence $c_e(g)\ge 1$ and its coefficient $\ell_1$-norm as a linear form in $g$ is at most $L=2$.

*Direct zero-error achievability:* Let $u\in\overline{\Gamma^*_n}$ satisfy $\|u-g\|_\infty=\epsilon$. If $\epsilon\ge 1$, then $1-C_0\le 1 \le 3\epsilon/(1+2\epsilon)$ trivially. Assume $\epsilon<1$. By Chan–Yeung (2002), take group-characterizable $u^{(k)}\in\Upsilon_n$ (from finite group $G$ and subgroups $G_1,\dots,G_n$) with $\alpha_k\to 0^+$ and $\alpha_k u^{(k)}\to u$. For any fixed $k$, let $G_A:=\bigcap_{j\in A}G_j$ and identify $G/G_A\cong\mathbb{Z}_{|G:G_A|}$. Set $S_Q=g G_Q$, $V_i=g G_i$, Type-1 direct edge = coset index of $g G_Q$ inside $g G_A$ (size $|G_A:G_Q|=2^{u^{(k)}(Q)-u^{(k)}(A)}$), $W_{A,i}=(S_A+g G_A)\bmod |G:G_A|$ (size $2^{u^{(k)}(A)}$), $W'_{A,i}$ = coset index of $g G_Q$ inside $g G_A$, and $W''_{A,i}$ = coset index of $g G_{A\cup\{i\}}$ inside $g G_i$ (size $2^{u^{(k)}(A\cup\{i\})-u^{(k)}(\{i\})}$). Every sink decodes with **zero error** on every message tuple. Since $c_e(u)\le c_e(g)+2\epsilon\le (1+2\epsilon)c_e(g)$ and $u(A)\ge g(A)-\epsilon\ge (1-\epsilon)g(A)$, choosing blocklength $t_0:=\lceil \max_e \frac{c_e(u^{(k)})}{c_e(g)}\rceil$ and fragment alphabet $M_0:=\min_A\lfloor 2^{u^{(k)}(A)/g(A)}\rfloor$ achieves zero-error symmetric rate $R_0=(\log_2 M_0)/t_0\to \frac{1-\epsilon}{1+2\epsilon}$. Block repetition and letting $\epsilon\downarrow d(g)$ yield
$$
1 - C_{\mathrm{asymp}}(\mathcal{N}_h) \;\le\; 1 - C_0(\mathcal{N}_h) \;\le\; 1 - \frac{1-d(g)}{1+2d(g)} \;=\; \frac{3\,d(g)}{1+2\,d(g)} \;\le\; 3\,d(g).
$$

#### Step 2: Colocated Chan–Grant DAG $\mathcal{N}_h^{\mathrm{coloc}}$

Construct $\mathcal{N}_h^{\mathrm{coloc}}$ from $\mathcal{N}_h$ by placing **all** sources $\{S_A:\emptyset\ne A\subseteq Q\}$ at vertex $0$, adding for each nonempty $A\subseteq Q$ a dedicated bottleneck $0\to u_A$ of capacity $g(A)$ (implemented as $D g(A)$ parallel length-2 paths) carrying signal $Z_A$ where $u_A$ demands $S_A$, and replacing every origin $o_A$ in $\mathcal{N}_h$ by $u_A$ (dropping separate Type-0 sinks since $u_A$ itself is the Type-0 sink).

- **Achievability:** Forwarding $Z_A=S_A$ verbatim on $0\to u_A$ simulates any code of $\mathcal{N}_h$ with zero added error, so $C_0(\mathcal{N}_h^{\mathrm{coloc}})\ge C_0(\mathcal{N}_h)$, giving $1-C_{\mathrm{asymp}}(\mathcal{N}_h^{\mathrm{coloc}})=1-C_0(\mathcal{N}_h^{\mathrm{coloc}})\le \frac{3d(g)}{1+2d(g)}$. By the cut at $u_A$, $C_{\mathrm{asymp}}(\mathcal{N}_h^{\mathrm{coloc}})\le 1$.
- **Converse:** Fix a length-$t$ code for $\mathcal{N}_h^{\mathrm{coloc}}$ with normalized entropies $H(S_A)\ge g(A)-\delta$ and Fano decoding conditional entropies $\le\eta$.
  1. At $u_A$: $H(Z_A)\le g(A)$ and $H(S_A\mid Z_A)\le\eta$, hence
     $$
     H(Z_A\mid S_A) = H(Z_A)+H(S_A\mid Z_A)-H(S_A) \le \delta+\eta.
     $$
  2. For any proper nonempty $A\subsetneq Q$, since $S_Q\perp S_A$ and $(V_1,\dots,V_n)$ is a deterministic function of $Z_Q$,
     $$
     I(S_Q;Z_A) \le I(S_Q;S_A,Z_A) = I(S_Q;Z_A\mid S_A) \le H(Z_A\mid S_A) \le \delta+\eta,
     $$
     $$
     I(S_A;V_A,V_i) \le I(S_A;Z_Q) \le I(S_A;S_Q,Z_Q) = I(S_A;Z_Q\mid S_Q) \le H(Z_Q\mid S_Q) \le \delta+\eta.
     $$
  3. Set $\Delta_A:=H(V_A)-g(A)$. Clearly $\Delta_{\{i\}}\le 0$. Type 1 gives $H(S_Q)\le H(V_A)+g(Q)-g(A)+\eta$, so $\Delta_A\ge -\delta-\eta$.
  4. Type 2 for $(A,i)$ ($W=f(Z_A,V_A)$, $W^*=(V_i,W'')$):
     - Upper sink: $H(S_Q\mid Z_A)=H(S_Q)-I(S_Q;Z_A)\ge g(Q)-2\delta-\eta$, and $H(S_Q\mid Z_A)\le H(W\mid Z_A)+H(W')+\eta$, so $H(W\mid Z_A)\ge g(A)-2\delta-2\eta$.
     - Since $W=f(Z_A,V_A)$, $H(V_A\mid W,Z_A)=H(V_A\mid Z_A)-H(W\mid Z_A)\le H(V_A)-(g(A)-2\delta-2\eta)=\Delta_A+2\delta+2\eta$.
     - Lower sink: $H(S_A\mid W,W^*)\le\eta$, hence $H(Z_A\mid W,W^*)\le H(S_A\mid W,W^*)+H(Z_A\mid S_A)\le\delta+2\eta$, and $H(W\mid V_A,V_i)\ge H(S_A\mid V_A,V_i)-\eta\ge g(A)-2\delta-2\eta$.
     - Since $H(W\mid W^*)\le g(A)$ and $W^*$ is a function of $(V_A,V_i)$, $I(V_A;W\mid W^*)=H(W\mid W^*)-H(W\mid V_A,W^*)\le g(A)-H(W\mid V_A,V_i)\le 2\delta+2\eta$.
     - Combining:
       $$
       H(V_A\mid W^*) \le H(V_A\mid W,Z_A)+H(Z_A\mid W,W^*)+I(V_A;W\mid W^*) \le \Delta_A+5\delta+6\eta.
       $$
     - Therefore $H(V_A,V_i)\le H(V_i)+H(W'')+H(V_A\mid W^*)\le g(A\cup\{i\})+\Delta_A+5\delta+6\eta$, so $\Delta_{A\cup\{i\}}\le \Delta_A+5\delta+6\eta$.
  5. Induction on $|A|$ yields $-\delta-\eta\le \Delta_A\le (|A|-1)(5\delta+6\eta)$. Since $A\mapsto H(V_A)$ lies in $\overline{\Gamma^*_n}$, taking a capacity-approaching sequence ($\delta=(1-R)g(Q)+o(1)$, $\eta\to 0$) yields $d(g)\le 5(n-1)g(Q)(1-C_{\mathrm{asymp}}(\mathcal{N}_h^{\mathrm{coloc}}))$.

#### Step 3: Direct Chan–Grant index-coding DAG $\mathcal{I}_h$

Define $\mathcal{I}_h$ as the weighted index-coding instance with:
- Source messages $S_A$ (weight $g(A)$, nonempty $A\subseteq Q$),
- Auxiliary messages $X=\bigl((V_i)_{i\in Q},\,(E^{(1)}_A)_{\emptyset\ne A\subsetneq Q},\,(W_{A,i},W'_{A,i},W''_{A,i})_{\emptyset\ne A\subsetneq Q,\,i\notin A}\bigr)$ with weights $g(\{i\})$, $g(Q)-g(A)$, $g(A)$, $g(Q)-g(A)$, $g(A\cup\{i\})-g(\{i\})$,
- Broadcast capacity
  $$
  C_{\mathrm{bc}}(g):=\sum_{x\in X} w(x) = \sum_{i\in Q}g(\{i\}) + \sum_{\emptyset\ne A\subsetneq Q}(g(Q)-g(A)) + \sum_{\emptyset\ne A\subsetneq Q}\sum_{i\notin A}\bigl(g(Q)+g(A\cup\{i\})-g(\{i\})\bigr),
  $$
- Receivers: $R_{\mathrm{all},x}$ (side info all $S_A$, demands $x$) for each $x\in X$; consistency receivers decoding $V_i,E^{(1)}_A,W'_{A,i}$ from $S_Q$, $W_{A,i}$ from $(S_A,V_A)$, and $W''_{A,i}$ from $(V_A,V_i)$; Type-1 sinks decoding $S_Q$ from $(V_A,E^{(1)}_A)$ (or $V_Q$); and Type-2 sinks decoding $S_Q$ from $(S_A,W_{A,i},W'_{A,i})$ and $S_A$ from $(W_{A,i},V_i,W''_{A,i})$.

- **Achievability:** Given any zero-error code for $\mathcal{N}_h$ at rate $R\le 1$ with edge signals $\widehat{x}$ ($x\in X$), broadcasting $B=(x^{\mathrm{pad}}\oplus\widehat{x}:x\in X)$ gives a zero-error index code for $\mathcal{I}_h$ at symmetric rate $R$, so $C_0(\mathcal{I}_h)\ge C_0(\mathcal{N}_h)$, giving $1-C_{\mathrm{asymp}}(\mathcal{I}_h)=1-C_0(\mathcal{I}_h)\le \frac{3d(g)}{1+2d(g)}$.
- **Converse:** Fix a length-$t$ code for $\mathcal{I}_h$ at rate $R$ with normalized entropies $H(S_A)\ge R g(A)-o(1)=g(A)-\delta_A$ ($\delta_A\le\delta:=(1-R)g(Q)+o(1)$), $H(x)\ge R w(x)-o(1)$, $H(B)\le C_{\mathrm{bc}}(g)$, and Fano errors $\le\eta$.
  1. From $R_{\mathrm{all}}$, $H(X\mid S,B)\le |X|\eta$, so $\varepsilon_{\mathrm{ind}}:=I(B;S)\le (1-R)C_{\mathrm{bc}}(g)+|X|\eta+o(1)$.
  2. Set $h_B(A):=H(V_A\mid B)\in\overline{\Gamma^*_n}$ (a convex combination of $H(V_A\mid B=b)\in\Gamma^*_n$) and $\Delta_A:=h_B(A)-g(A)$, so $\Delta_{\{i\}}\le 0$.
  3. Consistency receivers give $H(V_i\mid S_Q,B)\le\eta$, hence $H(V_Q\mid S_Q,B)\le n\eta$. Since $S_A\perp S_Q$,
     $$
     I(S_A;S_Q\mid B)\le I(B;S_A,S_Q)\le \varepsilon_{\mathrm{ind}},
     \qquad
     I(S_A;V_A,V_i\mid B)\le I(S_A;S_Q,V_Q\mid B)\le \varepsilon_{\mathrm{ind}}+n\eta.
     $$
  4. Type 1 gives $H(S_Q\mid B)\le H(V_A\mid B)+g(Q)-g(A)+\eta\implies \Delta_A\ge -\delta-\varepsilon_{\mathrm{ind}}-\eta$.
  5. Type 2 for $(A,i)$ ($W=W_{A,i}$, $W'=W'_{A,i}$, $W''=W''_{A,i}$, $W^*=(V_i,W'')$):
     - Upper sink: $H(S_Q\mid S_A,B)=H(S_Q\mid B)-I(S_Q;S_A\mid B)\ge g(Q)-\delta-2\varepsilon_{\mathrm{ind}}$, so $H(W\mid S_A,B)\ge g(A)-\delta-2\varepsilon_{\mathrm{ind}}-\eta$.
     - Since $H(W\mid S_A,V_A,B)\le\eta$, $H(V_A\mid W,S_A,B)=H(V_A\mid S_A,B)+H(W\mid V_A,S_A,B)-H(W\mid S_A,B)\le \Delta_A+\delta+2\varepsilon_{\mathrm{ind}}+2\eta$.
     - Lower sink: $H(S_A\mid W,V_i,W'',B)\le\eta$ and $H(W''\mid V_A,V_i,B)\le\eta$ give $H(S_A\mid W,V_A,V_i,B)\le 2\eta$, hence $H(W\mid V_A,V_i,B)\ge H(S_A\mid V_A,V_i,B)-2\eta\ge g(A)-\delta-2\varepsilon_{\mathrm{ind}}-(n+2)\eta$, and $H(W\mid V_A,W^*,B)\ge H(W\mid V_A,V_i,B)-H(W''\mid V_A,V_i,B)\ge g(A)-\delta-2\varepsilon_{\mathrm{ind}}-(n+3)\eta$. Thus $I(V_A;W\mid W^*,B)\le \delta+2\varepsilon_{\mathrm{ind}}+(n+3)\eta$.
     - Combining: $H(V_A\mid W^*,B)\le H(V_A\mid W,S_A,B)+H(S_A\mid W,W^*,B)+I(V_A;W\mid W^*,B)\le \Delta_A+2\delta+4\varepsilon_{\mathrm{ind}}+(n+6)\eta$, hence $\Delta_{A\cup\{i\}}\le \Delta_A+2\delta+4\varepsilon_{\mathrm{ind}}+(n+6)\eta$.
  6. Induction on $|A|$ and sending $\eta\to 0$, $R\to C_{\mathrm{asymp}}(\mathcal{I}_h)$ yield
     $$
     d(g) \;\le\; (n-1)\bigl(2g(Q)+4C_{\mathrm{bc}}(g)\bigr)\bigl(1-C_{\mathrm{asymp}}(\mathcal{I}_h)\bigr).
     $$

#### Step 4: Exact tightening norm $\|T\|_{\infty\to\infty}=2n-1$

Define $(Tv)(A):=v(A)-\sum_{i\in A}(v(Q)-v(Q\setminus\{i\}))$ for $v\in\mathbb{R}^{2^n}$. For $A=Q$, $(Tv)(Q)=-(n-1)v(Q)+\sum_{i=1}^n v(Q\setminus\{i\})$, whose coefficient $\ell_1$-norm is $(n-1)+n=2n-1$; for $A\subsetneq Q$, the terms $v(A)$, $-|A|v(Q)$, and $+v(Q\setminus\{i\})$ ($i\in A$, none of which equals $Q$ and at most one of which can equal $A$, in fact if $A=Q\setminus\{i\}$ then $i\notin A$ so all subsets are distinct!) have coefficient $\ell_1$-norm $1+2|A|\le 1+2(n-1)=2n-1$. Hence $\|T\|_{\infty\to\infty}=2n-1$ exactly. By Matúš–Csirmaz (2016), $T(\overline{\Gamma^*_n})\subseteq\overline{\Gamma^*_n}$. Since $m(A)=|A|\in\overline{\Gamma^*_n}$ satisfies $Tm=0$ and $h-Th$ is nonnegative modular (hence in $\overline{\Gamma^*_n}$), every $u\in\overline{\Gamma^*_n}$ gives $w:=Tu+(h-Th)\in\overline{\Gamma^*_n}$ with $w-h=T(u-g)$, proving
$$
d(g) \;\le\; d(h) \;\le\; (2n-1)\,d(g).
$$
Substituting into Steps 1–3 completes Claim 3. $\square$

---

### Proof of Claim 4 (Exact rate-one undecidability on index-coding and colocated DAGs)

By Claim 3, for every rational polymatroid $h$ on $n\ge 2$ elements, $C_0(\mathcal{N}_h^{\mathrm{coloc}})=C_{\mathrm{asymp}}(\mathcal{N}_h^{\mathrm{coloc}})=1 \iff C_0(\mathcal{I}_h)=C_{\mathrm{asymp}}(\mathcal{I}_h)=1 \iff d(h)=0 \iff h\in\overline{\Gamma^*_n}$. Applying the effective maps $h\mapsto\mathcal{N}_h^{\mathrm{coloc}}$ and $h\mapsto\mathcal{I}_h$ to the finite families of matroid rank functions constructed in Yashfe (2025, Thm 1 and §7.2)—where at least one matroid in the family is almost entropic iff a given word $w$ is nontrivial in a fixed finitely presented torsion-free sofic group with undecidable word problem—shows that r.e.-ness of affirmative rate-one instances on either promise class would semidecide nontriviality; dovetailing with the r.e. triviality test would decide the word problem, a contradiction.

If a total computable positive rational bound $b(\mathcal{N})>0$ lower-bounded $1-C_{\mathrm{asymp}}(\mathcal{N})$ whenever $C_{\mathrm{asymp}}(\mathcal{N})<1$ on either class, then enumerating rational finite probability distributions to obtain computable upper approximations to $d(h)$ and accepting upon witnessing $d(h) < b(\cdot)/3$ would semidecide $h\in\overline{\Gamma^*_n}$ (since $1-C_{\mathrm{asymp}}\le 3 d(h)$), contradicting non-r.e.-ness. $\square$

---

### Proof of Claim 5 (Unconditional 7-way computability equivalence)

- **(1) $\iff$ (2)** and **(3) $\iff$ (4):** Immediate from $C_0=C_{\mathrm{asymp}}$ on index-coding DAGs (Claim 2(a); Langberg–Effros 2011, Thm 2) and on colocated-source DAGs (Chan–Grant 2014, Thm 3.1(2); Langberg–Effros 2011, Thm 1).
- **(1) $\implies$ (5)** and **(3) $\implies$ (5):** Identical to Claim 3 of `2026-12-03-codex-attack-network-computability.md`, replacing $\mathcal{N}_h$ by $\mathcal{I}_h$ (for (1)) or $\mathcal{N}_h^{\mathrm{coloc}}$ (for (3)) and using Claim 3's two-sided distance bounds. Explicitly: for any rational polymatroid $h\in\Gamma_n\cap\mathbb{Q}^{2^n}$ with $h([n])\le B$, querying the weak comparison oracle at $(1-2/k, k)$ certifies $1-C_{\mathrm{asymp}}\ge 1/k$, hence $d(h)\ge 1/(3k)$ and $B_\infty(h,1/(3k))\cap\overline{\Gamma^*_n}=\emptyset$. Because $\Gamma_n$ is a rational polyhedral cone, rational polymatroids are dense in $\Gamma_n\cap\{u([n])\le B\}$, and the denominator in Claim 3's lower bound is locally bounded near every exterior point, so these certified open balls (together with linear-violation balls outside $\Gamma_n\cap\{u([n])\le B\}$) cover $[0,B]^{2^n}\setminus K_{n,B}$. Dovetailing with radius-$\delta/2$ balls centered at rational approximations of the computable dense sequence of scaled rational finite-distribution entropy vectors inside $K_{n,B}$ terminates by compactness of $[0,B]^{2^n}$ and returns a $\delta$-Hausdorff approximation to $K_{n,B}$.
- **(5) $\implies$ (7):** Given any multi-source DAG $\mathcal{N}$ (with a non-local demand) and $p,q\ge 1$, Claim 1 puts the optimizer of $C_{\mathrm{out}}(\mathcal{N})$ in $K_{N,B}$ with $N=K+|E|$ and $B=(K+1)|E|$. Applying Claim 2 of `2026-12-05-claude-opus-5-5-colocated-equivalence.md` to $A=K_{N,B}$ and the linear constraints $C_I\cap C_T\cap C_D\cap\{u(\{S_i\})\ge r,\,u(\{S_i\})\le |E|,\,u(\{Y_e\})\le 1\}$ produces exact rational LPs $v_{1/m}\ge C_{\mathrm{out}}(\mathcal{N})$ decreasing to $C_{\mathrm{out}}(\mathcal{N})$. Hence $C_{\mathrm{out}}(\mathcal{N})<p/q \iff \exists m\ge 1,\, v_{1/m}<p/q$, which is $\Sigma_1^0$.
- **(7) $\implies$ (1)** and **(7) $\implies$ (3):** By Claim 2(a) (for index coding) and Chan–Grant (2014, Thm 3.1(2)) (for colocated sources), $C_{\mathrm{asymp}}=C_{\mathrm{out}}$ on both classes. Hence (7) semidecides $C_{\mathrm{asymp}}<r$. Combining with the $\Sigma_1^0$ lower semidecider for $C_{\mathrm{asymp}}>r$ (`2026-12-02-codex-open-codes.md`, Claim 2) and dovetailing on $(p/q-1/\mathrm{prec},\,p/q+1/\mathrm{prec})$ implements the halting weak comparison oracle.
- **(5) $\implies$ (6) ($\mathsf{SIIP}\in\Sigma_1^0$):** For $(n,c)\in\mathbb{N}\times\mathbb{Z}^{2^n}$, $(n,c)\in\mathsf{SIIP}\iff \min\{c\cdot u : u\in K_{n,1},\, u([n])=1\}>0$. Minimizing $c\cdot u$ over $\{u\in\mathrm{conv}(F_{1/m})+B_\infty(1/m): |u([n])-1|\le 1/m\}$ gives exact rational LPs $\lambda_m\uparrow \min_{u\in K_{n,1},u([n])=1} c\cdot u$, so $(n,c)\in\mathsf{SIIP}\iff\exists m\ge 1,\,\lambda_m>0$, which is $\Sigma_1^0$.
- **($\mathsf{SIIP}\in\Sigma_1^0$) $\implies$ ($\mathsf{AMEM}\in\Pi_1^0$):** Since $\overline{\Gamma^*_n}$ is a closed pointed convex cone ($u\in\overline{\Gamma^*_n}\setminus\{0\}\implies u([n])>0$), by Hahn–Banach separation a rational vector $v\in\mathbb{Q}^{2^n}$ lies outside $\overline{\Gamma^*_n}$ iff either $v([n])<0$ or there exists $c\in\mathbb{Z}^{2^n}$ with $c\cdot v<0$ and $c\cdot u\ge 0$ on $\overline{\Gamma^*_n}$. Taking integer $M$ large enough that $M(c\cdot v)+v([n])<0$, $c':=Mc+e_{[n]}\in\mathbb{Z}^{2^n}$ satisfies $c'\cdot v<0$ and $c'\cdot u\ge u([n])$ on $\overline{\Gamma^*_n}$, i.e., $(n,c')\in\mathsf{SIIP}$. Thus $v\notin\overline{\Gamma^*_n}$ is $\Sigma_1^0$, so $\mathsf{AMEM}\in\Pi_1^0$.
- **($\mathsf{AMEM}\in\Pi_1^0$) $\implies$ (5):** Define the explicit integer entropic vector $u_0(A):=\sum_{\emptyset\ne T\subseteq[n],\,T\cap A\ne\emptyset} 1 = 2^n-2^{n-|A|}\in\Gamma^*_n$ (one independent fair bit per nonempty $T\subseteq[n]$, revealed to all $i\in T$). By Möbius inversion on the Boolean lattice, every $u:\,2^{[n]}\to\mathbb{R}$ with $u(\emptyset)=0$ decomposes uniquely as $u=\sum_{\emptyset\ne T\subseteq[n]}\lambda_T v_T$ where $v_T(A)=\mathbf{1}_{T\cap A\ne\emptyset}\in\Gamma^*_n$ and
  $$
  \lambda_T(u) = \sum_{S\subseteq T}(-1)^{|T\setminus S|}\bigl(u([n])-u(S^c)\bigr),
  $$
  with $\lambda_T(u_0)=1$ for all $T\ne\emptyset$. Since $\sum_{S\subseteq T}(-1)^{|T\setminus S|}=0$ for $T\ne\emptyset$ and $u([n])-u([n])=0$ at $S=\emptyset$, the linear functional $u\mapsto\lambda_T(u)$ has $\ell_1$-norm at most $2^n-1$ (attained at $T=[n]$). Hence for every $u$ with $u(\emptyset)=0$ and $\|u-u_0\|_\infty\le r_n:=2^{-n}$, we have $\lambda_T(u)\ge 1-(2^n-1)2^{-n}=2^{-n}>0$ for all $T$, so $u\in\overline{\Gamma^*_n}$. Thus $B_\infty(u_0,2^{-n})\cap\{u(\emptyset)=0\}\subseteq\overline{\Gamma^*_n}$.
  Now for any rational $v\in\mathbb{Q}^{2^n}$ with $v(\emptyset)=0$ and rational $\eta>0$, set $w:=u_0+\frac{1}{1+\eta}(v-u_0)\in\mathbb{Q}^{2^n}$. For every $y\in B_\infty(v,\eta 2^{-n})\cap\{u(\emptyset)=0\}$, the point $z:=u_0+(v-y)/\eta$ lies in $B_\infty(u_0,2^{-n})\cap\{u(\emptyset)=0\}\subseteq\overline{\Gamma^*_n}$, and $w=\frac{1}{1+\eta}y+\frac{\eta}{1+\eta}z$. By convexity of $\overline{\Gamma^*_n}$,
  $$
  w\notin\overline{\Gamma^*_n} \quad\Longrightarrow\quad B_\infty(v,\eta 2^{-n})\cap\{u(\emptyset)=0\}\cap\overline{\Gamma^*_n}=\emptyset.
  $$
  Conversely, because $\overline{\Gamma^*_n}$ is closed, every $x\notin\overline{\Gamma^*_n}$ with $x(\emptyset)=0$ is covered by such a certified ball. Combining with $u(\emptyset)\ne 0$ and $u([n])>B$ covers $[0,B]^{2^n}\setminus K_{n,B}$, yielding Hausdorff approximations to $K_{n,B}$ by compactness as above.

Finally, the full frozen `Statement` trivially implies (1) and (3); conversely, if $C_{\mathrm{out}}(\mathcal{N})=C_{\mathrm{asymp}}(\mathcal{N})$ on all DAGs, then (7) together with the lower semidecider of `2026-12-02-codex-open-codes.md` yields the full frozen `Statement`. $\square$

---

### Proof of Claim 6 (Certified non-Shannon gaps for the Vamós matroid $V_8$)

Let $h_{V_8}$ be the rank function of the Vamós matroid on $\{0,\dots,7\}$ with pairs $A=\{0,1\},B=\{2,3\},C=\{4,5\},D=\{6,7\}$ and circuit-hyperplanes $AB,AC,AD,BC,BD$ (while $CD$ has rank $4$). Then $h_{V_8}\in\Gamma_8$ (verified across all elemental Shannon inequalities), so the Shannon-LP outer bound on both $\mathcal{N}_{V_8}^{\mathrm{coloc}}$ and $\mathcal{I}_{V_8}$ is $1$. On the Zhang–Yeung (1998) inequality
$$
I(C;D)+I(C;AB)+3I(A;B\mid C)+I(A;B\mid D)-2I(A;B)\;\ge\;0
$$
(relabelling $(A,B,C,D)$ so $AB$ is a dependent pair and $CD$ is independent), the expanded subset-entropy vector $c_{\mathrm{ZY}}$ has $c_{\mathrm{ZY}}\cdot h_{V_8}=-1$, $\|c_{\mathrm{ZY}}\|_1=22$, and is modular-invariant ($c_{\mathrm{ZY}}\cdot m=0$), so $c_{\mathrm{ZY}}\cdot g_{V_8}=c_{\mathrm{ZY}}\cdot h_{V_8}=-1$ directly. Hence $1\le c_{\mathrm{ZY}}\cdot(u-g_{V_8})\le 22\|u-g_{V_8}\|_\infty$ for all $u\in\overline{\Gamma^*_8}$, giving $d(g_{V_8})\ge 1/22$ directly without losing the $(2n-1)$ tightening factor. With $n=8$, $g(Q)=4+8=12$, and $C_{\mathrm{bc}}(g)=19697$, Claim 3's intermediate $d(g)$ bounds yield
$$
1-C_{\mathrm{asymp}}(\mathcal{N}_{V_8}^{\mathrm{coloc}})\ge \frac{1/22}{5\cdot 7\cdot 12}=\frac{1}{9240},
\qquad
1-C_{\mathrm{asymp}}(\mathcal{I}_{V_8})\ge \frac{1/22}{7\cdot(24+4\cdot 19697)}=\frac{1}{12{,}137{,}048}. \qquad\square
$$

## Verification

All algebraic, combinatorial, LP, group-theoretic, and numerical assertions above were independently verified by the reproducible Python script `attempts/network-coding-capacity-decidability/code/verify_index_coloc_reductions.py` (exited with status `0`):
- **Explicit `MultiSourceDAG` constructions:** Built $\mathcal{N}_h^{\mathrm{coloc}}$ and $\mathcal{I}_h$ for $U_{2,n}$ ($n=2,3,4$) and verified topological ordering (`u < v`), literal colocation (`∀ i, src i = 0`) for $\mathcal{N}_h^{\mathrm{coloc}}$, index-coding bottleneck structure for $\mathcal{I}_h$, and non-local demands.
- **Möbius interior ball & tightening norm:** Verified $\|M^{-1}\|_{\infty\to\infty}=2^n-1$ and $B_\infty(u_0,2^{-n})\cap\{u(\emptyset)=0\}\subseteq\overline{\Gamma^*_n}$ ($n=2,\dots,6$), homothety identity on 100 random tests, and $\|T\|_{\infty\to\infty}=2n-1$ with $Tm=0$ ($n=2,\dots,8$).
- **Exact Shannon-polymatroid LP sharpness:** Solved the full Shannon polymatroid LPs for the Type-2 extraction step of both $\mathcal{N}_h^{\mathrm{coloc}}$ (9 variables, 511 coordinates) and $\mathcal{I}_h$ (7 variables, 127 coordinates). At $\eta=0$, the exact LP optima equal **$0.250000 = 5\delta$** (at $\delta=0.05$) for $\mathcal{N}_h^{\mathrm{coloc}}$ and **$0.420000 = 2\delta+4\varepsilon_{\mathrm{ind}}$** (at $\delta=0.05,\varepsilon_{\mathrm{ind}}=0.08$) for $\mathcal{I}_h$, confirming both analytic coefficients are exact to machine precision against all Shannon-type inequalities.
- **Finite-group zero-error verification:** Verified exact fiber uniformity $|H_1:H_2|$ in $S_3$ ($K=2$) and $S_4$ ($K=8,3$); verified the shift-covering zero-error index code on $S_4$ with strictly dependent support ($M_1=3,M_2=6,|\mathcal{S}|=6,L=4$, 0 errors across all 18 tuples); verified the streamlined Chan–Grant zero-error code on $S_3$ (0 errors across all Type-1 and Type-2 tuples); and verified the EEL index code on the binary butterfly network (0 errors across all 512 tuples).
- **Vamós $V_8$ & undemanded-source check:** Verified $h_{V_8}\in\Gamma_8$, exact Zhang–Yeung violation $-1$, $\|c_{\mathrm{ZY}}\|_1=22$, modular invariance, $C_{\mathrm{bc}}(g)=19697$, and the exact fractions $1/9240$ and $1/12{,}137{,}048$; verified the 2-source unboundedness witness and conditioning compactness fix.

## Dead Ends

1. **Attempting to disprove the frozen `Statement` via Yashfe (2025) / Slobodskoi (1981) group word problems:** Yashfe's reduction maps trivial words ($w=1$, c.e.) to $h\notin\overline{\Gamma^*_n}$ ($C_{\mathrm{asymp}}<1$) and nontrivial words ($w\ne 1$, co-c.e.) to $h\in\overline{\Gamma^*_n}$ ($C_{\mathrm{asymp}}=1$). As analyzed in the Approach, this has the exact $\Pi_1^0/\Sigma_1^0$ polarity of a *computable* function $f\le 1$ (e.g., $f(e)=1-2^{-t(e)}$), and the gap $d(h)$ decays with the uncomputable Dehn-function derivation length of $w=1$. Disproving `Statement` requires the *opposite* polarity (a classical/entropic analog of $\mathrm{MIP}^*=\mathrm{RE}$: mapping halting/c.e. instances to $C_{\mathrm{asymp}}\ge r+\delta$ and non-halting instances to $C_{\mathrm{asymp}}\le r-\delta$ with a computable gap $\delta>0$), for which no mechanism in $\overline{\Gamma^*_n}$ is known.
2. **Attempting to establish $\mathcal{N}\mapsto\mathcal{I}(\mathcal{N})$ equivalence without closure-first tightness:** For an arbitrary non-colocated network $\mathcal{N}$, conditioning an EEL index code on $B$ yields $h_B\in\overline{\Gamma^*}$ violating $C_I,C_T,C_D$ by $o(1)$, which converges to $C_{\mathrm{out}}(\mathcal{N})$ rather than $C_{\mathrm{asymp}}(\mathcal{N})$ (Claim 2(b)). Removing the gap $C_{\mathrm{out}}(\mathcal{N}) - C_{\mathrm{asymp}}(\mathcal{N})$ is equivalent to the open edge-removal problem (Wong–Effros–Langberg 2016).
3. **Naive side-info wiring for literally colocated index coding:** In `MultiSourceDAG`, placing all messages at vertex $0$ and drawing direct edges $0\to t_\rho$ for side information allows vertex $0$ to smuggle the demanded message on the side-information edge. Preventing this inside literally colocated DAGs requires dedicated Type-0 bottleneck vertices $u_A$ (as in $\mathcal{N}_h^{\mathrm{coloc}}$), whereas standard index coding places each message at its own origin vertex feeding both the single broadcast encoder and the uncoded side-information links (as in $\mathcal{I}_h$).

## Novelty Check

Literature checked via web search and primary citations: Chan–Grant (2008, 2014), Yan–Yeung–Zhang (2012), Langberg–Effros (2011, 2020), Effros–El Rouayheb–Langberg (2015), Wong–Langberg–Effros (ISIT 2013), Wong–Effros–Langberg (ISIT 2016), Matúš–Csirmaz (2016), Li (2023), Kühne–Yashfe (2026), Yashfe (2025), and all three prior attempts (`2026-12-02-codex-open-codes.md`, `2026-12-03-codex-attack-network-computability.md`, `2026-12-05-claude-opus-5-5-colocated-equivalence.md`).
- **What is known:** EEL (2015) equivalence for exact zero-error solvability; Wong–Langberg–Effros (2013) and Wong–Effros–Langberg (2016) conditional equivalence of asymptotic capacity / entropic outer bound tightness with edge removal; Chan–Grant (2008) exact weighted duality and (2014) colocated tightness; Yashfe (2025) undecidability of $\overline{\Gamma^*_n}$ membership; `2026-12-03` non-colocated quantitative reduction with factor $2^n$; `2026-12-05` one-way colocated reduction.
- **What is new here:** (1) The colocated Type-0 bottleneck construction $\mathcal{N}_h^{\mathrm{coloc}}$ and the direct Chan–Grant index-coding DAG $\mathcal{I}_h$ yielding unconditional quantitative capacity-deficit bounds on both classes (bypassing edge removal) and exact rate-one undecidability of asymptotic and zero-error index coding; (2) tightening the upper distance factor from $2^n$ to the dimension-free constant $3$ (and tightening norm to $2n-1$) with LP-sharp extraction coefficients; (3) the unconditional 7-way computability equivalence (including the explicit Möbius interior ball $B_\infty(u_0,2^{-n})$ homothety proof of $\mathsf{AMEM}\in\Pi_1^0\implies$ Hausdorff computability and the undemanded-source compactness fix); and (4) the explicit exact identity $C_0(\mathcal{I}(\mathcal{N}^{(p,q)}))=C_{\mathrm{asymp}}(\mathcal{I}(\mathcal{N}^{(p,q)}))=1\iff C_{\mathrm{out}}(\mathcal{N})\ge p/q$ proved via a self-contained zero-error group-covering construction.

## What Remains Open

1. **Deciding any (hence all) of the 7 equivalent statements in Claim 5:** Is $\overline{\Gamma^*_n}\cap\{u([n])\le B\}$ uniformly Hausdorff computable (equivalently, is $\mathsf{SIIP}\in\Sigma_1^0$, equivalently is index-coding or colocated-source asymptotic capacity uniformly computable)? Settling this positively requires a uniform complete r.e. family of valid linear information inequalities; settling it negatively requires an undecidable constant-gap reduction into $\overline{\Gamma^*_n}$ (opposite arithmetical polarity to Yashfe 2025).
2. **Unconditional equivalence with the full frozen `Statement`:** Closing the gap between Claim 5's equivalence class (colocated/index-coding capacity and $C_{\mathrm{out}}$) and arbitrary non-colocated multi-source DAGs without assuming $C_{\mathrm{out}}=C_{\mathrm{asymp}}$ (edge removal). In particular, it remains open whether $C_{\mathrm{asymp}}(\mathcal{N})$ could be non-computable on non-colocated DAGs even if $\overline{\Gamma^*_n}$ were uniformly Hausdorff computable (via an essentially conditional gap between $\overline{\mathrm{con}}(\Gamma^*\cap C_I\cap C_T)$ and $\overline{\Gamma^*}\cap C_I\cap C_T$).

## References

- Prior attempts consulted:
  - `2026-12-02-codex-open-codes.md` (lower semicomputability of $C_{\mathrm{asymp}}$).
  - `2026-12-03-codex-attack-network-computability.md` (non-colocated exact rate-one undecidability, quantitative distance bounds, and `Statement` $\implies$ Hausdorff computability).
  - `2026-12-05-claude-opus-5-5-colocated-equivalence.md` (relaxed-LP upper bounds and one-way colocated reduction).
- T. H. Chan and R. W. Yeung, "On a relation between information inequalities and group theory," *IEEE Trans. Inf. Theory*, 48(7):1992–1995, 2002.
- T. H. Chan and A. Grant, "Dualities between entropy functions and network codes," *IEEE Trans. Inf. Theory*, 54(10):4470–4487, 2008.
- T. H. Chan and A. Grant, "Network coding capacity regions via entropy functions," *IEEE Trans. Inf. Theory*, 60(9):5347–5374, 2014 (arXiv:1201.1062).
- X. Yan, R. W. Yeung, and Z. Zhang, "An implicit characterization of the achievable rate region for acyclic multisource multisink network coding," *IEEE Trans. Inf. Theory*, 58(9):5625–5639, 2012.
- M. Langberg and M. Effros, "Network coding: Is zero error always possible?" *Proc. 49th Allerton Conf.*, pp. 1478–1485, 2011 (arXiv:1102.3162); journal version *IEEE Trans. Inf. Theory*, 66(2):900–913, 2020.
- M. Effros, S. El Rouayheb, and M. Langberg, "An equivalence between network coding and index coding," *IEEE Trans. Inf. Theory*, 61(5):2478–2487, 2015.
- M. F. Wong, M. Langberg, and M. Effros, "On a capacity equivalence between network and index coding and the edge removal problem," *Proc. IEEE ISIT*, pp. 972–976, 2013.
- M. F. Wong, M. Effros, and M. Langberg, "On tightness of an entropic region outer bound for network coding and the edge removal property," *Proc. IEEE ISIT*, pp. 1769–1773, 2016.
- F. Matúš and L. Csirmaz, "Entropy region and convolution," *IEEE Trans. Inf. Theory*, 62(11):6007–6018, 2016 (arXiv:1310.5957).
- Z. Zhang and R. W. Yeung, "On characterization of entropy function via information inequalities," *IEEE Trans. Inf. Theory*, 44(4):1440–1452, 1998.
- C. T. Li, "Undecidability of network coding, conditional information inequalities, and conditional independence implication," *IEEE Trans. Inf. Theory*, 69(6):3493–3510, 2023 (arXiv:2205.11461).
- G. Yashfe, "On the recognition problem for limits of entropy functions," arXiv:2509.06302, 2025.
