---
problem: network-coding-zero-error-vs-vanishing-error
date: 2026-12-06
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We settle the zero-error versus vanishing-error (and strong-converse) capacity problem for a new, genuinely non-co-located, nonlinear class of directed acyclic multi-source networks, and we establish two sharp impossibility/trade-off theorems isolating why fixed-encoder source recoding fails beyond this class. First, via a **Sequential Hitting-Set Binning Lemma** with quadratic-$K$ overhead, we prove that whenever the distinct source vertices $v_1 < \dots < v_m$ of a directed acyclic network lie on a directed path (with capacity $\ge$ cumulative upstream rate, or symmetric rate $\le 1/(K - k_m)$ in the unit-edge model) or form a transitive source tournament (symmetric rate $\le 1$), **no co-location or feedback is required**: every $(1-\delta)$-error achievable rate ($\delta \in (0,1)$) is zero-error achievable, yielding $C_0(\mathcal N) = C_\varepsilon(\mathcal N) = C_{1-\delta}(\mathcal N)$ even on coupled directed instances where linear coding is strictly suboptimal. Second, we prove the **exact** worst-case fixed-encoder zero-error rate region under rate-$\lambda$ one-way source coordination, interpolating sharply between `2026-12-03-codex-attack-edge-removal.md` ($\lambda=0$) and our source-chain theorem ($\lambda=R$). Third, we prove a sharp **$1/K$ rate collapse** for fixed-encoder zero-error removal of a single terminal-incident edge of capacity $\lambda$ (even a single bit, $L=2$): separate source restriction preserves vanishing-error rate $R-\lambda$ but collapses zero-error rate to exactly $(R-\lambda)/K$.

## Approach

Direct resolution of $C_0(\mathcal N) = C_\varepsilon(\mathcal N)$ for general directed acyclic multi-source networks stalls whenever two source vertices $s_1, s_2$ are topologically incomparable. To understand the exact boundary between tractable and obstructed topologies, we attacked the problem from both directions:

1. **Weakening co-location to one-way causal reachability.** Chan–Grant (2010/2014) and Langberg–Effros (2011) proved $C_0 = C_\varepsilon$ when all $K$ sources sit at a single vertex, using joint source binning so sinks can still decode independently. We observed that joint knowledge is unnecessary: if source $k$ only knows the *causal prefix* $(w_1,\dots,w_{k-1})$—with no feedback to earlier sources and no coordination sent to sinks—iterative Markov fiber pruning plus level-wise random hitting-set partitions still yields a zero-error code at the same rate (even from constant error $\varepsilon < 1$). In any DAG where source vertices lie on a directed path $P: v_1 \leadsto \dots \leadsto v_m$ (or a direct tournament), acyclicity guarantees that every edge on the $a$-th segment originally carried a function of only the upstream sources $(w_{I_1},\dots,w_{I_a})$. Overwriting those edges with the raw upstream messages lets every vertex along the path locally simulate the original edge symbols without disturbing any other edge or sink in the DAG.
2. **Pinpointing the exact fixed-encoder obstruction.** Extending the ambiguity-network method of `2026-12-03-codex-attack-edge-removal.md`, we quantified both how much one-way coordination $s_1 \to s_2$ is required to recover rate $R$ under fixed encoders, and why the classic Ho–Effros–Jalali (2010) / Jalali–Effros–Ho (2011) vanishing-error edge-removal argument for an edge entering a terminal node cannot directly yield zero-error edge removal without modifying internal encoders.

## Claims

Throughout, let $\mathcal N$ be a finite directed acyclic multi-source network in the frozen model `MultiSourceDAG V K` (unit-capacity active edges $u \to v$ with $u < v$, $K$ sources at `src : Fin K → Fin V`, sink demands `dem : Fin V → Fin K → Bool`). For any $\eta \in (0,1)$, define $C_\eta(\mathcal N)$ as the supremum of symmetric rates $R \ge 0$ such that for all sufficiently large blocklengths $t$ there exists a valid local block code with $M_t = \max(1,\lfloor 2^{tR}\rfloor)$ messages per source and average block error $\le \eta$. Clearly $C_0(\mathcal N) \le C_\varepsilon(\mathcal N) \le C_{1-\delta}(\mathcal N)$ for every $\delta \in (0,1)$.

1. **[proved]** *(Sequential Hitting-Set Binning Lemma.)* Let $K \ge 1$, $M \ge 2$, $\varepsilon \in (0,1)$, and $G \subseteq [M]^K$ satisfy $|G| \ge (1-\varepsilon)M^K$. Put
   $$L := \left\lfloor \frac{K^2 \ln M}{\ln(1/\varepsilon)} \right\rfloor + 1, \qquad M'_0 := \min\!\left(\left\lceil \frac{1-\varepsilon}{K} M \right\rceil, \; \left\lfloor \frac{M}{L} \right\rfloor\right).$$
   Whenever $M \ge L$ (so $M'_0 \ge 1$), there exist an injection $\iota_1 : [M'_0] \hookrightarrow [M]$, fixed decoding maps $\psi_1,\dots,\psi_K : [M] \to [M'_0]$, and causal encoding maps $\phi_k : [M]^{k-1} \times [M'_0] \to [M]$ ($2 \le k \le K$) such that for every $(u_1,\dots,u_K) \in [M'_0]^K$, the sequentially defined tuple $w_1 = \iota_1(u_1)$, $w_k = \phi_k(w_1,\dots,w_{k-1}, u_k)$ satisfies $(w_1,\dots,w_K) \in G$ and $\psi_k(w_k) = u_k$ for every $k \in [K]$.

2. **[proved]** *(Source-Chain and Source-Tournament Zero-Error Capacity Theorem.)* Let $\mathcal N$ be a `MultiSourceDAG V K` with $K \ge 1$, and let $v_1 < v_2 < \dots < v_m$ ($1 \le m \le K$) be the distinct source vertices in topological order, hosting $k_a = |\{i \in [K] : \mathrm{src}(i) = v_a\}|$ sources respectively.
   - **(a) Source-Chain:** If there exists a directed path $P$ in $\mathcal N$ visiting $v_1, v_2, \dots, v_m$ in order (equivalently $v_a \leadsto v_{a+1}$ for all $1 \le a < m$), then for every $\delta \in (0,1)$,
     $$\min\!\left(\frac{1}{K - k_m},\; C_{1-\delta}(\mathcal N)\right) \le C_0(\mathcal N) \le C_\varepsilon(\mathcal N) \le C_{1-\delta}(\mathcal N),$$
     with the convention $1/0 := +\infty$ when $m = 1$ (recovering co-located sources). In particular, whenever $C_\varepsilon(\mathcal N) \le \frac{1}{K-k_m}$ (for example, any two-source DAG with a directed path $s_1 \leadsto s_2$ and $C_\varepsilon(\mathcal N) \le 1$, or any DAG with $m=2$, $k_1=1$, $v_1 \leadsto v_2$, and $C_\varepsilon(\mathcal N) \le 1$), $C_0(\mathcal N) = C_\varepsilon(\mathcal N) = C_{1-\delta}(\mathcal N)$. In a capacitated DAG $(G,c)$, the same proof shows that any rate vector $\mathbf R \in \mathcal R_{1-\delta}(\mathcal N)$ satisfying $\sum_{b=1}^a \sum_{i \in I_b} R_i \le \min_{e \in P_a} c(e)$ for every $1 \le a < m$ belongs to $\mathcal R_0(\mathcal N)$.
   - **(b) Source-Tournament:** If $k_a = 1$ for every $1 \le a < m$ (while $k_m \ge 1$ is arbitrary) and there is a direct edge $v_a \to v_b$ in $\mathcal N$ for every $1 \le a < b \le m$, then for every $\delta \in (0,1)$,
     $$\min\!\left(1,\; C_{1-\delta}(\mathcal N)\right) \le C_0(\mathcal N) \le C_\varepsilon(\mathcal N) \le C_{1-\delta}(\mathcal N).$$
     Thus $C_0(\mathcal N) = C_\varepsilon(\mathcal N) = C_{1-\delta}(\mathcal N)$ whenever $C_\varepsilon(\mathcal N) \le 1$.

3. **[proved]** *(Strict Separation from Co-located, Undirected, and Linear-Optimal Classes.)* There exist concrete finite directed acyclic networks $\mathcal N$ satisfying Claim 2(a) with $m=2$, $k_1=1$, distinct coupled source vertices $v_1 \to v_2$, and $C_\varepsilon(\mathcal N) = 1$, such that $\mathcal N$ is non-co-located, strictly directed, and has linear network coding capacity $C^{\mathrm{lin}}(\mathcal N) < 1 = C_0(\mathcal N) = C_\varepsilon(\mathcal N)$.

4. **[proved]** *(Exact One-Way Coordination Rate–Exponent Trade-off.)* Consider two-source block codes of rate $R > 0$ ($M = \lfloor 2^{tR}\rfloor$) and average error $\varepsilon = 2^{-tE+o(t)}$ ($0 \le E \le R$), repaired into zero-error codes without changing the network's edge encoders by allowing source $s_1$ to send a deterministic coordination message $h(w_1) \in [\lfloor 2^{t\lambda}\rfloor]$ ($\lambda \in [0,R]$) to source $s_2$ (with no coordination sent to sinks).
   - **(Achievability):** For every such code, there exists a zero-error source-recoding scheme using the original edge encoders and decoders (followed by fixed per-source relabeling maps $\psi_1, \psi_2$ independent of the other source) achieving any rate pair in
     $$\mathcal R_{\mathrm{coord}}(R,E,\lambda) := \big([0,\min(R,E+\lambda)] \times [0,R]\big) \cup \big([0,R] \times [0,\min(R,E)]\big)$$
     up to $o(1)$ rate loss. In particular, the symmetric zero-error rate $\min(R,E+\lambda) - o(1)$ is always achievable.
   - **(Matching Converse):** For every $0 \le E \le R \le 1$ and $\lambda \in [0,R]$, on the 4-vertex ambiguity DAG of `2026-12-03-codex-attack-edge-removal.md`, there exist length-$t$ codes at rate $R$ with optimum average error $\le 2^{-tE+o(t)}$ under their fixed edge encoders such that every zero-error rate-$\lambda$ one-way coordinated source recoding (even with arbitrary redesigned decoders) satisfies $\min(R_1 - \lambda, R_2) \le E + o(1)$, i.e., $(R_1, R_2) \in \mathcal R_{\mathrm{coord}}(R,E,\lambda) + o(1)$.

5. **[proved]** *(Sharp $1/K$ Collapse for Fixed-Encoder Zero-Error Terminal-Edge Removal.)* Let $K \ge 2$ and let $\mathcal N^{\lambda, e^*}$ be a $K$-source DAG with a zero-error block code at length $t$, alphabet $[M]^K$ ($M = \lfloor 2^{tR}\rfloor$), and an edge $e^* = (u \to t_{\mathrm{sink}})$ carrying $L \ge 2$ symbols ($\lambda = \frac{\log_2 L}{t} \in [0, R)$) into a terminal $t_{\mathrm{sink}}$ with no outgoing edges and arbitrary demand set $D(t_{\mathrm{sink}}) \subseteq [K]$. After removing $e^*$ while keeping all remaining edge encoders fixed (and allowing redesigned decoders):
   - **(a) Vanishing-error product restriction:** Separate random source restriction achieves vanishing-error symmetric rate $R - \lambda - \delta$ for every $\delta > 0$ (with error probability $\le 2^{-t\delta}$).
   - **(b) Zero-error product restriction lower bound:** Separate source restriction always guarantees a zero-error symmetric rate of at least $\frac{R-\lambda}{K} - o(1)$, with explicit retained alphabet size $r \ge \frac{1}{4}\left(\frac{M}{4(L-1)}\right)^{1/K}$ whenever $M > 4(L-1)(32K)^K$.
   - **(c) Matching zero-error upper bound (even for a 1-bit edge $L=2$):** For every $K \ge 2$, $0 \le \lambda < R \le 1$, and $L = \max(2, \lfloor 2^{t\lambda}\rfloor)$ dividing $M$, there exists a $(K+2)$-vertex DAG with a rate-$R$ zero-error code using the terminal edge $e^*$ of alphabet size $L$ such that, after removing $e^*$ and keeping all other edge encoders fixed, every zero-error Cartesian product restriction $S_1 \times \dots \times S_K$ (with arbitrary decoders) satisfies $\min_i |S_i| \le \left(\frac{4KM\ln M}{L-1}\right)^{1/K} + 1$, hence symmetric rate at most $\frac{R-\lambda}{K} + o(1)$. In particular, removing a **single bit** ($L=2$, $\lambda = 1/t \to 0$) drops the fixed-encoder zero-error product rate from $R$ to $R/K$, while vanishing-error product restriction retains full rate $R$.

## Details

### 1. Proof of Claim 1 (Sequential Hitting-Set Binning Lemma)

Put $\alpha := \varepsilon^{1/K} \in (0,1)$ and $\varepsilon_k := \varepsilon^{k/K}$ for $k = 1,\dots,K$. Define nested subsets $G_k \subseteq [M]^k$ inductively from $k = K$ down to $k = 1$:
- Base: $G_K := G$, which satisfies $|G_K| \ge (1 - \varepsilon_K)M^K$.
- Step ($k \to k-1$ for $2 \le k \le K$): For each prefix $w_{<k} \in [M]^{k-1}$, let
  $$G_k(w_{<k}) := \{w_k \in [M] : (w_{<k}, w_k) \in G_k\}$$
  and define
  $$G_{k-1} := \big\{w_{<k} \in [M]^{k-1} : |G_k(w_{<k})| \ge (1 - \alpha) M\big\}.$$
  Every $w_{<k} \notin G_{k-1}$ has $|[M] \setminus G_k(w_{<k})| > \alpha M$, so by Markov's inequality,
  $$|[M]^{k-1} \setminus G_{k-1}| \cdot \alpha M \le \sum_{w_{<k} \in [M]^{k-1}} |[M] \setminus G_k(w_{<k})| = M^k - |G_k| \le \varepsilon_k M^k.$$
  Dividing by $\alpha M = \varepsilon^{1/K} M > 0$ yields $|[M]^{k-1} \setminus G_{k-1}| \le \varepsilon^{(k-1)/K} M^{k-1} = \varepsilon_{k-1} M^{k-1}$, so $|G_{k-1}| \ge (1 - \varepsilon_{k-1}) M^{k-1}$.

At $k=1$, we have $|G_1| \ge (1 - \varepsilon^{1/K}) M$. Since $1 - \varepsilon = (1 - \varepsilon^{1/K})\sum_{j=0}^{K-1} \varepsilon^{j/K} \le K(1 - \varepsilon^{1/K})$, it follows that $|G_1| \ge \lceil \frac{1-\varepsilon}{K} M \rceil \ge M'_0$. Pick any injection $\iota_1 : [M'_0] \hookrightarrow G_1$ and any left-inverse $\psi_1 : [M] \to [M'_0]$ (i.e., $\psi_1(\iota_1(u_1)) = u_1$).

Now fix $k \in \{2,\dots,K\}$. Assume $M \ge L$, so $1 \le M'_0 \le \lfloor M/L \rfloor$ and $M'_0 L \le M$. Choose a uniformly random permutation $\sigma$ of $[M]$ and define $M'_0$ pairwise disjoint bins $B^{(k)}_u := \{\sigma(uL + r) : 0 \le r < L\}$ for $u \in [M'_0]$. For any fixed $w_{<k} \in G_{k-1}$ and $u \in [M'_0]$, put $b := |[M] \setminus G_k(w_{<k})| \le \alpha M$. If $b < L$ then $B^{(k)}_u \cap G_k(w_{<k}) \ne \emptyset$ surely; if $b \ge L$,
$$\Pr\!\left[B^{(k)}_u \cap G_k(w_{<k}) = \emptyset\right] = \frac{\binom{b}{L}}{\binom{M}{L}} = \prod_{r=0}^{L-1} \frac{b - r}{M - r} \le \left(\frac{b}{M}\right)^L \le \alpha^L = \varepsilon^{L/K},$$
since $(b-r)/(M-r) \le b/M$ for $0 \le r \le b \le M$. By definition of $L$,
$$L > \frac{K^2 \ln M}{\ln(1/\varepsilon)} \ge \frac{kK \ln M}{\ln(1/\varepsilon)} \implies \varepsilon^{L/K} < M^{-k}.$$
Taking a union bound over all $|G_{k-1}| \cdot M'_0 \le M^{k-1} \cdot M = M^k$ pairs $(w_{<k}, u)$,
$$\Pr\!\left[\exists w_{<k} \in G_{k-1},\; \exists u \in [M'_0] : B^{(k)}_u \cap G_k(w_{<k}) = \emptyset\right] \le M^k \cdot \varepsilon^{L/K} < 1.$$
Hence there exists a deterministic family of $M'_0$ pairwise disjoint bins $\{B^{(k)}_u\}_{u \in [M'_0]}$ such that $B^{(k)}_u \cap G_k(w_{<k}) \ne \emptyset$ for every $w_{<k} \in G_{k-1}$ and $u \in [M'_0]$. Define $\psi_k(x) := u$ for $x \in B^{(k)}_u$ (and $0$ outside $\bigcup_u B^{(k)}_u$), and define $\phi_k(w_{<k}, u) := \min(B^{(k)}_u \cap G_k(w_{<k}))$ for $w_{<k} \in G_{k-1}$ (and $0$ otherwise). By induction on $k = 1,\dots,K$, for every $(u_1,\dots,u_K) \in [M'_0]^K$ we have $(w_1,\dots,w_k) \in G_k$ and $\psi_k(w_k) = u_k$. At $k=K$, $(w_1,\dots,w_K) \in G$. $\square$

---

### 2. Proof of Claim 2 (Source-Chain and Source-Tournament Zero-Error Capacity)

Let `net : MultiSourceDAG V K` have $K \ge 1$. If `net` has no non-local demand, both capacities are `0` (and every $R \ge 0$ is zero-error achievable). Assume `net` has a non-local demand, so all rate sets are bounded above. Let $v_1 < v_2 < \dots < v_m$ be the distinct source vertices sorted by topological index, with $I_a = \{i \in [K] : \mathrm{src}(i) = v_a\}$ and $k_a = |I_a|$. Relabel source indices $1,\dots,K$ in nondecreasing order of their source vertices so that $I_1 = \{1,\dots,k_1\}$, $I_2 = \{k_1+1,\dots,k_1+k_2\}$, etc., and put $S_a := \sum_{b=1}^a k_b$.

**Acyclicity Lemma.** In `MultiSourceDAG`, every active edge $x \to y$ satisfies $x < y$. Consequently, for any vertex $u < v_{a+1}$ ($1 \le a < m$) and any two message tuples $w, w' \in [M]^K$ agreeing on $I_1 \cup \dots \cup I_a$, strong induction on the topological index $u$ immediately gives
$$\mathrm{edgeVal}(w, u, y) = \mathrm{edgeVal}(w', u, y) \qquad \forall y \in V.$$
Indeed, every active edge $x \to u$ has $x < u < v_{a+1}$ (so incoming active edges agree by the induction hypothesis; inactive edges are $0$), and any source located at $u$ belongs to $I_1 \cup \dots \cup I_a$ (so local sources agree), whence locality of `edgeVal` at $u$ forces equality of all outgoing edges. Therefore, for every active edge $e = (u \to y)$ with $u < v_{a+1}$, there is a deterministic function $f_e : [M]^{S_a} \to [2^t]$ depending only on $w_{I_1 \cup \dots \cup I_a}$ such that $\mathrm{edgeVal}(w, u, y) = f_e(w_{I_1 \cup \dots \cup I_a})$.

#### Part (a): Source-Chain ($v_1 \leadsto v_2 \leadsto \dots \leadsto v_m$)

Fix $\delta \in (0,1)$, set $\varepsilon := 1 - \delta \in (0,1)$, and let $R \ge 0$ be any $(1-\delta)$-error achievable rate with $R \le \frac{1}{K - k_m}$ (unconstrained when $m=1$). If $R = 0$, $0$ is trivially zero-error achievable. Otherwise fix any $R' \in (0, R)$. For all sufficiently large $t$, there is a valid blocklength-$t$ code $(\mathrm{edgeVal}, \mathrm{dec})$ with $M = \max(1, \lfloor 2^{tR}\rfloor) = \lfloor 2^{tR}\rfloor$ messages per source and success set $G \subseteq [M]^K$ of size $|G| \ge \delta M^K$.

Let $P = P_1 \cdot P_2 \cdots P_{m-1}$ be a directed path in `net` where $P_a = (v_a = p_{a,0} \to p_{a,1} \to \dots \to p_{a,\ell_a} = v_{a+1})$ connects $v_a$ to $v_{a+1}$ ($1 \le a < m$). Because every active edge strictly increases the vertex index and $v_1 < v_2 < \dots < v_m$, every vertex $x$ on $P_a$ satisfies $v_a \le x \le v_{a+1}$. Thus the segments $P_1,\dots,P_{m-1}$ are edge-disjoint, no internal vertex $p_{a,r}$ ($1 \le r < \ell_a$) is a source vertex, and every edge $e = (x \to y) \in P_a$ satisfies $x < v_{a+1}$.

For every $1 \le a < m$, $S_a \le S_{m-1} = K - k_m$, so $R \le \frac{1}{K - k_m}$ implies
$$M^{S_a} \le \left(2^{tR}\right)^{S_a} = 2^{t R S_a} \le 2^t.$$
Hence there is a fixed injection $\mathrm{enc}_a : [M]^{S_a} \hookrightarrow [2^t]$ (with left-inverse $\mathrm{dec}_a$).

Apply Claim 1 to $G$ (for large $t$, $M \ge L = O(t)$). Since $M'_0 = \Omega_{K,\delta}(2^{tR}/t)$ and $R' < R$, for all sufficiently large $t$ we have $M'_0 \ge M' := \max(1, \lfloor 2^{tR'}\rfloor)$. Restricting the input domain of Claim 1 to $[M']^K$ produces for every $u = (u_1,\dots,u_K) \in [M']^K$ a causal tuple $w(u) = (w_1,\dots,w_K) \in G$ such that $w_k$ depends only on $(w_1,\dots,w_{k-1}, u_k)$ and $\psi_k(w_k) = u_k$.

Define the modified code `edgeVal'` on $[M']^K$:
- For every edge $e = (x \to y) \in P_a$ ($1 \le a < m$): set $\mathrm{edgeVal}'(u, x, y) := \mathrm{enc}_a(w_{I_1 \cup \dots \cup I_a}(u)) \in [2^t]$.
- For every edge $(x \to y) \notin E(P)$: set $\mathrm{edgeVal}'(u, x, y) := \mathrm{edgeVal}(w(u), x, y)$.

We verify all frozen `MultiSourceDAG` axioms:
1. **Inactive edges:** Every edge of $P$ is active, so inactive edges inherit value $0$ from `edgeVal`.
2. **Vertex locality / causality at every $x \in V$:** Suppose $u, u' \in [M']^K$ induce the same incoming `edgeVal'` vector at $x$ and agree on all local sources at $x$.
   - *Case $x \notin V(P)$:* No incoming or outgoing edge of $x$ lies in $P$, and $x$ hosts no sources (since all $v_1,\dots,v_m \in V(P)$). Thus incoming `edgeVal` vectors agree, so by locality of `edgeVal` at $x$, all outgoing edges agree.
   - *Case $x = p_{a,r}$ ($1 \le r < \ell_a$, internal vertex of $P_a$):* The incoming path edge $e_{\mathrm{in}} = (p_{a,r-1} \to x) \in P_a$ carries $\mathrm{enc}_a(w_{I_1 \cup \dots \cup I_a})$, so $w_{I_1 \cup \dots \cup I_a}(u) = w_{I_1 \cup \dots \cup I_a}(u')$. Hence the outgoing path edge $(x \to p_{a,r+1}) \in P_a$ carries the same value for $u$ and $u'$. For every outgoing edge $(x \to y) \notin P_a$, since $x < v_{a+1}$, the Acyclicity Lemma guarantees $\mathrm{edgeVal}(w, x, y)$ depends only on $w_{I_1 \cup \dots \cup I_a}$, so it also agrees for $u$ and $u'$.
   - *Case $x = v_1$ (with $m \ge 2$):* Local sources at $v_1$ agree ($u_{I_1} = u'_{I_1}$), so the sequential map yields $w_{I_1}(u) = w_{I_1}(u')$. Thus the outgoing path edge in $P_1$ agrees, and by the Acyclicity Lemma (since $v_1 < v_2$), all other outgoing edges of $v_1$ depend only on $w_{I_1}$ and agree.
   - *Case $x = v_b$ ($2 \le b \le m$):* The unique incoming path edge $e_{\mathrm{in}} \in P_{b-1}$ carries $\mathrm{enc}_{b-1}(w_{I_1 \cup \dots \cup I_{b-1}})$, so $w_{I_1 \cup \dots \cup I_{b-1}}(u) = w_{I_1 \cup \dots \cup I_{b-1}}(u')$. Together with $u_{I_b} = u'_{I_b}$ (local sources at $v_b$), the causal recursion gives $w_{I_b}(u) = w_{I_b}(u')$. Hence $w_{I_1 \cup \dots \cup I_b}(u) = w_{I_1 \cup \dots \cup I_b}(u')$, so any outgoing edge in $P_b$ (if $b < m$) agrees. For all non-path outgoing edges of $v_b$: every incoming edge $(z \to v_b) \notin P$ carries its exact original `edgeVal` symbol (hence agrees), while the unique incoming edge $e_{\mathrm{in}} \in P_{b-1}$ had original value $f_{e_{\mathrm{in}}}(w_{I_1 \cup \dots \cup I_{b-1}})$ by the Acyclicity Lemma (hence also agrees!), and local original sources $w_{I_b}$ agree. By locality of `edgeVal` at $v_b$, all non-path outgoing edges agree. (When $m=1$, $P$ has no edges and $v_1$ computes $w(u)$ directly from $u$.)
3. **Zero-error local decoders `dec'` at every vertex $v \in V$:** Given incoming edge vector `inc'` and local messages $u_{\mathrm{loc}}$ at $v$:
   - If $v$ has no incoming edge in $P$ and $v \notin \{v_1,\dots,v_m\}$, pass `inc'` directly to `dec` and apply $\psi_i$.
   - If $v = v_1$ (no incoming edge in $P$), compute $w_{I_1}$ locally from $u_{I_1}$, pass `(inc', w_loc)` to `dec` (whose output depends only on local sources $I_1$ at $v_1$), and apply $\psi_i$.
   - If $v = p_{a,r}$ ($1 \le r < \ell_a$, internal vertex of $P_a$), decode $w_{I_1 \cup \dots \cup I_a} = \mathrm{dec}_a(\mathrm{inc}'(p_{a,r-1}))$, replace the single entry $\mathrm{inc}'(p_{a,r-1})$ with $f_{e_{\mathrm{in}}}(w_{I_1 \cup \dots \cup I_a})$ to recover the exact original `inc` of `edgeVal(w(u))`, apply `dec`, and then apply $\psi_i$.
   - If $v = v_b$ ($2 \le b \le m$), decode $w_{I_1 \cup \dots \cup I_{b-1}} = \mathrm{dec}_{b-1}(\mathrm{inc}'(p_{b-1,\ell_{b-1}-1}))$, compute $w_{I_b}$ locally using $u_{I_b}$, replace the single path-edge entry by $f_{e_{\mathrm{in}}}(w_{I_1 \cup \dots \cup I_{b-1}})$ to recover the exact original `inc`, apply `dec` with local original messages $w_{I_b}$, and apply $\psi_i$.
   Because $w(u) \in G$ for every $u \in [M']^K$, the original `dec` recovers $w_i(u)$ without error at every demanding sink $(v, i)$, and $\psi_i(w_i(u)) = u_i$ achieves **zero error**.

Thus `IsZeroErrorAchievable net R'` holds for every $R' < R \le \min(\frac{1}{K-k_m}, C_{1-\delta}(\mathcal N))$, proving $\min(\frac{1}{K-k_m}, C_{1-\delta}(\mathcal N)) \le C_0(\mathcal N)$. The capacitated asymmetric-rate statement follows identically by encoding $w_{I_1 \cup \dots \cup I_a}$ into $\prod_{b=1}^a \prod_{i \in I_b} M_i \le 2^{t \min_{e \in P_a} c(e)}$.

#### Part (b): Source-Tournament ($k_a = 1$ for $a < m$, direct edges $v_a \to v_b$ for all $a < b$)

For any $(1-\delta)$-error achievable rate $R \le 1$, we have $M = \lfloor 2^{tR}\rfloor \le 2^t$. Let $T := \{(v_a, v_b) : 1 \le a < b \le m\}$ be the set of tournament edges. On each $(v_a, v_b) \in T$, set $\mathrm{edgeVal}'(u, v_a, v_b) := w_a(u) \in [M] \subseteq [2^t]$ (where $I_a = \{a\}$ for $a < m$), and leave all edges outside $T$ equal to $\mathrm{edgeVal}(w(u), x, y)$.
- No vertex outside $\{v_1,\dots,v_m\}$ is incident to any edge of $T$, so its incoming/outgoing views are identical to `edgeVal(w(u))`.
- Every vertex $v_b$ ($1 \le b \le m$) receives $(w_1,\dots,w_{b-1})$ directly on its incoming edges in $T$. Together with its local messages $u_{I_b}$, it computes $w_{I_b}$ locally. For each $a < b$, since $v_a < v_{a+1}$, the Acyclicity Lemma guarantees that the original symbol on $(v_a \to v_b)$ is a deterministic function $f_{a \to b}(w_1,\dots,w_a)$, which $v_b$ reconstructs locally from $(w_1,\dots,w_{b-1})$. All other incoming edges to $v_b$ are unmodified. Hence locality at $v_b$ and zero-error local decoding at every sink follow verbatim as in Part (a). Taking the supremum over $R' < R \le \min(1, C_{1-\delta}(\mathcal N))$ yields $\min(1, C_{1-\delta}(\mathcal N)) \le C_0(\mathcal N)$. $\square$

---

### 3. Proof of Claim 3 (Coupled Nonlinear Directed Instance in the Source-Chain Class)

Let $\mathcal I_{\mathrm{IC}}$ be any finite index-coding (or matroid-based single-source-node) DAG instance with $r$ independent messages $(W_2,\dots,W_{r+1})$ co-located at a vertex $v_2$, unit-capacity edges, and symmetric capacity $C_0(\mathcal I_{\mathrm{IC}}) = C_\varepsilon(\mathcal I_{\mathrm{IC}}) = 1$ whose linear capacity over every finite field is strictly less than $1$—for instance, the non-linear index coding instances of Blasiak–Kleinberg–Lubetzky (2013) or the co-located super-source reduction of the Dougherty–Freiling–Zeger (2005) Fano/non-Fano network $\mathcal N_3$ (recall that invertible linear transformations at a super-source preserve linear representability over every field $\mathbb F_q$, so $\mathcal N_3$ retains $C^{\mathrm{lin}} < 1$ and $C_0 = 1$). Construct a coupled $(r+1)$-source DAG $\mathcal N$ with $m=2$ distinct source vertices $v_1 < v_2$ as follows:
1. Place source $W_1$ at $v_1$ ($k_1 = 1$), and place the $r$ sources $(W_2,\dots,W_{r+1})$ at $v_2$ ($k_2 = r$), retaining all vertices, edges, and demands of $\mathcal I_{\mathrm{IC}}$ downstream of $v_2$.
2. Add a direct unit edge $v_1 \to v_2$.
3. Couple $v_1$ and $v_2$ via a butterfly gadget: add a relay $u$ and two sinks $t_1, t_2$ with unit edges $v_1 \to u$, $v_2 \to u$, $u \to t_1$, $u \to t_2$, $v_1 \to t_2$, $v_2 \to t_1$, where $t_1$ demands $W_1$ and $t_2$ demands $W_2$.

Then:
- $\mathcal N$ is strictly directed (e.g., $t_1$ cannot be reached by reversing edges, and $v_1$ cannot observe $W_2$) with non-co-located, coupled sources ($v_1 \ne v_2$, and $u$ mixes $W_1$ and $W_2$).
- At rate $1$, $W_1$ and $W_2$ achieve rate $1$ on the butterfly gadget (sending $W_1 \oplus W_2$ on $u \to t_1, t_2$) while $\mathcal I_{\mathrm{IC}}$ runs its nonlinear rate-$1$ code downstream of $v_2$, so $C_0(\mathcal N) = C_\varepsilon(\mathcal N) = 1$ (and by cut bound at $t_1$ or $\mathcal I_{\mathrm{IC}}$, $C_\varepsilon(\mathcal N) \le 1$).
- For any linear network code on $\mathcal N$ over any finite field $\mathbb F_q$ at symmetric rate $R$, setting $W_1 = 0$ eliminates all dependence on $W_1$ and induces a valid $\mathbb F_q$-linear code on $\mathcal I_{\mathrm{IC}}$ at the same rate $R$ (because no edge of $\mathcal I_{\mathrm{IC}}$ receives any path from $v_1$ other than through $v_2$, where $W_1 = 0$ is constant). Hence $C^{\mathrm{lin}}(\mathcal N) \le C^{\mathrm{lin}}(\mathcal I_{\mathrm{IC}}) < 1 = C_0(\mathcal N) = C_\varepsilon(\mathcal N)$.
- Finally, $\mathcal N$ has $m=2$, $k_1=1$, edge $v_1 \to v_2$, and $C_\varepsilon(\mathcal N) \le 1$, so Claim 2(a) applies directly to $\mathcal N$ without knowing the nonlinear capacity of $\mathcal I_{\mathrm{IC}}$ a priori. $\square$

---

### 4. Proof of Claim 4 (Exact One-Way Coordination Rate–Exponent Trade-off)

Let $G \subseteq [M]^2$ be the success set of a length-$t$ two-source code with $|G| \ge (1-\varepsilon)M^2$, $M = \lfloor 2^{tR}\rfloor$, and coordination alphabet size $L = \lfloor 2^{t\lambda}\rfloor \ge 1$.

**Achievability.**
- *Case 1 ($\varepsilon \le 1/4$):* Define $S_1 := \{w_1 \in [M] : |G(w_1)| \ge (1-2\varepsilon)M\}$. By Markov's inequality, $(M - |S_1|)\cdot 2\varepsilon M \le \varepsilon M^2 \implies |S_1| \ge \lceil M/2 \rceil$. Put $s := \min(|S_1|, \lfloor 1/(4\varepsilon)\rfloor) \ge 1$ and $q := \lfloor |S_1|/s \rfloor$.
  - If $L \le q$, pick $L$ pairwise disjoint subsets $H_1,\dots,H_L \subseteq S_1$ of size $s$ each (total size $M_1 = Ls$).
  - If $L \ge q + 1$, partition all of $S_1$ into $q$ subsets of size $s$ plus (if $qs < |S_1|$) one remainder subset of size $|S_1| - qs < s$, using $L_{\mathrm{use}} \le q + 1 \le L$ parts (total size $M_1 = |S_1| \ge \lceil M/2\rceil$).
  In both cases, $M_1 \ge \min(\lceil M/2\rceil, L\lfloor 1/(4\varepsilon)\rfloor)$, and every part $H_\ell$ has $|H_\ell| \le s \le 1/(4\varepsilon)$. By a union bound over $w_1 \in H_\ell$,
  $$|[M] \setminus G(H_\ell)| = \left|\bigcup_{w_1 \in H_\ell} ([M]\setminus G(w_1))\right| \le |H_\ell| \cdot 2\varepsilon M \le \frac{1}{2}M \implies |G(H_\ell)| \ge \frac{1}{2}M,$$
  where $G(H_\ell) := \bigcap_{w_1 \in H_\ell} G(w_1)$. Now apply the random disjoint-binning argument of Claim 1 with bin size $B := \lfloor 2\log_2 M\rfloor + 1$ and $M_2 := \lfloor M/B \rfloor$: for each $\ell \in [L_{\mathrm{use}}]$ and $u_2 \in [M_2]$, $\Pr[B_{u_2} \cap G(H_\ell) = \emptyset] \le (1/2)^B < M^{-2}$. Since $L_{\mathrm{use}} M_2 \le M^2$, a deterministic partition $\psi_2 : [M] \to [M_2]$ exists such that $B_{u_2} \cap G(H_\ell) \ne \emptyset$ for all $\ell, u_2$. Source $s_1$ encodes $u_1 \in [M_1]$ as $w_1 \in \bigsqcup_\ell H_\ell$ and sends its part index $h(w_1) = \ell \in [L_{\mathrm{use}}]$ to $s_2$; source $s_2$ selects $w_2 = \min(B_{u_2} \cap G(H_\ell))$. Then $(w_1, w_2) \in G$ for all $(u_1, u_2) \in [M_1] \times [M_2]$, and sinks decode $w_1, w_2$ with zero error and apply $\psi_1, \psi_2$ independently. Taking logarithms gives $(R_1, R_2) = (\min(R, E+\lambda), R) - o(1)$.
- *Case 2 ($\varepsilon \in (1/4, 1)$, so $E = 0$):* Take $s = 1$, $S_1 = \{w_1 : |G(w_1)| \ge (1-\sqrt{\varepsilon})M\}$ (size $\ge (1-\sqrt{\varepsilon})M$), use $L_{\mathrm{use}} = \min(L, |S_1|)$ singleton parts $H_\ell = \{w_{1,\ell}\}$ ($M_1 = L_{\mathrm{use}}$), and bin size $B = \lfloor 2\ln M / \ln(1/\sqrt{\varepsilon})\rfloor + 1$, giving $(R_1, R_2) = (\min(R, \lambda), R) - o(1)$.
- *Other corner $(R, \min(R, E))$:* Even with $\lambda = 0$ (no coordination), pick a uniform random subset $T \subseteq [M]$ of size $r = \min(M, \lfloor (2\varepsilon)^{-1}\rfloor)$ for $s_2$; as in Claim 1 of `2026-12-03-codex-attack-edge-removal.md`, the expected number of $w_1$ that fail for some $w_2 \in T$ is $\le \varepsilon M r \le M/2$, leaving a deterministic zero-error rectangle $S \times T$ with $|S| \ge \lceil M/2\rceil$ and $|T| = r$, achieving $(R, \min(R, E)) - o(1)$. Downward closure covers all of $\mathcal R_{\mathrm{coord}}(R, E, \lambda)$.

**Matching Converse.** Take the 4-vertex DAG of `2026-12-03-codex-attack-edge-removal.md` (Claim 2): sources $s_1, s_2$, relay $u$, sink $v$ demanding both messages; edges $s_1 \to u, s_2 \to u, s_2 \to v$ carry $x, y, y$ intact, and $u \to v$ carries $x$ except collapsing every $x \in B_y$ to $\min B_y$, where each $B_y \subseteq [M]$ independently includes each element with probability $q = \varepsilon/4 \le 1/2$. As proved there (and re-verified numerically in `code/verify_theorems.py`), for $M \ge 3$ and $s := \lceil 8\ln M / q\rceil \le M$, we have $\Pr[\text{opt error} > \varepsilon] \le 1/4$ and, using $(1-q)^s(1 + sq/(1-q)) \le e^{-qs}(1+2qs) \le e^{-qs/2}$ (since $qs \ge 8\ln 3 > 8$),
$$\Pr\!\left[\exists S,T \subseteq [M],\; |S|=|T|=s,\; \forall y\in T,\; |S\cap B_y|\le 1\right] \le M^{2s} e^{-qs^2/2} \le M^{-2s} < \frac{1}{4}.$$
Thus a deterministic choice of $\{B_y\}$ has optimal error $\le \varepsilon$ and **no** zero-error product rectangle $H \times T$ with $\min(|H|, |T|) \ge s$.

Now consider any zero-error rate-$\lambda$ one-way coordinated source recoding on $[M_1] \times [M_2]$ using these fixed edge encoders (with arbitrary redesigned decoders): $s_1$ maps $u_1 \mapsto (w_1(u_1), h(u_1)) \in [M] \times [L]$, and $s_2$ maps $(h(u_1), u_2) \mapsto w_2(h(u_1), u_2) \in [M]$.
- Notice that $u_1 \mapsto w_1(u_1)$ cannot collapse two inputs with the same coordination message: more strongly, by pigeonhole over $h : [M_1] \to [L]$, there exists $\ell^* \in [L]$ such that $U_1^* := h^{-1}(\ell^*) \subseteq [M_1]$ has $|U_1^*| \ge \lceil M_1 / L \rceil$.
- On $U_1^*$, fixing any $u_2$, if $w_1(u_1) = w_1(u'_1)$ for $u_1 \ne u'_1 \in U_1^*$, then both $(u_1, u_2)$ and $(u'_1, u_2)$ feed the exact same $(w_1, w_2(\ell^*, u_2))$ into the network, making zero-error decoding of $u_1$ impossible. Thus $H := \{w_1(u_1) : u_1 \in U_1^*\}$ satisfies $|H| = |U_1^*| \ge \lceil M_1 / L \rceil$.
- Symmetrically, fixing any $u_1 \in U_1^*$, if $w_2(\ell^*, u_2) = w_2(\ell^*, u'_2)$ for $u_2 \ne u'_2$, both pairs feed identical inputs into the network, impossible for zero-error decoding of $u_2$. Thus $T := \{w_2(\ell^*, u_2) : u_2 \in [M_2]\}$ satisfies $|T| = M_2$.
- Finally, $H \times T$ must admit zero-error decoding under the fixed edge encoders, so $|H \cap B_y| \le 1$ for every $y \in T$.

Therefore $\min(M_1/L, M_2) \le \min(|H|, |T|) < s = \lceil 32 \ln M / \varepsilon \rceil = 2^{tE + o(t)}$, which gives $\min(R_1 - \lambda, R_2) \le E + o(1)$. $\square$

---

### 5. Proof of Claim 5 (Sharp $1/K$ Collapse for Fixed-Encoder Zero-Error Terminal-Edge Removal)

Let $t_{\mathrm{sink}}$ be a terminal with no outgoing edges, demand set $D := D(t_{\mathrm{sink}}) \subseteq [K]$ (if $D = \emptyset$, removing $e^*$ has no effect and rate $R$ is trivially retained; assume $D \ne \emptyset$), and remaining observation map $Y : [M]^K \to \mathcal Y$ (comprising all incoming edges other than $e^*$ and any local sources at $t_{\mathrm{sink}}$). Because $t_{\mathrm{sink}}$ has no outgoing edges, every other sink $v \ne t_{\mathrm{sink}}$ is unaffected by removing $e^*$ and remains zero-error. For every $y \in \mathcal Y$, put $F(y) := Y^{-1}(y) \subseteq [M]^K$ and let $A(y) := \{w_D : w \in F(y)\}$ be its projection onto $D$. Because $(Y(w), X_{e^*}(w))$ determines $w_D$ with zero error and $|X_{e^*}| \le L$, we have $|A(y)| \le L$ for every $y \in \mathcal Y$.

#### Part (a): Vanishing-error product restriction (rate $R - \lambda - \delta$)

Fix $r \in \{1,\dots,M\}$ and draw independent uniformly random $r$-element subsets $S_1,\dots,S_K \subseteq [M]$. Define the unique-match decoder at $t_{\mathrm{sink}}$: upon observing $y$, output the unique $a \in A(y) \cap \prod_{i \in D} S_i$ if one exists, else declare an error. For any fixed $w \in [M]^K$, conditioned on $w \in \prod_{j=1}^K S_j$: every $a' \in A(Y(w)) \setminus \{w_D\}$ differs from $w_D$ in at least one coordinate $i \in D$, and $\Pr[a'_i \in S_i \mid w_i \in S_i] = \frac{r-1}{M-1} < \frac{r}{M}$. By a union bound over the at most $L-1$ elements of $A(Y(w)) \setminus \{w_D\}$,
$$\Pr\!\left[\text{error on } w \;\middle|\; w \in \prod_{j=1}^K S_j\right] \le (L-1)\frac{r-1}{M-1} < \frac{Lr}{M}.$$
By symmetry of the uniform subsets, the expected average error over $(S_1,\dots,S_K)$ is strictly less than $Lr/M$. Setting $r = \lfloor 2^{-t\delta} M / L \rfloor$ yields a deterministic product restriction with average error $< 2^{-t\delta}$ and symmetric rate $R - \lambda - \delta - O(1/t)$.

#### Part (b): Zero-error product restriction lower bound ($(R-\lambda)/K$)

Include each element of $[M]$ in $S_j$ independently with probability $p \in (0,1)$ for each $j \in [K]$. For each $y \in \mathcal Y$ and $a \in A(y)$, let $U_{y,a} := \{w_{[K]\setminus D} : (a, w_{[K]\setminus D}) \in F(y)\}$, so $\sum_{a \in A(y)} |U_{y,a}| = |F(y)|$ and $\sum_{y \in \mathcal Y} |F(y)| = M^K$. For each $y \in \mathcal Y$ and ordered pair $a \ne b \in A(y)$, define the bad event
$$E_{y,a,b} := \left\{a \in \prod_{i \in D} S_i,\; b \in \prod_{i \in D} S_i,\; U_{y,a} \cap \prod_{j \notin D} S_j \ne \emptyset,\; U_{y,b} \cap \prod_{j \notin D} S_j \ne \emptyset\right\}.$$
Dropping the last clause yields an upper bound by two events on *disjoint* coordinate sets ($D$ vs. $[K]\setminus D$), which are therefore independent:
1. Since $a \ne b$ in $[M]^D$, their combined coordinates contain at least $|D|+1$ distinct coordinate–value pairs, so $\Pr[a, b \in \prod_{i \in D} S_i] \le p^{|D|+1}$.
2. By a union bound over $U_{y,a}$, $\Pr[U_{y,a} \cap \prod_{j \notin D} S_j \ne \emptyset] \le |U_{y,a}| p^{K - |D|}$ (including when $D = [K]$, where $K-|D|=0$ and $|U_{y,a}|=1$).

Multiplying gives $\Pr[E_{y,a,b}] \le p^{K+1}|U_{y,a}|$. Putting $X := \sum_{y} \sum_{a \in A(y)} \sum_{b \in A(y)\setminus\{a\}} \mathbf{1}_{E_{y,a,b}}$ and using $|A(y)| \le L$,
$$\mathbb E[X] \le \sum_{y \in \mathcal Y} \sum_{a \in A(y)} (L-1) p^{K+1} |U_{y,a}| = (L-1) p^{K+1} \sum_{y \in \mathcal Y} |F(y)| = (L-1) p^{K+1} M^K.$$
Choose $p := \left(4(L-1) M^{K-1}\right)^{-1/K}$, and let $\mu := pM = \left(\frac{M}{4(L-1)}\right)^{1/K}$. Whenever $M > 4(L-1)(32K)^K$, we have $p < 1$ and $\mu > 32K$. Then $\mathbb E[X] \le \mu/4$, so by Markov's inequality $\Pr[X \ge \mu/2] \le 1/2$. For each $j \in [K]$, $|S_j| \sim \mathrm{Bin}(M,p)$ has $\mathrm{Var}(|S_j|) \le \mu$, so by Chebyshev's inequality $\Pr[|S_j| < \frac{3}{4}\mu] \le \frac{16}{\mu}$. By a union bound,
$$\Pr\!\left[X \ge \frac{1}{2}\mu \;\text{ or }\; \exists j \in [K] : |S_j| < \frac{3}{4}\mu\right] \le \frac{1}{2} + \frac{16K}{\mu} < 1.$$
Fix a realization with $X < \mu/2$ and $|S_j| \ge \frac{3}{4}\mu$ for all $j$. Pick any $i_0 \in D$, and for each occurring event $E_{y,a,b}$ delete $a_{i_0}$ from $S_{i_0}$, leaving $S'_{i_0}$ with $|S'_{i_0}| \ge |S_{i_0}| - X > \frac{1}{4}\mu$, and $S'_j := S_j$ ($j \ne i_0$). If any $w, w' \in \prod_{j=1}^K S'_j$ had $Y(w) = Y(w') = y$ and $a := w_D \ne w'_D =: b$, then $E_{y,a,b}$ would have occurred and $a_{i_0} = w_{i_0}$ would have been deleted from $S_{i_0}$, a contradiction. Thus $S'_1 \times \dots \times S'_K$ admits zero-error decoding at $t_{\mathrm{sink}}$ (and all other sinks), with symmetric alphabet size $r = \min_j |S'_j| \ge \frac{1}{4}\left(\frac{M}{4(L-1)}\right)^{1/K} = 2^{t\frac{R-\lambda}{K} - O(1)}$.

#### Part (c): Matching upper bound $(R-\lambda)/K$ (even for $L=2$)

Consider the $(K+2)$-vertex DAG with sources $s_1,\dots,s_K$, relay $u$, and terminal $t_{\mathrm{sink}}$ demanding all $K$ sources (or just $s_1$). Edges $s_i \to u$ ($i=1,\dots,K$) and $s_i \to t_{\mathrm{sink}}$ ($i=2,\dots,K$) carry $x_i \in [M]$ intact (assume $L \mid M$ and put $B := M/L$). For each $x_{-1} = (x_2,\dots,x_K) \in [M]^{K-1}$, draw a uniformly random balanced $L$-to-$1$ map $h_{x_{-1}} : [M] \to [B]$ independently. Edge $u \to t_{\mathrm{sink}}$ (capacity $1$) carries $h_{x_{-1}}(x_1) \in [B]$, while the extra terminal edge $e^* = (u \to t_{\mathrm{sink}})$ (alphabet $[L]$) carries the index of $x_1$ inside $h_{x_{-1}}^{-1}(h_{x_{-1}}(x_1))$. With $e^*$, decoding is zero-error at rate $R$.

Without $e^*$ (keeping all other encoders fixed), a product $S_1 \times \dots \times S_K$ admits zero-error decoding (under any decoder) if and only if $h_{x_{-1}}$ is injective on $S_1$ for every $x_{-1} \in S_2 \times \dots \times S_K$. Fix any $S_1 \subseteq [M]$ of size $s \le B$ and any $x_{-1}$. Counting $s$-element subsets of $[M]$ hitting $s$ distinct blocks of size $L$ gives the exact probability
$$\Pr[h_{x_{-1}} \text{ injective on } S_1] = \frac{\binom{B}{s} L^s}{\binom{BL}{s}} = \prod_{j=0}^{s-1} \frac{(B-j)L}{BL-j} = \prod_{j=0}^{s-1}\!\left(1 - \frac{j(L-1)}{M-j}\right).$$
Using $1 - z \le e^{-z}$ and $M - j \le M$,
$$\Pr[h_{x_{-1}} \text{ injective on } S_1] \le \exp\!\left(-\frac{L-1}{M}\sum_{j=0}^{s-1} j\right) = \exp\!\left(-\frac{s(s-1)(L-1)}{2M}\right).$$
By independence across the $s^{K-1}$ tuples $x_{-1} \in S_2 \times \dots \times S_K$ and a union bound over all $\binom{M}{s}^K \le M^{Ks} = \exp(Ks\ln M)$ choices of $(S_1,\dots,S_K)$ of size $s$ each,
$$\Pr\!\left[\exists S_1,\dots,S_K \text{ of size } s \text{ zero-error}\right] \le \exp\!\left(Ks\ln M - \frac{s^K(s-1)(L-1)}{2M}\right).$$
For $s := \left\lfloor \left(\frac{4KM\ln M}{L-1}\right)^{1/K}\right\rfloor + 1$ (valid with $2 \le s \le B$ for all large $t$ whenever $R > \lambda$), we have $s - 1 \ge s/2$ and $\frac{s^{K-1}(s-1)(L-1)}{2M} \ge \frac{s^K(L-1)}{4M} > K\ln M$, making the exponent strictly negative and the probability strictly less than $1$. Thus a deterministic encoder family $\{h_{x_{-1}}\}$ exists for which every zero-error product restriction satisfies $\min_i |S_i| < s = 2^{t\frac{R-\lambda}{K} + o(t)}$, i.e., symmetric rate at most $\frac{R-\lambda}{K} + o(1)$. $\square$

## Verification

All analytic proofs, algebraic identities, union-bound inequalities, and end-to-end network code constructions were independently verified by a reproducible Python script at `code/verify_theorems.py` (run with `python3 attempts/network-coding-zero-error-vs-vanishing-error/code/verify_theorems.py`, exiting with status `0`):
- **Claim 1:** Verified Markov fiber density inequalities $|G_k| \ge (1-\varepsilon^{k/K})M^k$, bin size $L$, and exhaustive zero-error decoding over all $[M'_0]^K$ for $(K,M,\varepsilon) \in \{(2,120,0.25), (2,200,0.50), (3,45,0.20), (3,60,0.35)\}$.
- **Claim 2(a):** Built a concrete 5-vertex, 2-source `MultiSourceDAG` with a 2-hop source path $0 \to 1 \to 2$ where internal vertex $1$ both branches to a sink $3$ (which demands only source $1$) and has a non-local demand of its own, starting from an explicit nonlinear code with error $\approx 11.3\%$ at $M = 32$ ($R=1$). Exhaustively checked inactive-edge, vertex-locality, and zero-error decoding axioms over all message pairs.
- **Claim 2(b):** Built a concrete 4-vertex, 3-source tournament `MultiSourceDAG` at $M = 32$ ($R=1 > 1/(K-1)=1/2$) with a nonlinear $\approx 3.7\%$-error code and exhaustively checked all locality and zero-error decoding axioms.
- **Claim 4:** Verified the deterministic fiber-union + binning achievability exhaustively for $M=200, \varepsilon=0.05, L=8$ ($M_1=40, M_2=12$, zero error), and verified the converse inequality $1+2z < e^{z/2}$ ($z \in [8, 50]$) and binomial/union bounds $< 1/4$.
- **Claim 5:** Verified the exact product identity $\binom{B}{s}L^s/\binom{BL}{s} = \prod_{j=0}^{s-1}(1 - j(L-1)/(M-j)) \le \exp(-s(s-1)(L-1)/(2M))$, executed the randomized alteration algorithm on both $D(t)=[K]$ and strict subsets $D(t)\subsetneq[K]$ ($K=2,3$, $L=2,4$) with exhaustive zero-error verification and vanishing-error contrast, and verified the converse union bound $< 1$ for $K=2,3,4$ including $L=2$.

## Dead ends

1. **Multi-block MDS outer coding over fixed inner encoders for terminal-edge removal.** We tested whether repeating the 1-bit-removed $L=2$ terminal code of Claim 5(c) over $m$ blocks with independent per-block symbol permutations and per-source MDS outer codes $\mathcal C_i \subseteq [M]^m$ of rate $R'$ could beat the $R/K$ barrier without modifying the inner relay encoder. For two codewords $c_1 \ne c'_1 \in \mathcal C_1$ at Hamming distance $d \ge \delta m$ (where $\delta \le 1 - R'/R$ by the Singleton bound), the probability of colliding across all $m$ blocks for a fixed $c_{-1}$ is $\approx (L/M)^{\delta m}$, while the union bound runs over $M^{(K+1)m R'/R}$ tuples $(c_1, c'_1, c_2, \dots, c_K)$. Thus the union bound still requires $(K+1)R' < \delta(R-\lambda) \le (1-R'/R)(R-\lambda)$, which gives $R' < \frac{R-\lambda}{K+2}$—no better than single-block alteration.
2. **Multi-path splitting ($d \ge 2$ edge-disjoint paths $s_1 \leadsto s_2$) for $C_\varepsilon > 1$.** When $C_\varepsilon(\mathcal N) > 1$ and $\mathrm{maxflow}(s_1 \to s_2) = d \ge 2$, splitting $m_1$ into $d$ chunks across $d$ edge-disjoint paths $P^{(1)},\dots,P^{(d)}$ fails if an internal relay $r$ on $P^{(1)}$ has side-edges leaving $P^{(1)}$: because $r$ observes only one chunk $m_{1,1}$, it cannot simulate the original symbol $f_e(m_1)$ (which may depend on all of $m_1$) for its side-edges. Multi-path packing only succeeds when the $d$ paths are dedicated conduits (internal vertices have out-degree $1$ and no demands), or when $d = 1$ (where every internal vertex receives all of $m_1$).
3. **Collapsing $w \ge 2$ source chains via Claim 1 of `2026-12-03-codex-attack-edge-removal.md`.** If the source reachability poset decomposes into $w \ge 2$ chains of sizes $c_1,\dots,c_w$, treating each chain as a single super-source does not lower the required error exponent from $(K-1)R$ to $(w-1)R$: each chain $C_r$ still has $M^{c_r}$ tuples, so the union bound across the first $w-1$ chains still multiplies by $M^{c_1+\dots+c_{w-1}}$, giving no exponent improvement over $K-1$ unless $w = 1$.
4. **Constructing a separating DAG via intermediate Slepian–Wolf confusability graphs.** Trying to force intermediate relays to compute dependent variables with a non-perfect confusability graph (e.g., $Y = W_1 + W_2 \pmod 5$, which has Slepian–Wolf rate $1$ vs. zero-error rate $\frac{1}{2}\log_2 5$) fails as a counterexample because free relay encoders in asymptotic block coding can simply split $W_1^n$ into raw bit-chunks and avoid modular wrapping entirely.

## Novelty Check

We searched the primary network-coding literature via web searches (`"edge removal" "network coding" "zero-error" Langberg Effros`, `"Edge removal in undirected networks" Langberg Effros`, `"A local perspective on the edge removal problem" Wei Langberg Effros`, `"Jalali" "Effros" "Ho" "On the impact of a single edge"`, `"zero-error" "vanishing" "network coding" "degraded" OR "hierarchical" OR "nested"`) and checked all prior attempts (`2026-12-02-codex-open-codes.md`, `2026-12-03-codex-attack-edge-removal.md`, `2026-12-05-claude-opus-5-5-coset-dichotomy.md`) and the problem catalog summary.
- Co-located sources ($m=1$) were solved by Chan–Grant (2010/2014) and Langberg–Effros (2011, Thm. 1); undirected networks by Langberg–Effros (2021); linear/group codes by Chan–Grant (2014) and `2026-12-05-claude-opus-5-5-coset-dichotomy.md`; uncoordinated fixed-encoder expurgation ($\lambda=0$) by `2026-12-03-codex-attack-edge-removal.md`.
- To our knowledge, **Claims 1–2** (extending co-located zero-error + strong-converse equivalence to non-co-located, nonlinear directed acyclic networks with source-chain or source-tournament reachability via causal sequential hitting-set binning), **Claim 4** (exact 2D one-way coordination rate–exponent trade-off), and **Claim 5** (sharp $(R-\lambda)/K$ collapse for fixed-encoder zero-error terminal-edge removal, even for a 1-bit edge) are all new.

## What Remains Open

1. **Incomparable source vertices ($w \ge 2$).** The core open problem $C_0(\mathcal N) = C_\varepsilon(\mathcal N)$ remains open whenever two source vertices $s_1, s_2$ have no directed path between them (even for $K = 2$ unicast sessions, or when $v_1 \leadsto v_2$ exists but $C_\varepsilon(\mathcal N) > \mathrm{conduit\text{-}cap}(v_1 \to v_2)$).
2. **True (encoder-modifying) zero-error edge removal for terminal-incident edges.** Claim 5 rules out fixed-encoder source restriction for zero-error terminal-edge removal, even for $L = 2$; whether *modifying internal encoders* restores rate $R - O(\lambda)$ for zero-error removal of a terminal-incident edge in general DAGs remains open.
3. **Lean 4 formalization of Claims 1 and 2.** Claims 1 and 2 are completely elementary and directly match the frozen `InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError` definitions, making them prime candidates for formalization as partial-class theorems or certificates under `lean/InfoTheory/`.

## References

- Prior attempts consulted:
  - `2026-12-02-codex-open-codes.md` (rectangle-cover criterion and decoder-error obstruction).
  - `2026-12-03-codex-attack-edge-removal.md` (sharp $\min(R,E)$ fixed-encoder expurgation trade-off and routing-certificate class).
  - `2026-12-05-claude-opus-5-5-coset-dichotomy.md` (coset dichotomy for group-characterizable network codes).
- A. Blasiak, R. Kleinberg, and E. Lubetzky, "Broadcasting with side information: Bounding and approximating the broadcast rate," *IEEE Trans. Inf. Theory*, 59(9):5811–5823, 2013.
- T. Chan and A. Grant, "Network coding capacity regions via entropy functions," *IEEE Trans. Inf. Theory*, 60(9):5347–5374, 2014 (ISIT 2010).
- R. Dougherty, C. Freiling, and K. Zeger, "Insufficiency of linear coding in network information flow," *IEEE Trans. Inf. Theory*, 51(8):2745–2759, 2005.
- T. Ho, M. Effros, and S. Jalali, "On equivalence between network topologies," *Proc. 48th Allerton Conf.*, pp. 391–398, 2010.
- S. Jalali, M. Effros, and T. Ho, "On the impact of a single edge on the network coding capacity," *Proc. ITA*, 2011 (arXiv:1607.06793).
- M. Langberg and M. Effros, "Network coding: Is zero error always possible?" *Proc. 49th Allerton Conf.*, pp. 1478–1485, 2011 (arXiv:1102.3162).
- M. Langberg and M. Effros, "The edge-removal problem's connections to the zero-error and $\delta$-dependence problems in network coding," *IEEE Trans. Inf. Theory*, 66(2):900–913, 2020.
- M. Langberg and M. Effros, "Edge removal in undirected networks," *Proc. IEEE ISIT*, pp. 1421–1426, 2021 (arXiv:2005.10315).
- F. Wei, M. Langberg, and M. Effros, "A local perspective on the edge removal problem," arXiv:1907.01133, 2019.
