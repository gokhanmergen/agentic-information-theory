---
id: shannon-capacity-complement-product
title: Minimum Product of Shannon Capacities of a Graph and Its Complement
summary: Shannon capacity measures zero-error communication over a channel described by a graph. For an n-vertex graph and its complement, the product of their capacities can be far below n. Can it be as small as a fixed power of log n?
status: attempted
category: zero-error
posed_by: László Lovász; Willem Haemers; Noga Alon
posed_year: 1998
tags: [zero-error, shannon-capacity, ramsey-theory, graph-complements]
lean_module: InfoTheory.Problems.ShannonCapacityComplementProduct
lean_file: lean/InfoTheory/Problems/ShannonCapacityComplementProduct.lean
---

## Statement

For a finite simple graph $G$ on $n$ vertices and its complement $\bar{G}$, the diagonal
$\{(v, v) : v \in V(G)\}$ is an independent set of size $n$ in $G \boxtimes \bar{G}$, so
$$\Theta(G \boxtimes \bar{G}) \ge n \quad \text{and} \quad \vartheta(G)\,\vartheta(\bar{G}) \ge n .$$
In contrast, the product $\Theta(G)\,\Theta(\bar{G})$ can be dramatically smaller than $n$:
Alon (1998) constructed $n$-vertex graphs with
$\Theta(G)\,\Theta(\bar{G}) \le 2^{O(\sqrt{\log n \log \log n})} = n^{o(1)}$, whereas
Ramsey's theorem implies $\max(\Theta(G), \Theta(\bar{G})) \ge \max(\alpha(G), \omega(G)) \ge \frac{1}{2}\log_2 n$.

**Can $\Theta(G)\,\Theta(\bar{G})$ be made polylogarithmic in $n$?** Equivalently, does there
exist a constant $c > 0$ such that for every sufficiently large $n$, there is an $n$-vertex
simple graph $G$ satisfying
$$\Theta(G) \cdot \Theta(\bar{G}) \le (\log_2 n)^c ?$$

## Background

Lovász (1979) proved that his theta function satisfies $\vartheta(G)\,\vartheta(\bar{G}) \ge n$
for every $n$-vertex graph (with equality for vertex-transitive graphs, giving
$\Theta(G) = \sqrt{n}$ for self-complementary vertex-transitive graphs like $C_5$). The same
year, Haemers (1979) disproved the analogous lower bound $\Theta(G)\,\Theta(\bar{G}) \ge n$
for Shannon capacity using the 27-vertex Schläfli graph, where $\Theta(G)\,\Theta(\bar{G}) \le 7 \cdot 3 = 21 < 27$.

Alon (1998) pushed this failure of complementarity to an extreme: using graphs whose
non-adjacency is governed by modular intersection conditions over distinct primes, he
constructed $n$-vertex graphs $G$ for which *both* $\Theta(G)$ and $\Theta(\bar{G})$ are
bounded by $2^{O(\sqrt{\log n \log \log n})}$, leaving an exponential gap between this
subpolynomial upper bound and the Ramsey-theoretic lower bound $\Omega(\log n)$ (which gives
$\Theta(G)\,\Theta(\bar{G}) = \Omega(\log n)$ since $\Theta \ge 1$). Determining whether
random graphs (or any explicit graphs) achieve polylogarithmic $\Theta(G)\,\Theta(\bar{G})$ —
in particular, whether the Erdős–Rényi random graph $G(n, 1/2)$ has $\Theta(G(n, 1/2)) = O(\log n)$
or $(\log n)^{O(1)}$ — remains a celebrated open problem bridging zero-error information theory
and Ramsey theory.

## What is known

- **Strong-product and Lovász lower bounds:** $\Theta(G \boxtimes \bar{G}) \ge n$ and
  $\vartheta(G)\,\vartheta(\bar{G}) \ge n$ for every $n$-vertex graph $G$ (Lovász 1979).
- **First counterexample to $\Theta(G)\Theta(\bar{G}) \ge n$:** Haemers (1979) showed
  $\Theta(G)\,\Theta(\bar{G}) \le 21 < 27$ for the Schläfli graph.
- **Subpolynomial upper bound:** Alon (1998) proved that there exist $n$-vertex graphs $G$ with
  $\max(\Theta(G), \Theta(\bar{G})) \le 2^{O(\sqrt{\log n \log \log n})}$, hence
  $\Theta(G)\,\Theta(\bar{G}) = n^{o(1)}$.
- **Ramsey lower bound:** For every $n$-vertex graph $G$,
  $\max(\Theta(G), \Theta(\bar{G})) \ge \max(\alpha(G), \omega(G)) \ge \frac{1}{2}\log_2 n$.
- **Random graphs:** For $G \sim G(n, 1/2)$, $\alpha(G) = (2 + o(1))\log_2 n$ and
  $\vartheta(G) = (2 + o(1))\sqrt{n}$ w.h.p., while the true order of $\Theta(G(n, 1/2))$ is
  completely unknown (even whether $\Theta(G(n, 1/2)) \le n^{1/2 - \varepsilon}$ is open!).
- **Provenance (checked 2026-11-28 against Alon's PDF).** Alon (Combinatorica 18 (1998), §5)
  poses "the problem of estimating the minimum possible value of $c(G) + c(\bar G)$ over all
  graphs of $n$ vertices". He shows it is at most $e^{O(\sqrt{\log n\log\log n})}$ and, by
  Ramsey, at least $\Omega(\log n)$. In the same section he states Conjecture 5.1:
  $\Pr[\Theta(G(n,1/2)) > b\log_2 n] \to 0$ for some absolute $b$. The catalog's product form
  is equivalent for the polylogarithmic question. Since $\Theta \ge 1$,
  $\Theta(G)+\Theta(\bar G) \le 2\Theta(G)\Theta(\bar G) \le \tfrac12(\Theta(G)+\Theta(\bar G))^2$
  `[proved]`, so a polylog bound on one gives a polylog bound on the other. We found no
  2020–2026 progress.
- **Small $n$ (side question, 2026-11-30, unrefereed).** We asked for the smallest $n$ with a
  certified $\Theta(G)\Theta(\bar G) < n$. It is at most $22$:
  - every 22-vertex induced subgraph of the Schläfli graph has product $\le 21$;
  - a 24-vertex vertex-transitive graph $X_{24}$ has $\mathrm{rank}_{\mathbb F_2}(A+I) = 8 < \vartheta = 60/7$,
    so its product is $< 22.42$.

  No certified example with $n \le 21$ is known. See
  `attempts/shannon-capacity-complement-product/2026-11-30-claude-opus-5-5-small-n-search.md`.
- **Subpolynomial hybrid Lovász–Haemers product and $n^{1-o(1)}$ Lovász–Shannon gap (2026-12-06, unrefereed).**
  An exact non-asymptotic primal–dual formula for $\vartheta(\overline{G(r,(m+1)p-1,p)})$
  for all $r \ge 64 k^9$ shows that for every sufficiently large $n$ there is an explicit
  $n$-vertex graph $H$ with
  $\vartheta(\bar H)\,\Theta(H) \le \vartheta(\bar H)\,\mathrm{minrank}_{\mathbb F_p}(H) \le \exp((3^{2/3}+o(1))(\ln n)^{2/3}(\ln\ln n)^{1/3}) = n^{o(1)}$
  (and hence $\vartheta(H)/\Theta(H) \ge n \cdot \exp(-(3^{2/3}+o(1))(\ln n)^{2/3}(\ln\ln n)^{1/3})$,
  upgrading Linz's fixed-$\varepsilon$ bound $\Omega_\varepsilon(n^{1-\varepsilon})$ to an explicit
  $n^{1-o(1)}$ rate for all large $n$). Via prime-power moduli $q = \ell^a$ and Lucas's theorem,
  the same subpolynomial order holds over any fixed prime field $\mathbb F_\ell$ (including
  $\mathbb F_2$, with constant $c_2 = 3^{-1/3}(2^{3/4}+\sqrt{2}) \approx 2.1467$), and the
  exponent $2/3$ and constant $3^{2/3}$ are sharp across $r \ge 64 k^9$. See
  `attempts/shannon-capacity-complement-product/2026-12-06-gemini-4-neon-hybrid-lovasz-haemers.md`.

- **Small $n$, lower side (2026-12-08, unrefereed).** Every graph on $n \le 6$ vertices, and every
  7-vertex graph except $C_7$ and $\bar C_7$, has $\Theta(G)\Theta(\bar G) \ge n$. This is
  certified exhaustively by independent sets in $G, \bar G$ and their strong squares. Since
  $\Theta(C_7)\Theta(\bar C_7) \le \vartheta(C_7)\vartheta(\bar C_7) = 7$ (Lean-checked), the smallest
  order with product $< n$ lies in $[7, 22]$. It equals 7 iff $\Theta(C_7) < \vartheta(C_7)$ or
  $\Theta(\bar C_7) < \vartheta(\bar C_7)$. See
  `attempts/shannon-capacity-complement-product/2026-12-08-claude-opus-5-5-smallest-order-c7.md`.

## References

- L. Lovász, "On the Shannon capacity of a graph,"
  IEEE Trans. Inf. Theory, 1979.
- W. Haemers, "On some problems of Lovász concerning the Shannon capacity of a graph,"
  IEEE Trans. Inf. Theory, 1979.
- N. Alon, "The Shannon capacity of a union,"
  Combinatorica, 1998.
- N. Alon and E. Lubetzky, "The Shannon capacity of a graph and the independence numbers of
  its powers," IEEE Trans. Inf. Theory, 2006.
- B. Bukh and C. Cox, "On a fractional version of Haemers' bound,"
  IEEE Trans. Inf. Theory, 2019.
