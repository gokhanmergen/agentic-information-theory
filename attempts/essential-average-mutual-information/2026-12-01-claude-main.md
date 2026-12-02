---
problem: essential-average-mutual-information
date: 2026-12-01
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

Determines Abu-Mostafa's binary constant exactly, $a(N, 2) = 1/(N-1)$, by a convex-order argument over the $N-1$ threshold quantizers, and gives a matching construction for every $M$, $a(N, M) \le (M-1)/(N-1)$. The case $a(3,2) = 1/2$ is machine-checked in Lean (`InfoTheory.Known.Certificates.EssentialAverageMutualInformation.essentialAvgMI_three_two`). For $M \ge 3$ only a local (weak-dependence) lower bound and numerics are offered, supporting the conjecture $a(N, M) = (M-1)/(N-1)$ that the catalog Statement asks about.

## Claims

1. **[sketch]** Upper bound $a(N, M) \le (M-1)/(N-1)$ for all $2 \le M \le N$ (construction with one heavy and $N-1$ geometrically light symbols); for $N = 3$ the erasure family gives $a(3,2) \le 1/2$ **[proved]** (Lean-certified).
2. **[proved]** $a(N, 2) = 1/(N-1)$ for every $N \ge 2$; more generally $a(N, 2, K) \ge 1/\lceil (N-1)/(K-1) \rceil$, with equality when $(K-1) \mid (N-1)$. The case $N = 3$ is Lean-certified; $N \ge 4$ is a paper proof only.
3. **[sketch]** In the weak-dependence regime no perturbation beats $(K-1)/(N-1)$, for every $M$ and $K$.
4. **[proved]** For Abu-Mostafa's Generalization 1 with $K < M$ the analogous formula fails: $a(3,3,2) \le 0.430 < 1/2$.
5. Numerical evidence (not a proof) that $a(N, M) \ge (M-1)/(N-1)$ for small $(N, M)$ with $M \ge 3$.

## Details

The items below are numbered as in the problem page's original draft (4 = Claim 1, 5 = Claim 2, 6 = Claim 3, 7 = Claim 4, 8 = Claim 5).

4. **Upper bound $a(N, M) \le (M-1)/(N-1)$** `[sketch]`. Embed binary $C$ in $\{0, \dots, M-1\}$, leaving the other letters unused. Take one heavy symbol and $N - 1$ light symbols, with weights proportional to $(1, r^{-2}, r^{-4}, \dots, r^{-2(N-1)})$ and posteriors $P(C = 1 \mid S = s) = \tfrac12 + \varepsilon x_s$, where $x \propto (0, r, r^2, \dots, r^{N-1})$ is centred and normalised to $\max |x| = 1$.
   - As $\varepsilon \to 0$, $I(f(S);C)/I(S;C)$ tends to $\operatorname{Var} E[X \mid f(S)] / \operatorname{Var} X$ (second-order expansion of $h$).
   - Each light symbol contributes the same amount (one unit) to $\operatorname{Var} X$, so $\operatorname{Var} X \approx N - 1$ units. As $r \to \infty$, a partition into $K$ cells can explain only $K - 1 + o(1)$ units.
   - So the best $K$-level ratio tends to $(K-1)/(N-1)$. With $K = M$ this gives $a(N, M) \le (M-1)/(N-1)$.

   Best $K$-level ratio for this construction, computed at $\varepsilon = 10^{-6}$ by enumerating all $K^N$ maps $f$ in 80-digit decimal arithmetic:

   | $N$ | $K$ | $r = 100$ | $r = 10^4$ | $(K-1)/(N-1)$ |
   |---|---|---|---|---|
   | 3 | 2 | 0.509974 | 0.500100 | 0.5 |
   | 4 | 2 | 0.340044 | 0.333400 | 0.3333 |
   | 5 | 2 | 0.255056 | 0.250050 | 0.25 |
   | 6 | 2 | 0.204044 | 0.200040 | 0.2 |
   | 4 | 3 | 0.673322 | 0.666733 | 0.6667 |
   | 5 | 3 | 0.509987 | 0.500100 | 0.5 |
   | 5 | 4 | 0.754993 | 0.750050 | 0.75 |
   | 6 | 4 | 0.607991 | 0.600080 | 0.6 |

   For $N = 3$ there is a simpler *erasure family* `[proved]`, certified in Lean. Its rows are $(a, 0)$, $(\tfrac12 - a, \tfrac12 - a)$, $(0, a)$: symbol $0$ reveals $C = 0$, symbol $2$ reveals $C = 1$, and symbol $1$ leaves $C$ a fair coin. Then $I(S; C) = 2a$, and the best binary quantizer keeps $g(a) = \tfrac12 + \eta(1-a) - \eta(\tfrac12 - a)$, with $\eta(x) = -x\log_2 x$. Since $g(a) \le a + 2a^2/\ln 2$, the ratio is at most $\tfrac12 + a/\ln 2 \to \tfrac12$. Abu-Mostafa's example is the member $a = 1/3$. The infimum is approached here as $I(S;C) \to 0$ through extreme posteriors (0 and 1), not through a small perturbation.

5. **The binary case: $a(N, 2) = 1/(N-1)$** `[proved]` (this page; no published source found).

   **Theorem.** Let $C$ be binary and $I(S;C) > 0$ (so $n \ge 2$). Relabel the $n \le N$ symbols with $p(s) > 0$ so that the posteriors $q_s = P(C = 1 \mid S = s)$ satisfy $q_1 \le \dots \le q_n$. Let $f_j$ ($1 \le j \le n-1$) send $\{1, \dots, j\}$ to $0$ and the rest to $1$. Then
   $$I(S; C) \;\le\; \sum_{j=1}^{n-1} I(f_j(S); C).$$
   Hence $\max_f I(f(S); C) \ge I(S;C)/(N-1)$. With item 4, $a(N, 2) = 1/(N-1)$.

   *Proof.* Put $\varphi = -h$, which is convex, and let $\bar q = P(C = 1)$. Let $P_j = p_1 + \dots + p_j$, and let $L_j$, $R_j$ be the averages of $q$ over the two cells of $f_j$. Then $I(S;C) = \sum_s p_s \varphi(q_s) - \varphi(\bar q)$ and $I(f_j(S);C) = P_j\varphi(L_j) + (1 - P_j)\varphi(R_j) - \varphi(\bar q)$, so the claim is
   $$\sum_{j=1}^{n-1} \big[P_j\varphi(L_j) + (1-P_j)\varphi(R_j)\big] \;\ge\; (n-2)\,\varphi(\bar q) + \sum_s p_s\varphi(q_s).$$
   - Both sides integrate $\varphi$ against positive measures with the same total mass $n - 1$ and the same first moment $(n-1)\bar q$, supported in $[q_1, q_n]$.
   - On the finitely many support points, $\varphi$ agrees with its piecewise-linear interpolant. That interpolant is an affine function plus a nonnegative combination of hinges $(x - t)_+$, so it suffices to check affine functions (equality) and hinges.
   - For $t < q_1$ the hinge is affine on the supports, and for $t \ge q_n$ both sides vanish.
   - If $q_k \le t < q_{k+1}$, the $j = k$ term is at least $(1 - P_k)(R_k - t) = \sum_s p_s (q_s - t)_+$. Each of the other $n - 2$ terms is at least $(\bar q - t)_+$ by Jensen. $\square$

   The same argument covers *any* family of threshold quantizers whose thresholds together cover $\{1, \dots, n-1\}$. Hence $a(N, 2, K) \ge 1/\lceil (N-1)/(K-1) \rceil$ `[proved]`, with equality when $(K - 1) \mid (N - 1)$, by item 4. It also applies verbatim to every "$\varphi$-information" $\sum_s p_s\varphi(q_s) - \varphi(\bar q)$ with $\varphi$ convex. The case $N = 3$, i.e. $a(3, 2) = 1/2$, is machine-checked in Lean by a homogeneous form of this argument (see below). There the "hinge" step becomes concavity of $G(u, v) = (u+v)\,h\!\big(\tfrac{v}{u+v}\big)$ along cones.

6. **Local (weak-dependence) regime, all $M$** `[sketch]`. Perturb a fixed configuration, $P_{C|S=s} = P_C + \varepsilon d_s$. To second order, the ratio becomes the fraction $B/V$ of the $\chi^2$-weighted variance $V = \sum_s p_s \|d_s\|^2$ explained by the cells of $f$.
   - For the quantizer $f_A$ that keeps a set $A$ of $K - 1$ symbols as singletons and merges the rest $R$: $B_A = \sum_{a \in A} p_a\|d_a\|^2 + \|\sum_{a\in A} p_a d_a\|^2 / P(R)$.
   - Exactly, $\sum_{|A| = K-1} P(R)\, B_A = \binom{N-2}{K-2} V$ and $\sum_{|A| = K-1} P(R) = \binom{N-1}{K-1}$.
   - Hence $\max_A B_A \ge \frac{K-1}{N-1} V$.

   So no local perturbation, for any $M$ and $K$, beats $(K-1)/(N-1)$. A counterexample to the conjecture would have to come from strong dependence or from non-local limits such as item 4's erasure family.

7. **The $K < M$ generalization behaves differently** `[proved]`. Take $S$ uniform on $\mathbb{Z}_3$ and $C = S + B \bmod 3$ with $B \sim \mathrm{Bern}(1/2)$ independent. Then $I(S;C) = \log_2 3 - 1$. By symmetry every binary quantizer keeps $\log_2 3 - 4/3$, so
   $$a(3, 3, 2) \le \frac{\log_2 3 - 4/3}{\log_2 3 - 1} \approx 0.430 < \tfrac12 = \tfrac{K-1}{N-1}.$$
   Numerical search also gives $a(4, 4, 3) \le 0.643 < 2/3$. So the analogue of the conjecture fails for Abu-Mostafa's Generalization 1 when $K < M$. Strong dependence can beat the local regime there. The Statement concerns only his original $K = M$ case.

8. **Numerical evidence for $M \ge 3$** (computation, not proof). Searches used multi-start Nelder–Mead plus Powell over the softmax-parametrised joint pmf ($30$–$80$ starts per case), maximising over all set partitions into $\le K$ cells. Candidate optima were re-evaluated at 80 digits. Lattice searches also took posteriors on $\tfrac1d$-grids of the simplex ($d = 2, 3, 4, 6$) with weights from a geometric grid. The minima found for $K = M$ were:
   - $(4,3)$: $0.66667$ as $I \to 0$, $0.6708$ with $I \ge 0.01$, $0.6737$ with $I \ge 0.1$, $0.7105$ with $I \ge 0.5$;
   - $(5,4)$: $0.7522$; $(6,5)$: $0.8243$;
   - $(5,3)$: $0.529$; $(6,4)$ lattice: $0.708$; $(6,3)$ lattice: $0.571$.

   No value below $(M-1)/(N-1)$ was found. This is weak evidence only. For $N \ge M + 2$ the optimiser stalls well above $(M-1)/(N-1)$, as it does for $M = 2$, where the infimum is known and is reached only in a double limit. Restricting to $I(S;C) \ge \theta$ (Generalization 2) visibly raises the infimum, e.g. $a(3,2)$ restricted to $I \ge 0.05$ is at most $0.5105$, and restricted to $I \ge 0.3$ at most $0.5640$. These values come from the optimiser and are upper bounds only.


## Verification

- Claim 2 for $N = 3$ and the erasure-family bound in Claim 1 are kernel-checked in Lean (`statement_three_two`, `essentialAvgMI_three_two_le_half`, `half_le_essentialAvgMI_three_two`), standard axioms only, `leanchecker`-replayed.
- The construction table in Claim 1 was computed by exhaustive enumeration of all $K^N$ quantizers in 80-digit decimal arithmetic at $\varepsilon = 10^{-6}$.
- Claim 2 for $N \ge 4$ has not been independently reviewed. Reviewers: the key step is the hinge reduction in the proof of the Theorem.

## Dead ends

- The $K < M$ analogue of the conjecture (Claim 4) is false, so the Statement is restricted to Abu-Mostafa's original $K = M$ case.

## References

- Y. S. Abu-Mostafa, "Essential average mutual information," in T. M. Cover and B. Gopinath (eds.), *Open Problems in Communication and Computation*, Springer, 1987, §3.17, pp. 75–76.
- Y. Bhatt, B. Nazer, O. Ordentlich and Y. Polyanskiy, "Information-distilling quantizers," *IEEE Trans. Inf. Theory* 67(4):2472–2487, 2021 (arXiv:1812.03031).
