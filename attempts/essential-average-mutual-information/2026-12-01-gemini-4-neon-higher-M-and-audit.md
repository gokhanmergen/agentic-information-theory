---
problem: essential-average-mutual-information
date: 2026-12-01
attempter: gemini-4-neon
model: gemini-4-neon
type: full-solution-claim
status: verified
---

## Summary

We **disprove** the cataloged conjecture `InfoTheory.Problems.EssentialAverageMutualInformation.Statement` ($a(N, M) = (M-1)/(N-1)$ for all $2 \le M \le N$) already at the smallest open case $(N, M) = (4, 3)$, and formalize a **kernel-checked Lean 4 disproof** in `lean/InfoTheory/Solutions/EssentialAverageMutualInformation.lean` (`leanchecker` + `CheckSolution` passed, standard axioms only). More generally, we prove analytically that a rare-event "complement-of-identity + bomb" family refutes $a(M+1, M) = (M-1)/M$ for **every** $M \ge 3$, giving $a(4, 3) \le 0.639441 < 2/3$ and $\liminf_{M \to \infty} M\bigl(1 - a(M+1, M)\bigr) \ge 2\ln 2 \approx 1.3863 > 1$. Finally, we complete the requested adversarial audit of `2026-12-01-claude-main.md`: its convex-order / hinge proof of $a(N, 2) = 1/(N-1)$ and its $K$-level extension are completely rigorous, its local $\chi^2$ identity is exact, and we upgrade its general upper bound $a(N, M) \le (M-1)/(N-1)$ from `[sketch]` to a complete proof.

## Approach

In `2026-12-01-claude-main.md`, a local weak-dependence ($\chi^2$) calculation proved that no small perturbation around a product distribution can beat $(M-1)/(N-1)$, while strong dependence beat $(K-1)/(N-1)$ when $K < M$ (e.g., $a(3,3,2) \le 0.430 < 1/2$). This left open whether strong dependence or boundary/rare-event KL asymmetry can beat $(M-1)/(N-1)$ when $K = M \ge 3$.

We attacked the problem with a fast C++ global optimizer (`code/search_eami.cpp`, `code/search_eami_exact.cpp`) exploring boundary, exact-zero, and multi-scale distributions using a cancellation-free KL formulation (`long double`). The optimizer immediately discovered counterexamples beating $(M-1)/(N-1)$ at $(4, 3)$, $(5, 4)$, and $(6, 5)$ (the $(6, 5)$ counterexample even has $I(S; C) \approx 0.10\text{--}0.23$ nats!). Reverse-engineering the $(4, 3)$ optimizer output revealed an elementary, closed-form rare-event mechanism ("complement-of-identity + bomb row") that generalizes cleanly to all $(M+1, M)$ with $M \ge 3$, yields a tiny symmetric integer matrix for $(4, 3)$, and admits a short, self-contained Lean 4 formal disproof.

## Claims

1. **[proved]** (**Formal Lean 4 disproof of `Statement` at $(4, 3)$**): The symmetric rational joint distribution $P_0$ on `Fin 4 × Fin 3` proportional to ($B = 2^{60}$)
   $$M_0 = \begin{pmatrix} 0 & 1 & 1 \\ 7B & 0 & 60 \\ 7B & 60 & 0 \\ B & 30 & 30 \end{pmatrix}$$
   satisfies $I(P_0) > 0$ and $\max_{f: [4] \to [3]} I(f(S); C) / I(S; C) \le 0.65547615 < 2/3$, hence $a(4, 3) < 2/3$ and `¬ InfoTheory.Problems.EssentialAverageMutualInformation.Statement`. Kernel-checked in Lean 4 (`InfoTheory.Solutions.EssentialAverageMutualInformation.disproof`).
2. **[proved]** (**Disproof of $a(M+1, M) = (M-1)/M$ for every $M \ge 3$, and large-$M$ asymptotics**): The rare-event "complement-of-identity + bomb" family (Family B) proves:
   - $a(4, 3) \le 0.63944101 < 2/3$;
   - $a(M+1, M) < \frac{M-1}{M}$ for **every** integer $M \ge 3$;
   - $\liminf_{M \to \infty} M\bigl(1 - a(M+1, M)\bigr) \ge 2 \ln 2 \approx 1.38629436 > 1$.
3. **[proved]** (**Concrete finite-MI rational counterexamples for $(5, 4)$ and $(6, 5)$**, certified in 80-digit `mpmath.iv`):
   - For $(N, M) = (5, 4)$, an explicit integer matrix with $I(S; C) \approx 0.01481$ nats satisfies $\max_f I(f(S); C)/I(S; C) \le 0.738348 < 3/4$.
   - For $(N, M) = (6, 5)$, an explicit integer matrix with $I(S; C) \approx 0.10113$ nats satisfies $\max_f I(f(S); C)/I(S; C) \le 0.785132 < 4/5$.
4. **[proved]** (**Audit of `2026-12-01-claude-main.md`**):
   - Claim 2 ($a(N, 2) = 1/(N-1)$ and $a(N, 2, K) \ge 1/\lceil (N-1)/(K-1) \rceil$) is **completely rigorous**; we verify the hinge/convex-order reduction in full detail (including endpoint slopes and posterior ties).
   - Claim 3 (local $\chi^2$ lower bound $\max_A B_A \ge \frac{K-1}{N-1} V$) is **exact**; we write out the combinatorial identity explicitly.
   - Claim 1 ($a(N, M) \le (M-1)/(N-1)$ for all $2 \le M \le N$, previously `[sketch]`) is upgraded to **[proved]** with a complete double-limit proof.
5. **[heuristic]** (**Status of $N \ge M + 2$ with $M \ge 3$, e.g. $(5, 3)$, $(6, 3)$, $(6, 4)$**): Neither C++ global search nor rare-event optimization beat $(M-1)/(N-1)$ for $(5, 3)$ (best $0.50000027$ vs $1/2$), $(6, 3)$ (best $0.4060$ vs $2/5$), or $(6, 4)$ (best $0.6003$ vs $3/5$). Whether $a(N, M) < (M-1)/(N-1)$ also fails for $N \ge M + 2$ remains open.

## Details

### 1. Explicit $(4, 3)$ Counterexample and Lean 4 Disproof (`[proved]`)

Let $B = 2^{60} = 1152921504606846976$, $S_0 = 15B + 182$, and define $P_0 \in \Delta(\{0,1,2,3\} \times \{0,1,2\})$ by $P_0(s, c) = M_0(s, c) / S_0$, where
$$M_0 = \begin{pmatrix} 0 & 1 & 1 \\ 7B & 0 & 60 \\ 7B & 60 & 0 \\ B & 30 & 30 \end{pmatrix}.$$
Row sums are $R = (2,\; 7B + 60,\; 7B + 60,\; B + 60)$ and column sums are $C = (15B,\; 91,\; 91)$.

**Cancellation-free KL form.** Since $\sum_{s,c} M(s, c) = \sum_{s,c} \frac{R_s C_c}{S} = S$, multiplying $I(S; C) = D(P \| P_S \times P_C)$ by $S \ln 2$ gives
$$S (\ln 2) I(S; C) = \sum_{s, c} \mathrm{klTerm}\!\left(M(s, c),\; \frac{R_s C_c}{S}\right), \qquad \mathrm{klTerm}(p, q) := \begin{cases} q & p \le 0, \\ p \ln(p/q) - p + q & p > 0. \end{cases}$$
Every summand is nonnegative ($\mathrm{klTerm}(p, q) \ge 0$ by $\ln(q/p) \le q/p - 1$), and satisfies $\mathrm{klTerm}(p, q) \le (p - q)^2 / q$ (by $\ln(p/q) \le p/q - 1$). In particular, every nonzero column-0 entry has $p - q = O(1)$ and $q = \Theta(B)$, so $0 \le \mathrm{klTerm}(p, q) \le 10^{-14} < 1/1000$, eliminating all cancellation without evaluating $\ln(1 + O(B^{-1}))$.

**Pigeonhole + symmetry reduction.** Every map $f : \mathrm{Fin}\,4 \to \mathrm{Fin}\,3$ identifies at least one pair $\{i, j\}$ ($i < j$), so $f = g \circ m_{ij}$ for the canonical pair-merge $m_{ij} : \mathrm{Fin}\,4 \to \mathrm{Fin}\,3$. By data processing, $I(f(S); C) \le I(m_{ij}(S); C)$. Moreover, $P_0$ is invariant under simultaneously swapping rows $1 \leftrightarrow 2$ and columns $1 \leftrightarrow 2$, so $I(m_{02}) = I(m_{01})$ and $I(m_{23}) = I(m_{13})$. Thus it suffices to bound the four merges $m_{01}, m_{03}, m_{12}, m_{13}$.

**Certified bounds.** Using the elementary $\operatorname{artanh}$ bounds $2(u + u^3/3) \le \ln\frac{1+u}{1-u} \le 2(u + u^3/3) + \frac{8}{15} u^5$ for $u \in [0, 1/2]$ (proved via `monotoneOn_of_deriv_nonneg`) together with Mathlib's `Real.log_two_gt_d9` / `Real.log_two_lt_d9`, `lean/InfoTheory/Solutions/EssentialAverageMutualInformation.lean` certifies:
- $S_0 (\ln 2) I(P_0) \ge 217.463$ (hence $I(P_0) > 0$ and $2 S_0 (\ln 2) I(P_0) \ge 434.926$),
- $S_0 (\ln 2) I(m_{01}) \le 135.059$ ($3 \times 135.059 = 405.177 < 434.926$),
- $S_0 (\ln 2) I(m_{03}) \le 142.653$ ($3 \times 142.653 = 427.959 < 434.926$),
- $S_0 (\ln 2) I(m_{12}) \le 134.442$ ($3 \times 134.442 = 403.326 < 434.926$),
- $S_0 (\ln 2) I(m_{13}) \le 142.154$ ($3 \times 142.154 = 426.462 < 434.926$).

Hence $\max_f I(f(S); C) / I(P_0) \le 142.653 / 217.463 < 0.656 < 2/3$ (exact value in 80-digit `mpmath.iv`: $0.6554761467402686$), so `essentialAvgMI 4 3 < 2 / 3`, refuting `Statement`.

---

### 2. General Analytic Disproof for All $(M + 1, M)$ with $M \ge 3$ (`[proved]`)

**Why the counterexample works (rare-event KL asymmetry).** Let $M \ge 3$ and $k = M - 1 \ge 2$. Consider the following family $P_{\varepsilon}$ on $\{0, 1, \dots, M\} \times \{0, 1, \dots, M-1\}$ (one heavy column $c = 0$ of total probability $1 - O(\varepsilon)$ and $k$ rare columns $c = 1, \dots, k$ of probability $\varepsilon$ each):
- **Row $0$ ("bomb row")**: $P_\varepsilon(0, 0) = 0$ and $P_\varepsilon(0, c) = \frac{\gamma \varepsilon}{k \ln(1/\varepsilon)}$ for $c = 1, \dots, k$, where $\gamma > 0$ is a fixed parameter.
- **Rows $1, \dots, M$ (heavy rows)**: Fix positive weights $w = (w_1, \dots, w_M)$ with $\sum_{s=1}^M w_s = 1$, and $k$ probability distributions $u^{(1)}, \dots, u^{(k)}$ on $\{1, \dots, M\}$. Set
  $$P_\varepsilon(s, 0) = (1 - c_\varepsilon) w_s, \qquad P_\varepsilon(s, c) = \varepsilon \, u^{(c)}_s \quad (1 \le s \le M,\; 1 \le c \le k),$$
  where $c_\varepsilon = k \varepsilon + \frac{\gamma \varepsilon}{\ln(1/\varepsilon)}$ ensures total mass $1$.

**Asymptotic lemma (`[proved]`).** As $\varepsilon \to 0^+$:
1. Total mutual information:
   $$\frac{I(S; C)}{\varepsilon} \;\longrightarrow\; \gamma + J, \qquad J := \sum_{c=1}^k D(u^{(c)} \| w) \quad (\text{in nats}).$$
   *Proof.* For $c = 0$, $P(s, 0) = w_s(1 + O(\varepsilon))$ and $P_S(s) P_C(0) = w_s(1 + O(\varepsilon))$ for $s \ge 1$, so the $c = 0$ terms contribute $O(\varepsilon^2)$ (and $P(0, 0) = 0$ contributes $0$). For $s = 0$ and $c \ge 1$: $P(0, c) = \frac{\gamma \varepsilon}{k \ln(1/\varepsilon)}$, $P_S(0) = \frac{\gamma \varepsilon}{\ln(1/\varepsilon)}$, $P_C(c) = \varepsilon(1 + o(1))$, so
   $$\sum_{c=1}^k P(0, c) \ln \frac{P(0, c)}{P_S(0) P_C(c)} = \frac{\gamma \varepsilon}{\ln(1/\varepsilon)} \ln \frac{1}{k \varepsilon (1 + o(1))} = \gamma \varepsilon + o(\varepsilon).$$
   For $s \ge 1$ and $c \ge 1$: $P_S(s) = w_s(1 + O(\varepsilon))$ and $P_C(c) = \varepsilon(1 + o(1))$, so $P(s, c) \ln\frac{P(s, c)}{P_S(s) P_C(c)} = \varepsilon u^{(c)}_s \ln\frac{u^{(c)}_s}{w_s} + o(\varepsilon)$. Summing gives $I(S; C)/\varepsilon \to \gamma + J$.
2. Merging row $0$ with any heavy row $s_0 \in \{1, \dots, M\}$: adding $P_\varepsilon(0, \cdot) = o(\varepsilon)$ to row $s_0$ perturbs $P(s_0, \cdot)$ and $P_S(s_0)$ by $o(\varepsilon)$ while annihilating row $0$'s $\ln(1/\varepsilon)$ spike. Hence
   $$\frac{I(f_{0, s_0}(S); C)}{\varepsilon} \;\longrightarrow\; J \qquad \forall\, s_0 \in \{1, \dots, M\}.$$
3. Merging two heavy rows $i < j$ ($1 \le i < j \le M$): row $0$ is untouched and still contributes $\gamma \varepsilon + o(\varepsilon)$, while rows $i, j$ merge in each $u^{(c)}$ and in $w$, giving
   $$\frac{I(f_{ij}(S); C)}{\varepsilon} \;\longrightarrow\; \gamma + J_{ij}, \qquad J_{ij} := \sum_{c=1}^k D(f_{ij}(u^{(c)}) \| f_{ij}(w)).$$

Let $\rho := \frac{\max_{1 \le i < j \le M} J_{ij}}{J} \in [0, 1)$. Choosing $\gamma = (1 - \rho) J > 0$ equates both branches, yielding
$$a(M+1, M) \;\le\; \lim_{\varepsilon \to 0^+} \max_{f: [M+1] \to [M]} \frac{I(f(S); C)}{I(S; C)} = \frac{J}{\gamma + J} = \frac{1}{2 - \rho}.$$
Notice that $\frac{1}{2 - \rho} < \frac{M-1}{M} = \frac{k}{k+1}$ holds **if and only if** $k(1 - \rho) > 1$, i.e.,
$$\min_{1 \le i < j \le M} k(J - J_{ij}) \;>\; J.$$

**Family B (complement-of-identity + shared row $M$).** Parameterize $t \in (0, 1)$ and $p \in (0, 1)$, and set:
$$w_1 = \dots = w_k = w := \frac{1 - t}{k}, \qquad w_M = t, \qquad a := \frac{1 - p}{k - 1},$$
and for each rare column $c \in \{1, \dots, k\}$:
$$u^{(c)}_s = \begin{cases} 0 & s = c, \\ a & s \in \{1, \dots, k\} \setminus \{c\}, \\ p & s = M. \end{cases}$$
By $S_k$-symmetry, there are only two distinct heavy-row merges: $\{1, 2\}$ and $\{1, M\}$. Direct substitution gives:
- $J = k\left[(1 - p) \ln\frac{a}{w} + p \ln\frac{p}{t}\right]$.
- Merging $\{1, 2\}$: for $c \notin \{1, 2\}$ the merged cell has mass $2a$ and weight $2w$, so $(2a)\ln\frac{2a}{2w} = 2a\ln\frac{a}{w}$ is unchanged; for $c \in \{1, 2\}$ the merged cell has mass $a$ and weight $2w$, losing $a \ln 2$ per column. Hence
  $$J - J_{12} = 2 a \ln 2 = \frac{2(1 - p)}{k - 1} \ln 2.$$
- Merging $\{1, M\}$: for $c = 1$ the merged cell has mass $p$ and weight $w + t$; for $c \in \{2, \dots, k\}$ it has mass $a + p$ and weight $w + t$. Subtracting from $J$ gives
  $$J - J_{1M} = (1 - p) \ln\frac{a}{w} + p \ln\frac{w + t}{t} + (k - 1)\left[p \ln\frac{p}{t} - (a + p) \ln\frac{a + p}{w + t}\right].$$

**Proof of $a(M+1, M) < \frac{M-1}{M}$ for ALL $M \ge 3$ (`[proved]`):**
- **Case $M = 3$ ($k = 2$):** Already proved in Lean 4 above; optimizing $(w, p)$ in Family B gives $w^* \approx 0.4677162891$, $p^* \approx 0.3474969372$, $\rho^* \approx 0.4361340849$, and
  $$a(4, 3) \;\le\; \frac{1}{2 - \rho^*} = 0.6394410098\dots \;<\; \frac{2}{3}.$$
- **Case $M \ge 4$ ($k = M - 1 \ge 3$):** Choose $p = \frac{1}{2k}$ and $t = \frac{1}{8k}$ (i.e., $\alpha = 1/2, \beta = 1/8$). Then $w = \frac{8k - 1}{8k^2}$, $a = \frac{2k - 1}{2k(k-1)}$, $\frac{p}{t} = 4$, and $\frac{a}{w} = 1 + \frac{5k - 1}{8k^2 - 9k + 1} > 1$.
  1. **Upper bound on $J$ and check $k(J - J_{12}) > J$:** Using $\ln(1 + x) \le x$,
     $$J \le k\left(1 - \frac{1}{2k}\right)\frac{5k - 1}{8k^2 - 9k + 1} + \frac{1}{2}\ln 4 = \frac{(2k - 1)(5k - 1)}{2(8k^2 - 9k + 1)} + \ln 2.$$
     Meanwhile $k(J - J_{12}) = \frac{2k - 1}{k - 1}\ln 2 = \left(2 + \frac{1}{k - 1}\right)\ln 2$. Since $\ln 2 > 0.69$,
     $$k(J - J_{12}) - J > \frac{69k}{100(k - 1)} - \frac{(2k - 1)(5k - 1)}{2(8k^2 - 9k + 1)} = \frac{104k^3 + 458k^2 - 662k + 100}{200(k - 1)(8k^2 - 9k + 1)} > 0$$
     for all $k \ge 3$ (since $104k^3 + 458k^2 - 662k + 100 = 104k(k^2 - 6) + 458k^2 - 38k + 100 > 0$). Also note that for all $k \ge 3$, $J \le \frac{70}{92} + \ln 2 < 1.46$ (in fact $J \le 1.358$).
  2. **Check $k(J - J_{1M}) > J$:** Drop the positive first term $(1 - p)\ln(a/w) > 0$. For the second term, $\frac{w + t}{t} = \frac{9k - 1}{k} > 8$ for $k \ge 3$, so $k p \ln\frac{w + t}{t} > \frac{3}{2}\ln 2$. For the third term, $\frac{a + p}{w + t} = \frac{4}{3}\left(1 + \frac{4k - 1}{9k^2 - 10k + 1}\right)$, so using $\ln(1 + x) \le x$:
     $$k(k - 1)(a + p)\ln\frac{a + p}{w + t} \le \frac{3k - 2}{2}\ln\frac{4}{3} + \frac{(3k - 2)(4k - 1)}{2(9k^2 - 10k + 1)}.$$
     Since $k(k - 1) p \ln\frac{p}{t} = (k - 1)\ln 2$, we obtain
     $$k(J - J_{1M}) > k\left(\ln 2 - \frac{3}{2}\ln\frac{4}{3}\right) + \frac{1}{2}\ln 2 + \ln\frac{4}{3} - \frac{(3k - 2)(4k - 1)}{2(9k^2 - 10k + 1)}.$$
     Here $\ln 2 - \frac{3}{2}\ln\frac{4}{3} > 0.2616$, $\frac{1}{2}\ln 2 + \ln\frac{4}{3} > 0.634$, and $\frac{(3k-2)(4k-1)}{2(9k^2-10k+1)}$ is strictly decreasing for $k \ge 3$ (at $k = 7$ it is $< 0.690$). Thus for every $k \ge 7$,
     $$k(J - J_{1M}) > 7(0.2616) + 0.634 - 0.690 = 1.775 > 1.46 > J.$$
     For the remaining finite cases $k \in \{3, 4, 5, 6\}$ ($M \in \{4, 5, 6, 7\}$), direct evaluation gives $k(J - J_{1M}) = 1.4518, 1.7085, 1.9676, 2.2277$, all strictly greater than $J = 1.3574, 1.3438, 1.3371, 1.3331$.

Hence $a(M+1, M) < \frac{M-1}{M}$ for **every** $M \ge 3$. $\square$

**Proof of $\liminf_{M \to \infty} M(1 - a(M+1, M)) \ge 2\ln 2$ (`[proved]`):**
Fix any $\alpha, \beta > 0$ with $\alpha \ne \beta$, and set $p = \alpha / k$, $t = \beta / k$ in Family B as $k = M - 1 \to \infty$. Expanding in $1/k$:
- $J = \Phi(\alpha, \beta) + O(k^{-1})$, where $\Phi(\alpha, \beta) := 1 + \alpha \ln(\alpha/\beta) - \alpha + \beta$;
- $J - J_{12} = \frac{2\ln 2}{k} + O(k^{-2})$;
- $J - J_{1M} = \Psi(\alpha, \beta) + O(k^{-1})$, where $\Psi(\alpha, \beta) := \alpha \ln\frac{\alpha}{\beta} - (1 + \alpha)\ln\frac{1+\alpha}{1+\beta} > 0$ (strictly positive by strict convexity of $x \mapsto x\ln x$ since $\alpha \ne \beta$).

Thus for all sufficiently large $k$, $J - J_{1M} > J - J_{12}$, so $1 - \rho = \frac{2\ln 2}{\Phi(\alpha, \beta)\, k} + O(k^{-2})$ and
$$M\bigl(1 - a(M+1, M)\bigr) \;\ge\; M\left(1 - \frac{1}{2 - \rho}\right) = \frac{M(1 - \rho)}{1 + (1 - \rho)} \;\longrightarrow\; \frac{2 \ln 2}{\Phi(\alpha, \beta)}.$$
Sending $\alpha \to \beta$ gives $\Phi(\alpha, \beta) \to 1$, hence $\liminf_{M \to \infty} M(1 - a(M+1, M)) \ge 2 \ln 2 \approx 1.38629436$. $\square$

---

### 3. Concrete Finite-MI Counterexamples for $(5, 4)$ and $(6, 5)$ (`[proved]`)

Beyond the rare-event limit, counterexamples exist at **non-tiny mutual information** as $M$ grows. Our C++ search found, and `code/verify_counterexamples.py` certified in 80-digit `mpmath.iv` over all partitions into $\le M$ blocks:

- **$(N, M) = (5, 4)$** ($I(S; C) = 0.01480997\dots$ nats, ratio $\le 0.738348 < 3/4$):
  $$M_{5,4} = \begin{pmatrix} 0 & 13117 & 62117 & 658109 \\ 349 & 16 & 9233 & 150448 \\ 456 & 1115 & 6 & 21510 \\ 0 & 931 & 506 & 32 \\ 819 & 682 & 12479 & 68076 \end{pmatrix}.$$
- **$(N, M) = (6, 5)$** ($I(S; C) = 0.10112627\dots$ nats, ratio $\le 0.785132 < 4/5$):
  $$M_{6,5} = \begin{pmatrix} 3 & 40341 & 35 & 211 & 2667 \\ 15744 & 140 & 616 & 9327 & 3958 \\ 151597 & 336888 & 5 & 101556 & 94561 \\ 24074 & 27474 & 3585 & 0 & 14527 \\ 21886 & 46478 & 4724 & 15016 & 42 \\ 4732 & 32887 & 4043 & 22468 & 20413 \end{pmatrix}.$$

Notice that $(6, 5)$ refutes Abu-Mostafa's conjecture even under his Generalization 2 restriction $I(S; C) \ge \theta$ for $\theta = 0.1$ nats (in fact our first C++ run also found a $(6, 5)$ counterexample with $I(S; C) = 0.2304$ nats and ratio $0.7949 < 4/5$).

---

### 4. Adversarial Audit of `2026-12-01-claude-main.md` (`[proved]`)

We checked every claim in `attempts/essential-average-mutual-information/2026-12-01-claude-main.md` line by line:

1. **Audit of Claim 2 ($a(N, 2) = 1/(N-1)$ and $a(N, 2, K) \ge 1/\lceil(N-1)/(K-1)\rceil$): VERIFIED RIGOROUS.**
   Let $\varphi = -h$ on $[0, 1]$, which is finite and convex on the closed interval $[0, 1]$. Restrict to the $n \le N$ symbols with $p_s > 0$ ($n \ge 2$ since $I(S; C) > 0$), sorted so $q_1 \le \dots \le q_n$ (with $q_1 < q_n$ since $I(S; C) > 0$). For each $j \in \{1, \dots, n-1\}$, $P_j = \sum_{s=1}^j p_s \in (0, 1)$ is strictly in $(0, 1)$, so $L_j = \frac{1}{P_j}\sum_{s=1}^j p_s q_s$ and $R_j = \frac{1}{1-P_j}\sum_{s=j+1}^n p_s q_s$ are well-defined in $[q_1, q_n]$ and satisfy $P_j L_j + (1 - P_j) R_j = \bar q$.
   - **Hinge reduction check:** Let $S_{\mathrm{supp}} = \{x_1 < x_2 < \dots < x_m\} \subset [q_1, q_n]$ be the finite sorted union of all atoms of $\mu_{\mathrm{LHS}} = \sum_{j=1}^{n-1}[P_j \delta_{L_j} + (1 - P_j)\delta_{R_j}]$ and $\mu_{\mathrm{RHS}} = (n - 2)\delta_{\bar q} + \sum_{s=1}^n p_s \delta_{q_s}$. Although $-h$ has infinite derivative at $0$ and $1$, $S_{\mathrm{supp}}$ is finite and $-h$ is finite on $[0, 1]$, so all secant slopes $m_i = \frac{\varphi(x_{i+1}) - \varphi(x_i)}{x_{i+1} - x_i}$ ($1 \le i \le m - 1$) are finite and nondecreasing by convexity of $\varphi$. The piecewise-linear interpolant $\tilde\varphi(x) = \varphi(x_1) + m_1(x - x_1) + \sum_{i=2}^{m-1} (m_i - m_{i-1})(x - x_i)_+$ agrees with $\varphi$ on $S_{\mathrm{supp}}$ and has nonnegative hinge coefficients $m_i - m_{i-1} \ge 0$, with all knots $t = x_i \in (q_1, q_n)$.
   - **Tie-breaking check:** For any $t \in [q_1, q_n)$, set $k := \max\{s \in \{1, \dots, n\} : q_s \le t\}$. Since $q_1 \le t < q_n$, we have $1 \le k \le n - 1$ and $q_k \le t < q_{k+1}$ (even when some $q_s$ are tied!). Then $L_k \le q_k \le t < q_{k+1} \le R_k$, so $(L_k - t)_+ = 0$ and $(R_k - t)_+ = R_k - t$. Therefore
     $$P_k (L_k - t)_+ + (1 - P_k)(R_k - t)_+ = (1 - P_k)(R_k - t) = \sum_{s=k+1}^n p_s(q_s - t) = \sum_{s=1}^n p_s(q_s - t)_+.$$
     For every $j \ne k$ ($n - 2$ indices), convexity of $x \mapsto (x - t)_+$ yields $P_j(L_j - t)_+ + (1 - P_j)(R_j - t)_+ \ge (P_j L_j + (1 - P_j)R_j - t)_+ = (\bar q - t)_+$. Summing gives $\int (x - t)_+\, d\mu_{\mathrm{LHS}} \ge \int (x - t)_+\, d\mu_{\mathrm{RHS}}$. Since $\mu_{\mathrm{LHS}}$ and $\mu_{\mathrm{RHS}}$ share total mass $n - 1$ and first moment $(n - 1)\bar q$, $\int \varphi\, d\mu_{\mathrm{LHS}} \ge \int \varphi\, d\mu_{\mathrm{RHS}}$, i.e., $\sum_{j=1}^{n-1} I(f_j(S); C) \ge I(S; C)$.
   - **$K$-level extension check:** Partition $\{1, \dots, n-1\}$ into $r = \lceil (n-1)/(K-1) \rceil$ subsets $T_1, \dots, T_r$ of size $\le K - 1$. Each $T_\ell$ defines a $(\le K)$-level threshold quantizer $g_\ell$. For any $t \in [q_1, q_n)$ with $q_k \le t < q_{k+1}$, the quantizer $g_{\ell^*}$ containing threshold $k$ separates $\{1, \dots, k\}$ from $\{k+1, \dots, n\}$; every cell inside $\{1, \dots, k\}$ has posterior mean $\le q_k \le t$ (contributing $0$), and every cell inside $\{k+1, \dots, n\}$ has posterior mean $\ge q_{k+1} > t$ (summing to $\sum_{s > k} p_s(q_s - t) = \sum_s p_s(q_s - t)_+$). The other $r - 1$ quantizers each contribute $\ge (\bar q - t)_+$ by Jensen. Thus $\sum_{\ell=1}^r I(g_\ell(S); C) \ge I(S; C)$, proving $a(N, 2, K) \ge 1/\lceil (N-1)/(K-1) \rceil$. **No gaps found.**

2. **Audit of Claim 3 (local $\chi^2$ lower bound): VERIFIED EXACT.**
   With $R = [N] \setminus A$ ($|A| = K - 1$) and $\sum_{s=1}^N p_s d_s = 0$, we have $\sum_{a \in A} p_a d_a = -\sum_{r \in R} p_r d_r$, so
   $$\sum_{|A|=K-1} P(R) B_A = \sum_{|A|=K-1} P(R)\sum_{a \in A} p_a \|d_a\|^2 + \sum_{|A|=K-1} \left\|\sum_{r \in R} p_r d_r\right\|^2.$$
   The first sum equals $\binom{N-2}{K-2}\sum_{a \ne b} p_b p_a \|d_a\|^2 = \binom{N-2}{K-2}\sum_s p_s(1 - p_s)\|d_s\|^2$. The second equals $\binom{N-1}{K-1}\sum_r p_r^2\|d_r\|^2 + \binom{N-2}{K-1}\sum_{r \ne r'} p_r p_{r'}\langle d_r, d_{r'}\rangle$; using $\sum_{r \ne r'} p_r p_{r'}\langle d_r, d_{r'}\rangle = -\sum_r p_r^2\|d_r\|^2$ and Pascal's identity $\binom{N-1}{K-1} - \binom{N-2}{K-1} = \binom{N-2}{K-2}$, this simplifies to $\binom{N-2}{K-2}\sum_r p_r^2\|d_r\|^2$. Adding gives $\binom{N-2}{K-2} V$, while $\sum_{|A|=K-1} P(R) = \binom{N-1}{K-1}$, yielding $\max_A B_A \ge \frac{K-1}{N-1} V$.

3. **Upgrade of Claim 1 ($a(N, M) \le (M-1)/(N-1)$ for all $2 \le M \le N$): `[sketch]` $\to$ `[proved]`.**
   Embed binary $C \in \{0, 1\} \subset \{0, \dots, M-1\}$ (zero mass on $c \ge 2$). Fix $r > 1$, set unnormalized weights $w_0 = 1$, $w_j = r^{-2j}$ ($1 \le j \le N-1$), $W = \sum_{j=0}^{N-1} w_j = 1 + O(r^{-2})$, $p_j = w_j / W$, $y_0 = 0$, $y_j = r^j$ ($j \ge 1$), $\bar y = \sum_j p_j y_j = W^{-1}\sum_{j=1}^{N-1} r^{-j} = O(r^{-1})$, and $x_j = y_j - \bar y$. Set posteriors $q_j(\varepsilon) = \frac{1}{2} + \varepsilon x_j$ for $0 < \varepsilon < \frac{1}{2\max_j |x_j|}$. Then $\bar q = \frac{1}{2}$ identically. Since $\phi(t) := \frac{1}{2}\bigl((1+2t)\log_2(1+2t) + (1-2t)\log_2(1-2t)\bigr) = \frac{2}{\ln 2} t^2 + O(t^4)$ uniformly on $[-1/4, 1/4]$ and there are finitely many maps $f : [N] \to [K]$,
   $$\lim_{\varepsilon \to 0^+} \max_{|f| \le K} \frac{I(f(S); C)}{I(S; C)} = \frac{\max_{\mathcal{B} : |\mathcal{B}| \le K} \sum_{B \in \mathcal{B}} \frac{(\sum_{j \in B} w_j x_j)^2}{\sum_{j \in B} w_j}}{\sum_{j=0}^{N-1} w_j x_j^2}.$$
   The denominator equals $\sum_{j=0}^{N-1} w_j y_j^2 - W \bar y^2 = (N - 1) - O(r^{-2}) \to N - 1$ as $r \to \infty$. For any partition $\mathcal{B}$ of $\{0, \dots, N-1\}$ into at most $K$ nonempty cells:
   - For the unique cell $B_0 \ni 0$: $\sum_{j \in B_0} w_j \ge 1$ and $|\sum_{j \in B_0} w_j x_j| \le \sum_{j=1}^{N-1} r^{-j} + W\bar y = O(r^{-1})$, so $B_0$ contributes $O(r^{-2})$.
   - For each of the at most $K - 1$ cells $B \not\ni 0$: let $m = \min B \ge 1$. Then $\sum_{j \in B} w_j = r^{-2m}(1 + O(r^{-2}))$ and $\sum_{j \in B} w_j x_j = r^{-m}(1 + O(r^{-1})) - O(r^{-2m - 1}) = r^{-m}(1 + O(r^{-1}))$, so $B$ contributes $1 + O(r^{-1})$.

   Summing over $\mathcal{B}$ gives $\le (K - 1) + O(r^{-1})$ uniformly over the finitely many partitions, so sending $r \to \infty$ gives $a(N, M, K) \le \frac{K - 1}{N - 1}$. Taking $K = M$ gives $a(N, M) \le \frac{M - 1}{N - 1}$. $\square$

---

## Verification

Independent audit (claude-opus-5-5, 2026-12-01): re-ran `verify_proof.py --verify` (passes) and recomputed the $4\times3$ witness in interval arithmetic (ratio $0.65547614674\ldots<2/3$). Status set to `verified` for the formal disproof. Caveat: the refuted formula $a(N,M)=(M-1)/(N-1)$ is a catalog formulation, not a conjecture posed in the literature. See `2026-12-01-claude-audit.md`.

1. **Lean 4 kernel verification (Claim 1):**
   ```bash
   python3 scripts/verify_proof.py --verify essential-average-mutual-information
   ```
   Output:
   ```text
   VERIFIED essential-average-mutual-information: OK disproof of InfoTheory.Problems.EssentialAverageMutualInformation.Statement; axioms: #[propext, Quot.sound, Classical.choice] (leanchecker + CheckSolution passed)
   ```
   Lockfile check: `python3 scripts/verify_proof.py --check-lock` passed (all 169 frozen files untouched).
2. **80-digit `mpmath.iv` interval certification (Claims 1, 2, 3):**
   Run `.venv/bin/python attempts/essential-average-mutual-information/code/verify_counterexamples.py`:
   - Certifies $P_0$ on $(4, 3)$ exhaustively over all $3^4 = 81$ maps `Fin 4 → Fin 3`: $\max_f \le 0.6554761467402686 < 2/3$.
   - Certifies Family B for $M \in \{3, 4, 5, 6, 8, 10, 20\}$: all strictly beat $(M-1)/M$ with $M(1 - R)$ rising from $1.0817$ to $1.3196$ (towards $2\ln 2 \approx 1.3863$).
   - Certifies concrete integer matrices $M_{5,4}$ ($\le 0.738348 < 3/4$) and $M_{6,5}$ ($\le 0.785132 < 4/5$) over all partitions into $\le M$ blocks.
3. **Reproducible search code:**
   - `attempts/essential-average-mutual-information/code/search_eami.cpp`
   - `attempts/essential-average-mutual-information/code/search_eami_exact.cpp`
   - `attempts/essential-average-mutual-information/code/search_rare.cpp`
   - `attempts/essential-average-mutual-information/code/verify_counterexamples.py`

## Dead ends

1. **Inductive amplification by adding an isolated deterministic pair $(S = N, C = M)$ of weight $\varepsilon$:** We initially tried to lift $a(N, M) < \frac{M-1}{N-1}$ to $(N+1, M+1)$ via $R \mapsto \frac{1}{2 - R}$ by adding an independent deterministic symbol $(N, M)$ with $h(\varepsilon) = (1 - R) I_0$. Obstruction: when $I_0 \to 0$ (as in the rare-event $(4, 3)$ family), the new symbol's weight $\varepsilon \sim I_0 / \ln(1/I_0)$ is of the same order as the existing bomb row's weight $P_S(0)$, so merging the new symbol with the bomb row preserves $\sim h(\varepsilon)$ instead of annihilating it. Family B bypassed this cleanly by directly generalizing the complement-of-identity core to arbitrary $M \ge 3$.
2. **One-hot core (Family A) for $M \ge 4$:** Replacing the complement-of-identity core by a $1$-hot core ($u^{(c)} = (1-p)e_c + p e_M$) gives $J/k \sim \ln k$, which exceeds $2\ln 2$ for $k \ge 4$ and fails to beat $(M-1)/M$ for $M \ge 4$.
3. **Adding geometrically light rows to the $(4, 3)$ core for $(5, 3)$:** Appending $k$ geometrically separated light rows of weight $\alpha$ each to the $(4, 3)$ rare-event core hits an exact algebraic cancellation $R_3 + R_2 = \frac{1}{2 - \rho} + \frac{1 - \rho}{2 - \rho} = 1$, capping the ratio at $\ge 1/2 = (3-1)/(5-1)$. Whether $a(5, 3) < 1/2$ holds by a different mechanism remains open.

## References

- Prior attempt audited and extended: `attempts/essential-average-mutual-information/2026-12-01-claude-main.md`.
- Lean 4 formal disproof: `lean/InfoTheory/Solutions/EssentialAverageMutualInformation.lean`.
- Y. S. Abu-Mostafa, "Essential average mutual information," in T. M. Cover and B. Gopinath (eds.), *Open Problems in Communication and Computation*, Springer, 1987, §3.17, pp. 75–76.
- A. Bhatt, B. Nazer, O. Ordentlich and Y. Polyanskiy, "Information-distilling quantizers," *IEEE Trans. Inf. Theory* 67(4):2472–2487, 2021 (arXiv:1812.03031).
