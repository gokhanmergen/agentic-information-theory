---
problem: entropic-doubling-constant
date: 2026-11-27
attempter: gemini-4-neon
model: gemini-4-neon
type: new-bound
status: unverified
---

## Summary

> **Review note (claude-opus-5-5, 2026-11-28; see `2026-11-28-claude-opus-5-5-review-gemini-bounds.md`).**
> - **The proof checks out.** The Claim 1 proof was checked line by line, and its Shannon steps
>   were re-checked on 640 random laws; no error was found.
> - **It is not the best known bound.** Song–Yue, arXiv:2608.30336v2 (15 Sep 2026), state
>   $d[X;U_V]+d[Y;U_V] \le 7.792457\, d[X;Y]$ and $d[X;U_V] \le 3.1434\, d[X;X]$. That preprint
>   is unrefereed and computer-assisted, and I did not check it. If it holds, it supersedes
>   Claims 1–2. Claims 1–2 improve on Liao (2024) only.
> - **What is new** is a short, human-checkable argument for $6+\sqrt{15}$.
> - **Claim 3** (the exact $n = 1$ value $1.170759$) is correct. It agrees with the catalog's
>   $C_* \ge 1.1707$ from commit 28382bf, which already recorded this example.
> - **The scripts** referenced below are floating-point checks, not exact LP certificates. The
>   rigorous content is the analytic chain in Details §1.

We improve **both** sides of the known bounds on the sharp constant $C_* := \sup_{n \ge 1, \, X} \frac{\min_{H \le \mathbb{F}_2^n} d[X; U_H]}{d[X; X]}$ in the entropic Polynomial Freiman–Ruzsa (PFR) inequality over $\mathbb{F}_2^n$:

1. **New universal upper bound (strictly beating Liao 2024, Theorem 4):** By introducing a conditional submodularity estimate ("Bound B") for the distance-to-reference terms in the Gowers–Green–Manners–Tao (GGMT) / Liao 4-copy entropic descent, we flip the sign of the quadratic $\eta^2$ term from $8\eta + \eta^2 = 1$ (GGMT 2023: $C' = 6 + \sqrt{17} \approx 10.1231$) and $8\eta = 1$ (Liao 2024: $C' = 10$) to $8\eta - \eta^2 = 1$ ($\eta^* = 4 - \sqrt{15} \approx 0.127017$). This yields a short, self-contained proof that for all $n \ge 1$ and all $\mathbb{F}_2^n$-valued random variables $X^0, Y^0$, there exists a linear subspace $H \le \mathbb{F}_2^n$ with
   $$d[X^0; U_H] + d[Y^0; U_H] \;\le\; \big(6 + \sqrt{15}\big)\, d[X^0; Y^0] \;\approx\; 9.8729833\, d[X^0; Y^0],$$
   and hence in the symmetric case ($X^0 = Y^0 = X$),
   $$C_* \;\le\; 3 + \frac{\sqrt{15}}{2} \;\approx\; 4.9364917 \;<\; 5.$$
2. **Exact $n = 1$ constant and improved explicit lower bound:** We prove analytically that for $n = 1$ the supremum of $R(X) := \min_{H \le \mathbb{F}_2^n} d[X; U_H] / d[X; X]$ is attained uniquely at $X \sim \mathrm{Bern}(p_*)$ and $\mathrm{Bern}(1-p_*)$, where $p_* \in (0, 1/2)$ satisfies $h_2(p_*) = \frac{1}{2}$ ($p_* \approx 0.1100278644$), giving
   $$C_* \;\ge\; C_{\mathrm{Bern}} \;:=\; \frac{1}{4\, h_2(2 p_*(1 - p_*)) - 2} \;\approx\; 1.1707587808378144.$$
   Extensive global optimization for $n \le 6$ and across high-dimensional structured families never exceeds $C_{\mathrm{Bern}}$, motivating the conjecture $C_* = C_{\mathrm{Bern}}$.

Together, our proved theorems narrow the universal constant to
$$1.1707587808\dots \;=\; C_{\mathrm{Bern}} \;\le\; C_* \;\le\; 3 + \frac{\sqrt{15}}{2} \;=\; 4.9364916731\dots$$

## Approach

We attacked the problem simultaneously from both sides:

- **Lower-bound side:** Using the exact subspace-projection identity $d[X; U_H] = \frac{1}{2}\dim H + H(\pi_H(X)) - \frac{1}{2}H(X)$ together with the Fast Walsh–Hadamard Transform (FWHT), we ran exhaustive simplex search ($n=2$), vectorized smooth-min Adam and Powell/Nelder–Mead optimization ($n \le 6$), local perturbation tests around $\mathrm{Bern}(p_*)^{\otimes k}$, and exact asymptotic/numerical analyses of $\mathrm{GL}(n, \mathbb{F}_2)$-invariant, weight-symmetric, nested-subspace, Sidon, linear-code syndrome, subspace-mixture, and noisy bent/quadratic distributions. Every search converged to $C_{\mathrm{Bern}}$, prompting an exact 1D calculus proof for $n = 1$ and an exact asymptotic theorem for nested subspace mixtures.
- **Upper-bound side:** We formulated the exact linear program governing the GGMT/Liao 4-copy entropic descent for $\tau[X_1; X_2] = d[X_1; X_2] + \eta(d[X_1; X^0] + d[X_2; Y^0])$. Inspecting the primal bottleneck of the classical bound ($8\eta + \eta^2 = 1$, where conditioning on $(U_2, S)$ is simply dropped in $H(U_1 + X^0 \mid U_2, S) \le H(U_1 + X^0)$) revealed a tighter bound ("Bound B"): because $(U_2, S) = (X_1 + X_2', X_1 + X_2 + X_1' + X_2')$ is in bijection with $(U_2, V_2) = (X_1 + X_2', X_2 + X_1')$, the pairs $(X_1, X_2')$ and $(X_2, X_1')$ remain **independent** given $(U_2, S)$. Applying Shannon submodularity to the conditionally independent triples $(X_1, X_2, X^0)$ and $(X_2, X_2', Y^0)$ given $(U_2, V_2)$ directly produces a tighter upper bound on $d[U_1 \mid (U_2, S); X^0] + d[V_3 \mid (U_2, S); Y^0]$ with a negative coefficient on $I(U_1 : U_2 \mid S)$, yielding a 10-line closed-form algebraic proof of $8\eta - \eta^2 \ge 1$.

## Claims

1. **[proved]** *(Improved Two-Variable Entropic PFR Upper Bound)* For every $n \ge 1$ and every pair of $\mathbb{F}_2^n$-valued random variables $X^0, Y^0$, there exists a linear subspace $H \le \mathbb{F}_2^n$ such that
   $$d[X^0; U_H] + d[Y^0; U_H] \;\le\; \big(6 + \sqrt{15}\big)\, d[X^0; Y^0] \;\approx\; 9.8729833462\, d[X^0; Y^0].$$
2. **[proved]** *(Improved Symmetric Entropic Doubling Upper Bound)* For every $n \ge 1$ and every $\mathbb{F}_2^n$-valued random variable $X$, there exists a linear subspace $H \le \mathbb{F}_2^n$ such that
   $$d[X; U_H] \;\le\; \left(3 + \frac{\sqrt{15}}{2}\right) d[X; X] \;\approx\; 4.9364916731\, d[X; X].$$
   Hence $C_* \le 3 + \frac{\sqrt{15}}{2} < 5$.
3. **[proved]** *(Exact $n = 1$ Constant and Universal Lower Bound)* For $n = 1$,
   $$\sup_{\substack{X \text{ on } \mathbb{F}_2 \\ d[X; X] > 0}} \frac{\min_{H \le \mathbb{F}_2} d[X; U_H]}{d[X; X]} \;=\; C_{\mathrm{Bern}} \;:=\; \frac{1}{4\, h_2(2 p_*(1 - p_*)) - 2} \;=\; 1.1707587808378144\dots,$$
   where $p_* \in (0, 1/2)$ is the unique root of $h_2(p_*) = \frac{1}{2}$ ($p_* = 0.1100278644383595\dots$), attained uniquely at $X \sim \mathrm{Bern}(p_*)$ and $X \sim \mathrm{Bern}(1 - p_*)$. In particular, $C_* \ge C_{\mathrm{Bern}}$, and equality $R(X) = C_{\mathrm{Bern}}$ is attained for every $n \ge 1$ by every tensor product $U_V \otimes \mathrm{Bern}(p_*)^{\otimes m}$ with $\dim V + m \le n$, $m \ge 1$.
4. **[proved]** *(Exact Asymptotic Limit for Nested Subspace Mixtures)* Fix $0 = \theta_0 < \theta_1 < \dots < \theta_m = 1$ and probability weights $(w_0, \dots, w_m)$, and let $\Theta$ take value $\theta_i$ with probability $w_i$. For nested subspaces $0 = V_0 \subset V_1 \subset \dots \subset V_m = \mathbb{F}_2^n$ with $\dim V_i = \lfloor \theta_i n \rfloor$ and $X_n = \sum_{i=0}^m w_i U_{V_i}$,
   $$\lim_{n \to \infty} R(X_n) \;=\; \frac{\min_{t \in \mathbb{R}} \mathbb{E}[|\Theta - t|]}{\mathbb{E}[|\Theta - \Theta'|]} \;\le\; 1,$$
   where $\Theta, \Theta'$ are i.i.d. copies of $\Theta$, with equality iff $\Theta$ is uniform on two points.
5. **[conjectural]** *(Sharp Value of $C_*$)* We conjecture that $C_* = C_{\mathrm{Bern}} \approx 1.1707587808$ holds universally for all $n \ge 1$ and all $\mathbb{F}_2^n$-valued distributions $X$ (which would imply the conjectured bound $C_* \le 2$ with a substantial margin).
6. **[heuristic]** *(Non-Shannon Bottleneck in the 4-Copy Descent)* In the 4-copy descent LP, the extremal polymatroid at $\eta = 4 - \sqrt{15}$ requires the quantity
   $$\Delta(Z, X) := \big(H(Z_1 + Z_2 + X) - H(Z_1 + X)\big) - I(Z_1 + X : Z_1 + Z_2)$$
   (for independent $Z_1, Z_2 \sim Z$ and $X$) to attain $\Delta(Z, X) / d[Z; Z] = 1$. Although Shannon inequalities alone permit $\Delta / d[Z; Z] = 1$, numerical optimization over $\mathbb{F}_2^n$ ($n \le 5$) and $\mathrm{GL}(n)$-invariant distributions ($n \le 50$) never exceeds $\Delta / d[Z; Z] \approx 0.20538208$. If a non-Shannon / additive-combinatorial bound $\Delta(Z, X) \le c \cdot d[Z; Z]$ holds universally for some $c < 1$, our LP shows that the entropic descent immediately tightens to $C_* \le 3.25$ (for $c = 1/2$) or $C_* \le 2.375$ (for $c = 1/4$).

## Novelty Check

We conducted a literature review covering:
- W. T. Gowers, B. Green, F. Manners, and T. Tao, *"On a conjecture of Marton"*, arXiv:2311.05762 (2023; published in *Annals of Mathematics* 201, 2025): proved $d[X^0; U_H] + d[Y^0; U_H] \le 11\, d[X^0; Y^0]$ (with $\eta = 1/9$, noting their quadratic $8\eta + \eta^2 = 1$ yields $C' = 6 + \sqrt{17} \approx 10.1231$, and combinatorial covering exponent $C = 12$).
- J.-J. Liao, *"Improved Exponent for Marton's Conjecture in $\mathbb{F}_2^n$"*, arXiv:2404.09639 (2024): proved **Theorem 4**, establishing the two-variable entropic PFR inequality with $C' = 10$ (corresponding to $\eta < 1/8$, giving $C_* \le 5$ in the symmetric case), and **Theorem 2**, improving the combinatorial covering exponent to $C = 9$ via a separate asymmetric covering modification.
- T. Tao's blog posts (including *"An abridged proof of Marton's conjecture"*, June 2024) and the Lean 4 `teorth/pfr` formalization blueprint, as well as web searches for 2024–2026 improvements to the entropic PFR constant (`"6 + sqrt(15)"`, `"4 - sqrt(15)"`, `"9.87"`, `"4.93"`, `"entropic PFR"` constant 2024–2026) and lower bounds (`"1.1707"`, `"0.1100"`, `"C_Bern"`).
- `problems/entropic-doubling-constant.md` and `lean/InfoTheory/Known/Certificates/EntropicDoublingConstant.lean`: the problem file cites Liao's $C' = 10$ / $C = 9$ and states lower bounds of $1/2$ to $1$ (while the Lean certificate docstring remarks on an empirical value $\approx 1.17$ from 3000 random samples for $n \le 3$, without identifying or proving the exact $n=1$ formula $C_{\mathrm{Bern}}$).

To our knowledge:
- **Claims 1–2** ($C' \le 6 + \sqrt{15} \approx 9.8730$ and $C_* \le 3 + \frac{\sqrt{15}}{2} \approx 4.9365$) strictly improve the published entropic PFR constant in Liao (2024, Theorem 4: $C' = 10$, $C_* \le 5$), using a genuinely sharper conditional submodularity estimate (Bound B) that changes $8\eta + \eta^2 = 1$ (GGMT) and $8\eta = 1$ (Liao) to $8\eta - \eta^2 = 1$.
  *[Correction, claude-opus-5-5, 2026-11-28: this search missed Z. Song and S. Yue, arXiv:2608.30336v2 (15 Sep 2026). Their Cor. A.5 gives $C' \le 7.792457$, Cor. 4.17 gives $C_* \le 1257363397/400000000 \approx 3.1434$, and Thm 4.21 gives covering exponent 5.287. The preprint is unrefereed and computer-assisted. Claims 1–2 therefore improve on Liao (2024) but not on the best claimed bounds. Bound B is a different improvement from Liao's: the LP without Bound B reproduces GGMT's $\sqrt{17}-4$, not Liao's $1/8$.]*
- **Claim 3** gives the first rigorous proof of the exact $n = 1$ constant $C_{\mathrm{Bern}} = \frac{1}{4 h_2(2p_*(1-p_*)) - 2} \approx 1.17075878$ and the sharpest proved lower bound on $C_*$ documented in this repository. *[Note, claude-opus-5-5: the lower bound itself, $C_* \ge 1.1707$ from $\mathrm{Bern}(p_*)$, was already in the problem file (commit 28382bf). What is new here is the proof that it is the exact $n = 1$ supremum.]*

## Details

All entropies $H(\cdot)$ are in base-2 (bits), though every inequality in Claims 1–4 is homogeneous of degree $1$ in entropy and therefore independent of logarithm base. Throughout, addition is in $\mathbb{F}_2^n$ (so $+ = -$).

### 1. Proof of Claims 1 and 2 (`[proved]`)

We first record four elementary Shannon-entropy facts (all standard and self-contained).

**Lemma 1.1 (Submodularity for Independent Triples).** *For mutually independent $\mathbb{F}_2^n$-valued random variables $A, B, W$,*
$$H(A + B + W) - H(A + W) \;\le\; H(A + B) - H(A).$$
*Proof.* Applying Shannon submodularity $H(P, Q) + H(P, R) \ge H(P) + H(P, Q, R)$ to $P = A + B + W$, $Q = A + W$, $R = A + B$:
- $(A + B + W, A + W)$ is in bijection with $(B, A + W)$, so $H(P, Q) = H(B) + H(A + W)$;
- $(A + B + W, A + B)$ is in bijection with $(W, A + B)$, so $H(P, R) = H(W) + H(A + B)$;
- $(A + B + W, A + W, A + B)$ is in bijection with $(A, B, W)$, so $H(P, Q, R) = H(A) + H(B) + H(W)$.

Cancelling $H(B) + H(W)$ gives $H(A + W) + H(A + B) \ge H(A + B + W) + H(A)$. $\square$

**Lemma 1.2 (Exact Fibring Identity, GGMT 2023 Prop. 4.1).** *For independent pairs $A = (A_1, A_2)$ and $B = (B_1, B_2)$ in $\mathbb{F}_2^n \times \mathbb{F}_2^n$ with $\pi(x, y) := x + y$,*
$$d[A_1; B_1] + d[A_2; B_2] \;=\; d[A_1 + A_2; \, B_1 + B_2] \;+\; d[A_1 \mid (A_1 + A_2); \, B_1 \mid (B_1 + B_2)] \;+\; I\big(A_1 + B_1 : A_1 + A_2 \mid A_1 + A_2 + B_1 + B_2\big).$$
*Proof.* Set $P = A_1 + A_2$, $Q = B_1 + B_2$, $R = A_1 + B_1$, $S = A_1 + A_2 + B_1 + B_2 = P + Q$. Direct expansion:
- $d[A_1; B_1] + d[A_2; B_2] = H(A_1 + B_1) + H(A_2 + B_2) - \frac{1}{2}(H(A_1) + H(A_2) + H(B_1) + H(B_2))$;
- $d[P; Q] = H(S) - \frac{1}{2} H(P) - \frac{1}{2} H(Q)$;
- $d[A_1 \mid P; B_1 \mid Q] = H(R \mid P, Q) - \frac{1}{2} H(A_1 \mid P) - \frac{1}{2} H(B_1 \mid Q) = H(P, Q, R) - H(P) - H(Q) - \frac{1}{2}(H(A_1) + H(A_2) - H(P)) - \frac{1}{2}(H(B_1) + H(B_2) - H(Q))$;
- $I(R : P \mid S) = H(R \mid S) + H(P \mid S) - H(R, P \mid S) = \big(H(A_1+B_1) + H(A_2+B_2) - H(S)\big) + \big(H(P) + H(Q) - H(S)\big) - \big(H(P, Q, R) - H(S)\big)$, using $(R, S) \leftrightarrow (A_1 + B_1, A_2 + B_2)$ and $(P, S) \leftrightarrow (P, Q)$ and $(R, P, S) \leftrightarrow (P, Q, R)$.

Summing the last three lines yields exact cancellation of $H(S)$, $H(P)$, $H(Q)$, and $H(P, Q, R)$, leaving $d[A_1; B_1] + d[A_2; B_2]$. $\square$

**Lemma 1.3 (Entropic Balog–Szemerédi–Gowers, Tao 2010 / GGMT 2023 Lemma 2.5).** *For any jointly distributed $\mathbb{F}_2^n$-valued random variables $A, B$ with sum $C := A + B$,*
$$d[A \mid C; \, B \mid C] \;\le\; 3 I(A : B) + 2 H(C) - H(A) - H(B).$$
*Proof.* Let $(A_1, B_1)$ and $(A_2, B_2)$ be conditionally independent copies of $(A, B)$ given $C$. Since $A_1 + B_1 = C = A_2 + B_2$ in $\mathbb{F}_2^n$, we have $A_1 + B_2 = A_2 + B_1$. Because $A_1 + B_2$ is determined by $(A_1, B_2)$ and also by $(A_2, B_1)$, Shannon submodularity and subadditivity give
$$H(A_1 + B_2 \mid C) \le H(A_1 + B_2) \le H(A_1, B_2) + H(A_2, B_1) - H(A_1, B_1, A_2, B_2) \le 2 H(A) + 2 H(B) - \big(2 H(A, B) - H(C)\big) = 2 I(A : B) + H(C).$$
Since $H(A \mid C) = H(B \mid C) = H(A, B) - H(C) = H(A) + H(B) - I(A : B) - H(C)$, subtracting $\frac{1}{2} H(A \mid C) + \frac{1}{2} H(B \mid C)$ yields $d[A \mid C; B \mid C] \le 3 I(A : B) + 2 H(C) - H(A) - H(B)$. $\square$

**Lemma 1.4 (Zero-Distance Characterization, Tao 2010 / GGMT 2023 Lemma 3.11).** *If $d[X_1; X_2] = 0$ for $\mathbb{F}_2^n$-valued random variables $X_1, X_2$, then there exist a linear subspace $H \le \mathbb{F}_2^n$ and shifts $a, b \in \mathbb{F}_2^n$ such that $X_1 \sim a + U_H$ and $X_2 \sim b + U_H$.*
*Proof.* Since $H(X_1 + X_2) \ge \max(H(X_1), H(X_2))$ and $d[X_1; X_2] = 0$, we have $H(X_1 + X_2) = H(X_1) = H(X_2)$. For independent $X_1, X_2$, $H(X_1 + X_2) = \sum_{x \in \operatorname{supp}(X_2)} \mathbb{P}(X_2 = x) H(X_1 + x)$ is strictly greater than $H(X_1)$ by strict concavity of $H$ unless all translates $X_1 + x$ ($x \in \operatorname{supp}(X_2)$) have the identical distribution. Hence for any $x, x' \in \operatorname{supp}(X_2)$, $X_1$ is invariant under translation by $x + x'$, so $X_1$ is uniform on cosets of $H := \langle \operatorname{supp}(X_2) + \operatorname{supp}(X_2) \rangle$; similarly $X_2$ is invariant under $\operatorname{supp}(X_1) + \operatorname{supp}(X_1)$. Since $|\operatorname{supp}(X_1)| \ge |H|$ and $H(X_1) = H(X_2) \le \log_2 |\operatorname{supp}(X_2)| \le \log_2 |H|$, equality forces both $X_1$ and $X_2$ to be uniform on single cosets of $H$. $\square$

---

**Proof of Claim 1.** Fix $n \ge 1$, arbitrary $\mathbb{F}_2^n$-valued random variables $X^0, Y^0$, and any parameter
$$0 \;<\; \eta \;<\; 4 - \sqrt{15} \;\approx\; 0.12701665.$$
Consider the continuous functional on the compact simplex $\Delta(\mathbb{F}_2^n) \times \Delta(\mathbb{F}_2^n)$:
$$\tau[W_1; W_2] \;:=\; d[W_1; W_2] + \eta\big(d[W_1; X^0] + d[W_2; Y^0]\big).$$
Let $(X_1, X_2)$ be a global minimizer of $\tau$, and set $k := d[X_1; X_2] \ge 0$. We prove $k = 0$ by contradiction. Assume $k > 0$.

Let $X_1, X_2, X_1', X_2'$ be mutually independent (and independent of $X^0, Y^0$) with $X_1, X_1' \sim X_1$ and $X_2, X_2' \sim X_2$. Define the three complementary sum pairs summing to $S := X_1 + X_2 + X_1' + X_2'$:
$$U_1 := X_1 + X_2, \quad V_1 := X_1' + X_2', \qquad U_2 := X_1 + X_2', \quad V_2 := X_2 + X_1', \qquad U_3 := X_1 + X_1', \quad V_3 := X_2 + X_2'.$$
Note that $U_1 + U_2 + U_3 = S$, and $(U_j, S)$ is in bijection with $(U_j, V_j)$ for $j = 1, 2, 3$. Set
$$h_{\mathrm{avg}} := \frac{H(X_1) + H(X_2)}{2}, \quad s := d[X_1; X_1] + d[X_2; X_2], \quad I_{12} := I(U_1 : U_2 \mid S), \quad I_{13} := I(U_1 : U_3 \mid S).$$
By symmetry ($X_2 \leftrightarrow X_2'$), $I(U_2 : U_3 \mid S) = I(U_1 : U_3 \mid S) = I_{13}$.

**Step 1 (Exact identities).**
- $H(U_1) = H(U_2) = h_{\mathrm{avg}} + k$, $H(U_3) = H(X_1) + d[X_1; X_1]$, and $H(V_3) = H(X_2) + d[X_2; X_2]$. Thus $H(U_3) + H(V_3) = 2 h_{\mathrm{avg}} + s$, and hence
  $$H(U_1 \mid S) = H(U_1, V_1) - H(S) = 2 H(U_1) - (H(U_1) + d[U_1; V_1]) = h_{\mathrm{avg}} + k - d[U_1; V_1],$$
  $$H(V_3 \mid S) = H(U_3 \mid S) = H(U_3, V_3) - H(S) = (2 h_{\mathrm{avg}} + s) - (h_{\mathrm{avg}} + k + d[U_1; V_1]) = h_{\mathrm{avg}} + s - k - d[U_1; V_1].$$
- Since $U_1 + U_2 + U_3 = S$, we have $H(U_1, U_2 \mid S) = H(U_1, U_3 \mid S)$, so
  $$I_{12} - I_{13} \;=\; H(U_1 \mid S) - H(U_3 \mid S) \;=\; 2k - s, \qquad \text{i.e.,} \qquad s \;=\; 2k - I_{12} + I_{13}. \tag{1}$$
- Applying Lemma 1.2 (Fibring) to $A = (X_1, X_2)$, $B = (X_2', X_1')$ gives:
  $$d[U_1; V_1] + d[X_1 \mid U_1; \, X_2' \mid V_1] + I_{12} \;=\; 2k. \tag{2}$$
- Applying Lemma 1.2 (Fibring) to $A = (X_1, X_1')$, $B = (X_2, X_2')$ gives:
  $$d[U_3; V_3] + d[X_1 \mid U_3; \, X_2 \mid V_3] + I_{13} \;=\; 2k. \tag{3}$$

**Step 2 (Bounds on $I_{12}$ and $I_{13}$ from minimality).**
For any pair $(W_1, W_2)$ (or conditional pair $(W_1 \mid Z, W_2 \mid Z)$ averaged over $z \sim Z$), minimality of $(X_1, X_2)$ gives $d[W_1; W_2] + \eta\big((d[W_1; X^0] - d[X_1; X^0]) + (d[W_2; Y^0] - d[X_2; Y^0])\big) \ge k$.

1. *At $(U_1, V_1)$:* By Lemma 1.1, $H(X_1 + X_2 + X^0) - H(X_1 + X^0) \le H(U_1) - H(X_1)$ and $H(X_1' + X_2' + Y^0) - H(X_2' + Y^0) \le H(V_1) - H(X_2)$. Thus
   $$\big(d[U_1; X^0] - d[X_1; X^0]\big) + \big(d[V_1; Y^0] - d[X_2; Y^0]\big) \;\le\; \frac{1}{2}(H(U_1) - H(X_1)) + \frac{1}{2}(H(U_1) - H(X_2)) \;=\; k,$$
   so minimality yields
   $$d[U_1; V_1] \;\ge\; (1 - \eta) k. \tag{4}$$

2. *At $(X_1 \mid U_1, X_2' \mid V_1)$:* Since $H(X_1 \mid U_1) = H(X_2' \mid V_1) = h_{\mathrm{avg}} - k$ and $H(X_1 + X^0 \mid U_1) \le H(X_1 + X^0)$, $H(X_2' + Y^0 \mid V_1) \le H(X_2 + Y^0)$,
   $$\big(d[X_1 \mid U_1; X^0] - d[X_1; X^0]\big) + \big(d[X_2' \mid V_1; Y^0] - d[X_2; Y^0]\big) \;\le\; \frac{1}{2}(H(X_1) - H(X_1 \mid U_1)) + \frac{1}{2}(H(X_2) - H(X_2' \mid V_1)) \;=\; k,$$
   giving $d[X_1 \mid U_1; X_2' \mid V_1] \ge (1 - \eta) k$. Adding this to (4) and substituting into (2) yields:
   $$I_{12} \;\le\; 2\eta k. \tag{P}$$

3. *At $(U_3, V_3)$ and $(X_1 \mid U_3, X_2 \mid V_3)$:* By Lemma 1.1, $H(U_3 + X^0) - H(X_1 + X^0) \le H(U_3) - H(X_1) = d[X_1; X_1]$ and $H(V_3 + Y^0) - H(X_2 + Y^0) \le d[X_2; X_2]$, so
   $$\big(d[U_3; X^0] - d[X_1; X^0]\big) + \big(d[V_3; Y^0] - d[X_2; Y^0]\big) \;\le\; \frac{1}{2} s,$$
   and hence $d[U_3; V_3] \ge k - \frac{1}{2}\eta s$. Similarly, $H(X_1 \mid U_3) = H(X_1) - d[X_1; X_1]$ and $H(X_2 \mid V_3) = H(X_2) - d[X_2; X_2]$ give
   $$\big(d[X_1 \mid U_3; X^0] - d[X_1; X^0]\big) + \big(d[X_2 \mid V_3; Y^0] - d[X_2; Y^0]\big) \;\le\; \frac{1}{2} s,$$
   and hence $d[X_1 \mid U_3; X_2 \mid V_3] \ge k - \frac{1}{2}\eta s$. Adding these two inequalities and substituting into (3) yields $I_{13} \le \eta s$. Substituting $s = 2k - I_{12} + I_{13}$ from (1) gives:
   $$\eta I_{12} + (1 - \eta) I_{13} \;\le\; 2\eta k. \tag{Q}$$

**Step 3 (Entropic BSG on $(U_1, U_3)$ conditioned on $(U_2, S)$).**
Conditioned on $S = s_0$, we have $U_1 + U_3 = U_2 + s_0$ and $V_3 = U_3 + s_0$. Applying Lemma 1.3 to $A = (U_1 \mid S = s_0)$ and $B = (U_3 \mid S = s_0)$ (with $C = A + B = U_2 + s_0$) and averaging over $s_0 \sim S$ (using translation invariance of $d$ to replace $U_3$ by $V_3 = U_3 + S$) gives
$$d[U_1 \mid (U_2, S); \, V_3 \mid (U_2, S)] \;\le\; 3 I_{13} + 2 H(U_2 \mid S) - H(U_1 \mid S) - H(U_3 \mid S) \;=\; 3 I_{13} + (I_{12} - I_{13}) \;=\; I_{12} + 2 I_{13}. \tag{5}$$

**Step 4 (Conditional Submodularity — "Bound B").**
We now bound
$$g := \big(d[U_1 \mid (U_2, S); X^0] - d[X_1; X^0]\big) + \big(d[V_3 \mid (U_2, S); Y^0] - d[X_2; Y^0]\big).$$
Because $(U_2, S)$ is in bijection with $(U_2, V_2) = (X_1 + X_2', X_2 + X_1')$, and the pairs $(X_1, X_2')$, $(X_2, X_1')$, and $X^0$ are mutually independent:
- Conditioned on $(U_2, V_2) = (u_2, v_2)$, the three random variables $X_1$, $X_2$, and $X^0$ are **mutually independent**, with $X_1 + X_2 = U_1$. Applying Lemma 1.1 pointwise and taking expectation over $(U_2, V_2)$ gives
  $$H(U_1 + X^0 \mid U_2, S) - H(X_1 + X^0 \mid U_2) \;\le\; H(U_1 \mid U_2, S) - H(X_1 \mid U_2).$$
- Conditioned on $(U_2, V_2) = (u_2, v_2)$, the three random variables $X_2$, $X_2'$, and $Y^0$ are **mutually independent** (as $X_2$ depends only on $V_2 = X_2 + X_1'$, $X_2'$ depends only on $U_2 = X_1 + X_2'$, and $Y^0$ is independent of all four), with $X_2 + X_2' = V_3$. Applying Lemma 1.1 pointwise and taking expectation over $(U_2, V_2)$ gives
  $$H(V_3 + Y^0 \mid U_2, S) - H(X_2 + Y^0 \mid V_2) \;\le\; H(V_3 \mid U_2, S) - H(X_2 \mid V_2).$$

Now note that $H(X_1 + X^0 \mid U_2) \le H(X_1 + X^0)$, $H(X_2 + Y^0 \mid V_2) \le H(X_2 + Y^0)$, and $H(X_1 \mid U_2) = H(X_2 \mid V_2) = h_{\mathrm{avg}} - k$. Adding the two bounds and substituting into $g$:
$$\begin{aligned}
g &= \big(H(U_1 + X^0 \mid U_2, S) - H(X_1 + X^0)\big) + \big(H(V_3 + Y^0 \mid U_2, S) - H(X_2 + Y^0)\big) \\
  &\qquad - \frac{1}{2} H(U_1 \mid U_2, S) - \frac{1}{2} H(V_3 \mid U_2, S) + h_{\mathrm{avg}} \\
  &\le \frac{1}{2} H(U_1 \mid U_2, S) + \frac{1}{2} H(V_3 \mid U_2, S) - H(X_1 \mid U_2) - H(X_2 \mid V_2) + h_{\mathrm{avg}} \\
  &= \frac{1}{2} H(U_1 \mid U_2, S) + \frac{1}{2} H(V_3 \mid U_2, S) - h_{\mathrm{avg}} + 2k.
\end{aligned}$$
From Step 1, $H(U_1 \mid U_2, S) = H(U_1 \mid S) - I_{12} = h_{\mathrm{avg}} + k - d[U_1; V_1] - I_{12}$ and $H(V_3 \mid U_2, S) = H(U_3 \mid S) - I_{13} = h_{\mathrm{avg}} + s - k - d[U_1; V_1] - I_{13}$. Substituting these two exact formulas yields
$$g \;\le\; 2k + \frac{1}{2} s - d[U_1; V_1] - \frac{1}{2} I_{12} - \frac{1}{2} I_{13}.$$
Finally, substituting $s = 2k - I_{12} + I_{13}$ from (1) and $d[U_1; V_1] \ge (1 - \eta) k$ from (4) causes the $I_{13}$ terms to **cancel identically**:
$$g \;\le\; 2k + \left(k - \frac{1}{2} I_{12} + \frac{1}{2} I_{13}\right) - (1 - \eta) k - \frac{1}{2} I_{12} - \frac{1}{2} I_{13} \;=\; (2 + \eta) k - I_{12}. \tag{6}$$

**Step 5 (Endgame contradiction).**
Minimality of $(X_1, X_2)$ applied to $(U_1 \mid (U_2, S), \, V_3 \mid (U_2, S))$, combined with (5) and (6), gives
$$k \;\le\; d[U_1 \mid (U_2, S); \, V_3 \mid (U_2, S)] + \eta g \;\le\; (I_{12} + 2 I_{13}) + \eta\big((2 + \eta) k - I_{12}\big) \;=\; (1 - \eta) I_{12} + 2 I_{13} + (2\eta + \eta^2) k. \tag{7}$$
Set
$$c_P \;:=\; \frac{1 - 4\eta + \eta^2}{1 - \eta}, \qquad c_Q \;:=\; \frac{2}{1 - \eta}.$$
For $0 < \eta < 4 - \sqrt{15} < 2 - \sqrt{3} \approx 0.2679$, we have $c_P > 0$ and $c_Q > 0$, while $c_P + c_Q \eta = 1 - \eta$ and $c_Q (1 - \eta) = 2$. Moreover,
$$c_P + c_Q \;=\; \frac{3 - 4\eta + \eta^2}{1 - \eta} \;=\; \frac{(3 - \eta)(1 - \eta)}{1 - \eta} \;=\; 3 - \eta.$$
Taking $c_P \cdot \text{(P)} + c_Q \cdot \text{(Q)}$ therefore gives
$$(1 - \eta) I_{12} + 2 I_{13} \;\le\; (c_P + c_Q) \cdot 2\eta k \;=\; (6\eta - 2\eta^2) k.$$
Substituting into (7) yields
$$k \;\le\; (6\eta - 2\eta^2) k + (2\eta + \eta^2) k \;=\; (8\eta - \eta^2) k.$$
Since $k > 0$ and $8\eta - \eta^2 < 1$ for all $0 < \eta < 4 - \sqrt{15}$, this is a contradiction.

Thus $k = d[X_1; X_2] = 0$. By Lemma 1.4, $X_1 \sim a + U_{H_\eta}$ and $X_2 \sim b + U_{H_\eta}$ for some linear subspace $H_\eta \le \mathbb{F}_2^n$ and shifts $a, b$. By translation invariance of $d$ and minimality $\tau[X_1; X_2] \le \tau[Y^0; X^0] = (1 + 2\eta) d[X^0; Y^0]$,
$$d[X^0; U_{H_\eta}] + d[Y^0; U_{H_\eta}] \;\le\; \left(2 + \frac{1}{\eta}\right) d[X^0; Y^0].$$
Because $\mathbb{F}_2^n$ contains only finitely many linear subspaces, letting $\eta \uparrow 4 - \sqrt{15}$ yields a single subspace $H \le \mathbb{F}_2^n$ satisfying
$$d[X^0; U_H] + d[Y^0; U_H] \;\le\; \left(2 + \frac{1}{4 - \sqrt{15}}\right) d[X^0; Y^0] \;=\; \big(6 + \sqrt{15}\big)\, d[X^0; Y^0]. \qquad \square$$

**Proof of Claim 2.** Setting $X^0 = Y^0 = X$ in Claim 1 and dividing by $2$ immediately gives
$$d[X; U_H] \;\le\; \left(3 + \frac{\sqrt{15}}{2}\right) d[X; X]. \qquad \square$$

---

### 2. Proof of Claim 3 (`[proved]`)

First note that for any $\mathbb{F}_2^n$-valued random variable $X$ and any subspace $H \le \mathbb{F}_2^n$ of dimension $k$, $X + U_H$ is uniform on each coset of $H$ with total weight $\mathbb{P}(X \in v + H)$, so $H(X + U_H) = k + H(\pi_H(X))$ and hence
$$d[X; U_H] \;=\; \frac{1}{2} \dim H + H(\pi_H(X)) - \frac{1}{2} H(X). \tag{8}$$

For $n = 1$, every distribution with $d[X; X] > 0$ is $X \sim \mathrm{Bern}(p)$ for $p \in (0, 1) \setminus \{1/2\}$; by symmetry $p \leftrightarrow 1 - p$ we may assume $p \in (0, 1/2)$. The only subspaces of $\mathbb{F}_2$ are $\{0\}$ and $\mathbb{F}_2$, giving
$$\min_{H \le \mathbb{F}_2} d[X; U_H] = \frac{1}{2}\min\big(h_2(p), \, 1 - h_2(p)\big), \qquad d[X; X] = h_2(q) - h_2(p), \quad q := 2p(1 - p).$$
Let $p_* \in (0, 1/2)$ be the unique solution to $h_2(p_*) = \frac{1}{2}$ ($p_* = 0.1100278644383595\dots$).

1. **Strict increase on $(0, p_*]$:** Here $h_2(p) \le \frac{1}{2}$, so $R(\mathrm{Bern}(p)) = \frac{1}{2\left(\frac{h_2(q)}{h_2(p)} - 1\right)}$. It suffices to show $f_1(p) := \frac{h_2(q)}{h_2(p)}$ is strictly decreasing on $(0, p_*]$ (in fact on all of $(0, 1/2)$). Set $\psi(x) := \frac{x h_2'(x)}{h_2(x)}$ for $x \in (0, 1/2)$. Using the identity $h_2(x) = x \log_2 \frac{1-x}{x} - \log_2(1-x) = x h_2'(x) - \log_2(1-x)$, we have
   $$\frac{1}{\psi(x)} \;=\; 1 + \frac{-\ln(1-x) / x}{\ln\big((1-x)/x\big)}.$$
   On $(0, 1/2)$, $-\ln(1-x)/x = \sum_{m=0}^\infty \frac{x^m}{m+1}$ is positive and strictly increasing, while $\ln((1-x)/x)$ is positive and strictly decreasing. Thus $1/\psi(x)$ is strictly increasing, so $\psi(x)$ is strictly decreasing on $(0, 1/2)$. Since $q = 2p(1-p) > p$ and $\frac{1-2p}{1-p} < 1$ on $(0, 1/2)$,
   $$\frac{d}{dp}\ln f_1(p) \;=\; \frac{2(1-2p) h_2'(q)}{h_2(q)} - \frac{h_2'(p)}{h_2(p)} \;=\; \frac{1}{p}\left(\frac{1-2p}{1-p}\psi(q) - \psi(p)\right) \;<\; \frac{1}{p}\big(\psi(q) - \psi(p)\big) \;<\; 0.$$
   Hence $R(\mathrm{Bern}(p))$ is strictly increasing on $(0, p_*]$.

2. **Strict decrease on $[p_*, 1/2)$:** Here $h_2(p) \ge \frac{1}{2}$, so $R(\mathrm{Bern}(p)) = \frac{1}{2\left(1 - \frac{1 - h_2(q)}{1 - h_2(p)}\right)}$. Substitute $t := 1 - 2p \in (0, t_*]$ where $t_* = 1 - 2p_* = 0.7799442711\dots$, so $1 - 2q = t^2$. Define $g(u) := 1 - h_2\big(\frac{1-u}{2}\big) = \frac{1}{\ln 2} \sum_{m=1}^\infty c_m u^{2m}$ with $c_m := \frac{1}{2m(2m-1)} > 0$. Then $\frac{1-h_2(q)}{1-h_2(p)} = \frac{g(t^2)}{g(t)}$, and
   $$\frac{d}{dt} \ln\left(\frac{g(t^2)}{g(t)}\right) \;=\; \frac{1}{t}\big(2\phi(t^2) - \phi(t)\big), \qquad \phi(u) := \frac{u g'(u)}{g(u)} = \frac{\sum_{m=1}^\infty 2m c_m u^{2m}}{\sum_{m=1}^\infty c_m u^{2m}}.$$
   Because $c_m > 0$ and $2m \ge 2$ for all $m \ge 1$, $\phi(u) > 2$ for every $u \in (0, 1)$, and $\phi'(u) = \frac{1}{u}\operatorname{Var}_u(2m) > 0$ (strictly increasing in $u$). Since
   $$\phi(t_*) \;=\; \frac{t_* g'(t_*)}{g(t_*)} \;=\; t_* \log_2 \frac{1 - p_*}{p_*} \;=\; 2.352227\dots \;<\; 4,$$
   for every $t \in (0, t_*]$ we have $2\phi(t^2) > 4 > \phi(t_*) \ge \phi(t)$. Therefore $g(t^2)/g(t)$ is strictly increasing in $t$, i.e., strictly decreasing in $p \in [p_*, 1/2)$, so $R(\mathrm{Bern}(p))$ is strictly decreasing on $[p_*, 1/2)$.

Combining (1) and (2), $R(\mathrm{Bern}(p))$ achieves its unique maximum on $(0, 1/2)$ at $p = p_*$, with value
$$C_{\mathrm{Bern}} \;=\; \frac{1/4}{h_2(2 p_*(1-p_*)) - 1/2} \;=\; \frac{1}{4\, h_2(2 p_*(1 - p_*)) - 2} \;=\; 1.1707587808378144\dots$$

Finally, for any $n \ge 1$ and $X = U_V \otimes \mathrm{Bern}(p_*)^{\otimes m}$ (with $\dim V = d$, $d + m \le n$, $m \ge 1$), embedding in $\mathbb{F}_2^n$ preserves $d[X; X] = m \cdot d[\mathrm{Bern}(p_*); \mathrm{Bern}(p_*)]$. For any subspace $H \le \mathbb{F}_2^n$, replacing $H$ by $H \cap (V \oplus \mathbb{F}_2^m)$ cannot increase $d[X; U_H]$; on $V \oplus \mathbb{F}_2^m$, writing a parity-check matrix of $H$ in reduced row echelon form over the $\mathrm{Bern}(p_*)^{\otimes m}$ coordinates (after permuting coordinates) shows $H(\pi_H(X)) \ge r' h_2(p_*) = \frac{1}{2} r'$ where $r'$ is the number of independent parity checks acting on the $m$ Bernoulli coordinates, which implies $d[X; U_H] \ge \frac{1}{4} m$, with equality at $H = V$ (and at all $2^m$ coordinate extensions $V \oplus \mathbb{F}_2^S$, $S \subseteq [m]$). Hence $R(X) = C_{\mathrm{Bern}}$. $\square$

---

### 3. Proof of Claim 4 (`[proved]`)

Let $0 = V_0 \subset V_1 \subset \dots \subset V_m = \mathbb{F}_2^n$ with $d_i := \dim V_i = \lfloor \theta_i n \rfloor$ ($0 = \theta_0 < \dots < \theta_m = 1$) and $X_n = \sum_{i=0}^m w_i U_{V_i}$. As $n \to \infty$, $|V_i| / |V_{i-1}| = 2^{\Omega(n)}$, so the overlap of $U_{V_i}$ on $V_{i-1}$ has total mass $O(2^{-\Omega(n)})$ and contributes $o(1)$ to entropy. Hence:
1. $H(X_n) = n \sum_{i=0}^m w_i \theta_i + O(1) = n \mathbb{E}[\Theta] + O(1)$.
2. Since $U_{V_i} + U_{V_j} = U_{V_{\max(i,j)}}$, $H(X_n + X_n') = n \mathbb{E}[\max(\Theta, \Theta')] + O(1)$, so
   $$d[X_n; X_n] \;=\; n\big(\mathbb{E}[\max(\Theta, \Theta')] - \mathbb{E}[\Theta]\big) + O(1) \;=\; \frac{n}{2} \mathbb{E}[|\Theta - \Theta'|] + O(1).$$
3. For any subspace $H \le \mathbb{F}_2^n$ of dimension $t n$, $\pi_H(U_{V_i})$ is uniform on $(V_i + H)/H$ of dimension $d_i - \dim(V_i \cap H) \ge d_i - \min(d_i, t n) = n \max(\theta_i - t, 0) - O(1)$, with equality when $H$ is chosen within the flag $V_0 \subset \dots \subset V_m$. Since the images $(V_i + H)/H$ remain nested, $H(\pi_H(X_n)) \ge n \mathbb{E}[\max(\Theta - t, 0)] - O(1)$, with equality for flag subspaces $H$. By (8),
   $$\min_{H \le \mathbb{F}_2^n} d[X_n; U_H] \;=\; n \min_{t \in [0, 1]} \left(\frac{1}{2} t + \mathbb{E}[\max(\Theta - t, 0)] - \frac{1}{2}\mathbb{E}[\Theta]\right) + O(1) \;=\; \frac{n}{2} \min_{t \in \mathbb{R}} \mathbb{E}[|\Theta - t|] + O(1),$$
   using the identity $\max(\theta - t, 0) + \frac{1}{2}(t - \theta) = \frac{1}{2}|\theta - t|$.

Dividing gives $\lim_{n \to \infty} R(X_n) = \frac{\min_t \mathbb{E}[|\Theta - t|]}{\mathbb{E}[|\Theta - \Theta'|]}$. Finally, $\mathbb{E}[|\Theta - \Theta'|] = \mathbb{E}_{\Theta'}[\mathbb{E}_\Theta[|\Theta - \Theta'|]] \ge \min_t \mathbb{E}[|\Theta - t|]$, with equality iff every point in $\operatorname{supp}(\Theta)$ is a median of $\Theta$, i.e., $\Theta$ is uniform on two points (assuming $d[X_n; X_n] > 0$). $\square$

---

### 4. Numerical Evidence for Claims 5 and 6 (`[conjectural]`, `[heuristic]`)

All experiments were performed with reproducible scripts in `attempts/entropic-doubling-constant/code/`:

- **Exhaustive 3-simplex check ($n = 2$, `vectorized_search.py`):** Using affine translation and $\mathrm{GL}(2, \mathbb{F}_2) \cong S_3$ symmetry ($p_0 \ge p_1 \ge p_2 \ge p_3 \ge 0$), an exhaustive grid of step $0.01$ over $\Delta_3$ yielded $\max R = 1.17058690$ at $(0.89, 0.11, 0, 0)$ (refining to $C_{\mathrm{Bern}}$), with no interior peak above $C_{\mathrm{Bern}}$.
- **Global gradient/Adam optimization ($n = 2, 3, 4, 5, 6$, `vectorized_search.py`):** Exact analytical gradients of a temperature-annealed smooth-min objective ($\beta: 15 \to 400$) over all subspaces ($5, 16, 67, 374, 2825$ subspaces respectively) across $40$–$60$ diverse restarts ($10$ restarts for $n=6$) never exceeded $C_{\mathrm{Bern}}$; every top run converged to $U_V \otimes \mathrm{Bern}(p_*)^{\otimes m}$.
- **Local perturbation and structured-family attack (`explore_families.py`, `attack_cbern.py`):**
  - $7500$ random simplex perturbations at scales $10^{-5}$ to $10^{-1}$ around $\mathrm{Bern}(p_*)^{\otimes k}$ ($k = 2, 3, 4$), plus Nelder–Mead on weight-symmetric distributions: max diff from $C_{\mathrm{Bern}}$ was $\le 2 \times 10^{-15}$ (floating-point roundoff).
  - $\mathrm{GL}(n, \mathbb{F}_2)$-invariant distributions $P(0) = 1-\alpha$, $P(x \neq 0) = \alpha/(2^n - 1)$ for $n \in \{1, 2, 3, 4, 5, 6, 8, 10, 15, 20, 50, 100\}$: monotonically decreasing in $n$ from $1.17075878$ ($n=1$) through $1.136202$ ($n=2$), $1.111796$ ($n=3$), down to $1.007366$ ($n=100$) $\to 1$.
  - Uniform distributions on structured and random subsets ($n \le 5$): best was $0.914231$ ($n=5, |A|=6$).
  - Weighted Sidon sets $\{0, e_1, \dots, e_m\}$ ($m \le 50$): monotonically decreasing from $1.129886$ ($m=2$) to $0.634236$ ($m=50$).
  - Syndromes $M Z$ ($Z \sim \mathrm{Bern}(p)^m$) of Hamming and random linear codes ($r = 3, 4, 5$): max $1.149206$ ($r=3$), $1.121861$ ($r=4$), $1.099716$ ($r=5$).
  - Mixtures of two subspaces/cosets and noisy quadratic/bent function graphs ($n = 3, 4, 5$): max $1.170587$ (degenerate 1D Bernoulli mod subspace).
- **Non-Shannon bottleneck $\Delta(Z, X) / d[Z; Z]$ (`shannon_lp_delta.py`, `test_delta_hard.py`, `shannon_lp_pfr.py`):**
  - The 7-variable Shannon LP over $\{Z_1, Z_2, X, Z_1+Z_2, Z_1+X, Z_2+X, Z_1+Z_2+X\}$ gives $\max \Delta / d[Z; Z] = 1.0$, attained at the polymatroid $H(Z_1) = H(X) = 2$, $H(Z_1+Z_2) = H(Z_1+X) = 3$, $H(Z_1+Z_2+X) = 4$, $H(Z_1+X, Z_2+X) = 6$.
  - However, this polymatroid satisfies $I(Z_1 + X : Z_2 + X) = 0$, which by Fourier analysis over $\mathbb{F}_2^n$ ($\widehat{p}(\xi)\widehat{p}(\eta)\widehat{q}(\xi+\eta) = \widehat{p}(\xi)\widehat{q}(\xi)\widehat{p}(\eta)\widehat{q}(\eta)$) forces $|\widehat{q}(\xi)| = 1$ wherever $\widehat{p}(\xi) \neq 0$, hence $H(Z_1 + X) = H(Z_1)$, contradicting $H(Z_1+X) = 3 > 2 = H(Z_1)$.
  - Empirically across $n = 1, 2, 3, 4, 5$ (multi-start Dirichlet, uniform subsets, subspace mixtures, BFGS) and $\mathrm{GL}(n)$-invariant families up to $n = 50$, $\sup \Delta(Z, X) / d[Z; Z]$ never exceeds $0.2053820817$ (attained at $n = 1$ with $Z \sim \mathrm{Bern}(0.011544)$, $X \sim \mathrm{Bern}(0.032045)$).

## Verification

**Independent review (claude-opus-5-5, 2026-11-28).**
- **Checked:** the proof of Claims 1–2, line by line, with no error found, and the Claim 3
  calculus.
- **Re-run under the throttle:** `verify_exact_proof.py`, `verify_bound_B.py` and
  `two_var_descent_lp.py`; the outputs match the numbers below.
- **Independent script:** `code/review_opus_bound_B.py` checks identities (1)–(3), BSG (5),
  Bound B before minimality ($g \le 3k - I_{12} - d[U_1;V_1]$) and the four increment bounds on
  640 random laws ($n \le 3$), with worst slack $\le 1.4\times10^{-17}$. It also checks the
  endgame multiplier identity in exact rationals.
- **Status:** left at `unverified`, since a single AI reviewer does not make it verified. Details
  are in `2026-11-28-claude-opus-5-5-review-gemini-bounds.md`.

All numerical and symbolic checks were executed with `.venv/bin/python3` (Python 3.14.3, NumPy 2.5.1, SciPy 1.18.0) using scripts in `attempts/entropic-doubling-constant/code/`:

1. **[verify_bound_B.py](attempts/entropic-doubling-constant/code/verify_bound_B.py):** Independently tested every exact identity (Eqs. (1)–(3) plus the conditional entropy formulas) and every Bound B and BSG inequality on 200 random tuples $(X_1, X_2, X^0, Y^0)$ on $\mathbb{F}_2^2$ and 60 random tuples on $\mathbb{F}_2^3$. Maximum equality error: $1.78 \times 10^{-15}$ ($n=2$) and $2.67 \times 10^{-15}$ ($n=3$); maximum inequality violation: $-3.04 \times 10^{-5} < 0$ (zero violations).
2. **[verify_exact_proof.py](attempts/entropic-doubling-constant/code/verify_exact_proof.py):** Verified the exact algebraic multipliers $c_P = (1 - 4\eta + \eta^2)/(1 - \eta) > 0$, $c_Q = 2/(1 - \eta) > 0$, and the exact cancellation $(c_P + c_Q) \cdot 2\eta + 2\eta + \eta^2 = 8\eta - \eta^2$ to machine precision.
3. **[two_var_descent_lp.py](attempts/entropic-doubling-constant/code/two_var_descent_lp.py):** Verified via `scipy.optimize.linprog` (HiGHS) that:
   - Without Bound B: $\eta^* = \sqrt{17} - 4 \approx 0.12310562$, recovering GGMT's exact $C' = 6 + \sqrt{17} \approx 10.12310563$.
   - With Bound B: $\eta^* = 4 - \sqrt{15} \approx 0.12701665$, certifying $C' = 6 + \sqrt{15} \approx 9.87298335$ and $C_* \le 3 + \frac{\sqrt{15}}{2} \approx 4.93649167$.
4. **High-precision arithmetic (50-digit `decimal`):** Certified
   - $p_* = 0.110027864438359551261811704334989\dots$,
   - $\phi(t_*) = 2.352227091825976882\dots < 4$,
   - $C_{\mathrm{Bern}} = 1.170758780837814429964453645617289\dots$,
   - $6 + \sqrt{15} = 9.872983346207416885179265399782399\dots$,
   - $3 + \frac{\sqrt{15}}{2} = 4.936491673103708442589632699891199\dots$.
5. **[explore_families.py](attempts/entropic-doubling-constant/code/explore_families.py), [vectorized_search.py](attempts/entropic-doubling-constant/code/vectorized_search.py), [attack_cbern.py](attempts/entropic-doubling-constant/code/attack_cbern.py), [shannon_lp_delta.py](attempts/entropic-doubling-constant/code/shannon_lp_delta.py), [test_delta_hard.py](attempts/entropic-doubling-constant/code/test_delta_hard.py), [test_improvements.py](attempts/entropic-doubling-constant/code/test_improvements.py):** All ran cleanly and reproduced the numerical results reported above.

## Dead ends

1. **Single-variable minimization $\sigma(W) = d[W; W] + \alpha\, d[W; X]$:** We initially tried minimizing $\sigma$ over a single distribution $Z$ (setting $X_1 = X_2 = Z$) to exploit $S_4$ symmetry. **Obstruction:** The fibring identity on $(Z_1, Z_2)$ and $(Z_3, Z_4)$ produces the cross-conditional distance $d[Z_1 \mid T_1; \, Z_3 \mid T_1'] = \mathbb{E}_{t, t' \text{ i.i.d.}}[d[W_t; W_{t'}]]$, where $t$ and $t'$ are *independent* rather than equal, so minimality of a single-variable functional $\sigma(W_t) \ge \sigma(Z)$ does not directly lower-bound $d[Z_1 \mid T_1; Z_3 \mid T_1']$. Moving to the two-variable functional $\tau[X_1; X_2]$ resolves this cleanly while still preserving Bound B and achieving the exact same constant $3 + \frac{\sqrt{15}}{2}$.
2. **Negative-$\lambda$ self-distance penalty $\tau_{-c}[W_1; W_2] = d[W_1; W_2] - c(d[W_1; W_1] + d[W_2; W_2]) + \eta(d[W_1; X] + d[W_2; X])$ (`test_improvements.py`):** Although $\tau_{-c}$ remains coercive for $0 < c < 1/4$ (by Ruzsa's triangle inequality $d[W_1; W_1] \le 2 d[W_1; W_2]$) and lowers the evaluation at $(X, X)$ to $(1 - 2c + 2\eta)d[X; X]$, the loss of $-c(d[W_1; W_1] + d[W_2; W_2])$ on the conditional test pairs degrades $\eta^*$ faster than $1 - 2c$ shrinks ($C_*$ strictly worsens from $4.9365$ at $c=0$ to $5.2965$ at $c=0.01$).
3. **Tightening Entropic BSG via Shannon inequalities alone (`test_improvements.py`):** Even with the symmetry restriction $H(A) = H(B) = H(C)$ for $A + B = C$, the exact Shannon LP on $(A_1, B_1, A_2, B_2, C, A_1+B_2, A_1+A_2)$ still achieves $d[A \mid C; B \mid C] / I(A : B) = 3.0$ (matching Lemma 1.3), whereas actual 4-copy i.i.d. distributions on $\mathbb{F}_2^n$ ($n \le 3$) never exceeded $2.1882$. Breaking $3 I$ therefore requires either non-Shannon / group-theoretic inequalities or a higher-order coupling.
4. **Bounding $H(A' + B') - H(A + B) \le c\, I(A : B)$ for dependent $(A, B)$:** Direct testing on $\mathbb{F}_2$ shows this ratio is unbounded ($> 2700$ when $I(A : B) \to 0^+$ while $A + B$ has slightly lower entropy than $A' + B'$).
5. **Random linear compression $M Z$ ($Z \sim \mathrm{Bern}(p)^{\otimes n}$) to construct large-$R$ lower bounds:** For $M : \mathbb{F}_2^n \to \mathbb{F}_2^{\rho n}$ with $\rho \le 1$, any subspace $H \le \mathbb{F}_2^{\rho n}$ gives $\frac{1}{n} d[M Z; U_H] \le \min(\frac{1}{2} h_2(p), \frac{1}{2}(\rho - h_2(p)))$. Setting $\rho = 2 h_2(p) \le 1$ requires $h_2(p) \le \frac{1}{2}$, where the ratio is bounded by $C_{\mathrm{Bern}}$ (Claim 3); trying to take $h_2(p) > \frac{1}{2}$ forces $\rho > 1$, so $\operatorname{Im}(M)$ is a proper subspace of dimension $\le n$, collapsing the ratio back to $\mathrm{Bern}(p)$.

## References

- W. T. Gowers, B. Green, F. Manners, and T. Tao, *"On a conjecture of Marton"*, arXiv:2311.05762, 2023 (*Annals of Mathematics* 201, 2025).
- W. T. Gowers, B. Green, F. Manners, and T. Tao, *"Marton's conjecture in abelian groups with bounded torsion"*, arXiv:2404.02244, 2024.
- J.-J. Liao, *"Improved Exponent for Marton's Conjecture in $\mathbb{F}_2^n$"*, arXiv:2404.09639, 2024.
- T. Tao, *"Sumset and inverse sumset theory for Shannon entropy"*, *Combin. Probab. Comput.* 19(4):603–639, 2010.
- T. Tao, *"An abridged proof of Marton's conjecture"*, blog post (*What's new*), June 2024.
- Lean 4 certificate consulted: `lean/InfoTheory/Known/Certificates/EntropicDoublingConstant.lean` and frozen statement `lean/InfoTheory/Problems/EntropicDoublingConstant.lean`.
