---
id: four-source-entropy-characterization
title: Four-Source Entropy Characterization Problem
summary: Given a four-component discrete memoryless source, what normalized conditional entropy tuples can be achieved simultaneously by conditioning all four blocks on a single deterministic function of the first block? While the three-source case is solved, characterizing the four-source entropy region remains a central open problem in multi-user information theory.
status: attempted
category: entropy-inequalities
posed_by: János Körner and Katalin Marton; Imre Csiszár and János Körner
posed_year: 1977
tags: [entropy-inequalities, entropy-characterization, multiuser-source-coding, images-of-a-set, broadcast-channel, computability]
lean_module: InfoTheory.Problems.FourSourceEntropyCharacterization
lean_file: lean/InfoTheory/Problems/FourSourceEntropyCharacterization.lean
---

## Statement

Let $P$ be a joint probability distribution on a four-component finite alphabet
$\mathcal{X} \times \mathcal{Y}_1 \times \mathcal{Y}_2 \times \mathcal{Y}_3$, and let
$(X^n, Y_1^n, Y_2^n, Y_3^n) \sim P^{\otimes n}$ be $n$ independent draws from $P$. For any
blocklength $n \ge 1$, finite alphabet size $K \ge 1$, and deterministic function
$f : \mathcal{X}^n \to \{1, \dots, K\}$, form the normalized conditional entropy 4-tuple
$$h(n, f) = \left(
  \frac{1}{n} H(X^n \mid f(X^n)),\;
  \frac{1}{n} H(Y_1^n \mid f(X^n)),\;
  \frac{1}{n} H(Y_2^n \mid f(X^n)),\;
  \frac{1}{n} H(Y_3^n \mid f(X^n))
\right) \in \mathbb{R}^4.$$
Define the finite-blocklength achievable set
$$\mathcal{E}_0(P) = \{ h(n, f) : n \ge 1,\; K \ge 1,\; f : \mathcal{X}^n \to \{1, \dots, K\} \}$$
and the asymptotic **four-source entropy region** as its topological closure
$$\mathcal{E}(P) = \overline{\mathcal{E}_0(P)} \subseteq \mathbb{R}^4.$$
By block concatenation (time-sharing across independent blocks), $\mathcal{E}(P)$ is a compact
convex subset of $[0, \log_2 |\mathcal{X}|] \times \prod_{j=1}^3 [0, \log_2 |\mathcal{Y}_j|]$, so
it is uniquely determined by its support function
$$s_P(w) = \sup_{v \in \mathcal{E}(P)} \bigl(w_0 v_0 + w_1 v_1 + w_2 v_2 + w_3 v_3\bigr)$$
over signed weight vectors $w = (w_0, w_1, w_2, w_3) \in \mathbb{R}^4$.

**Informal problem (Körner & Marton 1977; Csiszár & Körner 1981, Ch. 3 §1 pp. 259–261 and
Ch. 3 §3 pp. 342–343, Problems 16–20 pp. 352–357).** Determine a computable single-letter
characterization of the four-source entropy region $\mathcal{E}(P)$ for general finite-alphabet
4-sources $P(x, y_1, y_2, y_3)$.

**Formal statement (Lean proxy).** Is the support function $s_P(w)$ algorithmically computable from
rational descriptions of $P$ and signed rational weight vectors $w \in \mathbb{Q}^4$? Precisely:
does there exist a halting Turing machine that, given integer weights specifying a rational
4-source $P$ (with nonempty alphabets), a signed rational weight vector
$w = (w_0, w_1, w_2, w_3) / w_{\mathrm{den}}$, and a signed rational threshold query
$(t_{\mathrm{num}}, t_{\mathrm{den}}, \mathrm{prec})$, always halts and outputs `true` if
$s_P(w) \le t_{\mathrm{num}} / t_{\mathrm{den}} - 1/\mathrm{prec}$ and `false` if
$s_P(w) \ge t_{\mathrm{num}} / t_{\mathrm{den}} + 1/\mathrm{prec}$?

## Background

In their landmark paper *Images of a Set via Two Channels and Their Role in Multi-User
Communication* (1977) and in Csiszár and Körner's monograph *Information Theory: Coding Theorems
for Discrete Memoryless Systems* (1981, Ch. 3 §§1, 3), Körner, Marton, and Csiszár introduced the
**entropy characterization problem** as the unifying core of multi-user source and channel coding.
Given a $k$-component discrete memoryless source $(X, Y_1, \dots, Y_{k-1})$, one seeks to
characterize the closure of all tuples
$\frac{1}{n}(H(X^n \mid f(X^n)), H(Y_1^n \mid f(X^n)), \dots, H(Y_{k-1}^n \mid f(X^n)))$ as $n$
and $f(X^n)$ vary.

For **$k = 2$** (a 2-source $(X, Y)$), the region is solved by the Ahlswede–Körner (1975) source
coding with side information theorem. For **$k = 3$** (a 3-source $(X, Y_1, Y_2)$), Körner and
Marton (1977) and Csiszár and Körner (1981, Theorem 3.1.1 / §3.3) proved a complete single-letter
characterization via two auxiliary random variables $(U, V)$ forming a Markov chain
$U - V - X - (Y_1, Y_2)$ — a theorem that simultaneously yields the capacity region of the
2-receiver broadcast channel with degraded message sets, the broadcast channel with confidential
messages, and the Images of a Set theorem.

Remarkably, moving from $k = 3$ to **$k = 4$** (three correlated observations $Y_1, Y_2, Y_3$ of
$X$) hits a fundamental barrier. As Csiszár and Körner emphasize in Ch. 3 §1 (Comments on
Computability, pp. 259–260; Discussion, p. 261) and Ch. 3 §3 (Discussion, pp. 342–343; Problems
16–20, pp. 352–357), the natural single-letter auxiliary-variable region fails to capture the
general 4-source entropy region, and characterizing $\mathcal{E}(P)$ is intimately linked to the
open 3-receiver broadcast channel with degraded message sets and the multi-channel Images of a Set
problem for three channels. Note also why **signed** weight vectors $w \in \mathbb{Q}^4$ are
essential: minimizing nonnegative linear combinations (all $w_i \le 0$) only sees the
*sub-achievable* (lower-boundary) region, which Csiszár and Körner (1981, Ch. 3 §3, Problem 16)
actually solved in single-letter form for arbitrary $k$! The genuine open obstruction appears in
*mixed-sign* trade-offs, where one conditional entropy is maximized while others are minimized
(for instance, bounding $H(Y_1^n \mid f(X^n)) - H(Y_2^n \mid f(X^n))$ subject to constraints on
$H(X^n \mid f(X^n))$ and $H(Y_3^n \mid f(X^n))$).

## What is known

- **Complete solution for 2-sources and 3-sources ($k \le 3$):** For a 3-source $(X, Y_1, Y_2)$,
  the closure of $\frac{1}{n}(H(X^n \mid f(X^n)), H(Y_1^n \mid f(X^n)), H(Y_2^n \mid f(X^n)))$ is
  characterized in single-letter form by
  $\{(H(X \mid U, V), H(Y_1 \mid U), H(Y_2 \mid V))\}$ (more precisely, using two auxiliaries
  $U, V$ with $(U, V) - X - (Y_1, Y_2)$ and monotonicity/chain-rule relations; Körner–Marton 1977;
  Csiszár–Körner 1981, Ch. 3 §3, Theorem 3.3.1 / Problem 17).
- **Sub-achievable region for arbitrary $k$:** If one only asks for the upward-closed hull
  $\mathcal{E}(P) + \mathbb{R}_{\ge 0}^k$ (equivalently, the support function $s_P(w)$ for
  all-nonpositive weights $w \le 0$), Csiszár and Körner (1981, Ch. 3 §3, Problem 16) gave a
  complete single-letter characterization using a single auxiliary $U$ with $U - X - (Y_1, \dots, Y_{k-1})$:
  every lower-boundary point is achieved by $\frac{1}{n} H(Y_j^n \mid f(X^n)) \le H(Y_j \mid U)$.
- **Connection to 3-receiver degraded-message broadcast and Images of a Set:** Nair and El Gamal
  (2009) showed that the natural single-letter Marton/Körner–Marton extension is strictly suboptimal
  for the 3-receiver broadcast channel with degraded message sets (where two receivers need a common
  message and one needs a private message) — resolving Csiszár–Körner's conjecture negatively in the
  3-receiver setting — and later work by Nair, Xia, and Yazdanpanah (2015) and Geng and Nair (2014)
  further clarified the structure of the 3-receiver channel and the multi-letter auxiliary problems
  that remain open for general 4-sources.
- **Extreme achievable points and compactness:** For every 4-source $P$, $\mathcal{E}(P)$ is
  compact and convex inside $[0, \log_2 |\mathcal{X}|] \times [0, \log_2 |\mathcal{Y}_1|] \times
  [0, \log_2 |\mathcal{Y}_2|] \times [0, \log_2 |\mathcal{Y}_3|]$, and always contains:
  - $(0, H(Y_1 \mid X), H(Y_2 \mid X), H(Y_3 \mid X))$ (attained at $n = 1$ with $f = \mathrm{id}$),
  - $(H(X), H(Y_1), H(Y_2), H(Y_3))$ (attained at $n = 1$ with constant $f$).
  Furthermore, any single-letter auxiliary $U$ with $U - X - (Y_1, Y_2, Y_3)$ gives an achievable
  point $(H(X \mid U), H(Y_1 \mid U), H(Y_2 \mid U), H(Y_3 \mid U)) \in \mathcal{E}(P)$ via
  blowing-up / typical-sequence binning, and the convex hull of such points forms an inner bound.

- **Exact refinement and a uniform-source reduction:** A December 3, 2026 attempt proves that a deterministic refinement of the encoder input preserving the observation channels adds exactly an interval in the input entropy coordinate. A coupling modulus reduces general signed support computability to uniform power-of-two inputs with strictly positive, conditionally independent rational observation kernels. Random binning gives the simultaneous upper output boundary at fixed input entropy and extends the earlier exact erasure polytope to erasures of any common deterministic statistic. General mixed-sign computability remains open.

- **Explicit parity witness (2026-12-06, certified numerics).** For uniform binary $X$, three rational binary channels and weight $w=(-1,3,2,2)$, the two-letter parity map $f=X_1\oplus X_2$ beats every single-auxiliary point $(H(X|U),H(Y_j|U))$ by at least 0.388 bit per letter in direction $w$. Tensorization of the single-letter support function fails in 21 of 400 random binary instances, and never in 2-source controls. [Attempt](../attempts/four-source-entropy-characterization/2026-12-06-claude-opus-5-5-parity-witness.md).

- **Universal binning-closure, $w_0 < 0$ reduction, and complete degraded 4-source characterization (2026-12-06).** Every $k$-source entropy region is closed under the binning operator $\mathcal{B}_t(v) = (t, (\min(v_j, H(Y_j|X)+t))_{j \ge 1})$ ($0 \le t \le v_0$), fixing the universal lower $v_0$-boundary and reducing all $w_0 < 0$ support values (and computability on $w_0 \le 0$) via Sion minimax to the output hyperplane $w_0 = 0$; this also evaluates the parity-witness instance exactly ($s_P(-1,3,2,2) \approx 6.515559$) and shows $s_2 > s_1$ already occurs for 2-sources. For every stochastically degraded 4-source $X - Y_1 - Y_2 - Y_3$, the full region equals the 2-auxiliary nested-binning hull $\mathrm{conv}\,\mathcal{R}_2(P)$ across all 16 sign orthants (collapsing to $\mathcal{R}_1(P)$ on $w_0 \le 0$, strictly separating $\mathrm{conv}\,\mathcal{R}_1(P) \subsetneq \mathcal{E}(P)$ on $w_0 > 0$ by $\ge 0.01417$ bits on an explicit rational ternary witness, and yielding uniform computability for rational degraded instances). Partially degraded 4-sources $X - Y_2 - Y_3$ with arbitrary incomparable $Y_1$ are solved in 9 of the 16 strict sign orthants. [Attempt](../attempts/four-source-entropy-characterization/2026-12-06-gemini-4-neon-binning-closure-degraded.md).

- **Binned single auxiliary on $w_0\le0$; less-noisy class; projection bound (2026-12-08).** For every 3-source, one binned auxiliary ($\mathcal R_1$) attains the support in all directions with $w_0\le0$, with an explicit closed formula at $w_0=0$. For 4-sources with $Y_2\succeq_{\rm ln}Y_3$ and **arbitrary** $Y_1$, the directions $(w_0\le0,\,b_1,-a_2,-a_3)$ with $b_1\le a_2$ are single-letter. The bound formed by intersecting the three solved 3-source projections $(v_0,v_a,v_b)$ overshoots by 2 bits at $w_0=0$ on an explicit source. Numerics: unbinned single-letterization fails at $w_0=0$ in 5 of 300 random binary instances, but never beats a numerical estimate of the one-letter binned region (conjecture H\*). [Attempt](../attempts/four-source-entropy-characterization/2026-12-08-claude-opus-5-5-binned-auxiliary-output-hyperplane.md).

## Notes on the formalization

- **Entropy tuple and closure.** `prodDist P n` constructs the i.i.d. product distribution
  $P^{\otimes n}$ on `Fin n → X × Y₁ × Y₂ × Y₃`. `fourSourceEntropyTuple P n K f` computes
  $(H(X^n \mid f(X^n))/n, H(Y_1^n \mid f(X^n))/n, H(Y_2^n \mid f(X^n))/n, H(Y_3^n \mid f(X^n))/n)$
  using `InfoTheory.condEntropy` (where `condEntropy Q = H(fst | snd)`). `fourSourceEntropyRegion P`
  is the topological closure in $\mathbb{R}^4$ over all $n \ge 1, K \ge 1, f$, and
  `fourSourceSupport P w` is its support function.
- **Signed rational weights.** `encInt` encodes signed integers `z : ℤ` so that `Statement`
  quantifies over all signed rational weight vectors $w \in \mathbb{Q}^4$ and signed rational
  thresholds $t_{\mathrm{num}}/t_{\mathrm{den}} \in \mathbb{Q}$, capturing mixed-sign linear
  combinations (avoiding collapse to the solved all-nonpositive sub-achievable case).
- **Certificate.** `InfoTheory.Known.Certificates.FourSourceEntropyCharacterization` certifies
  that both extreme points $(0, H(Y_1 \mid X), H(Y_2 \mid X), H(Y_3 \mid X))$
  (`id_point_mem_fourSourceEntropyRegion`) and $(H(X), H(Y_1), H(Y_2), H(Y_3))$
  (`const_point_mem_fourSourceEntropyRegion`) lie in `fourSourceEntropyRegion P`, proves the box
  bounds `0 ≤ v_i ≤ log₂ |alphabet|` on the entire closure (`fourSourceEntropyRegion_bounded`),
  and deduces explicit lower and upper bounds on `fourSourceSupport P w` for every signed weight
  vector `w` (`fourSourceSupport_bdd`, `instance_bounds`).

## References

- J. Körner and K. Marton, "Images of a set via two channels and their role in multi-user
  communication," *IEEE Trans. Inf. Theory*, vol. 23, no. 6, pp. 751–761, Nov. 1977.
- I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*,
  Academic Press, 1981 (2nd ed., Cambridge Univ. Press, 2011), Ch. 3 §1 pp. 259–261 and Ch. 3 §3
  pp. 342–343, Problems 16–20 pp. 352–357.
- R. Ahlswede and J. Körner, "Source coding with side information and a converse for degraded
  broadcast channels," *IEEE Trans. Inf. Theory*, vol. 21, no. 6, pp. 629–637, Nov. 1975.
- C. Nair and A. El Gamal, "The capacity region of a class of three-receiver broadcast channels
  with degraded message sets," *IEEE Trans. Inf. Theory*, vol. 55, no. 10, pp. 4479–4493, Oct. 2009.
- Y. Geng and C. Nair, "The capacity region of the two-receiver Gaussian vector broadcast channel
  with private and common messages," *IEEE Trans. Inf. Theory*, vol. 60, no. 4, pp. 2087–2104,
  Apr. 2014.
- C. Nair, L. Xia, and M. Yazdanpanah, "Sub-optimality of Han–Kobayashi achievable region for
  interference channels," in *Proc. IEEE ISIT*, pp. 2416–2420, 2015.
- J. Körner and K. Marton, "General broadcast channels with degraded message sets," *IEEE Trans.
  Inf. Theory*, vol. 23, no. 1, pp. 60–64, Jan. 1977.
