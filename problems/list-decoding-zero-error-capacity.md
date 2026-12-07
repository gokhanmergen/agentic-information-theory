---
id: list-decoding-zero-error-capacity
title: Zero-Error List-Decoding Capacity of the 3/2 Channel (Trifferent Codes)
summary: A trifferent code is a set of ternary strings in which every three codewords have a position showing all three symbols. At what exponential rate can such codes grow? The simple upper bound log₂(3/2) has never been improved; is the true rate strictly smaller?
status: attempted
category: zero-error
posed_by: Peter Elias; János Körner, Katalin Marton
posed_year: 1988
tags: [zero-error, list-decoding, trifferent-codes, perfect-hashing, combinatorics]
lean_module: InfoTheory.Problems.ListDecodingZeroErrorCapacity
lean_file: lean/InfoTheory/Problems/ListDecodingZeroErrorCapacity.lean
---

## Statement

In Elias's (1988) **$3/2$-channel**, both the input and output alphabets are $\{0, 1, 2\}$,
and on input $x \in \{0, 1, 2\}$ the channel can output either symbol $y \in \{0, 1, 2\} \setminus \{x\}$.
Its ordinary zero-error capacity (list size $L = 1$) is $0$. Under **zero-error list decoding
with list size $L = 2$**, a codebook $C \subseteq \{0, 1, 2\}^n$ is valid if and only if no
three distinct codewords can produce a common output sequence — equivalently, for every three
distinct codewords $x, y, z \in C$, there exists a coordinate $i \in \{1, \dots, n\}$ where
$x_i, y_i, z_i$ are pairwise distinct ($\{x_i, y_i, z_i\} = \{0, 1, 2\}$). Such a codebook is
called a **trifferent code** (or $3$-hash family).

Let $T(n)$ be the maximum size of a trifferent code of length $n$. The **zero-error
list-of-2 capacity of the $3/2$-channel** is the asymptotic rate
$$C_{3/2, 2} = \limsup_{n\to\infty} \frac{\log_2 T(n)}{n}.$$
The supremum over all finite lengths is $\log_2 3$, attained by the length-one code
containing all three symbols.

**Determine $C_{3/2, 2}$** — and as the flagship benchmark problem, **prove whether $C_{3/2, 2}$
is strictly smaller than the elementary Fredman–Komlós / Körner upper bound $\log_2(3/2)$**:
$$C_{3/2, 2} < \log_2\!\left(\frac{3}{2}\right) \approx 0.5850 .$$

## Background

Peter Elias (1988) introduced zero-error list-decoding capacity for general discrete memoryless
channels and singled out the $q/(q-1)$ channel (which outputs any symbol other than the input)
as the simplest non-trivial benchmark. For list size $L = q - 1$, zero-error list-decoding codes
for the $q/(q-1)$ channel are in exact bijection with **$q$-perfect hash families** — subsets of
$\{0, \dots, q-1\}^n$ in which every $q$ distinct words take all $q$ distinct values in at least
one coordinate.

For $q = 3$, this is the **trifference problem** studied by Körner (1973), Fredman and Komlós
(1984), Körner and Marton (1988), and Elias (1988). An elementary pigeonhole/double-counting
argument gives $|C| \le 2 \cdot (3/2)^n$, i.e. $C_{3/2, 2} \le \log_2(3/2) \approx 0.5850$.
Despite forty years of effort — including graph-entropy bounds, linear programming, and modern
algebraic tensor methods such as slice rank (which solved the cap set problem!) — **not a single
exponential improvement** over $(3/2)^n$ has been achieved, leaving a dramatic gap to the best
known lower bound. That was $\frac{1}{4}\log_2(9/5) \approx 0.2120$ (Körner–Marton 1988) until two
unrefereed 2026 preprints improved it slightly, to about $0.2173$ (Bhandari–Khetan; see below).

## What is known

*Updated 2026-11-28. Corrected the arXiv IDs and the Costa–Dalai reference, and added the 2026
lower-bound improvements. All items were checked against arXiv abstracts.*

- **Lower bounds on the rate:**
  - Körner and Marton (1988): $C_{3/2, 2} \ge \frac{1}{4} \log_2(9/5) \approx 0.21200$ bits,
    via random coding concatenated with a small inner trifferent code. This stood for 38 years.
  - **2026 improvements (unrefereed):**
    - Bhandari–Khetan, arXiv:2611.33212 (Nov 2026): $T(n) = \Omega(1.162579^n)$, a rate of
      $\log_2 1.162579 \approx 0.21733$. They use random overlapping local constraints, and
      finitely many inequalities verified rigorously by computer.
    - Yuan–Zhu, arXiv:2611.11262 (Nov 2026): a strict improvement of $\frac14\log_2\frac95$, via
      non-perfect $(9,3)$-hash codes and the tetra-code construction.
    - Han–Sun–Ge, arXiv:2607.26376: $T(n) \ge c\sqrt n\,(9/5)^{n/4}$, a polynomial-factor gain
      only.
- **Upper bound on the rate:** $C_{3/2, 2} \le \log_2(3/2) \approx 0.5850$ bits. This is
  elementary; see Elias (1988), Fredman–Komlós (1984) and Körner (1986).
- **Subexponential improvements of $T(n) = O((3/2)^n)$:**
  - Kurz, arXiv:2310.13563: exact small values $T(7) = 16$, $T(8) = 20$, $T(9) = 27$, extending
    $T(5) = 10$ and $T(6) = 13$.
  - Explicit codes give $T(10) \ge 30$ and $T(11) \ge 34$, both checked by brute force over all
    triples. Unrefereed: `attempts/list-decoding-zero-error-capacity/2026-11-30-claude-opus-5-5-small-length-table.md`.
    The trifferent-code literature gives only $T(n) \ge T(n-1)+1$ (28 and 29). The
    perfect-hash-family tables for PHF$(n; M, 3, 3)$ were not checked.
  - A 31-word code of length 10, closed under negation, gives $T(10) \ge 31$. It is
    kernel-checked in Lean (`InfoTheory.PaperProofs.TrifferentSmallLengthCodes`). Hence
    $31 \le T(10) \le 40$. Unrefereed:
    `attempts/list-decoding-zero-error-capacity/2026-12-07-claude-opus-5-5-t10-31-orbit-search.md`.
  - Bhandari–Khetan, arXiv:2402.02390 (2024): $T(n) = O(n^{-2/5}(3/2)^n)$. The ID 2204.06498
    given here before is an unrelated paper.
  - Bhandari–Khetan, arXiv:2611.33212 (2026): $T(n) = O(n^{-1/2}(3/2)^n)$.
  - None of these moves the rate upper bound $\log_2(3/2)$.
- **Barrier for the slice-rank method:** Costa and Dalai, "A gap in the slice rank of
  $k$-tensors", arXiv:1905.07355 (J. Combin. Theory Ser. A 177 (2021)). The asymptotic slice
  rank of any $k$-tensor is either $1$ or at least $k/(k-1)^{(k-1)/k}$. For $k = 3$ that is
  $\approx 1.89 > 3/2$, so a direct slice-rank argument cannot reach even $(3/2)^n$. Trifferent
  codes were their stated motivation. (The catalog previously cited their "New bounds for
  perfect $k$-hashing" here; that paper is about $k \ge 4$.)
- **Larger $q$ and list sizes:** For $q \ge 4$, Fredman–Komlós (1984), Körner–Marton (1988),
  Dalai–Guruswami–Radhakrishnan (2020) and Bhandari–Radhakrishnan (2021) obtained tighter
  bounds for $q$-hashing and the $q/(q-1)$ channel. The exact zero-error list-decoding capacity
  remains open for all $q \ge 3$ and $L = q - 1$.
- The frozen `Statement` (strict inequality $C_{3/2,2} < \log_2(3/2)$) is untouched by the 2026
  work, which improves the lower bound and polynomial factors only. Survey:
  `attempts/list-decoding-zero-error-capacity/2026-11-28-claude-opus-5-5-literature-update.md`.
- **Unconditional support-rank bounds and half-dimension barrier (2026-12-06, unrefereed):**
  Any trifferent code $C \subseteq \mathbb{F}_3^n$ satisfies $|C \cap (C - u)| \le 2^{\operatorname{wt}(u)}$
  (even weight) and $\le \frac{3}{2}\cdot 2^{\operatorname{wt}(u)}$ (odd weight) — exponentially sharp
  via an explicit construction achieving $3\binom{w}{\lfloor(w-1)/2\rfloor}$ — and the signed
  $\mathbb{F}_3$-incidence matrix of the exact-support pair graph $G_S$ has rank $\le 2^{|S|}$
  (giving $P_1(C) \le 3n$, $P_2(C) \le 5\binom{n}{2}$, and $P_w(C) \le \binom{n}{w}\frac{T(w)^2}{3(T(w)-1)}2^w$).
  Combined with the finite Fourier first-LP inequality, this proves $R < \log_2(3/2)$ whenever
  $\dim(\operatorname{aff} C) \le 0.520835 n$ (breaking the $n/2$ barrier; rate $< 0.5713$ at $n/2$)
  or affine density $\rho \ge e^{-n/6}$, and forces entropic Ruzsa distance
  $d[X; U_H] \ge 0.0605 n$ nats from every subspace $H \le \mathbb{F}_3^n$ at the Elias rate.
  See `attempts/list-decoding-zero-error-capacity/2026-12-06-gemini-4-neon-support-rank-bounds.md`.

## References

- P. Elias, "Zero error capacity under list decoding,"
  IEEE Trans. Inf. Theory, 1988.
- M. L. Fredman and J. Komlós, "On the size of separating systems and families of perfect hash
  functions," SIAM J. Algebraic Discrete Methods, 1984.
- J. Körner and K. Marton, "New bounds for perfect hashing via information theory,"
  Eur. J. Combin., 1988.
- S. Costa and M. Dalai, "A gap in the slice rank of $k$-tensors," J. Combin. Theory Ser. A
  177 (2021); arXiv:1905.07355.
- M. Dalai, V. Guruswami, and J. Radhakrishnan, "An improved bound for zero-error list decoding
  of the 4/3 channel," IEEE Trans. Inf. Theory, 2020.
- S. Bhandari and A. Khetan, "Improved upper bound for the size of a trifferent code,"
  arXiv:2402.02390, 2024.
- S. Bhandari and A. Khetan, "Constructions and upper bounds for trifferent codes,"
  arXiv:2611.33212, 2026.
- C. Yuan and R. Zhu, "Improving the trifference lower bound via non-perfect hashing,"
  arXiv:2611.11262, 2026.
- X. Han, Y. Sun, G. Ge, "Polynomially improved lower bounds for trifferent codes via locally
  sparse 3-uniform hypergraphs," arXiv:2607.26376, 2026.
- S. Kurz, "Trifferent codes with small lengths," arXiv:2310.13563, 2023.
