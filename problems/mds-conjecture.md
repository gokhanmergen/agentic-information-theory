---
id: mds-conjecture
title: The MDS Conjecture
summary: MDS codes are linear error-correcting codes with the best possible distance for their size. The conjecture says their length is at most q + 1 over a field of size q, apart from two exceptions. It is proved for prime q; unrefereed 2026 preprints claim much more.
status: attempted
category: coding-theory
posed_by: Beniamino Segre
posed_year: 1955
tags: [coding-theory, mds-codes, finite-geometry, arcs]
lean_module: InfoTheory.Problems.MdsConjecture
lean_file: lean/InfoTheory/Problems/MdsConjecture.lean
---

## Statement

Let $\mathbb{F}_q$ be a finite field of order $q$. A linear $[n, k, d]_q$ code $C \subseteq \mathbb{F}_q^n$ is called **Maximum Distance Separable (MDS)** if its minimum Hamming distance meets the Singleton bound with equality: $d = n - k + 1$.

**MDS Conjecture (Segre 1955):** For every finite field $\mathbb{F}_q$ and every linear $[n, k, n - k + 1]_q$ MDS code with $2 \le k \le q - 1$,
$$n \le \begin{cases} q + 2 & \text{if } q \text{ is even and } k \in \{3, q - 1\}, \\ q + 1 & \text{otherwise.} \end{cases}$$

Equivalently, in projective geometry over $\mathbb{F}_q$, the maximum size of an arc (a set of points in $\mathrm{PG}(k - 1, q)$ with no $k$ points lying in a common hyperplane) is at most $q + 1$, except for hyperovals and their duals when $q$ is even and $k \in \{3, q - 1\}$, where $q + 2$ points are achievable.

## Background

MDS codes achieve the optimal tradeoff between redundancy and minimum distance allowed by the Singleton bound, making them foundational across storage systems, communication protocols, and secret sharing. Doubly extended Reed–Solomon codes provide linear $[q + 1, k, q - k + 2]_q$ MDS codes for all $1 \le k \le q$, and when $q$ is even, hyperovals in $\mathrm{PG}(2, q)$ (and their duals) yield $[q + 2, 3, q]_q$ and $[q + 2, q - 1, 4]_q$ MDS codes.

Segre posed the problem in 1955 in the language of arcs in finite projective spaces. Beyond its intrinsic interest in coding theory and Galois geometry, the MDS conjecture determines the maximum blocklength of optimal erasure-correcting codes over a fixed finite alphabet and connects deeply to algebraic hypersurfaces, Segre's lemma of tangents, and polynomial methods over finite fields.

## What is known

- **Prime fields (Ball 2012):** Simeon Ball proved the MDS conjecture completely whenever $q = p$ is prime, for all $2 \le k \le p - 1$. This is the most celebrated breakthrough on the conjecture since Segre's work.
- **Small dimensions and co-dimensions:**
  - $k = 2$: elementary ($n \le q + 1$, as $|\mathrm{PG}(1, q)| = q + 1$).
  - $k = 3$: Bose (1947) proved $n \le q + 1$ for $q$ odd and $n \le q + 2$ for $q$ even.
  - $k = 4, 5$: Segre (1955) and Casse–Glynn (1982, 1984) proved the conjecture for $k \in \{4, 5\}$ (and by duality for $k \in \{q - 2, q - 3\}$).
  - By MDS duality (the dual of an $[n, k, n - k + 1]_q$ MDS code is an $[n, n - k, k + 1]_q$ MDS code), if the conjecture holds for $(q, k)$ up to $n = q + 1$, it holds for $(q, q + 2 - k)$ as well.
- **Non-prime powers $q = p^h$ ($h \ge 2$):**
  - Ball (2012) proved the conjecture for $q = p^h$ whenever $k \le p$, and Ball–De Beule (2012, arXiv:1201.5994) extended this to $k \le 2p - 2$ for **every** non-prime $q = p^h$. (Correction 2026-11-28: this bullet previously restricted the $2p-2$ range to $h = 2$ or squares; the arXiv abstract states it for all non-prime $q$.)
  - Until 2026, for general non-prime $q = p^h$ ($h \ge 2$) and intermediate dimensions ($2p - 2 < k < q + 4 - 2p$ after duality), the conjecture was **open**.
- **2026 preprints (unrefereed; checked on arXiv 2026-11-28):**
  - **Even characteristic, claimed in full.** Chen and Huang, "On the MDS conjecture in even characteristic" (arXiv:2610.28208, 20 Oct 2026, 34 pp.), claim that every nontrivial linear $[n,k]$ MDS code over $\mathbb{F}_{2^h}$ has $n \le q+1$, except $k \in \{3, q-1\}$, where $n \le q+2$: "This resolves the linear MDS conjecture in even characteristic." An independent report by P. Kumar with a Lean formalization is cited in the search results we saw. We could not fetch it, so it is unverified.
  - **Odd characteristic, linear-in-$q$ range.** Fan (arXiv:2610.03740, v2 6 Oct 2026) proves the conjecture over $\mathbb{F}_q$, $q = p^h$ odd, for $2 \le k \le B(p,q)$ and $q + 2 - B(p,q) \le k \le q$, with $B(p,q) = \lfloor ((p-2)q + 6p - 10)/(2p-3) \rfloor$. This covers a fraction $1 - 1/(2p-3)$ of all dimensions. Our arithmetic: every $k$ is covered when $q \le 10p - 17$, for example $q = 9, 25, 49$. The first uncovered band is $q = 27$, $12 \le k \le 17$, then $q = 81$, $30 \le k \le 53$, and so on. Small $q$ is *not* settled by computer: classifications cover $q \le 19$ in all dimensions (Keri 2006) and only the plane for $q = 27$ (Coolsaet–Sticker 2011). No source we checked supports "known for $q \le 27$" (checked 2026-12-05). A hypothetical 29-arc in the $q = 27$ band has a stabilizer that is faithful and intransitive on the arc, with order coprime to 29. Its prime-order cycle types are restricted to a short list; see `attempts/mds-conjecture/2026-12-05-claude-opus-5-5-q27-band-status.md`.
  - **Correction (2026-12-08): $q = 27$ is settled by computer.** Ball–Weiner (*An Introduction to Finite Geometry*, 2011, §2.5) state that Chao and Kaneta (Discrete Math. 226, 2001) verified the conjecture by computer for $q \le 27$. Fan v2 §6 cites the same result for $\mathrm{PG}(N,27)$, $2 \le N \le 25$. The statements above that $q = 27$, $12 \le k \le 17$, is open are therefore wrong. Combining Ball, Chao–Kaneta and Fan (unrefereed), the first open case is $q = 81$, $30 \le k \le 53$. Machine-checked against the frozen predicate (Lean, `InfoTheory.PaperProofs.MdsBoseDuality`): Bose's theorem ($k = 3$, $q$ odd), MDS duality and puncturing. Together these give the `Statement` for $k \in \{2,3\}$, for $k = q-1$ with $q$ odd, and for all $q \le 5$. See `attempts/mds-conjecture/2026-12-08-claude-opus-5-5-bose-duality-lean.md`.
  - Deng, Feng, and Vasil'ev (arXiv:2609.05292, Sept. 2026) prove $n \le q+1$ for $4 \le k \le q-3$ when the code has a 2-transitive permutation automorphism group.
  - **Net effect, if both main preprints are correct:** the linear MDS conjecture is settled for all prime $q$ (Ball 2012) and all even $q$, and for odd non-prime $q$ outside a middle band of dimensions. The frozen `Statement` quantifies over all finite fields, so it remains open until the odd non-prime middle band is resolved.
- **Nonlinear MDS codes:** Notice the conjecture above is specifically for *linear* MDS codes; for general (nonlinear) MDS codes over a $q$-ary alphabet, the analogous bound also remains open in general (settled for small $q$ and small $k$).

## References

- R. C. Bose, "Mathematical theory of the symmetrical factorial design," *Sankhyā*, 8(2):107–166, 1947.
- B. Segre, "Curve razionali normali e $k$-archi negli spazi finiti," *Annali di Matematica Pura ed Applicata*, 39:357–379, 1955.
- L. R. A. Casse and D. G. Glynn, "The solution to Beniamino Segre's problem $I_{r,q}$, $r = 3$, $q = 2^h$," *Geometriae Dedicata*, 13:157–163, 1982.
- L. R. A. Casse and D. G. Glynn, "On the uniqueness of $(q+1)_4$-arcs of $\mathrm{PG}(4,q)$, $q = 2^h$, $h \ge 3$," *Discrete Mathematics*, 48:173–186, 1984.
- S. Ball, "On sets of vectors of a finite vector space in which every subset of basis size is a basis," *Journal of the European Mathematical Society*, 14(3):733–748, 2012.
- S. Ball and J. De Beule, "On sets of vectors of a finite vector space in which every subset of basis size is a basis II," *Designs, Codes and Cryptography*, 65:5–14, 2012 (arXiv:1201.5994).
- B. Chen and J. Huang, "On the MDS conjecture in even characteristic," arXiv:2610.28208, 2026 (unrefereed).
- X. Fan, "A linear-in-$q$ range of dimensions for the MDS conjecture over $\mathbb{F}_q$ in odd characteristic," arXiv:2610.03740, 2026 (unrefereed).
- H. Deng, T. Feng, and A. V. Vasil'ev, "On the lengths of MDS codes with a two-transitive permutation automorphism group," arXiv:2609.05292, 2026.
