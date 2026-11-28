---
problem: sperner-capacity-directed-graphs
date: 2026-11-28
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is a provenance check, a set of corrections, and one computer check.

1. Alon's Eur. J. Combin. 19 (1998) note states the frozen question verbatim as
   **Conjecture 4.1**.
2. Alon's Theorem 1.3 gives tournaments on $2n$ vertices with capacity
   $C(T) = 2^{\Sigma(T)} \ge \sqrt n$, not $\ge n$ as the catalog said. The ratio $C/t$ is only
   known to reach $\Omega(\sqrt n/\log n)$.
3. The catalog's unsourced claim "every tournament on at most 6 vertices has $C = t$, and
   separation starts at 7" is correct by computer. This answers Alon's 1998 question about the
   smallest counterexample to the Körner–Simonyi conjecture: it has exactly 7 vertices. An
   unrefereed Lean repository (October 2026) had already found the 7-vertex example. We checked
   both halves independently.

None of this bears on the random-tournament `Statement`, which remains open. We found no
2020–2026 literature on it.

## Claims

1. **[proved]** (cited, read in Alon's PDF) Alon 1998, §4, Conjecture 4.1: "There is an
   absolute constant c so that the probability that the capacity of a random tournament on n
   vertices exceeds c log2 n tends to 0 as n tends to infinity." The frozen `Statement` is this
   conjecture, with capacity $= 2^{\Sigma}$.
2. **[proved]** (cited)
   - Alon 1998, Theorem 1.3: for every $n$ there is a tournament on $2n$ vertices with
     $C(T) \ge \sqrt n$ and $t(T) \le 4\log_2 n + 2$.
   - Theorem 1.2: $C(D) \le \min(\Delta^+, \Delta^-) + 1$.
   - §4: $C(Q_p) \ge \sqrt p$; $Q_{67}$ has $t \le 8$, found by computer with Szabó.
   - §4: the conjecture $C = t$ was verified for at most 5 vertices, with Szabó and Tardos.
   - §4: the max ratio $C/t$ is "at least $\Omega(\sqrt n/\log n)$".
3. **[proved]** (computer, exact integer arithmetic) Every tournament $T$ on $n \le 6$ vertices
   satisfies $C(T) = t(T)$. For each of the $1, 1, 2, 4, 12, 56$ isomorphism classes there is a
   $0/1$ matrix $M$ with $M_{vv} = 1$, $M_{uv} = 0$ for every arc $(u,v)$, and
   $\mathrm{rank}_{\mathrm{GF}(2)} M \le t(T)$.
   - This gives $C(T) \le \mathrm{rank}\,M$. For a Sperner code $S \subseteq V^k$, every ordered
     pair $x \ne y$ in $S$ has a coordinate with $(x_i,y_i)$ an arc, so $M^{\otimes k}[S,S]$ is
     diagonal with unit diagonal and $|S| \le (\mathrm{rank}\,M)^k$. This is the method behind
     Alon's Theorem 1.2.
   - $C \ge t$ always holds.
   - Code: `code/small_tournaments.py 6`, about 40 s.
4. **[proved]** (computer, exact) Let $T_7$ be $Q_{23}$ restricted to
   $\{0,1,2,3,9,14,18\}$. Then $t(T_7) = 4$ and $C(T_7) \ge \sqrt{18} > 4$.
   - The witness is an 18-element $S \subseteq V^2$ with a linear order in which every earlier
     $\to$ later pair $(u,v)$ has $(u_i,v_i) \in E$ for some $i$. This is a transitive
     tournament inside the digraph $D$ on $V^2$, whose capacity is $C(T_7)^2$.
   - Capacity is monotone under adding arcs and passing to induced subgraphs, and the transitive
     tournament on $m$ vertices has capacity $m$ (Alon 1998, p. 1).
   - Search: `code/t7_lower_bound.py`. Exact check of the listed witness:
     `code/verify_t7_witness.py`.
5. **[proved]** From 3 and 4: the smallest tournament violating the Körner–Simonyi conjecture
   has exactly 7 vertices. The 7-vertex example also appears in the unrefereed repository
   `github.com/JD-Jones-ASES/sperner-t7-lean` (created 2026-10-09; we read only its
   description, not its proofs). The 6-vertex half is, as far as we know, recorded here for the
   first time.

## Verification

- `small_tournaments.py 6` was run on 2026-11-28. It reported 0 classes without a certificate
  for $n \le 6$, and $t(T_7) = 4$. The class counts $1,1,2,4,12,56$ match OEIS A000568.
- `verify_t7_witness.py` checks the 18-element witness directly: every pair has an arc in at
  least one direction, and a topological order exists. Output: "witness of size 18 verified".
- The scripts were written by a sub-agent of this session. They were re-run and their logic
  reviewed by the attempter: the rank certificate convention ($M_{uv} = 0$ on arcs) and the
  acyclicity criterion.

## Dead ends

None.

## References

- N. Alon, "On the capacity of digraphs," Eur. J. Combin. 19 (1998) 1–5 (Theorems 1.2, 1.3,
  Conjecture 4.1, §4).
- L. Kiviluoto, P. R. J. Östergård, V. P. Vaskelainen, "Sperner capacity of small digraphs,"
  Adv. Math. Commun. 3 (2009) 125–133.
- J. Körner, G. Simonyi, "A Sperner-type theorem and qualitative independence," JCTA 59 (1992).
