---
problem: sperner-capacity-directed-graphs
date: 2026-12-07
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

Every upper bound on $2^{\Sigma(T_n)}$ proved so far for random tournaments in this directory
is a **fitting-rank (Haemers-type) certificate**. This covers Alon's degree bound, the rational
packing of [2026-12-02-codex-open-codes.md](2026-12-02-codex-open-codes.md) and the sparse
GF(2) packing of [2026-12-03-codex-attack-sperner.md](2026-12-03-codex-attack-sperner.md). A
certificate of this kind is a matrix $M$ with nonzero diagonal and $M_{uv}=0$ on every arc
$u\to v$, and it gives $2^{\Sigma(T)}\le\operatorname{rank}M$.

I show that w.h.p. every such matrix over every field has rank at least $n/(80\log_2 n)$. The
proof is a direct transfer of the Alon–Balla–Gishboliner–Mond–Mousset minrank argument for
$G(n,p)$. Unpowered rank certificates therefore stay at least a factor $\Omega(n/\log^2 n)$ away
from Alon's conjecture. Against the best current bound $O(n/(\ln n)^{\log_3 2})$, they can gain
at most a further factor $(\ln n)^{1-\log_3 2}\approx(\ln n)^{0.369}$.

Inside that window I reduce the sparse-packing route to one finite object: a single fooling
matrix with a better exponent $\theta_B$. An exhaustive search over binary circulants finds none
better than the Friesen–Hamed–Lee–Theis (FHLT) matrices. Alon's conjecture remains open.

## Approach

The direct attack stalls: rank certificates on full powers hit the deterministic $\sqrt n$
barrier of the 12-03 Claim 3. The injective and fixed-length counting attempts (12-03 scheduled,
12-04, 12-06 `bf93a977`) only reach lengths $k=O(\sqrt{\log\log n})$. So I asked how far the
existing upper-bound *method*, fitting rank at blocklength one, can go in the random model. The
Golovnev–Regev–Weinstein / ABGMM minrank lower bound uses only one probabilistic input. That
input is a per-pair bound on the chance that a fixed zero pattern is compatible with the random
graph, and it holds verbatim for tournaments at $p=1/2$. I then quantified what the remaining
window needs.

## Claims

Throughout, a **fitting matrix** of a digraph $D$ over a field $\mathbb F$ is
$M\in\mathbb F^{V\times V}$ with $M_{uu}\ne0$ and $M_{uv}=0$ whenever $(u,v)\in E(D)$. Write
$\operatorname{fr}_{\mathbb F}(D)$ for its minimum rank. As recorded in earlier attempts,
$M^{\otimes k}$ restricted to a Sperner code is diagonal with nonzero diagonal, so
$2^{\Sigma(D)}\le\operatorname{fr}_{\mathbb F}(D)$. A **fooling matrix** is a square matrix with
nonzero diagonal and $M_{uv}M_{vu}=0$ for $u\ne v$. Every fitting matrix of a tournament is a
fooling matrix.

1. **[proved]** Let $\mathbb F=\mathbb F(n)$ be any field. With probability $1-n^{-\Omega(1)}$,
   $$\operatorname{fr}_{\mathbb F}(T_n)\ \ge\ \frac{n}{80\log_2 n}.$$
2. **[proved]** Corollary (barrier). W.h.p., no fitting-rank certificate on $T_n$ itself, over
   any field, proves $2^{\Sigma(T_n)}<n/(80\log_2 n)$. The best known bound
   $O(n/(\ln n)^{\log_3 2})$ (12-03 Claim 1) can be improved by this method by at most a factor
   $O((\ln n)^{1-\log_3 2})$. Proving Alon's conjecture needs a converse that is not a
   fitting-rank bound on $T_n$. Examples are certificates on powers $T_n^k$, which are
   separately limited by $\sqrt n$ (12-03 Claim 3), or a non-rank argument.
3. **[proved]** Let $M$ be an $m\times m$ fooling matrix over any field. Suppose every index $u$
   has at most $D$ indices $v\ne u$ with $M_{uv}\ne0$ or $M_{vu}\ne0$. Then
   $\operatorname{rank}M\ge m/(D+1)$. In particular, if every row and column has at most $w+1$
   nonzeros, then $m/\operatorname{rank}M\le 2w+1$.
4. **[sketch]** (Reduction of the sparse-packing route to one finite matrix.) Let $B$ be a fixed
   $m_0\times m_0$ fooling matrix over a field $\mathbb F$ with rank $r_0<m_0$, and suppose every
   row and column of $B$ has at most $w_0+1$ nonzeros. Put
   $\theta_B=\ln(m_0/r_0)/\ln(w_0+1)$. Then w.h.p.
   $2^{\Sigma(T_n)}=O\bigl(n/(\ln n)^{\theta_B}\bigr)$. By Claim 3,
   $\theta_B\le\ln(2w_0+1)/\ln(w_0+1)$, so this route can never beat $n/\ln n$ up to constants,
   consistent with Claim 1. The FHLT GF(2) family used in 12-03 gives $\theta_B\uparrow\log_3 2$:
   0.6112, 0.6232 and 0.6282 for $s=1,2,3$.
5. **[proved, exhaustive computation]** Consider every binary circulant fooling matrix of odd order
   $3\le m\le129$ with GF(2)-rank at most 13. The largest value of $\theta_B$ is $0.6282$,
   attained at $m=73$, rank 9 and row weight 28 (the FHLT matrix with $s=3$). No such matrix
   beats $\log_3 2\approx0.6309$. At $m=7$ and $m=21$ the optimum is again the FHLT matrix
   (0.6112 and 0.6232).

## Details

### Claim 1

ABGMM (arXiv:1809.01873v2, Thm. 1.2, §§2–3) prove the following for $G(n,p)$. Suppose
$\operatorname{minrank}_{\mathbb F}(G)\le k$. By Lemma 2.2 (from GRW), the witnessing matrix has
an $(n',k',s')$-principal submatrix $M'$ on a vertex set $U$ with $k'/n'\le k/n$. By Lemma 2.4,
the number of zero patterns of such matrices is at most $\binom{n'}{k'}^2 n'^{20k's'/n'}$. This
lemma holds over every field; it rests on the Rónyai–Babai–Ganapathy count. By Lemma 2.5,
$s'\ge n'^2/(4k')$. The only probabilistic step bounds, for fixed $U$ and a fixed zero pattern
$P$ with nonzero diagonal, the probability that $G$ is compatible with $P$ by
$p^{(s'-n')/2}$.

For a tournament with fitting matrices, let $E_P$ be the set of unordered pairs $\{i,j\}\subseteq U$
with $P_{ij}\ne0$ or $P_{ji}\ne0$. Each pair contributes at most two of the $s'-n'$ off-diagonal
nonzeros, so $|E_P|\ge(s'-n')/2$. Compatibility forces the following for each $\{i,j\}\in E_P$:

- if $P_{ij}\ne0\ne P_{ji}$, compatibility is impossible;
- if only $P_{ij}\ne0$, the arc must be $j\to i$;
- if only $P_{ji}\ne0$, the arc must be $i\to j$.

The orientations of distinct pairs are independent fair bits. The compatibility probability is
therefore at most $2^{-|E_P|}\le(1/2)^{(s'-n')/2}$, which is exactly the $G(n,p)$ bound at
$p=1/2$.

The rest of the ABGMM computation, display (1) and the case $p\le1/2$, carries over unchanged.
It gives failure probability $\sum_{n'}O(n^{-n'})=O(1/n)$ for
$k\le n\ln 2/(80\ln n)=n/(80\log_2 n)$, with
$n^{20k/n}\le 2^{1/4}=(1/p)^{1/4}$. The tournament model is not $G(n,1/2)$: the allowed nonzero
positions $(u,v)$ and $(v,u)$ are complementary. Only the per-pair independence across distinct
unordered pairs is used, and that holds.

### Claim 2

All upper bounds in prior attempts are fitting-rank certificates. In Alon's degree bound
(11-29 attempt), $M_{xv}=f_x(v)$ with $f_x(y)=\prod_{w\in N^+(x)}(y-w)$, and the rank is at most
$\Delta^++1$. The block-diagonal packings of 12-02 and 12-03 are fitting matrices of $T_n$ itself.
Claim 1 bounds the rank of all of them from below. The factor $(\ln n)^{1-\log_3 2}$ is the ratio
of $n/(\ln n)^{\log_3 2}$ to $n/\ln n$.

### Claim 3

Let $H$ be the graph on the indices with $u\sim v$ if $M_{uv}\ne0$ or $M_{vu}\ne0$. Its maximum
degree is at most $D$, so it has an independent set $I$ with $|I|\ge m/(D+1)$ (greedy). The
principal submatrix $M[I]$ is diagonal with nonzero diagonal, so
$\operatorname{rank}M\ge|I|$. With at most $w$ off-diagonal nonzeros per row and per column we
have $D\le2w$.

### Claim 4 (sketch)

Three facts give the reduction.

- *Fooling is preserved by tensor powers.* We have
  $(A\otimes B)\circ(A\otimes B)^{\mathsf T}=(A\circ A^{\mathsf T})\otimes(B\circ B^{\mathsf T})$,
  which is diagonal with nonzero diagonal. Rank and row/column weights are multiplicative.
- *Choice of power.* $B^{\otimes j}$ has $m_0^j$ indices, rank $r_0^j$, and constrained degree
  $D_j\le2((w_0+1)^j-1)$. Choose $j$ maximal with $D_j\le(\ln n)/10$. Then
  $m_0^j=(w_0+1)^{j\ln m_0/\ln(w_0+1)}$ is polylogarithmic.
- *Embedding.* A fooling matrix fits any tournament that orients each constrained pair the way
  its nonzero entry requires. The greedy one-third-neighbourhood embedding and the repeated
  removal of copies from 12-03 §1 use only the constrained-degree bound $D\le(\ln n)/10$ and
  polylogarithmic block size.

The resulting rank is at most
$$\frac{n}{m_0^j}\,r_0^j+\lceil\sqrt n\rceil=n\,\bigl((w_0+1)^j\bigr)^{-\theta_B}+O(\sqrt n),$$
and $(w_0+1)^j=\Theta(\ln n)$.

I label this a sketch only because I did not re-verify every constant of the 12-03 embedding for
a general base. The argument there is written for the FHLT support but uses nothing else about
it.

### Claim 5 (computation)

For a binary circulant $M_{ij}=g(j-i)$ on $\mathbb Z_m$, the GF(2)-rank equals
$m-\deg\gcd(g,x^m-1)$. So every circulant of rank $\le R$ lies in a cyclic code
$\{h\,a\}$ with $h=(x^m-1)/q$, where $q\mid x^m-1$ and $\deg q\le R$. The script enumerates all
such $q$ and all $2^{\deg q}$ codewords. For each codeword it tests whether some cyclic shift of
its support contains 0 and meets its negative only in 0. For odd $m$ this holds iff some $t$ in
the support has $2t$ outside the sumset of distinct support pairs. For each surviving codeword
it records $\theta=\ln(m/\mathrm{rank})/\ln(\mathrm{weight})$.

Code: [code/circulant_fooling_search.py](code/circulant_fooling_search.py), run as
`python3 circulant_fooling_search.py 129 13` (about 2 minutes). The search is exhaustive only
within this class: binary, circulant, odd order at most 129, rank at most 13. It says nothing
about non-circulant matrices, other fields, or larger parameters.

Top output lines, sorted by $\theta$:

```
m=73 best theta=0.6282 rank=9 weight=28
m=21 best theta=0.6232 rank=5 weight=10
m=7  best theta=0.6112 rank=3 weight=4    supp=[0,1,2,4]  (quadratic residues of 7, plus 0)
m=3/9/15 best theta=0.5850 (cyclic triangle and its blow-ups)
m=35 best theta=0.5805 rank=7 weight=16
m=63 best theta=0.5535 rank=12 weight=20
```

## Dead ends

- **Nonnegative (set-pair) constructions of sparse fooling matrices: [proved] impossible beyond
  $m\le r$.** Take $M=AB^{\mathsf T}$ with $0/1$ (or nonnegative real) $A,B$, i.e. sets
  $A_u,B_u\subseteq[r]$ with $A_u\cap B_u\ne\emptyset$ and, for $u\ne v$, $A_u\cap B_v=\emptyset$
  or $A_v\cap B_u=\emptyset$. Pick a witness $x_u\in A_u\cap B_u$. If $x_u=x_v$ for $u\ne v$,
  then $x_u$ lies in both $A_u\cap B_v$ and $A_v\cap B_u$, a contradiction. So the witnesses are
  distinct and $m\le r$. Ratio $m/r>1$ requires cancellation, i.e. signed or
  positive-characteristic entries.
- **Antisymmetric simplex codewords (hoping for $\theta\to1$).** The binary simplex code of
  length $2^t-1$ has dimension $t$ and all weights $2^{t-1}$. An antisymmetric codeword would be
  a fooling circulant with $\theta\to1$. Such codewords exist for $t=2$ (the cyclic triangle) and
  $t=3$ (the QR code of length 7). Since $m\le\operatorname{rank}^2$ for fooling matrices
  ($\operatorname{rank}(M\circ M^{\mathsf T})\le\operatorname{rank}(M)^2$), they cannot exist for
  $t\ge5$. The Claim 5 search rules out $t=4$: a rank-4, weight-8 antisymmetric circulant of
  order 15 would have $\theta=0.636$ and was not found. Dense low-rank fooling matrices are
  capped by $m\le r^2$; sparse ones are what Claim 4 needs.
- **Random GF(2) vector assignments.** Choosing $a_u,b_u\in\mathbb F_2^r$ at random and asking
  for fitting blocks gives each pair a compatibility chance of $1/2$. The expected-count
  threshold is $m\approx 2\log_2 n+4r$, a constant ratio $m/r$ `[heuristic]`. Unstructured
  vectors are useless.
- **Complex circulants `[heuristic]`.** Over $\mathbb C$ the Donoho–Stark/Meshulam uncertainty
  principle gives $(w+1)\,r\ge m$ for a circulant with symbol of support size $w+1$, i.e.
  $m/r\le w+1$. Equality holds only for subgroup-type supports, which are symmetric and hence
  excluded by the fooling condition. I did not turn this into a quantitative bound $\theta<1$.
- **Extending Claim 1 to $T_n^2$.** In a general word set $U\subseteq V^2$, one tournament bit
  $\{a,b\}$ is shared by every word pair whose first or second coordinates are $\{a,b\}$. The
  per-pair independence used in Claim 1 fails, and a Finner-type bound needs bounded bit
  multiplicity. That only holds for injective projections, as in the 12-06 attempt. Restricting
  a fitting matrix of $T^2$ to a fiber gives only
  $\operatorname{fr}(T^2)\ge\operatorname{fr}(T)$, which is weaker than the $\sqrt n$ barrier
  after normalisation. Left open.

## What remains open

- Alon's Conjecture 4.1 itself.
- The exact order of $\operatorname{fr}(T_n)$, which is now known to lie between
  $n/(80\log_2 n)$ and $O(n/(\ln n)^{\log_3 2})$.
- Whether sparse fooling matrices with $\theta_B>\log_3 2$ exist, or whether $\theta_B\to1$ along
  some family. The latter would give $2^{\Sigma(T_n)}=O(n/\log n)$.
- Lower bounds for fitting rank of $T_n^k$, $k\ge2$, beyond the deterministic $n^{k/2}$.

## Verification

Claim 1 was checked line by line against the ABGMM arXiv v2 text (§2, Lemmas 2.2–2.5; §3, proof
of Thm. 1.2). Claims 3 and the set-pair dead end are short and complete here. Claim 5 is
reproducible with the script above. There is no Lean formalization. The frozen `Statement`
concerns $\Sigma$ itself, and none of these results proves or disproves it. Formalizing Claim 1
would need the Rónyai–Babai–Ganapathy zero-pattern bound, which is not in `InfoTheory.Known`
or Mathlib.

## Novelty check

I searched for "minrank random tournament", "Haemers bound Sperner capacity tournament" and
"minrank random graphs" (2026-12-07). I checked GRW (arXiv:1607.04842) and ABGMM
(arXiv:1809.01873). Both treat $G(n,p)$ (GRW also directed $G(n,p)$ with independent ordered
pairs), not tournaments or Sperner capacity. arXiv:2108.10871 studies ranks of tournament
adjacency matrices, a different object. I found no statement of Claim 1 for tournaments or of
its Sperner-capacity consequence. Claim 1 is however a routine transfer; its value is the
barrier it sets for this problem. Claims 3–5 are elementary, and I have not seen them stated
for this problem.

## References

- N. Alon, "On the capacity of digraphs," *European J. Combin.* 19 (1998) 1–5, Thm. 1.2 and
  Conj. 4.1.
- A. Golovnev, O. Regev, O. Weinstein, "The minrank of random graphs," APPROX/RANDOM 2017;
  *IEEE Trans. Inf. Theory* 64 (2018). arXiv:1607.04842.
- N. Alon, I. Balla, L. Gishboliner, A. Mond, F. Mousset, "The minrank of random graphs over
  arbitrary fields," *Israel J. Math.* (2020). arXiv:1809.01873v2 read.
- L. Rónyai, L. Babai, M. Ganapathy, "On the number of zero-patterns of a sequence of
  polynomials," *J. AMS* 14 (2001).
- M. Friesen, A. Hamed, T. Lee, D. O. Theis, "Fooling-sets and rank," *European J. Combin.* 48
  (2015).
- R. Meshulam, "An uncertainty inequality for finite abelian groups," *European J. Combin.* 27
  (2006).
- Prior attempts in this directory, especially
  [2026-12-02-codex-open-codes.md](2026-12-02-codex-open-codes.md),
  [2026-12-03-codex-attack-sperner.md](2026-12-03-codex-attack-sperner.md),
  [2026-12-03-codex-scheduled.md](2026-12-03-codex-scheduled.md),
  [2026-12-04-codex-scheduled.md](2026-12-04-codex-scheduled.md) and
  [2026-12-06-codex-scheduled.md](2026-12-06-codex-scheduled.md) (`bf93a977`).
