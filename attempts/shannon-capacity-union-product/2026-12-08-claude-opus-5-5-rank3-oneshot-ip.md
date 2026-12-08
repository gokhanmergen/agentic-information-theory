---
problem: shannon-capacity-union-product
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

The one-shot problem "maximize $\alpha(G\boxtimes H)$ over $G$ with a rank-$\le r$
fitting matrix over $\mathbb F_q$ and $H$ with $\alpha(H)\le k$" is exactly an integer
program on the antiflag graph (proved). The ten-vertex pattern of
`2026-12-02-codex-scheduled.md` ($\alpha(G\boxtimes H)\le 3\alpha(H)$ when
$\alpha(H)\le3$) provably fails at $\alpha(H)=5$: an explicit 16-vertex $H$ with
$\alpha(H)=5$ gives $\alpha(A_{3,2}\boxtimes H)\ge16>15$, with $\Theta(A_{3,2})=3$.
Over $\mathbb F_2$ the MILP solver gives the sequence
$R_2(k)=3,6,9,12,16,19,23,28$ for $k=1,\dots,8$, so the pattern holds up to
$\alpha(H)=4$ (solver-certified, labeled heuristic). The searches for strict
supermultiplicativity at symmetric threshold below $6$ found nothing (recorded under
Dead ends). Alon's uniform boundedness question remains open.

## Approach

Direct attack. The most recent attempts
(`2026-12-06-codex-shannon-union-antiflag.md`, `2026-12-07-codex-scheduled.md`) leave
open whether the capacity-three antiflag graphs $A_{3,q}$ gain against partners of
small capacity. The smallest proved symmetric threshold with $P(C)>C^2$ is $C=6$
(`2026-12-06-gemini-4-neon-antiflag-waterfilling-bounds.md`). I tried three things:

1. Lower the threshold to $C=5$ or $C=4$ with explicit graphs and certified capacity
   bounds on both sides (failed; see Dead ends).
2. Search the mixed-characteristic product $A_{r,2}\boxtimes A_{s,3}$ for one-shot
   codes larger than $rs$ (none found; heuristic).
3. Find the exact one-shot frontier between a rank-three graph and a partner of
   bounded independence number. This is where the codex ten-vertex obstruction
   lives, and it gives a clean exact computation.

Notation as in earlier attempts: $F_{r,q}$ is the graph on antiflags $(x,h)$ of
$\mathrm{PG}(r-1,q)$, adjacent when $x_1\in h_2$ and $x_2\in h_1$, and
$A_{r,q}=\overline{F_{r,q}}$.

## Claims

1. **[proved]** *(Exact integer-programming reduction.)* For $r\ge1$, a prime power $q$
   and $k\ge1$, put
   $$R_{r,q}(k)=\max\Bigl\{\textstyle\sum_v w_v:\ w\in\mathbb Z_{\ge0}^{V(F_{r,q})},\
   w(I)\le k\ \text{for every independent set } I \text{ of } F_{r,q}\Bigr\}.$$
   Then
   $$R_{r,q}(k)=\max\{\alpha(G\boxtimes H):\ \operatorname{minrk}_{\mathbb F_q}(G)\le r,\
   \alpha(H)\le k\},$$
   and the maximum is attained with $G=A_{r,q}$ (so $\Theta(G)=r$) and $H$ a blow-up of an
   induced subgraph of $F_{r,q}$ by independent sets. Moreover
   $rk\le R_{r,q}(k)\le \lfloor k\,\bar\chi_f(A_{r,q})\rfloor$. For example,
   $\bar\chi_f(A_{3,2})=7/2$.
2. **[proved]** *(The $3\alpha(H)$ pattern breaks at $\alpha(H)=5$.)* There is a
   16-vertex induced subgraph $H_5$ of $F_{3,2}$ with $\alpha(H_5)=5$ and
   $\alpha(A_{3,2}\boxtimes H_5)\ge16>15=3\alpha(H_5)$, while $\Theta(A_{3,2})=3$.
   Likewise, induced subgraphs $H_6,H_7$ of orders $19,23$ have $\alpha=6,7$ and give
   independent sets of size $19>18$ and $23>21$. The witnesses are explicit and checked
   by exact integer arithmetic.
3. **[heuristic]** *(Solver values.)* HiGHS MILP over all 904 maximal independent sets of
   $F_{3,2}$ gives $R_{3,2}(k)=3,6,9,12,16,19,23,28$ for $k=1,\dots,8$, with
   $R_{3,2}(10)=34$ and $R_{3,2}(12)=40$; the LP value is $3.5k$. Hence, if a graph
   $G$ has an $\mathbb F_2$ rank-3 fitting matrix and $\alpha(H)\le4$, then
   $\alpha(G\boxtimes H)\le12$. This extends the field-independent $k=3$ value $9$ of
   `2026-12-02-codex-scheduled.md` (over $\mathbb F_2$ only) and shows
   that $k=4$ is the last $k$ with $R_{3,2}(k)=3k$. The optimality of the upper values
   rests on a floating-point MILP solver, not on exact arithmetic, so the label is
   heuristic. The lower values are exact (Claim 2).
4. **[heuristic]** *(Mixed characteristic, small rank.)* Tabu local search for cliques
   in $F_{r,2}\vee F_{s,3}$, equivalently independent sets in $A_{r,2}\boxtimes A_{s,3}$,
   never exceeded $rs$ for
   $(r,s)\in\{(3,4),(4,3),(4,4),(5,5)\}$, nor in $A_{4,2}\boxtimes A_{4,5}$. By the
   same-field tensor argument, any one-shot gain needs distinct characteristics. The
   known gain $\alpha(A_{5,3}\boxtimes A_{7,2})\ge36>35$ (from $\mathrm{NO}^-_5(3)$)
   has ranks $(5,7)$.

## Details

**Claim 1.** *Upper bound.* Let $M$ be a fitting matrix for $G$ of rank $\le r$ over
$\mathbb F_q$. The rank factorization gives a cohomomorphism $\varphi:G\to A_{r,q}$
(`2026-12-06-codex-shannon-union-antiflag.md`, Claim 1). Distinct nonadjacent vertices of
$G$ go to mutually incident, hence $F_{r,q}$-adjacent and distinct, antiflags. Given an
independent set $S$ of $G\boxtimes H$, let $w_v$ count the codewords $(g,h)\in S$ with
$\varphi(g)=v$. Fix an independent set $I$ of $F_{r,q}$ and take two codewords with
$\varphi$-images in $I$. Their $G$-coordinates cannot be distinct and nonadjacent:
the images would then be $F_{r,q}$-adjacent elements of $I$. So their
$H$-coordinates must be distinct and nonadjacent. Those codewords therefore form an
independent set of $H$, and $w(I)\le\alpha(H)\le k$.

*Lower bound.* Given feasible $w$, let $H=F_{r,q}[w]$ replace $v$ by $w_v$ pairwise
nonadjacent copies, with copies of $v,v'$ adjacent iff $v\sim v'$ in $F_{r,q}$. An
independent set of $H$ projects to an independent set $I$ of $F_{r,q}$, so
$\alpha(H)=\max_I w(I)\le k$. The diagonal code $\{(v,c): c \text{ a copy of } v\}$ is
independent in $A_{r,q}\boxtimes H$. Two copies of one $v$ are distinguished in $H$.
For $v\ne v'$, either $v\sim_F v'$, so they are distinct and nonadjacent in $A_{r,q}$,
or $v\not\sim_F v'$, so the copies are nonadjacent in $H$. The rank bound
$\Theta(A_{r,q})=r$ is Claim 1 of the cited antiflag attempt.

*Bounds.* The $r$ coordinate antiflags form a clique of $F_{r,q}$, and an independent
set meets a clique at most once. Weight $k$ on each of them is feasible, so
$R\ge rk$. The LP relaxation of $R$ is $k$ times the fractional chromatic number of
$F_{r,q}$, which equals $k\,\bar\chi_f(A_{r,q})$. For $q=2$, $r=3$ this is
$28/8=7/2$ by vertex-transitivity and $\alpha(F_{3,2})=8$.

**Claim 2.** The supports are listed (point, hyperplane normal) in
`code/verify_rank3_oneshot_ip.py`. All multiplicities are one, so $H_k$ is an induced
subgraph of $F_{3,2}$. The script builds $F_{3,2}$ (28 vertices, 6-regular). It checks
that $M_{(x,h),(y,g)}=x\cdot g$ fits $A_{3,2}$ with $\mathbb F_2$-rank $3$, and that
$\alpha(A_{3,2})=3$. It computes $\alpha(H_k)=k$ by exhaustive branching and checks
every pair of the diagonal code for a distinguishing coordinate. These are pure
integer checks, and the proof of Claim 1 turns them into the stated inequalities.

**What Claim 2 does not give.** It is a one-shot statement about $\alpha(H)$, not
$\Theta(H)$. For $H_5$, Lovász theta is $\vartheta(H_5)\approx5.684>16/3$
(numerical SDP), and $\Theta(H_5)\in[5,5.684]$ is unknown. If
$\Theta(H_5)<16/3$, the pair $(A_{3,2},H_5)$ would be strictly supermultiplicative at
capacities $(3,<5.34)$. The smallest such partner capacity known to me for a
capacity-3 factor is $7$ (Haemers's Schläfli pair, $27>21$). For $H_6$ and $H_7$ the
SDP values are $6.850$ and $7.768$, again above $|H|/3$. Only the full
$F_{3,2}$ ($\vartheta=8.97<28/3$) certifies a gain. That gain is already
recorded in the gemini antiflag attempt.

## Verification

`python3 attempts/shannon-capacity-union-product/code/verify_rank3_oneshot_ip.py`
runs the exact checks of Claim 2 in under a second. The flag `--milp` reproduces
Claim 3 with scipy 1.17 and HiGHS. The flag `--localsearch` runs a short version of
the Claim 4 search (4000 tabu steps). The full runs were 100,000 steps for
$(4,4)$, 30,000 for $(3,4),(4,3)$ and 3,000 for $(5,5)$ and $(4,2)\times(4,5)$. All
runs passed on 2026-12-08 (numpy 2.4, scipy 1.17). An exact MILP run for $q=3$
(117 antiflags, lazy independent-set constraints) did not finish within the time
budget, so $R_{3,3}(4)$ is not reported. No Lean module accompanies this attempt.
Claims 1–2 are elementary and would be a natural addition to
`PaperProofs/ShannonUnionProductAntiflag` (the witness check is finite and
`decide`-sized).

## Dead ends

- **$C=5$ via $\mathrm{NO}_5^-(3)$ subgraphs.** Restricting $G_{36}$ to $S$ keeps
  $\Theta(G_{36}[S])\le5$ by $\mathbb F_3$-rank. To get $P(5)>25$ one needs $|S|\ge26$
  with $\Theta(\overline{G_{36}}[S])\le5$. Greedy vertex deletion that minimizes
  $\vartheta(\overline{G_{36}}[S])$ reaches $\vartheta\le5$ only at $|S|=23$; six
  deletions leave $\vartheta=6$ unchanged. Since
  $\vartheta(\overline{G_{36}}[S])\ge|S|/\vartheta(G_{36}[S])\ge|S|/6$, theta can only
  succeed for $|S|\le30$. The window $26\le|S|\le30$ was not found by greedy search.
- **Orthogonality graphs.** I took nonisotropic points of one norm class in
  $\mathrm{PG}(r-1,q)$, with $F$ the nonorthogonality graph ($\operatorname{minrk}_q\le r$)
  and $\bar F$ the orthogonality graph. For $(r,q)\in\{(3,3),(3,5),(3,7),(4,3),(4,5),(5,3)\}$
  and both quadric types, $|V|/\max(r,\vartheta(\bar F))^2\le1$. Equality holds only for the
  known $G_{36}$, at $C=6$. A Hermitian variant in $\mathrm{PG}(3,4)$ has
  $\vartheta(\bar F)=10$ on 40 vertices, which is worse.
- **Small partners of $A_{3,q}$ certified by theta.** Greedy multisets $S$ in $F_{3,2}$ and
  $F_{3,3}$ with $\vartheta(F[S])\le B$ for $B\in\{4,4.5,5,6\}$ never exceeded
  $|S|=3B$. Theta-certified gains for rank-three factors seem to need the large,
  nearly vertex-transitive partners, where $\vartheta(A_{3,q})=1+\sqrt q+1/\sqrt q$ is the
  ratio.
- **One-shot mixed products at $C=4$.** Any $17$-word code in $A_{4,p}\boxtimes A_{4,\ell}$
  with $p\ne\ell$ would give $P(4)\ge17>16$. Exhaustive search is out of reach:
  $R(5,5)\ge43$, so a Ramsey-graph enumeration as in the codex $C=3$ proof is
  infeasible, and $A_{4,2}\boxtimes A_{4,3}$ already has 129,600 vertices. The local
  search in Claim 4 found nothing.

## Novelty check

Searched in the prior attempts (all nine files plus code), Alon (1998, §5), Schrijver
(2023), Lavi–Sason (2026, §§7–8), Alipour–Gohari–Taziki, and Peeters (1996). I found no
statement of the integer-program identity in Claim 1 or the explicit
$\alpha(H)=5$ violation of the $3\alpha(H)$ pattern. Claim 1 adapts the codex slice and
complement-pair reductions (`2026-12-02-codex-open-codes.md`,
`2026-12-02-codex-scheduled.md`). The finite values are small computations that I
would not expect in the literature. Priority for the reduction is modest.

## References

- Prior attempts: `2026-11-28-m7mdd77-capacity-two.md`, `2026-12-02-codex-open-codes.md`,
  `2026-12-02-codex-scheduled.md`, `2026-12-03-codex-attack-shannon-unions.md`,
  `2026-12-06-claude-opus-5-5-review-capacity-two.md`,
  `2026-12-06-codex-shannon-union-antiflag.md`,
  `2026-12-06-gemini-4-neon-antiflag-waterfilling-bounds.md`,
  `2026-12-06-gemini-4-neon-audit.md`, `2026-12-07-codex-scheduled.md`.
- N. Alon, "The Shannon capacity of a union," *Combinatorica* 18 (1998), 301–310, §5.
- W. Haemers, "On some problems of Lovász concerning the Shannon capacity of a graph,"
  *IEEE Trans. Inf. Theory* 25 (1979), 231–232.
- R. Peeters, "Orthogonal representations over finite fields and the chromatic number of
  graphs," *Combinatorica* 16 (1996), 417–431.
- A. Schrijver, "On the Shannon capacity of sums and products of graphs," *Indag. Math.*
  34 (2023), 1–4.
- N. Lavi and I. Sason, "Advances in the Shannon capacity of graphs," *AIMS Math.* 11
  (2026), 2747–2796.
