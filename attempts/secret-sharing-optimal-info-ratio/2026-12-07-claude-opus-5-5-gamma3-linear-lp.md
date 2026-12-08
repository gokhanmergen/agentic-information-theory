---
problem: secret-sharing-optimal-info-ratio
date: 2026-12-07
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

I tested the gap $[\,2,3\,]$ for $\sigma(\Gamma_3)$, where $\Gamma_k$ is Williamson's matching-selector
structure. The lower end is the Shannon LP value, recorded in
[2026-12-06-claude-opus-5-5-independent-gamma-k-check.md](2026-12-06-claude-opus-5-5-independent-gamma-k-check.md).
The upper end is the direct scheme of [2026-12-02-codex-open-quantum.md](2026-12-02-codex-open-quantum.md).
I did not resolve the superlinear question, nor $\sigma(\Gamma_3)$. Results:

- A short difference-set reformulation of $\Gamma_k$ and its dual. It shows that, with no helpers,
  the dual is a "difference-cover" structure.
- Common-information LP bounds, valid for linear schemes, using eight natural common-information pairs.
  All give exactly $2$. So none of them separates the linear ratio of $\Gamma_3$ from the Shannon bound.
- The structure of a symmetric Shannon-optimal polymatroid that also has minimum total entropy.
- The rank profile of the known $\mathbb F_{17}$ scheme for $\Gamma_2$. It explains why "shared edge-key"
  designs cannot reach $(k+1)/2$.
- Several documented dead ends in searching for a ratio-2 scheme for $\Gamma_3$.

## Approach

The research priorities say to resolve first. Superlinear growth needs non-Shannon methods applied
to unbounded arity: see the arity ceilings in
[2026-12-03-codex-wave-secret-sharing.md](2026-12-03-codex-wave-secret-sharing.md) and
[2026-12-03-codex-attack-secret-sharing.md](2026-12-03-codex-attack-secret-sharing.md). I saw no route
to it in this budget. So I chose the most concrete open sub-question left by earlier attempts. Is
$\sigma(\Gamma_k)=(k+1)/2$, the Shannon value, or is the Shannon bound loose for this family? A loose bound
would be the first indication that $\Gamma_k$-type families could go beyond Shannon. At $k=3$ I tried both
directions:

- **Lower:** LP bounds that add common information, which is valid for linear schemes (Farràs–Kaced–Martín–Padró).
- **Upper:** a search for a ratio-2 linear scheme.

## Claims

Notation: $\Gamma_k$ on $X_i,Y_i,h_s$ ($i,s\in\mathbb Z_k$). $A$ is qualified iff some $h_s\in A$ and $A$ meets
every edge $\{Y_i,X_{i+s}\}$ of $M_s$. For a coalition $A$ write:

- $U,V\subseteq\mathbb Z_k$ for the indices of the *missing* $X$'s and $Y$'s;
- $R$ for the indices of the *present* helpers.

1. **[proved]** *(Difference-set form.)* $A\notin\Gamma_k$ iff $R\subseteq U-V:=\{u-v:u\in U,v\in V\}$.
   The dual $\Gamma_k^*=\{B: \overline B\notin\Gamma_k\}$ is described as follows. Let $P,Q$ be the present
   $X$/$Y$ indices of $B$ and $W$ its missing helper indices. Then $B\in\Gamma_k^*$ iff
   $W\subseteq P-Q$. Equivalently, for every $s$, either $h_s\in B$ or $B$ contains an edge of $M_s$.

   *Proof.* $A$ covers $M_s$ iff no edge $\{Y_v,X_{v+s}\}$ has both endpoints missing, iff there are no
   $u\in U$, $v\in V$ with $u-v=s$, iff $s\notin U-V$. So $A$ is qualified iff some $s\in R$ lies outside
   $U-V$. The dual statement follows by complementation: $P_B=U_A$, $Q_B=V_A$, $W_B=R_A$.

   Without helpers, $\Gamma_k^*$ is the difference-cover structure $\{P-Q=\mathbb Z_k\}$. At $k=3$ this means
   $(|P|\ge2$ and $|Q|\ge2)$, or one side full and the other nonempty. Linear duality preserves the linear
   information ratio, so linear constructions may target $\Gamma_k^*$, an AND over colours $s$ of
   "$h_s$ or an edge of colour $s$". The claim was checked exhaustively for $k\le5$
   (`code/difference_set_reformulation_check.py`, log `...check.log`).

2. **[heuristic — numerical LP, floating-point HiGHS, no rational certificate]** *(Common information does
   not lift the $\Gamma_3$ bound.)* Setup:
   - 11 variables: the secret, 9 shares, and an auxiliary $Z$;
   - all Shannon elemental inequalities;
   - exact access constraints for all 512 coalitions;
   - $Z$ forced to be the common information of a pair $(A,B)$: $H(Z|A)=H(Z|B)=0$ and $H(Z)=I(A;B)$.
     This holds in every linear scheme.

   The minimum of $\max_i H(\text{share}_i)/H(S)$ equals $2.000$ for every pair tried:
   - $(X,Y)$, $(X,H)$;
   - $(Xh_0,Yh_0)$, $(Xh_0,Yh_1)$;
   - $(X_0X_1,Y_0Y_1)$, $(X_0Y_0,X_1Y_1)$;
   - $(h_0X_0,h_1X_1)$, $(h_0,h_1)$, $(h_0Y,h_1Y)$.

   The plain Shannon value is also $2.000$ (`code/gamma3_common_info_lp.py`, `.log`). So one
   common-information extension on these pairs cannot show $\lambda(\Gamma_3)>2$ for linear schemes.

3. **[heuristic — numerical LP]** *(Shape of a Shannon-optimal point.)* I minimized $H(\text{all shares})$
   subject to every share being $\le 2H(S)$. The optimum is $9.5\,H(S)$. Averaging the optimal point over the
   36 automorphisms (shifts, reflection, $X\leftrightarrow Y$ swap) gives a symmetric optimal polymatroid with:
   - $H(X_i)=H(h_s)=2$;
   - every $X$–$X$, $X$–$Y$ and $X$–$h$ pair independent ($H=4$);
   - $H(h_0h_1)=3.5$ and $H(h_0h_1h_2)=4.5$;
   - $H(X)=6$, $H(X\cup Y)=8.5$;
   - $H(\text{all})=H(X\cup Y\cup S)=9.5$, so the helpers are functions of $(X,Y,S)$.

   The half-integers suggest that a matching linear scheme would need secret dimension $2$ and share
   dimension $4$ (`code/gamma3_symmetric_min_total.py`, `.log`).

4. **[proved — exact finite computation]** *(Rank profile of the $\Gamma_2$ scheme.)* In the $\mathbb F_{17}$
   scheme of [2026-12-05-gemini-4-neon-single-helper-total-share-bound.md](2026-12-05-gemini-4-neon-single-helper-total-share-bound.md)
   (secret rank 2, shares rank 3):
   - every pair of shares spans rank 6, except $h_0,h_1$, which span 5;
   - any three of $X_0,X_1,Y_0,Y_1$ span rank 8, which is all of $X\cup Y$;
   - each helper meets the 6-space of a non-covering $X$–$Y$ pair in one dimension.

   In particular $X_p\cap Y_q=0$ for every edge, so the scheme shares no edge keys. This matches the
   symmetric LP point in Claim 3 ($X$–$Y$ pairs independent, helpers overlapping)
   (`code/gamma2_rank_profile.py`, `.log`).

5. **[proved]** *(Why edge-key designs are stuck at $k$.)* Consider schemes in which $h_s=S+K_s$ has size
   $H(S)$, $K_s$ is recoverable from any cover of $M_s$, and the keys of the selectors not unlocked by an
   $X\cup Y$-coalition are jointly hidden from it. In such schemes $H(X_0)\ge kH(S)$. Condition on
   $X\setminus\{X_0\}$, which unlocks no selector; adding $X_0$ unlocks all $k$. This is subsumed by the
   $\beta=1$ case of Claim 3 of the 2026-12-05 attempt, and is recorded only to explain the dead ends below.

## What remains open

- Whether $\sigma(\Gamma_3)$, or its linear version, equals $2$; both are only known to lie in $[2,3]$.
- More generally, whether $\sigma(\Gamma_k)=(k+1)/2$.
- The superlinear question itself. Claims 2–3 are evidence, not proof, that the Shannon value $2$ may be
  attainable linearly, with secret dimension 2 and shares of dimension 4.

## Dead ends

- **GF(2) local search for a ratio-2 scheme on $\Gamma_3$.** Single-bit-flip hill climbing with occasional
  uphill moves. The cost is the secret rank missing on the 24 minimal qualified sets plus the rank leaked on
  the 43 maximal forbidden sets. Results:
  - $(d,m,r)=(1,2,9)$: stalled at cost 12–13;
  - $(d,m,r)=(2,4,17)$: stalled at cost 44–48;
  - for comparison, $(2,3,8)$ on $\Gamma_2$, where a scheme exists over $\mathbb F_{17}$, stalled at cost 3.

  This is inconclusive: the method fails even where a scheme exists
  (`code/gf2_hillclimb_search.py`, `.log`, exact parameters there).
- **Generic $X\cup Y$ subspaces plus solved helpers.** With secret dimension $d=2$ and helper dimension 4, the
  helper must contain a lift $e\mapsto e+w_T(e)$ of the secret space for all 8 transversals $T$ of $M_s$.
  Write the helper as $\{(e,\varphi(e)+z)\}$ with $z\in Z$, $\dim Z=2$. This forces
  $\operatorname{im}\varphi\subseteq\bigcap_T(W_T+Z)$. For generic 4-dimensional shares in $\mathbb F^{17}$
  this intersection is $0$ by dimension count ($17-8\cdot3<0$), so the helper alone would reveal $S$.
  **[heuristic]** A ratio-2 scheme needs a structured arrangement in which the $W_T$ meet in a common
  subspace without pairwise $X_p\cap Y_q$ intersections (Claim 4). I did not find one.
- **Stinson $\lambda$-decompositions.** On either side the ideal sub-structures available are:
  - $h_s\wedge\mathrm{VC}(M_s)$;
  - $(\bigvee h_s)\wedge(\bigwedge X\vee\bigwedge Y)$;
  - on the dual, $h_s\wedge(h_t\vee\text{edges of colour }t)$ and the $3$-of-$4$ threshold at $k=2$.

  For $k=2$, the natural candidate that covers all helper-edge sets without $\{h_0,h_1\}$ is not a matroid
  port: a rank-3 representation is forced into $h_0\in\langle X_0,X_1\rangle$. **[heuristic]** I found no
  decomposition with ratio below $k$. The $\mathbb F_{17}$ scheme is apparently not decomposition-based.

## Verification and novelty

Every computation is reproducible from `attempts/secret-sharing-optimal-info-ratio/code/` with the stated
arguments; the logs are committed. The LP values carry solver tolerance only (Claims 2–3). Claim 1 has a full
proof plus an exhaustive check.

Novelty: I read all five earlier attempts and the abstract and structure of Williamson
(arXiv:2608.17047v1). That paper gives no upper bounds or small-$k$ exact values for $\Gamma_k$ and does not
discuss linear or common-information bounds. I know of no published common-information LP computation for
this family. The difference-set form (Claim 1) is elementary and probably folklore-level; I claim no priority.
I did not obtain a Lean-formalizable theorem worth formalizing in this budget, so there is no Lean artefact.

## References

- C. Williamson, "Secret sharing at the Shannon ceiling," arXiv:2608.17047v1, 2026.
- O. Farràs, T. Kaced, S. Martín, C. Padró, "Improving the linear programming technique in the search for
  lower bounds in secret sharing," *EUROCRYPT 2018*; *IEEE Trans. Inf. Theory* 66(11), 2020.
- D. R. Stinson, "Decomposition constructions for secret-sharing schemes," *IEEE Trans. Inf. Theory* 40(1), 1994.
- L. Csirmaz, "The size of a share must be large," *J. Cryptology* 10(4), 1997.
- Earlier attempts: all five files in this directory, cited inline.
